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

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2211_08256.BasicIdentities

/-!
# The $q$-Binomial Coefficient for Negative Arguments

This module formalizes Section 2 ("The q-Binomial Coefficient for Negative Arguments") of
M. J. Kronenburg, *The q-Binomial Coefficient for Negative Arguments and Some q-Binomial Summation
Identities* (`arXiv:2211.08256`), under standard Lean axioms:

1. **$q$-Pochhammer reversal identity**:
   $(a; q)_k = (-a)^k q^{k(k - 1)/2} (q^{1 - k} / a; q)_k$ for $k \in \mathbb{N}$ and nonzero
   $q, a$ in any field.
2. **Upper- and lower-argument negation transformations**:
   $\binom{n}{k}_q = (-1)^k q^{n k - k(k - 1)/2} \binom{-n + k - 1}{k}_q$ for $k \ge 0$ (proved
   across all $q \ne 0$, including roots of unity and $q = 1$), complementary symmetry
   $\binom{n}{n - k}_q = \binom{n}{k}_q$, and
   $\binom{n}{k}_q = (-1)^{n - k} q^{(n - k)(n + k + 1)/2} \binom{-k - 1}{n - k}_q$ for $k \le n$.
3. **Integer absorption, full negative-argument piecewise formula, and uniqueness**:
   denominator-cleared and divided integer absorption identities, the three-branch formula for
   $\binom{n}{k}_q$ when $n < 0$, and non-circular uniqueness of `qBinomInt` from the nonnegative
   $q$-Pochhammer quotient, symmetry, and negative-upper absorption when $q$ is not a nontrivial
   root of unity.
4. **Classical $q = 1$ reduction, explicit evaluations, palindromicity, and self-reciprocity**:
   specialization at $q = 1$ to `Ring.choose`, closed forms at $n = -1$ and $(n, k) = (-3, -5)$,
   palindromicity $a_j = a_{k(n - k) - j}$ of `QAnalogue.polyQBinom`, self-reciprocity
   $\binom{n}{k}_q = q^{k(n - k)} \binom{n}{k}_{q^{-1}}$ for all $n, k \in \mathbb{Z}$, and the
   resulting $q^{-1}$-binomial negation transformations.

## Main declarations

* `Papers.arxiv_2211_08256.qPochhammer_eq_neg_pow_mul_inv`,
  `Papers.arxiv_2211_08256.qPochhammer_eq_neg_pow_mul_inv_nat`:
  $q$-Pochhammer reversal formula in integer-exponent and natural-exponent forms.
* `Papers.arxiv_2211_08256.qBinomUpper_eq_neg_upper`,
  `Papers.arxiv_2211_08256.qBinomInt_ofNat_eq_neg_upper`,
  `Papers.arxiv_2211_08256.qBinomInt_eq_neg_upper`:
  upper-argument negation transformation for `qBinomUpper` and `qBinomInt`.
* `Papers.arxiv_2211_08256.qBinomInt_sub_self`,
  `Papers.arxiv_2211_08256.qBinomInt_eq_neg_lower`:
  complementary-index symmetry and lower-argument negation transformation for $k \le n$.
* `Papers.arxiv_2211_08256.one_sub_zpow_mul_qBinomInt_pred`,
  `Papers.arxiv_2211_08256.qBinomInt_pred_pred`,
  `Papers.arxiv_2211_08256.qBinomInt_absorption`,
  `Papers.arxiv_2211_08256.qBinomInt_of_neg`,
  `Papers.arxiv_2211_08256.eq_qBinomInt_of_symm_of_absorption`,
  `Papers.arxiv_2211_08256.eq_qBinomInt_of_symm_of_absorption_witness`:
  integer absorption identities, three-branch negative-upper formula, and axiomatic uniqueness of
  `qBinomInt` from nonnegative quotient values, symmetry, and negative-upper absorption.
* `Papers.arxiv_2211_08256.qBinomInt_one_ofNat_eq_ringChoose`,
  `Papers.arxiv_2211_08256.qBinomInt_one_ofNat_eq_ringChoose_of_charZero`,
  `Papers.arxiv_2211_08256.qBinomInt_one_of_neg`,
  `Papers.arxiv_2211_08256.qBinomInt_neg_one`,
  `Papers.arxiv_2211_08256.qBinomInt_neg_three_neg_five`:
  specialization at $q = 1$ and explicit evaluations at $n = -1$ and $(n, k) = (-3, -5)$.
* `Papers.arxiv_2211_08256.coeff_polyQBinom_palindromic`,
  `Papers.arxiv_2211_08256.qBinom_self_reciprocal`,
  `Papers.arxiv_2211_08256.qBinomInt_self_reciprocal`,
  `Papers.arxiv_2211_08256.qBinomInt_inv_eq_neg_upper`,
  `Papers.arxiv_2211_08256.qBinomInt_inv_eq_neg_lower`:
  palindromicity of Gaussian polynomials, self-reciprocity across all integer arguments, and
  negation transformations for $\binom{n}{k}_{q^{-1}}$.

## Source correspondence

* `main.tex` (Section 2, lines 103–233):
  - Theorem 2.1 (lines 107–128): `Papers.arxiv_2211_08256.qPochhammer_eq_neg_pow_mul_inv`,
    `Papers.arxiv_2211_08256.qPochhammer_eq_neg_pow_mul_inv_nat`.
  -  (Theorem 2.2, lines 129–143):
    `Papers.arxiv_2211_08256.qBinomUpper_eq_neg_upper`,
    `Papers.arxiv_2211_08256.qBinomInt_ofNat_eq_neg_upper`,
    `Papers.arxiv_2211_08256.qBinomInt_eq_neg_upper`.
  -  (Eq. 2.8, lines 153–155): `Papers.arxiv_2211_08256.qBinomInt_sub_self`.
  -  (Theorem 2.3, lines 144–158):
    `Papers.arxiv_2211_08256.qBinomInt_eq_neg_lower`.
  -  (Theorem 2.4 and absorption proof, lines 164–187):
    `Papers.arxiv_2211_08256.one_sub_zpow_mul_qBinomInt_pred`,
    `Papers.arxiv_2211_08256.qBinomInt_pred_pred`,
    `Papers.arxiv_2211_08256.qBinomInt_absorption`,
    `Papers.arxiv_2211_08256.qBinomInt_of_neg`,
    `Papers.arxiv_2211_08256.eq_qBinomInt_of_symm_of_absorption`,
    `Papers.arxiv_2211_08256.eq_qBinomInt_of_symm_of_absorption_witness`.
  - Classical $q = 1$ reduction (lines 188–189):
    `Papers.arxiv_2211_08256.qBinomInt_one_ofNat_eq_ringChoose`,
    `Papers.arxiv_2211_08256.qBinomInt_one_ofNat_eq_ringChoose_of_charZero`,
    `Papers.arxiv_2211_08256.qBinomInt_one_of_neg`.
  - Evaluations at $n = -1$ and $(-3, -5)$ (lines 190–203):
    `Papers.arxiv_2211_08256.qBinomInt_neg_one`,
    `Papers.arxiv_2211_08256.qBinomInt_neg_three_neg_five`.
  -  and palindromicity (lines 204–216):
    `Papers.arxiv_2211_08256.coeff_polyQBinom_palindromic`,
    `Papers.arxiv_2211_08256.qBinom_self_reciprocal`,
    `Papers.arxiv_2211_08256.qBinomInt_self_reciprocal`.
  - Reciprocal transformations (lines 217–232):
    `Papers.arxiv_2211_08256.qBinomInt_inv_eq_neg_upper`,
    `Papers.arxiv_2211_08256.qBinomInt_inv_eq_neg_lower`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_08256

/-! ### Arithmetic helpers for triangular integer exponents -/

section ArithmeticHelpers

private lemma two_dvd_mul_sub_one (x : ℤ) : 2 ∣ x * (x - 1) := by
  rcases Int.even_or_odd x with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨r * (2 * r - 1), by ring⟩
  · exact ⟨(2 * r + 1) * r, by ring⟩

private lemma two_mul_ediv_two_mul_sub_one (x : ℤ) : 2 * (x * (x - 1) / 2) = x * (x - 1) :=
  Int.mul_ediv_cancel' (two_dvd_mul_sub_one x)

private lemma two_dvd_mul_add_one (x : ℤ) : 2 ∣ x * (x + 1) := by
  have h : x * (x + 1) = (x + 1) * ((x + 1) - 1) := by ring
  rw [h]
  exact two_dvd_mul_sub_one (x + 1)

private lemma two_mul_ediv_two_mul_add_one (x : ℤ) : 2 * (x * (x + 1) / 2) = x * (x + 1) :=
  Int.mul_ediv_cancel' (two_dvd_mul_add_one x)

private lemma two_dvd_sub_mul_add_one (n k : ℤ) : 2 ∣ (n - k) * (n + k + 1) := by
  obtain ⟨m, hm⟩ := two_dvd_mul_sub_one (n - k)
  refine ⟨m + (n - k) * (k + 1), ?_⟩
  linear_combination hm

private lemma two_mul_ediv_two_sub_mul_add_one (n k : ℤ) :
    2 * ((n - k) * (n + k + 1) / 2) = (n - k) * (n + k + 1) :=
  Int.mul_ediv_cancel' (two_dvd_sub_mul_add_one n k)

private lemma int_mul_sub_one_div_two_nat (k : ℕ) :
    (k : ℤ) * ((k : ℤ) - 1) / 2 = ((k * (k - 1) / 2 : ℕ) : ℤ) := by
  cases k with
  | zero => simp
  | succ m =>
    have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hsub, Nat.add_sub_cancel, Int.natCast_ediv, Nat.cast_mul, Nat.cast_ofNat]

private lemma int_mul_add_one_div_two_nat (k : ℕ) :
    (k : ℤ) * ((k : ℤ) + 1) / 2 = ((k * (k + 1) / 2 : ℕ) : ℤ) := by
  have hcast : (k : ℤ) * ((k : ℤ) + 1) = ((k * (k + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, Int.natCast_ediv, Nat.cast_ofNat]

end ArithmeticHelpers

/-! ### $q$-Pochhammer reversal identity -/

section QPochhammerReversal

variable {K : Type*} [Field K]

/-- Natural-exponent reversal identity $(a; q)_k = (-a)^k q^{k(k - 1)/2} (q^{1 - k} / a; q)_k$ for
$q \ne 0$, $a \ne 0$, and $k \in \mathbb{N}$. -/
theorem qPochhammer_eq_neg_pow_mul_inv_nat {q a : K} (hq : q ≠ 0) (ha : a ≠ 0) (k : ℕ) :
    TauCeti.qPochhammer a q k =
      (-a) ^ k * q ^ (k * (k - 1) / 2) *
        TauCeti.qPochhammer (q ^ (1 - (k : ℤ)) / a) q k := by
  have hsum : k * (k - 1) / 2 = ∑ j ∈ Finset.range k, j := (Finset.sum_range_id k).symm
  have hqprod : q ^ (k * (k - 1) / 2) = ∏ j ∈ Finset.range k, q ^ (k - 1 - j) := by
    rw [hsum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_range_reflect (fun j ↦ q ^ j) k]
  have haprod : (-a) ^ k = ∏ _j ∈ Finset.range k, (-a) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, haprod, hqprod,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_range_reflect (fun j ↦ 1 - a * q ^ j) k]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjk : j < k := Finset.mem_range.mp hj
  have hexp : ((k - 1 - j : ℕ) : ℤ) + (1 - (k : ℤ)) + (j : ℤ) = 0 := by omega
  have hqcancel : q ^ (k - 1 - j) * q ^ (1 - (k : ℤ)) * q ^ j = 1 := by
    rw [← zpow_natCast q (k - 1 - j), ← zpow_natCast q j, ← zpow_add₀ hq, ← zpow_add₀ hq, hexp,
      zpow_zero]
  have hterm : (-a) * q ^ (k - 1 - j) * ((q ^ (1 - (k : ℤ)) / a) * q ^ j) = -1 := by
    calc
      (-a) * q ^ (k - 1 - j) * ((q ^ (1 - (k : ℤ)) / a) * q ^ j)
        = -(a * a⁻¹) * (q ^ (k - 1 - j) * q ^ (1 - (k : ℤ)) * q ^ j) := by
            rw [div_eq_mul_inv]; ring
      _ = -1 := by rw [mul_inv_cancel₀ ha, hqcancel, mul_one]
  rw [mul_sub, mul_one, hterm]
  ring

/-- Reversal identity $(a; q)_k = (-a)^k q^{k(k - 1)/2} (q^{1 - k} / a; q)_k$ with integer
triangular exponent for $q \ne 0$, $a \ne 0$, and $k \in \mathbb{N}$. -/
theorem qPochhammer_eq_neg_pow_mul_inv {q a : K} (hq : q ≠ 0) (ha : a ≠ 0) (k : ℕ) :
    TauCeti.qPochhammer a q k =
      (-a) ^ k * q ^ ((k : ℤ) * ((k : ℤ) - 1) / 2) *
        TauCeti.qPochhammer (q ^ (1 - (k : ℤ)) / a) q k := by
  rw [int_mul_sub_one_div_two_nat, zpow_natCast]
  exact qPochhammer_eq_neg_pow_mul_inv_nat hq ha k

end QPochhammerReversal

/-! ### Negation transformations and symmetry for integer $q$-binomial coefficients -/

section NegationTransformations

variable {K : Type*} [Field K]

private lemma qBinomUpper_negSucc_eq_neg_upper {q : K} (hq : q ≠ 0) (m k : ℕ) :
    qBinomUpper q (Int.negSucc m) k =
      (-1 : K) ^ k * q ^ (Int.negSucc m * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) *
        QAnalogue.qBinom q (m + k) k := by
  induction m generalizing k with
  | zero =>
    have hneg1 : (Int.negSucc 0 : ℤ) = -1 := rfl
    have hexp : (-1 : ℤ) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2 =
        -(((k * (k + 1) / 2 : ℕ) : ℤ)) := by
      rw [← int_mul_add_one_div_two_nat]
      have h1 := two_mul_ediv_two_mul_sub_one (k : ℤ)
      have h2 := two_mul_ediv_two_mul_add_one (k : ℤ)
      have hlin :
          2 * ((-1 : ℤ) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) -
            2 * (-((k : ℤ) * ((k : ℤ) + 1) / 2)) = 0 := by
        linear_combination -h1 + h2
      omega
    rw [hneg1, qBinomUpper_neg_one, zero_add, QAnalogue.qBinom_self, mul_one, hexp, zpow_neg,
      zpow_natCast]
  | succ m ih_m =>
    induction k with
    | zero => simp
    | succ k ih_k =>
      apply mul_left_cancel₀ (pow_ne_zero (k + 1) hq)
      have hp := qBinomUpper_succ_succ hq (Int.negSucc (m + 1)) k
      have hstep : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hstep] at hp
      have hlhs :
          q ^ (k + 1) * qBinomUpper q (Int.negSucc (m + 1)) (k + 1) =
            qBinomUpper q (Int.negSucc m) (k + 1) - qBinomUpper q (Int.negSucc (m + 1)) k := by
        linear_combination -hp
      rw [hlhs, ih_m (k + 1), ih_k]
      have hm1 : (Int.negSucc m : ℤ) = -((m : ℤ) + 1) := by omega
      have hm2 : (Int.negSucc (m + 1) : ℤ) = -((m : ℤ) + 2) := by omega
      have hexp1 :
          ((k + 1 : ℕ) : ℤ) +
              (Int.negSucc (m + 1) * ((k + 1 : ℕ) : ℤ) -
                ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) / 2) =
            Int.negSucc m * ((k + 1 : ℕ) : ℤ) -
              ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) / 2 := by
        rw [hm1, hm2]; ring
      have hexp2 :
          (Int.negSucc m * ((k + 1 : ℕ) : ℤ) -
              ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) / 2) + ((m + 1 : ℕ) : ℤ) =
            Int.negSucc (m + 1) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2 := by
        have h1 := two_mul_ediv_two_mul_sub_one ((k + 1 : ℕ) : ℤ)
        have h2 := two_mul_ediv_two_mul_sub_one (k : ℤ)
        rw [hm1, hm2]
        push_cast at h1 ⊢
        have hlin :
            2 * ((-((m : ℤ) + 1) * ((k : ℤ) + 1) -
                ((k : ℤ) + 1) * ((k : ℤ) + 1 - 1) / 2) + ((m : ℤ) + 1)) -
              2 * (-((m : ℤ) + 2) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) = 0 := by
          linear_combination -h1 + h2
        omega
      have hq1 :
          q ^ (k + 1) *
              q ^ (Int.negSucc (m + 1) * ((k + 1 : ℕ) : ℤ) -
                ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) / 2) =
            q ^ (Int.negSucc m * ((k + 1 : ℕ) : ℤ) -
              ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) / 2) := by
        rw [← zpow_natCast q (k + 1), ← zpow_add₀ hq, hexp1]
      have hq2 :
          q ^ (Int.negSucc m * ((k + 1 : ℕ) : ℤ) -
              ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) / 2) * q ^ (m + 1) =
            q ^ (Int.negSucc (m + 1) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) := by
        rw [← zpow_natCast q (m + 1), ← zpow_add₀ hq, hexp2]
      have hadd : m + 1 + (k + 1) = (m + k + 1) + 1 := by omega
      have hmk : m + k + 1 = m + (k + 1) := by omega
      have hmk' : m + k + 1 = m + 1 + k := by omega
      have hsub : m + k + 1 - k = m + 1 := by omega
      have hpas := QAnalogue.qBinom_succ_succ' q (m + k + 1) k
      rw [← hadd, hsub] at hpas
      calc
        (-1 : K) ^ (k + 1) *
            q ^ (Int.negSucc m * ((k + 1 : ℕ) : ℤ) -
              ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) / 2) *
            QAnalogue.qBinom q (m + (k + 1)) (k + 1) -
          (-1 : K) ^ k *
            q ^ (Int.negSucc (m + 1) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) *
            QAnalogue.qBinom q (m + 1 + k) k
          = (-1 : K) ^ (k + 1) *
              q ^ (Int.negSucc m * ((k + 1 : ℕ) : ℤ) -
                ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) / 2) *
              (QAnalogue.qBinom q (m + k + 1) (k + 1) +
                q ^ (m + 1) * QAnalogue.qBinom q (m + k + 1) k) := by
              rw [← hmk, ← hmk', ← hq2, pow_succ (-1 : K) k]
              ring
        _ = q ^ (k + 1) *
              ((-1 : K) ^ (k + 1) *
                q ^ (Int.negSucc (m + 1) * ((k + 1 : ℕ) : ℤ) -
                  ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) / 2) *
                QAnalogue.qBinom q (m + 1 + (k + 1)) (k + 1)) := by
              rw [← hpas, ← hq1]
              ring

/-- Upper-argument negation transformation
$\binom{n}{k}_q = (-1)^k q^{n k - k(k - 1)/2} \binom{-n + k - 1}{k}_q$ for `qBinomUpper` over any
field `K` with $q \ne 0$, $n \in \mathbb{Z}$, and $k \in \mathbb{N}$ (including at roots of unity
and $q = 1$). -/
theorem qBinomUpper_eq_neg_upper {q : K} (hq : q ≠ 0) (n : ℤ) (k : ℕ) :
    qBinomUpper q n k =
      (-1 : K) ^ k * q ^ (n * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) *
        qBinomUpper q (-n + (k : ℤ) - 1) k := by
  cases n with
  | negSucc m =>
    have harg : -Int.negSucc m + (k : ℤ) - 1 = ((m + k : ℕ) : ℤ) := by omega
    rw [harg, qBinomUpper_natCast]
    exact qBinomUpper_negSucc_eq_neg_upper hq m k
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast]
    rcases le_or_gt k m with hkm | hmk
    · have harg : -(m : ℤ) + (k : ℤ) - 1 = Int.negSucc (m - k) := by omega
      have hmk_add : m - k + k = m := Nat.sub_add_cancel hkm
      have hneg := qBinomUpper_negSucc_eq_neg_upper hq (m - k) k
      rw [← harg, hmk_add] at hneg
      have hexp :
          ((m : ℤ) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) +
              ((-(m : ℤ) + (k : ℤ) - 1) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) = 0 := by
        have h2 := two_mul_ediv_two_mul_sub_one (k : ℤ)
        have hlin :
            2 * (((m : ℤ) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) +
                ((-(m : ℤ) + (k : ℤ) - 1) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2)) = 0 := by
          linear_combination -2 * h2
        omega
      have hsign : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      have hqcancel :
          q ^ ((m : ℤ) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) *
              q ^ ((-(m : ℤ) + (k : ℤ) - 1) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) = 1 := by
        rw [← zpow_add₀ hq, hexp, zpow_zero]
      rw [qBinomUpper_natCast, hneg]
      calc
        QAnalogue.qBinom q m k
          = ((-1 : K) ^ k * (-1 : K) ^ k) *
              (q ^ ((m : ℤ) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) *
                q ^ ((-(m : ℤ) + (k : ℤ) - 1) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2)) *
              QAnalogue.qBinom q m k := by
              rw [hsign, hqcancel, one_mul, one_mul]
        _ = (-1 : K) ^ k * q ^ ((m : ℤ) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) *
              ((-1 : K) ^ k *
                q ^ ((-(m : ℤ) + (k : ℤ) - 1) * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) *
                QAnalogue.qBinom q m k) := by ring
    · cases k with
      | zero => omega
      | succ r =>
        have harg : -(m : ℤ) + ((r + 1 : ℕ) : ℤ) - 1 = ((r - m : ℕ) : ℤ) := by omega
        have hlt2 : r - m < r + 1 := by omega
        rw [qBinomUpper_natCast, QAnalogue.qBinom_eq_zero_of_lt q hmk, harg, qBinomUpper_natCast,
          QAnalogue.qBinom_eq_zero_of_lt q hlt2, mul_zero]

/-- Upper-argument negation transformation for `qBinomInt` at natural-number lower index
$k \in \mathbb{N}$: $\binom{n}{k}_q = (-1)^k q^{n k - k(k - 1)/2} \binom{-n + k - 1}{k}_q$ for
$q \ne 0$ and $n \in \mathbb{Z}$. -/
theorem qBinomInt_ofNat_eq_neg_upper {q : K} (hq : q ≠ 0) (n : ℤ) (k : ℕ) :
    qBinomInt q n (k : ℤ) =
      (-1 : K) ^ k * q ^ (n * (k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) / 2) *
        qBinomInt q (-n + (k : ℤ) - 1) (k : ℤ) := by
  rw [qBinomInt_ofNat_right, qBinomInt_ofNat_right]
  exact qBinomUpper_eq_neg_upper hq n k

/-- Upper-argument negation transformation
$\binom{n}{k}_q = (-1)^k q^{n k - k(k - 1)/2} \binom{-n + k - 1}{k}_q$ for $q \ne 0$,
$n \in \mathbb{Z}$, and integer $k \ge 0$. -/
theorem qBinomInt_eq_neg_upper {q : K} (hq : q ≠ 0) (n : ℤ) {k : ℤ} (hk : 0 ≤ k) :
    qBinomInt q n k =
      (-1 : K) ^ k * q ^ (n * k - k * (k - 1) / 2) * qBinomInt q (-n + k - 1) k := by
  cases k with
  | negSucc _ => omega
  | ofNat r =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact qBinomInt_ofNat_eq_neg_upper hq n r

/-- Complementary-argument symmetry $\binom{n}{n - k}_q = \binom{n}{k}_q$ for all
$n, k \in \mathbb{Z}$. -/
@[simp, grind =]
theorem qBinomInt_sub_self (q : K) (n k : ℤ) :
    qBinomInt q n (n - k) = qBinomInt q n k :=
  (qBinomInt_symm q n k).symm

/-- Lower-argument negation transformation
$\binom{n}{k}_q = (-1)^{n - k} q^{(n - k)(n + k + 1)/2} \binom{-k - 1}{n - k}_q$ for $q \ne 0$ and
integers $k \le n$. -/
theorem qBinomInt_eq_neg_lower {q : K} (hq : q ≠ 0) {n k : ℤ} (hkn : k ≤ n) :
    qBinomInt q n k =
      (-1 : K) ^ (n - k) * q ^ ((n - k) * (n + k + 1) / 2) *
        qBinomInt q (-k - 1) (n - k) := by
  have harg : -n + (n - k) - 1 = -k - 1 := by ring
  have hexp : n * (n - k) - (n - k) * (n - k - 1) / 2 = (n - k) * (n + k + 1) / 2 := by
    have h1 := two_mul_ediv_two_mul_sub_one (n - k)
    have h2 := two_mul_ediv_two_sub_mul_add_one n k
    have hlin :
        2 * (n * (n - k) - (n - k) * (n - k - 1) / 2) -
          2 * ((n - k) * (n + k + 1) / 2) = 0 := by
      linear_combination -h1 - h2
    omega
  rw [qBinomInt_symm q n k, qBinomInt_eq_neg_upper hq n (sub_nonneg.mpr hkn), harg, hexp]

end NegationTransformations

/-! ### Integer absorption, negative-argument formula, and axiomatic uniqueness -/

section AbsorptionAndNegativeFormula

variable {K : Type*} [Field K]

private lemma one_sub_zpow_mul_qBinomUpper_pred_succ {q : K} (hq : q ≠ 0) (n : ℤ) (r : ℕ) :
    (1 - q ^ n) * qBinomUpper q (n - 1) r =
      (1 - q ^ (r + 1)) * qBinomUpper q n (r + 1) := by
  have hn1 : n - 1 + 1 = n := sub_add_cancel n 1
  have hd := qBinomUpper_succ_succ' hq (n - 1) r
  rw [hn1] at hd
  have hs := one_sub_pow_mul_qBinomUpper_succ hq (n - 1) r
  have hexp : ((r + 1 : ℕ) : ℤ) + (n - 1 - (r : ℤ)) = n := by omega
  have hqprod : q ^ (r + 1) * q ^ (n - 1 - (r : ℤ)) = q ^ n := by
    rw [← zpow_natCast q (r + 1), ← zpow_add₀ hq, hexp]
  have hscal : 1 - q ^ n =
      (1 - q ^ (n - 1 - (r : ℤ))) + (1 - q ^ (r + 1)) * q ^ (n - 1 - (r : ℤ)) := by
    rw [sub_mul, one_mul, hqprod]; ring
  rw [hscal, add_mul, ← hs, hd]
  ring

private lemma one_sub_zpow_mul_qBinomUpper_pred_sub {q : K} (hq : q ≠ 0) (n : ℤ) (r : ℕ) :
    (1 - q ^ n) * qBinomUpper q (n - 1) r =
      (1 - q ^ (n - (r : ℤ))) * qBinomUpper q n r := by
  cases r with
  | zero => simp
  | succ t =>
    have hn1 : n - 1 + 1 = n := sub_add_cancel n 1
    have hp := qBinomUpper_succ_succ hq (n - 1) t
    rw [hn1] at hp
    have hs := one_sub_pow_mul_qBinomUpper_succ hq (n - 1) t
    have hexp_sub : n - ((t + 1 : ℕ) : ℤ) = n - 1 - (t : ℤ) := by omega
    have hexp_add : (n - 1 - (t : ℤ)) + ((t + 1 : ℕ) : ℤ) = n := by omega
    have hqprod : q ^ (n - 1 - (t : ℤ)) * q ^ (t + 1) = q ^ n := by
      rw [← zpow_natCast q (t + 1), ← zpow_add₀ hq, hexp_add]
    have hscal : 1 - q ^ n =
        (1 - q ^ (n - 1 - (t : ℤ))) * q ^ (t + 1) + (1 - q ^ (t + 1)) := by
      rw [sub_mul, one_mul, hqprod]; ring
    rw [hexp_sub, hscal, add_mul, hs, hp]
    ring

/-- Denominator-cleared integer absorption identity
$(1 - q^n) \binom{n - 1}{k - 1}_q = (1 - q^k) \binom{n}{k}_q$ for $q \ne 0$ and all
$n, k \in \mathbb{Z}$. -/
theorem one_sub_zpow_mul_qBinomInt_pred {q : K} (hq : q ≠ 0) (n k : ℤ) :
    (1 - q ^ n) * qBinomInt q (n - 1) (k - 1) = (1 - q ^ k) * qBinomInt q n k := by
  cases k with
  | ofNat r =>
    cases r with
    | zero =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_zero, zpow_zero, sub_self, zero_mul, zero_sub]
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · rw [qBinomInt_eq_zero_of_lt_of_neg q (by omega) (by decide), mul_zero]
      · simp
      · rw [qBinomInt_eq_zero_of_neg q (by omega) (by decide), mul_zero]
    | succ r =>
      have hk1 : Int.ofNat (r + 1) - 1 = (r : ℤ) := by
        simp only [Int.ofNat_eq_natCast]; omega
      have hk0 : Int.ofNat (r + 1) = ((r + 1 : ℕ) : ℤ) := rfl
      rw [hk1, hk0, qBinomInt_ofNat_right, qBinomInt_ofNat_right, zpow_natCast]
      exact one_sub_zpow_mul_qBinomUpper_pred_succ hq n r
  | negSucc s =>
    cases hnk : n - Int.negSucc s with
    | ofNat r =>
      have hnk' : (n - 1) - (Int.negSucc s - 1) = (r : ℤ) := by
        simp only [Int.ofNat_eq_natCast] at hnk; omega
      have hk_eq : Int.negSucc s = n - (r : ℤ) := by
        simp only [Int.ofNat_eq_natCast] at hnk; omega
      rw [qBinomInt_of_neg_of_le q (by omega) hnk', qBinomInt_of_neg_of_le q (by omega) hnk,
        hk_eq]
      exact one_sub_zpow_mul_qBinomUpper_pred_sub hq n r
    | negSucc t =>
      have hlt1 : n - 1 < Int.negSucc s - 1 := by omega
      have hlt2 : n < Int.negSucc s := by omega
      rw [qBinomInt_eq_zero_of_lt_of_neg q hlt1 (by omega),
        qBinomInt_eq_zero_of_lt_of_neg q hlt2 (by omega), mul_zero, mul_zero]

/-- Downward integer absorption identity
$\binom{n - 1}{k - 1}_q = \frac{1 - q^k}{1 - q^n} \binom{n}{k}_q$ for $q \ne 0$ and integers
$n, k \in \mathbb{Z}$ with $1 - q^n \ne 0$. -/
theorem qBinomInt_pred_pred {q : K} (hq : q ≠ 0) {n : ℤ} (hn : 1 - q ^ n ≠ 0) (k : ℤ) :
    qBinomInt q (n - 1) (k - 1) = ((1 - q ^ k) / (1 - q ^ n)) * qBinomInt q n k := by
  have hmul := one_sub_zpow_mul_qBinomInt_pred hq n k
  rw [div_mul_eq_mul_div]
  exact eq_div_of_mul_eq hn (by linear_combination hmul)

/-- Upward integer absorption identity
$\binom{n}{k}_q = \frac{1 - q^n}{1 - q^k} \binom{n - 1}{k - 1}_q$ for $q \ne 0$ and integers
$n, k \in \mathbb{Z}$ with $1 - q^k \ne 0$. -/
theorem qBinomInt_absorption {q : K} (hq : q ≠ 0) (n : ℤ) {k : ℤ} (hk : 1 - q ^ k ≠ 0) :
    qBinomInt q n k = ((1 - q ^ n) / (1 - q ^ k)) * qBinomInt q (n - 1) (k - 1) := by
  have hmul := one_sub_zpow_mul_qBinomInt_pred hq n k
  rw [div_mul_eq_mul_div]
  exact eq_div_of_mul_eq hk (by linear_combination -hmul)

/-- Three-branch evaluation of $\binom{n}{k}_q$ for negative integer upper index $n < 0$ and
arbitrary integer lower index $k \in \mathbb{Z}$ when $q \ne 0$, expressing $\binom{n}{k}_q$ in
terms of nonnegative-argument $q$-binomial coefficients. -/
theorem qBinomInt_of_neg {q : K} (hq : q ≠ 0) {n : ℤ} (hn : n < 0) (k : ℤ) :
    qBinomInt q n k =
      if 0 ≤ k then (-1 : K) ^ k * q ^ (n * k - k * (k - 1) / 2) * qBinomInt q (-n + k - 1) k
      else if k ≤ n then
        (-1 : K) ^ (n - k) * q ^ ((n - k) * (n + k + 1) / 2) * qBinomInt q (-k - 1) (n - k)
      else 0 := by
  cases n with
  | ofNat m => exact absurd hn (not_lt.mpr (Int.natCast_nonneg m))
  | negSucc m =>
    split_ifs with hk hkn
    · exact qBinomInt_eq_neg_upper hq (Int.negSucc m) hk
    · exact qBinomInt_eq_neg_lower hq hkn
    · exact qBinomInt_eq_zero_of_lt_of_neg q (by omega) (by omega)

/-- Non-circular uniqueness of `qBinomInt`: when $q \ne 0$ is not a nontrivial root of unity
($q^m \ne 1$ for all $m > 0$), `qBinomInt q` is the unique two-integer function $B : \mathbb{Z} \to
\mathbb{Z} \to K$ satisfying the $q$-Pochhammer quotient formula on $k \in \mathbb{N}$, symmetry
$B(n, k) = B(n, n - k)$, and the downward absorption law
$B(n - 1, k - 1) = \frac{1 - q^k}{1 - q^n} B(n, k)$ for $n < 0$. -/
theorem eq_qBinomInt_of_symm_of_absorption {q : K} (hq : q ≠ 0)
    (hroot : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {B : ℤ → ℤ → K}
    (h_nonneg : ∀ (n : ℤ) (k : ℕ),
      B n (k : ℤ) = TauCeti.qPochhammer (q ^ (n - (k : ℤ) + 1)) q k / TauCeti.qPochhammer q q k)
    (h_symm : ∀ n k : ℤ, B n k = B n (n - k))
    (h_abs : ∀ n k : ℤ, n < 0 → B (n - 1) (k - 1) = ((1 - q ^ k) / (1 - q ^ n)) * B n k)
    (n k : ℤ) :
    B n k = qBinomInt q n k := by
  have hB_nat : ∀ (u : ℤ) (r : ℕ), B u (r : ℤ) = qBinomInt q u (r : ℤ) := fun u r ↦ by
    have hpoch : TauCeti.qPochhammer q q r ≠ 0 :=
      TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ by
        rw [← pow_succ']; exact hroot (j + 1) (Nat.succ_pos j)
    rw [h_nonneg u r, qBinomInt_eq_qPochhammer_div hq u hpoch]
  have hB_zero_neg : ∀ (s : ℕ) (u : ℤ), u < Int.negSucc s → B u (Int.negSucc s) = 0 := by
    intro s
    induction s with
    | zero =>
      intro u hu
      have habs0 := h_abs (u + 1) 0 (by omega)
      have hsub_u : (u + 1) - 1 = u := by omega
      have hsub_0 : (0 : ℤ) - 1 = Int.negSucc 0 := rfl
      rwa [hsub_u, hsub_0, zpow_zero, sub_self, zero_div, zero_mul] at habs0
    | succ s ih =>
      intro u hu
      have habs_s := h_abs (u + 1) (Int.negSucc s) (by omega)
      have hsub_u : (u + 1) - 1 = u := by omega
      have hsub_s : Int.negSucc s - 1 = Int.negSucc (s + 1) := rfl
      rwa [hsub_u, hsub_s, ih (u + 1) (by omega), mul_zero] at habs_s
  cases k with
  | ofNat r => exact hB_nat n r
  | negSucc s =>
    cases hnk : n - Int.negSucc s with
    | ofNat r =>
      have hcast : Int.ofNat r = (r : ℤ) := rfl
      rw [h_symm n (Int.negSucc s), hnk, hcast, hB_nat n r, ← hcast, ← hnk,
        ← qBinomInt_symm q n (Int.negSucc s)]
    | negSucc t =>
      have hlt : n < Int.negSucc s := by omega
      rw [hB_zero_neg s n hlt, qBinomInt_eq_zero_of_lt_of_neg q hlt (by omega)]

/-- Concrete witness at $q = 1 / 2 \in \mathbb{Q}$ verifying that $q \ne 0$, $q^m \ne 1$ for all
$m > 0$, and `qBinomInt (1 / 2 : ℚ)` jointly satisfies every hypothesis of
`eq_qBinomInt_of_symm_of_absorption`. -/
theorem eq_qBinomInt_of_symm_of_absorption_witness :
    (1 / 2 : ℚ) ≠ 0 ∧
      (∀ m : ℕ, 0 < m → (1 / 2 : ℚ) ^ m ≠ 1) ∧
      (∀ (n : ℤ) (k : ℕ),
        qBinomInt (1 / 2 : ℚ) n (k : ℤ) =
          TauCeti.qPochhammer ((1 / 2 : ℚ) ^ (n - (k : ℤ) + 1)) (1 / 2 : ℚ) k /
            TauCeti.qPochhammer (1 / 2 : ℚ) (1 / 2 : ℚ) k) ∧
      (∀ n k : ℤ, qBinomInt (1 / 2 : ℚ) n k = qBinomInt (1 / 2 : ℚ) n (n - k)) ∧
      (∀ n k : ℤ, n < 0 →
        qBinomInt (1 / 2 : ℚ) (n - 1) (k - 1) =
          ((1 - (1 / 2 : ℚ) ^ k) / (1 - (1 / 2 : ℚ) ^ n)) * qBinomInt (1 / 2 : ℚ) n k) := by
  have hq : (1 / 2 : ℚ) ≠ 0 := by norm_num
  have hroot : ∀ m : ℕ, 0 < m → (1 / 2 : ℚ) ^ m ≠ 1 := fun m hm ↦
    (pow_lt_one₀ (by norm_num) (by norm_num) hm.ne').ne
  refine ⟨hq, hroot, fun n k ↦ qBinomInt_eq_qPochhammer_div hq n ?_,
    qBinomInt_symm (1 / 2 : ℚ), fun n k hn ↦ qBinomInt_pred_pred hq ?_ k⟩
  · refine TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ ?_
    rw [← pow_succ']; exact hroot (j + 1) (Nat.succ_pos j)
  · cases n with
    | ofNat m => exact absurd hn (not_lt.mpr (Int.natCast_nonneg m))
    | negSucc m =>
      have hneg : Int.negSucc m = -(((m + 1 : ℕ) : ℤ)) := rfl
      rw [hneg, zpow_neg, zpow_natCast]
      exact sub_ne_zero.mpr fun h ↦ hroot (m + 1) (Nat.succ_pos m) (inv_eq_one.mp h.symm)

end AbsorptionAndNegativeFormula

/-! ### Classical $q = 1$ reduction and explicit negative-argument evaluations -/

section ClassicalLimitAndExamples

variable {K : Type*} [Field K]

/-- Specialization at $q = 1$: for every $n \in \mathbb{Z}$ and $k \in \mathbb{N}$,
$\binom{n}{k}_1$ agrees with the generalized binomial coefficient `((Ring.choose n k : ℤ) : K)`. -/
theorem qBinomInt_one_ofNat_eq_ringChoose (n : ℤ) (k : ℕ) :
    qBinomInt (1 : K) n (k : ℤ) = ((Ring.choose n k : ℤ) : K) := by
  cases n with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, qBinomInt_natCast, QAnalogue.qBinom_one_left,
      Ring.choose_natCast, Int.cast_natCast]
  | negSucc m =>
    have hneg : Int.negSucc m = -(((m + 1 : ℕ) : ℤ)) := rfl
    have harg1 : -Int.negSucc m + (k : ℤ) - 1 = ((m + k : ℕ) : ℤ) := by omega
    have harg2 : (((m + 1 : ℕ) : ℤ)) + (k : ℤ) - 1 = ((m + k : ℕ) : ℤ) := by omega
    rw [qBinomInt_ofNat_eq_neg_upper (one_ne_zero : (1 : K) ≠ 0) (Int.negSucc m) k, one_zpow,
      mul_one, harg1, qBinomInt_natCast, QAnalogue.qBinom_one_left, hneg,
      Ring.choose_neg (((m + 1 : ℕ) : ℤ)) k, harg2, Ring.choose_natCast, Units.smul_def,
      zsmul_eq_mul, Int.coe_negOnePow, Int.natAbs_natCast, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast]

/-- Over a characteristic-zero field `K`, $\binom{n}{k}_1 = \mathrm{Ring.choose}(n, k)$ directly in
`K` for all $n \in \mathbb{Z}$ and $k \in \mathbb{N}$. -/
theorem qBinomInt_one_ofNat_eq_ringChoose_of_charZero [CharZero K] (n : ℤ) (k : ℕ) :
    qBinomInt (1 : K) n (k : ℤ) = Ring.choose (n : K) k := by
  rw [qBinomInt_one_ofNat_eq_ringChoose]
  exact Ring.map_choose (Int.castRingHom K) n k

/-- Classical $q = 1$ specialization of the three-branch negative-upper-index formula for
$n < 0$ and $k \in \mathbb{Z}$. -/
theorem qBinomInt_one_of_neg {n : ℤ} (hn : n < 0) (k : ℤ) :
    qBinomInt (1 : K) n k =
      if 0 ≤ k then (-1 : K) ^ k * qBinomInt (1 : K) (-n + k - 1) k
      else if k ≤ n then (-1 : K) ^ (n - k) * qBinomInt (1 : K) (-k - 1) (n - k)
      else 0 := by
  have h := qBinomInt_of_neg (one_ne_zero : (1 : K) ≠ 0) hn k
  simpa only [one_zpow, mul_one] using h

/-- Closed-form evaluation of $\binom{-1}{k}_q$ across all integers $k \in \mathbb{Z}$ for
$q \ne 0$: $(-1)^k q^{-k(k + 1)/2}$ if $k \ge 0$, and $(-1)^{k + 1} q^{-k(k + 1)/2}$ if
$k < 0$. -/
theorem qBinomInt_neg_one {q : K} (hq : q ≠ 0) (k : ℤ) :
    qBinomInt q (-1) k =
      if 0 ≤ k then (-1 : K) ^ k * q ^ (-(k * (k + 1) / 2))
      else (-1 : K) ^ (k + 1) * q ^ (-(k * (k + 1) / 2)) := by
  split_ifs with hk
  · have harg : -(-1 : ℤ) + k - 1 = k := by ring
    have hexp : (-1 : ℤ) * k - k * (k - 1) / 2 = -(k * (k + 1) / 2) := by
      have h1 := two_mul_ediv_two_mul_sub_one k
      have h2 := two_mul_ediv_two_mul_add_one k
      have hlin : 2 * ((-1 : ℤ) * k - k * (k - 1) / 2) - 2 * (-(k * (k + 1) / 2)) = 0 := by
        linear_combination -h1 + h2
      omega
    rw [qBinomInt_eq_neg_upper hq (-1) hk, harg, qBinomInt_self, mul_one, hexp]
  · have hkle : k ≤ -1 := by omega
    have harg : -1 - k = -k - 1 := by ring
    have hneg_pow : (-1 : K) ^ (-1 - k) = (-1 : K) ^ (k + 1) := by
      have hsub : (-1 : ℤ) - k = -(k + 1) := by ring
      rw [hsub, zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have hexp : (-1 - k) * (-1 + k + 1) / 2 = -(k * (k + 1) / 2) := by
      have h2 := two_mul_ediv_two_mul_add_one k
      obtain ⟨m, hm⟩ := two_dvd_mul_add_one k
      have hlhs : (-1 - k) * (-1 + k + 1) = (-m) * 2 := by linear_combination -hm
      rw [hlhs, Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]
      omega
    rw [qBinomInt_eq_neg_lower hq hkle, hneg_pow, hexp, harg, qBinomInt_self, mul_one]

/-- Explicit evaluation $\binom{-3}{-5}_q = q^{-7} \binom{4}{2}_q = q^{-7} (1 + q^2)(1 + q + q^2)$
for $q \ne 0$. -/
theorem qBinomInt_neg_three_neg_five {q : K} (hq : q ≠ 0) :
    qBinomInt q (-3) (-5) = q ^ (-7 : ℤ) * qBinomInt q 4 2 ∧
      qBinomInt q (-3) (-5) = q ^ (-7 : ℤ) * (1 + q ^ 2) * (1 + q + q ^ 2) := by
  have h1 : qBinomInt q (-3) (-5) = q ^ (-7 : ℤ) * qBinomInt q 4 2 := by
    have hlow := qBinomInt_eq_neg_lower (q := q) hq (by decide : (-5 : ℤ) ≤ -3)
    have hsub : (-3 : ℤ) - (-5) = 2 := by decide
    have harg : -(-5 : ℤ) - 1 = 4 := by decide
    have hexp : ((-3 : ℤ) - (-5)) * ((-3 : ℤ) + (-5) + 1) / 2 = (-7 : ℤ) := by decide
    rw [hlow, hexp, hsub, harg]; ring
  refine ⟨h1, ?_⟩
  have h4 : (4 : ℤ) = ((4 : ℕ) : ℤ) := rfl
  have h2 : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
  have h42 : qBinomInt q 4 2 = (1 + q ^ 2) * (1 + q + q ^ 2) := by
    rw [h4, h2, qBinomInt_natCast, QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_succ_succ,
      QAnalogue.qBinom_self, QAnalogue.qBinom_one_right, QAnalogue.qBinom_one_right]
    simp only [QAnalogue.qInt_succ, QAnalogue.qInt_zero]
    ring
  rw [h1, h42, mul_assoc]

end ClassicalLimitAndExamples

/-! ### Palindromicity of Gaussian polynomials and self-reciprocity -/

section PalindromicityAndReciprocity

open scoped Polynomial

private lemma coeff_polyQBinom_eq_zero_of_gt {R : Type*} [Semiring R] {n k m : ℕ}
    (hkn : k ≤ n) (hm : k * (n - k) < m) :
    (QAnalogue.polyQBinom R n k).coeff m = 0 := by
  induction n generalizing k m with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    have hm0 : 0 ≠ m := by omega
    rw [QAnalogue.polyQBinom_zero_right, Polynomial.coeff_one]
    split_ifs with h
    · exact absurd h.symm hm0
    · rfl
  | succ n ih =>
    cases k with
    | zero =>
      have hm0 : 0 ≠ m := by omega
      rw [QAnalogue.polyQBinom_zero_right, Polynomial.coeff_one]
      split_ifs with h
      · exact absurd h.symm hm0
      · rfl
    | succ r =>
      rcases eq_or_lt_of_le hkn with heq | hlt
      · obtain rfl : r = n := Nat.succ.inj heq
        have hm0 : 0 ≠ m := by omega
        rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_self, Polynomial.coeff_one]
        split_ifs with h
        · exact absurd h.symm hm0
        · rfl
      · have hrn : r + 1 ≤ n := Nat.le_of_lt_succ hlt
        have hr0 : r ≤ n := Nat.le_of_succ_le hrn
        have hsub : n + 1 - (r + 1) = n - r := Nat.succ_sub_succ_eq_sub n r
        rw [hsub] at hm
        have hmul_eq : (r + 1) * (n - r) = (r + 1) * (n - (r + 1)) + (r + 1) := by
          have hnr : n - r = (n - (r + 1)) + 1 := by omega
          rw [hnr, Nat.mul_succ]
        have hm2 : r * (n - r) < m :=
          (Nat.mul_le_mul_right (n - r) (Nat.le_succ r)).trans_lt hm
        rw [QAnalogue.polyQBinom_succ_succ, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
          ih hr0 hm2, add_zero]
        split_ifs with hrm
        · refine ih hrn ?_
          omega
        · rfl

/-- Coefficient palindromicity of the Gaussian $q$-binomial polynomial: for $k \le n$ and
$j \le k(n - k)$ over any commutative ring `R`, the coefficient of $X^j$ in
`QAnalogue.polyQBinom R n k` equals the coefficient of $X^{k(n - k) - j}$. -/
theorem coeff_polyQBinom_palindromic {R : Type*} [CommRing R] {n k j : ℕ}
    (hkn : k ≤ n) (hj : j ≤ k * (n - k)) :
    (QAnalogue.polyQBinom R n k).coeff j =
      (QAnalogue.polyQBinom R n k).coeff (k * (n - k) - j) := by
  induction n generalizing k j with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    simp only [Nat.sub_zero, mul_zero, nonpos_iff_eq_zero] at hj
    subst hj
    simp
  | succ n ih =>
    cases k with
    | zero =>
      simp only [zero_mul, nonpos_iff_eq_zero] at hj
      subst hj
      simp
    | succ r =>
      rcases eq_or_lt_of_le hkn with heq | hlt
      · obtain rfl : r = n := Nat.succ.inj heq
        simp only [Nat.sub_self, mul_zero, nonpos_iff_eq_zero] at hj
        subst hj
        simp
      · have hrn : r + 1 ≤ n := Nat.le_of_lt_succ hlt
        have hr0 : r ≤ n := Nat.le_of_succ_le hrn
        let d : ℕ := (r + 1) * (n - r)
        have hd_eq : (r + 1) * (n + 1 - (r + 1)) = d := by rw [Nat.succ_sub_succ_eq_sub]
        have hd1 : d = (r + 1) * (n - (r + 1)) + (r + 1) := by
          have hnr : n - r = (n - (r + 1)) + 1 := by omega
          change (r + 1) * (n - r) = (r + 1) * (n - (r + 1)) + (r + 1)
          rw [hnr, Nat.mul_succ]
        have hd2 : d = r * (n - r) + (n - r) := Nat.succ_mul r (n - r)
        have hjd : j ≤ d := by rwa [hd_eq] at hj
        have hdual :
            QAnalogue.polyQBinom R (n + 1) (r + 1) =
              QAnalogue.polyQBinom R n (r + 1) +
                Polynomial.X ^ (n - r) * QAnalogue.polyQBinom R n r := by
          rw [QAnalogue.polyQBinom_def, QAnalogue.polyQBinom_def, QAnalogue.polyQBinom_def]
          exact QAnalogue.qBinom_succ_succ' (Polynomial.X : R[X]) n r
        have hL :
            (QAnalogue.polyQBinom R (n + 1) (r + 1)).coeff j =
              (if r + 1 ≤ j then (QAnalogue.polyQBinom R n (r + 1)).coeff (j - (r + 1)) else 0) +
                (QAnalogue.polyQBinom R n r).coeff j := by
          rw [QAnalogue.polyQBinom_succ_succ, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
        have hR :
            (QAnalogue.polyQBinom R (n + 1) (r + 1)).coeff (d - j) =
              (QAnalogue.polyQBinom R n (r + 1)).coeff (d - j) +
                (if n - r ≤ d - j then
                  (QAnalogue.polyQBinom R n r).coeff (d - j - (n - r))
                else 0) := by
          rw [hdual, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
        rw [hd_eq, hL, hR]
        congr 1
        · split_ifs with hrj
          · have hj1 : j - (r + 1) ≤ (r + 1) * (n - (r + 1)) := by omega
            have hidx1 : (r + 1) * (n - (r + 1)) - (j - (r + 1)) = d - j := by omega
            rw [ih hrn hj1, hidx1]
          · symm
            exact coeff_polyQBinom_eq_zero_of_gt hrn (by omega)
        · split_ifs with hnrj
          · have hj2 : j ≤ r * (n - r) := by omega
            have hidx2 : r * (n - r) - j = d - j - (n - r) := by omega
            rw [ih hr0 hj2, hidx2]
          · exact coeff_polyQBinom_eq_zero_of_gt hr0 (by omega)

variable {K : Type*} [Field K]

/-- Self-reciprocity $\binom{n}{k}_q = q^{k(n - k)} \binom{n}{k}_{q^{-1}}$ for natural-number
Gaussian $q$-binomial coefficients with $k \le n$ and $q \ne 0$. -/
theorem qBinom_self_reciprocal {q : K} (hq : q ≠ 0) {n k : ℕ} (hkn : k ≤ n) :
    QAnalogue.qBinom q n k = q ^ (k * (n - k)) * QAnalogue.qBinom q⁻¹ n k := by
  let P : K[X] := QAnalogue.polyQBinom K n k
  let d : ℕ := k * (n - k)
  have hdeg : P.natDegree < d + 1 := by
    rw [Nat.lt_succ_iff, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    exact coeff_polyQBinom_eq_zero_of_gt hkn hm
  have heval_q : QAnalogue.qBinom q n k = ∑ j ∈ Finset.range (d + 1), P.coeff j * q ^ j := by
    rw [← QAnalogue.eval_polyQBinom q n k, Polynomial.eval_eq_sum_range' hdeg]
  have heval_inv :
      QAnalogue.qBinom q⁻¹ n k = ∑ j ∈ Finset.range (d + 1), P.coeff j * (q⁻¹) ^ j := by
    rw [← QAnalogue.eval_polyQBinom q⁻¹ n k, Polynomial.eval_eq_sum_range' hdeg]
  rw [heval_q, heval_inv, Finset.mul_sum]
  calc
    ∑ j ∈ Finset.range (d + 1), P.coeff j * q ^ j
      = ∑ j ∈ Finset.range (d + 1), P.coeff (d - j) * q ^ j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [coeff_polyQBinom_palindromic hkn hjd]
    _ = ∑ j ∈ Finset.range (d + 1), P.coeff j * q ^ (d - j) := by
          rw [← Finset.sum_range_reflect (fun j ↦ P.coeff j * q ^ (d - j)) (d + 1)]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub1 : d + 1 - 1 - j = d - j := by omega
          have hsub2 : d - (d - j) = j := by omega
          rw [hsub1, hsub2]
    _ = ∑ j ∈ Finset.range (d + 1), q ^ d * (P.coeff j * (q⁻¹) ^ j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hpow : q ^ (d - j) = q ^ d * (q⁻¹) ^ j := by
            have hmul : q ^ (d - j) * q ^ j = q ^ d := by
              rw [← pow_add, Nat.sub_add_cancel hjd]
            rw [eq_div_of_mul_eq (pow_ne_zero j hq) hmul, div_eq_mul_inv, inv_pow]
          rw [hpow]
          ring

private lemma qBinomInt_ofNat_self_reciprocal {q : K} (hq : q ≠ 0) (n : ℤ) (r : ℕ) :
    qBinomInt q n (r : ℤ) = q ^ ((r : ℤ) * (n - (r : ℤ))) * qBinomInt q⁻¹ n (r : ℤ) := by
  cases n with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, qBinomInt_natCast]
    rcases le_or_gt r m with hrm | hmr
    · have hexp : (r : ℤ) * ((m : ℤ) - (r : ℤ)) = ((r * (m - r) : ℕ) : ℤ) := by
        rw [← Nat.cast_sub hrm, ← Nat.cast_mul]
      rw [hexp, zpow_natCast]
      exact qBinom_self_reciprocal hq hrm
    · rw [QAnalogue.qBinom_eq_zero_of_lt q hmr, QAnalogue.qBinom_eq_zero_of_lt q⁻¹ hmr, mul_zero]
  | negSucc m =>
    have hq_inv : q⁻¹ ≠ 0 := inv_ne_zero hq
    have harg : -Int.negSucc m + (r : ℤ) - 1 = ((m + r : ℕ) : ℤ) := by omega
    have hrm : r ≤ m + r := Nat.le_add_left r m
    have hexp :
        (Int.negSucc m * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2) + ((r * m : ℕ) : ℤ) =
          (r : ℤ) * (Int.negSucc m - (r : ℤ)) -
            (Int.negSucc m * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2) := by
      have h2 := two_mul_ediv_two_mul_sub_one (r : ℤ)
      have hm : (Int.negSucc m : ℤ) = -((m : ℤ) + 1) := by omega
      rw [hm]
      push_cast
      have hlin :
          2 * ((-((m : ℤ) + 1) * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2) + (r : ℤ) * (m : ℤ)) -
            2 * ((r : ℤ) * (-((m : ℤ) + 1) - (r : ℤ)) -
              (-((m : ℤ) + 1) * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2)) = 0 := by
        linear_combination -2 * h2
      omega
    have hq_rel :
        q ^ (Int.negSucc m * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2) * q ^ (r * m) =
          q ^ ((r : ℤ) * (Int.negSucc m - (r : ℤ))) *
            (q⁻¹) ^ (Int.negSucc m * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2) := by
      rw [← zpow_natCast q (r * m), ← zpow_add₀ hq, inv_zpow, ← zpow_neg, ← zpow_add₀ hq,
        ← sub_eq_add_neg, hexp]
    have hsub : m + r - r = m := Nat.add_sub_cancel m r
    rw [qBinomInt_ofNat_eq_neg_upper hq (Int.negSucc m) r,
      qBinomInt_ofNat_eq_neg_upper hq_inv (Int.negSucc m) r, harg, qBinomInt_natCast,
      qBinomInt_natCast, qBinom_self_reciprocal hq hrm, hsub]
    calc
      (-1 : K) ^ r *
          q ^ (Int.negSucc m * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2) *
          (q ^ (r * m) * QAnalogue.qBinom q⁻¹ (m + r) r)
        = (-1 : K) ^ r *
            (q ^ (Int.negSucc m * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2) * q ^ (r * m)) *
            QAnalogue.qBinom q⁻¹ (m + r) r := by ring
      _ = q ^ ((r : ℤ) * (Int.negSucc m - (r : ℤ))) *
            ((-1 : K) ^ r *
              (q⁻¹) ^ (Int.negSucc m * (r : ℤ) - (r : ℤ) * ((r : ℤ) - 1) / 2) *
              QAnalogue.qBinom q⁻¹ (m + r) r) := by
            rw [hq_rel]; ring

/-- Self-reciprocity $\binom{n}{k}_q = q^{k(n - k)} \binom{n}{k}_{q^{-1}}$ across all integers
$n, k \in \mathbb{Z}$ for any nonzero $q \in K$. -/
theorem qBinomInt_self_reciprocal {q : K} (hq : q ≠ 0) (n k : ℤ) :
    qBinomInt q n k = q ^ (k * (n - k)) * qBinomInt q⁻¹ n k := by
  cases k with
  | ofNat r => exact qBinomInt_ofNat_self_reciprocal hq n r
  | negSucc s =>
    cases hnk : n - Int.negSucc s with
    | ofNat r =>
      have hcast : Int.ofNat r = (r : ℤ) := rfl
      have hsub_r : n - (r : ℤ) = Int.negSucc s := by rw [← hcast, ← hnk, sub_sub_cancel]
      have hexp : (r : ℤ) * (n - (r : ℤ)) = Int.negSucc s * (r : ℤ) := by rw [hsub_r, mul_comm]
      rw [qBinomInt_symm q n (Int.negSucc s), qBinomInt_symm q⁻¹ n (Int.negSucc s), hnk, hcast,
        qBinomInt_ofNat_self_reciprocal hq n r, hexp]
    | negSucc t =>
      have hlt : n < Int.negSucc s := by omega
      rw [qBinomInt_eq_zero_of_lt_of_neg q hlt (by omega),
        qBinomInt_eq_zero_of_lt_of_neg q⁻¹ hlt (by omega), mul_zero]

/-- Upper-argument negation transformation for reciprocal-base $q$-binomial coefficients:
$\binom{n}{k}_{q^{-1}} = (-1)^k q^{-(n k - k(k - 1)/2)} \binom{-n + k - 1}{k}_{q^{-1}}$ for
$q \ne 0$, $n \in \mathbb{Z}$, and $k \ge 0$. -/
theorem qBinomInt_inv_eq_neg_upper {q : K} (hq : q ≠ 0) (n : ℤ) {k : ℤ} (hk : 0 ≤ k) :
    qBinomInt q⁻¹ n k =
      (-1 : K) ^ k * q ^ (-(n * k - k * (k - 1) / 2)) * qBinomInt q⁻¹ (-n + k - 1) k := by
  rw [qBinomInt_eq_neg_upper (inv_ne_zero hq) n hk, inv_zpow, zpow_neg]

/-- Lower-argument negation transformation for reciprocal-base $q$-binomial coefficients:
$\binom{n}{k}_{q^{-1}} = (-1)^{n - k} q^{-(n - k)(n + k + 1)/2} \binom{-k - 1}{n - k}_{q^{-1}}$ for
$q \ne 0$ and integers $k \le n$. -/
theorem qBinomInt_inv_eq_neg_lower {q : K} (hq : q ≠ 0) {n k : ℤ} (hkn : k ≤ n) :
    qBinomInt q⁻¹ n k =
      (-1 : K) ^ (n - k) * q ^ (-((n - k) * (n + k + 1) / 2)) *
        qBinomInt q⁻¹ (-k - 1) (n - k) := by
  rw [qBinomInt_eq_neg_lower (inv_ne_zero hq) hkn, inv_zpow, zpow_neg]

end PalindromicityAndReciprocity

end Papers.arxiv_2211_08256

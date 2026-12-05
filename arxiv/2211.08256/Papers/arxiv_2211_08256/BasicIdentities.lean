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

public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.Analysis.QCalculus.QGamma

/-!
# Definitions and Basic Identities for $q$-Binomial Coefficients

This module formalizes Section 1 ("Definitions and Basic Identities") of M. J. Kronenburg,
*The q-Binomial Coefficient for Negative Arguments and Some q-Binomial Summation Identities*
(`arXiv:2211.08256`), under standard Lean axioms:

1. **Complex $q$-Gamma functional equation and complex $q$-binomial coefficients**:
   the functional equation $\Gamma_q(x + 1) = \frac{1 - q^x}{1 - q} \Gamma_q(x)$ on the full
   nonvanishing locus $(q^x; q)_\infty \ne 0$, the complex $q$-binomial coefficient
   $\binom{x}{y}_q = \frac{\Gamma_q(x + 1)}{\Gamma_q(y + 1) \Gamma_q(x - y + 1)}$, symmetry
   $\binom{x}{y}_q = \binom{x}{x - y}_q$, the absorption identity
   $\binom{x}{y}_q = \frac{1 - q^x}{1 - q^y} \binom{x - 1}{y - 1}$, and specialization to
   `QAnalogue.qBinom` at natural numbers $k \le n$.
2. **Integer-argument $q$-binomial coefficients, $q$-Pascal recurrences, product formulas, and
   boundary vanishing**:
   the extension `qBinomUpper` to upper index $n \in \mathbb{Z}$ and lower index $k \in \mathbb{N}$
   over an arbitrary field, both primary and dual $q$-Pascal recurrences across all $n \in
   \mathbb{Z}$, the $q$-Pochhammer quotient and finite-product representations, the full two-integer
   extension `qBinomInt` for $n, k \in \mathbb{Z}$ compatible with symmetry $\binom{n}{k}_q =
   \binom{n}{n - k}_q$, and the vanishing laws for $n \ge 0$ when $k > n$ or $k < 0$.

## Main declarations

* `Papers.arxiv_2211_08256.qGamma_add_one_of_ne_zero`,
  `Papers.arxiv_2211_08256.qGamma_add_one_eq_qNumber_mul`,
  `Papers.arxiv_2211_08256.qGamma_ne_zero_of_qPochhammerInf_ne_zero`:
  functional equation and nonvanishing of `QCalculus.qGamma` whenever $(q^x; q)_\infty \ne 0$.
* `Papers.arxiv_2211_08256.qBinomComplex`, `Papers.arxiv_2211_08256.qBinomComplex_symm`,
  `Papers.arxiv_2211_08256.qBinomComplex_sub_self`,
  `Papers.arxiv_2211_08256.qBinomComplex_absorption`,
  `Papers.arxiv_2211_08256.qBinomComplex_absorption_of_re_pos`,
  `Papers.arxiv_2211_08256.qBinomComplex_natCast`:
  complex $q$-binomial coefficient, symmetry, absorption identity, right half-plane specialization,
  and agreement with `QAnalogue.qBinom`.
* `Papers.arxiv_2211_08256.qBinomUpper`, `Papers.arxiv_2211_08256.qBinomUpper_succ_succ`,
  `Papers.arxiv_2211_08256.qBinomUpper_neg_one`,
  `Papers.arxiv_2211_08256.qBinomUpper_succ_succ'`,
  `Papers.arxiv_2211_08256.one_sub_pow_mul_qBinomUpper_succ`,
  `Papers.arxiv_2211_08256.qBinomUpper_mul_qPochhammer`:
  upper-integer $q$-binomial coefficient, primary and dual $q$-Pascal recurrences, evaluation at
  $n = -1$, multiplicative step identity, and denominator-cleared $q$-Pochhammer identity.
* `Papers.arxiv_2211_08256.qBinomInt`, `Papers.arxiv_2211_08256.qBinomInt_symm`,
  `Papers.arxiv_2211_08256.qBinomInt_add_eq_prod_Icc`,
  `Papers.arxiv_2211_08256.qBinom_add_eq_prod_Icc`,
  `Papers.arxiv_2211_08256.qBinomInt_eq_qPochhammer_div`,
  `Papers.arxiv_2211_08256.qBinomInt_eq_prod_Icc`,
  `Papers.arxiv_2211_08256.qBinomInt_eq_zero_of_gt`,
  `Papers.arxiv_2211_08256.qBinomInt_eq_zero_of_neg`:
  two-integer $q$-binomial coefficient, symmetry, finite-product and $q$-Pochhammer quotient
  identities, and boundary vanishing for $0 \le n < k$ and $k < 0 \le n$.

## Source correspondence

* `main.tex` (Section 1, lines 58–102):
  - : `Papers.arxiv_2211_08256.qBinomInt_add_eq_prod_Icc`,
    `Papers.arxiv_2211_08256.qBinom_add_eq_prod_Icc`.
  - : `Papers.arxiv_2211_08256.qBinomUpper_mul_qPochhammer`,
    `Papers.arxiv_2211_08256.qBinomInt_eq_qPochhammer_div`,
    `Papers.arxiv_2211_08256.qBinomInt_eq_prod_Icc`,
    `Papers.arxiv_2211_08256.qBinomInt_neg_two_two_witness`.
  - : `Papers.arxiv_2211_08256.qBinomComplex`,
    `Papers.arxiv_2211_08256.qBinomComplex_def`,
    `Papers.arxiv_2211_08256.qBinomComplex_natCast`.
  - : `Papers.arxiv_2211_08256.qBinomComplex_symm`,
    `Papers.arxiv_2211_08256.qBinomComplex_sub_self`,
    `Papers.arxiv_2211_08256.qBinomInt_symm`.
  - : `Papers.arxiv_2211_08256.qGamma_add_one_of_ne_zero`,
    `Papers.arxiv_2211_08256.qGamma_add_one_eq_qNumber_mul`,
    `Papers.arxiv_2211_08256.qGamma_ne_zero_of_qPochhammerInf_ne_zero`.
  - : `Papers.arxiv_2211_08256.qBinomComplex_absorption`,
    `Papers.arxiv_2211_08256.qBinomComplex_absorption_of_re_pos`,
    `Papers.arxiv_2211_08256.qBinomComplex_absorption_witness`.
  - : `Papers.arxiv_2211_08256.qBinomInt_eq_zero_of_gt`.
  - : `Papers.arxiv_2211_08256.qBinomInt_eq_zero_of_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_08256

/-! ### Complex $q$-Gamma functional equation and complex $q$-binomial coefficient -/

section ComplexQBinomial

private lemma norm_ofReal_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg hq0.le]
  exact hq1

private lemma qPochhammerInf_cpow_ne_zero_of_re_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : 0 < z.re) : TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ) ≠ 0 := by
  have hq : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have hz_norm : ‖(q : ℂ) ^ z‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
    exact Real.rpow_lt_one hq0.le hq1 hz
  exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz_norm

/-- Functional equation $\Gamma_q(x + 1) = \frac{1 - q^x}{1 - q}\,\Gamma_q(x)$ for $0 < q < 1$ and
any $x \in \mathbb{C}$ outside the pole set where $(q^x; q)_\infty = 0$. -/
theorem qGamma_add_one_of_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx : TauCeti.qPochhammerInf ((q : ℂ) ^ x) (q : ℂ) ≠ 0) :
    QCalculus.qGamma q (x + 1) = ((1 - (q : ℂ) ^ x) / (1 - (q : ℂ))) * QCalculus.qGamma q x := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  have h1q_ne' : (1 : ℂ) - (q : ℂ) ≠ 0 := by simpa using h1q_ne
  have hsub : (1 : ℂ) - (x + 1) = (1 - x) - 1 := by ring
  have hpow :
      ((1 - q : ℝ) : ℂ) ^ (1 - (x + 1)) = ((1 - q : ℝ) : ℂ) ^ (1 - x) / (1 - (q : ℂ)) := by
    rw [hsub, Complex.cpow_sub _ _ h1q_ne, Complex.cpow_one]
    push_cast
    rfl
  have hqx : (q : ℂ) ^ (x + 1) = (q : ℂ) ^ x * (q : ℂ) := by
    rw [Complex.cpow_add _ _ hq_ne, Complex.cpow_one]
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq_norm ((q : ℂ) ^ x)
  have hx_mul :
      (1 - (q : ℂ) ^ x) * TauCeti.qPochhammerInf ((q : ℂ) ^ x * (q : ℂ)) (q : ℂ) ≠ 0 := by
    rwa [← hshift]
  have h1qx_ne : 1 - (q : ℂ) ^ x ≠ 0 := left_ne_zero_of_mul hx_mul
  have hpoch_x1 : TauCeti.qPochhammerInf ((q : ℂ) ^ x * (q : ℂ)) (q : ℂ) ≠ 0 :=
    right_ne_zero_of_mul hx_mul
  rw [QCalculus.qGamma_def, QCalculus.qGamma_def, hpow, hqx, hshift]
  field_simp [h1q_ne', h1qx_ne, hpoch_x1]

/-- Reformulation of the $q$-Gamma functional equation in terms of `QCalculus.qNumber`:
$\Gamma_q(x + 1) = [x]_q \Gamma_q(x)$ whenever $0 < q < 1$ and $(q^x; q)_\infty \ne 0$. -/
theorem qGamma_add_one_eq_qNumber_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx : TauCeti.qPochhammerInf ((q : ℂ) ^ x) (q : ℂ) ≠ 0) :
    QCalculus.qGamma q (x + 1) = QCalculus.qNumber (q : ℂ) x * QCalculus.qGamma q x := by
  rw [QCalculus.qNumber_def, qGamma_add_one_of_ne_zero hq0 hq1 hx]

/-- Nonvanishing $\Gamma_q(x) \ne 0$ for $0 < q < 1$ whenever $(q^x; q)_\infty \ne 0$. -/
theorem qGamma_ne_zero_of_qPochhammerInf_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx : TauCeti.qPochhammerInf ((q : ℂ) ^ x) (q : ℂ) ≠ 0) :
    QCalculus.qGamma q x ≠ 0 := by
  have hq : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  rw [QCalculus.qGamma_def]
  refine div_ne_zero (mul_ne_zero ?_ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)) hx
  rw [Complex.cpow_def_of_ne_zero h1q_ne]
  exact Complex.exp_ne_zero _

/-- The complex $q$-binomial coefficient
$\binom{x}{y}_q = \frac{\Gamma_q(x + 1)}{\Gamma_q(y + 1)\,\Gamma_q(x - y + 1)}$ for real base $q$
and complex arguments $x, y \in \mathbb{C}$. -/
noncomputable def qBinomComplex (q : ℝ) (x y : ℂ) : ℂ :=
  QCalculus.qGamma q (x + 1) /
    (QCalculus.qGamma q (y + 1) * QCalculus.qGamma q (x - y + 1))

/-- Defining quotient formula for `qBinomComplex` in terms of `QCalculus.qGamma`. -/
theorem qBinomComplex_def (q : ℝ) (x y : ℂ) :
    qBinomComplex q x y =
      QCalculus.qGamma q (x + 1) /
        (QCalculus.qGamma q (y + 1) * QCalculus.qGamma q (x - y + 1)) := by rfl

/-- Symmetry identity $\binom{x}{y}_q = \binom{x}{x - y}_q$ for complex arguments
$x, y \in \mathbb{C}$. -/
theorem qBinomComplex_symm (q : ℝ) (x y : ℂ) :
    qBinomComplex q x y = qBinomComplex q x (x - y) := by
  rw [qBinomComplex_def, qBinomComplex_def, sub_sub_cancel, mul_comm]

/-- Complementary-argument simplification $\binom{x}{x - y}_q = \binom{x}{y}_q$ for complex
arguments $x, y \in \mathbb{C}$. -/
@[simp, grind =]
theorem qBinomComplex_sub_self (q : ℝ) (x y : ℂ) :
    qBinomComplex q x (x - y) = qBinomComplex q x y :=
  (qBinomComplex_symm q x y).symm

/-- Absorption identity $\binom{x}{y}_q = \frac{1 - q^x}{1 - q^y}\,\binom{x - 1}{y - 1}_q$ for
$0 < q < 1$ and $x, y \in \mathbb{C}$ satisfying $(q^x; q)_\infty \ne 0$, $(q^y; q)_\infty \ne 0$,
and $(q^{x - y + 1}; q)_\infty \ne 0$. -/
theorem qBinomComplex_absorption {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x y : ℂ}
    (hx : TauCeti.qPochhammerInf ((q : ℂ) ^ x) (q : ℂ) ≠ 0)
    (hy : TauCeti.qPochhammerInf ((q : ℂ) ^ y) (q : ℂ) ≠ 0)
    (hxy : TauCeti.qPochhammerInf ((q : ℂ) ^ (x - y + 1)) (q : ℂ) ≠ 0) :
    qBinomComplex q x y =
      ((1 - (q : ℂ) ^ x) / (1 - (q : ℂ) ^ y)) * qBinomComplex q (x - 1) (y - 1) := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have h1q_ne : (1 : ℂ) - (q : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq1.ne).symm
  have hshift_y := TauCeti.qPochhammerInf_eq_mul_shift hq_norm ((q : ℂ) ^ y)
  have hy_mul :
      (1 - (q : ℂ) ^ y) * TauCeti.qPochhammerInf ((q : ℂ) ^ y * (q : ℂ)) (q : ℂ) ≠ 0 := by
    rwa [← hshift_y]
  have h1qy_ne : 1 - (q : ℂ) ^ y ≠ 0 := left_ne_zero_of_mul hy_mul
  have hy1_poch : TauCeti.qPochhammerInf ((q : ℂ) ^ (y + 1)) (q : ℂ) ≠ 0 := by
    rw [Complex.cpow_add _ _ hq_ne, Complex.cpow_one]
    exact right_ne_zero_of_mul hy_mul
  have hy_gam : QCalculus.qGamma q y ≠ 0 := qGamma_ne_zero_of_qPochhammerInf_ne_zero hq0 hq1 hy
  have hy1_gam : QCalculus.qGamma q (y + 1) ≠ 0 :=
    qGamma_ne_zero_of_qPochhammerInf_ne_zero hq0 hq1 hy1_poch
  have hxy_gam : QCalculus.qGamma q (x - y + 1) ≠ 0 :=
    qGamma_ne_zero_of_qPochhammerInf_ne_zero hq0 hq1 hxy
  have hx_sub : x - 1 + 1 = x := sub_add_cancel x 1
  have hy_sub : y - 1 + 1 = y := sub_add_cancel y 1
  have hxy_sub : x - 1 - (y - 1) + 1 = x - y + 1 := by ring
  rw [qBinomComplex_def, qBinomComplex_def, hx_sub, hy_sub, hxy_sub,
    div_eq_iff (mul_ne_zero hy1_gam hxy_gam),
    qGamma_add_one_of_ne_zero hq0 hq1 hx, qGamma_add_one_of_ne_zero hq0 hq1 hy]
  field_simp [h1q_ne, h1qy_ne, hy_gam, hxy_gam]

/-- Absorption identity $\binom{x}{y}_q = \frac{1 - q^x}{1 - q^y}\,\binom{x - 1}{y - 1}_q$ on the
open right half-plane domain $\mathrm{Re}(x) > 0$, $\mathrm{Re}(y) > 0$,
$\mathrm{Re}(x - y + 1) > 0$ for $0 < q < 1$. -/
theorem qBinomComplex_absorption_of_re_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x y : ℂ}
    (hx : 0 < x.re) (hy : 0 < y.re) (hxy : 0 < (x - y + 1).re) :
    qBinomComplex q x y =
      ((1 - (q : ℂ) ^ x) / (1 - (q : ℂ) ^ y)) * qBinomComplex q (x - 1) (y - 1) :=
  qBinomComplex_absorption hq0 hq1
    (qPochhammerInf_cpow_ne_zero_of_re_pos hq0 hq1 hx)
    (qPochhammerInf_cpow_ne_zero_of_re_pos hq0 hq1 hy)
    (qPochhammerInf_cpow_ne_zero_of_re_pos hq0 hq1 hxy)

/-- At natural numbers $k \le n$, `qBinomComplex q n k` agrees with the Gaussian $q$-binomial
coefficient `QAnalogue.qBinom (q : ℂ) n k` for $0 < q < 1$. -/
theorem qBinomComplex_natCast {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n k : ℕ} (hkn : k ≤ n) :
    qBinomComplex q (n : ℂ) (k : ℂ) = QAnalogue.qBinom (q : ℂ) n k := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have hn1 : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  have hk1 : (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
  have hnk1 : (n : ℂ) - (k : ℂ) + 1 = ((n - k + 1 : ℕ) : ℂ) := by
    rw [← Nat.cast_sub hkn]
    push_cast
    ring
  have hfk : QAnalogue.qFactorial (q : ℂ) k ≠ 0 :=
    QCalculus.qFactorial_ne_zero_of_norm_lt_one hq_norm k
  have hfnk : QAnalogue.qFactorial (q : ℂ) (n - k) ≠ 0 :=
    QCalculus.qFactorial_ne_zero_of_norm_lt_one hq_norm (n - k)
  rw [qBinomComplex_def, hn1, hk1, hnk1,
    QCalculus.qGamma_natCast_add_one hq0 hq1 n,
    QCalculus.qGamma_natCast_add_one hq0 hq1 k,
    QCalculus.qGamma_natCast_add_one hq0 hq1 (n - k),
    QCalculus.qGammaNat_succ, QCalculus.qGammaNat_succ, QCalculus.qGammaNat_succ]
  exact (eq_div_of_mul_eq (mul_ne_zero hfk hfnk)
    (QAnalogue.qBinom_mul_qFactorial (q : ℂ) hkn)).symm

/-- Concrete witness for `qBinomComplex` and its absorption identity at $q = 1 / 2$, $x = 2$, and
$y = 1$: $\binom{2}{1}_{1/2} = \frac{1 - (1/2)^2}{1 - (1/2)^1} \binom{1}{0}_{1/2} = \frac{3}{2}$. -/
theorem qBinomComplex_absorption_witness :
    qBinomComplex (1 / 2) 2 1 =
        ((1 - ((1 / 2 : ℝ) : ℂ) ^ (2 : ℂ)) / (1 - ((1 / 2 : ℝ) : ℂ) ^ (1 : ℂ))) *
          qBinomComplex (1 / 2) 1 0 ∧
      qBinomComplex (1 / 2) 2 1 = (3 / 2 : ℂ) := by
  constructor
  · have habs := qBinomComplex_absorption_of_re_pos (q := 1 / 2) (x := 2) (y := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h21 : (2 : ℂ) - 1 = 1 := by ring
    have h11 : (1 : ℂ) - 1 = 0 := sub_self 1
    rwa [h21, h11] at habs
  · have hnat := qBinomComplex_natCast (q := 1 / 2) (n := 2) (k := 1)
      (by norm_num) (by norm_num) (by decide)
    have hbinom : QAnalogue.qBinom ((1 / 2 : ℝ) : ℂ) 2 1 = (3 / 2 : ℂ) := by
      rw [QAnalogue.qBinom_one_right, QAnalogue.qInt_def]
      norm_num [Finset.sum_range_succ]
    simpa only [Nat.cast_ofNat, Nat.cast_one, hbinom] using hnat

end ComplexQBinomial

/-! ### Integer-argument $q$-binomial coefficient, $q$-Pascal recurrences, and vanishing -/

section IntegerQBinomial

variable {K : Type*} [Field K]

private def qBinomNegOne (q : K) : ℕ → K
  | 0 => 1
  | k + 1 => -(q ^ (k + 1))⁻¹ * qBinomNegOne q k

private def qBinomNegStep (q : K) (prev : ℕ → K) : ℕ → K
  | 0 => 1
  | k + 1 => (q ^ (k + 1))⁻¹ * (prev (k + 1) - qBinomNegStep q prev k)

private def qBinomNegSucc (q : K) : ℕ → ℕ → K
  | 0 => qBinomNegOne q
  | m + 1 => qBinomNegStep q (qBinomNegSucc q m)

/-- The $q$-binomial coefficient $\binom{n}{k}_q$ for arbitrary integer upper index $n \in
\mathbb{Z}$ and natural lower index $k \in \mathbb{N}$ over a field `K`. -/
def qBinomUpper (q : K) : ℤ → ℕ → K
  | Int.ofNat n, k => QAnalogue.qBinom q n k
  | Int.negSucc m, k => qBinomNegSucc q m k

/-- Structural unfolding of `qBinomUpper` across nonnegative and negative upper indices. -/
theorem qBinomUpper_def (q : K) (n : ℤ) (k : ℕ) :
    qBinomUpper q n k =
      match n, k with
      | Int.ofNat m, k => QAnalogue.qBinom q m k
      | Int.negSucc _, 0 => 1
      | Int.negSucc 0, k + 1 => -(q ^ (k + 1))⁻¹ * qBinomUpper q (-1) k
      | Int.negSucc (m + 1), k + 1 =>
        (q ^ (k + 1))⁻¹ *
          (qBinomUpper q (Int.negSucc m) (k + 1) - qBinomUpper q (Int.negSucc (m + 1)) k) := by
  cases n with
  | ofNat m => rfl
  | negSucc m => cases m <;> cases k <;> rfl

/-- Right-zero boundary value $\binom{n}{0}_q = 1$ for every $n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem qBinomUpper_zero_right (q : K) (n : ℤ) : qBinomUpper q n 0 = 1 := by
  cases n with
  | ofNat n => exact QAnalogue.qBinom_zero_right q n
  | negSucc m => cases m <;> rfl

/-- At a nonnegative integer upper index $(n : \mathbb{Z})$, `qBinomUpper` agrees with
`QAnalogue.qBinom`. -/
@[simp, grind =]
theorem qBinomUpper_natCast (q : K) (n k : ℕ) :
    qBinomUpper q (n : ℤ) k = QAnalogue.qBinom q n k := by rfl

/-- Left-zero boundary value $\binom{0}{k + 1}_q = 0$ for every $k \in \mathbb{N}$. -/
theorem qBinomUpper_zero_left_succ (q : K) (k : ℕ) : qBinomUpper q 0 (k + 1) = 0 := by rfl

/-- Primary $q$-Pascal recurrence $\binom{n + 1}{k + 1}_q = q^{k + 1} \binom{n}{k + 1}_q +
\binom{n}{k}_q$ for $q \ne 0$, $n \in \mathbb{Z}$, and $k \in \mathbb{N}$. -/
theorem qBinomUpper_succ_succ {q : K} (hq : q ≠ 0) (n : ℤ) (k : ℕ) :
    qBinomUpper q (n + 1) (k + 1) =
      q ^ (k + 1) * qBinomUpper q n (k + 1) + qBinomUpper q n k := by
  have hqk : q ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hq
  cases n with
  | ofNat m =>
    have hm1 : Int.ofNat m + 1 = ((m + 1 : ℕ) : ℤ) := rfl
    rw [hm1]
    exact QAnalogue.qBinom_succ_succ q m k
  | negSucc m =>
    cases m with
    | zero =>
      change qBinomUpper q 0 (k + 1) =
        q ^ (k + 1) * (-(q ^ (k + 1))⁻¹ * qBinomNegSucc q 0 k) + qBinomNegSucc q 0 k
      rw [qBinomUpper_zero_left_succ, ← mul_assoc, mul_neg, mul_inv_cancel₀ hqk]
      ring
    | succ m =>
      have hstep : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hstep]
      change qBinomNegSucc q m (k + 1) =
        q ^ (k + 1) *
          ((q ^ (k + 1))⁻¹ * (qBinomNegSucc q m (k + 1) - qBinomNegSucc q (m + 1) k)) +
          qBinomNegSucc q (m + 1) k
      rw [← mul_assoc, mul_inv_cancel₀ hqk, one_mul, sub_add_cancel]

/-- Closed-form evaluation $\binom{-1}{k}_q = (-1)^k (q^{k(k + 1)/2})^{-1}$ at upper index
$n = -1$. -/
theorem qBinomUpper_neg_one (q : K) (k : ℕ) :
    qBinomUpper q (-1) k = (-1 : K) ^ k * (q ^ (k * (k + 1) / 2))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
    have htri : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
      rw [hmul]
      exact Nat.add_mul_div_left (k * (k + 1)) (k + 1) two_pos
    change -(q ^ (k + 1))⁻¹ * qBinomUpper q (-1) k =
      (-1 : K) ^ (k + 1) * (q ^ ((k + 1) * (k + 2) / 2))⁻¹
    rw [ih, htri, pow_add, mul_inv, pow_succ (-1 : K) k]
    ring

/-- Dual $q$-Pascal recurrence $\binom{n + 1}{k + 1}_q = \binom{n}{k + 1}_q +
q^{n - k} \binom{n}{k}_q$ for $q \ne 0$, $n \in \mathbb{Z}$, and $k \in \mathbb{N}$. -/
theorem qBinomUpper_succ_succ' {q : K} (hq : q ≠ 0) (n : ℤ) (k : ℕ) :
    qBinomUpper q (n + 1) (k + 1) =
      qBinomUpper q n (k + 1) + q ^ (n - (k : ℤ)) * qBinomUpper q n k := by
  cases n with
  | ofNat m =>
    have hm1 : Int.ofNat m + 1 = ((m + 1 : ℕ) : ℤ) := rfl
    have hm0 : Int.ofNat m = (m : ℤ) := rfl
    rw [hm1, hm0, qBinomUpper_natCast, qBinomUpper_natCast, qBinomUpper_natCast]
    rcases le_or_gt k m with hkm | hmk
    · have hsub : (m : ℤ) - (k : ℤ) = ((m - k : ℕ) : ℤ) := by omega
      rw [hsub, zpow_natCast]
      exact QAnalogue.qBinom_succ_succ' q m k
    · have h1 : m + 1 < k + 1 := by omega
      have h2 : m < k + 1 := by omega
      rw [QAnalogue.qBinom_eq_zero_of_lt q h1, QAnalogue.qBinom_eq_zero_of_lt q h2,
        QAnalogue.qBinom_eq_zero_of_lt q hmk, mul_zero, add_zero]
  | negSucc m =>
    induction m generalizing k with
    | zero =>
      have hsub : Int.negSucc 0 - (k : ℤ) = -(((k + 1 : ℕ) : ℤ)) := by omega
      change qBinomUpper q 0 (k + 1) =
        -(q ^ (k + 1))⁻¹ * qBinomNegSucc q 0 k +
          q ^ (Int.negSucc 0 - (k : ℤ)) * qBinomNegSucc q 0 k
      rw [qBinomUpper_zero_left_succ, hsub, zpow_neg, zpow_natCast]
      ring
    | succ m ih_m =>
      let u : ℤ := Int.negSucc (m + 1)
      let v : ℤ := Int.negSucc m
      have huv : u + 1 = v := by omega
      change qBinomUpper q (u + 1) (k + 1) =
        qBinomUpper q u (k + 1) + q ^ (u - (k : ℤ)) * qBinomUpper q u k
      rw [huv]
      induction k with
      | zero =>
        apply mul_left_cancel₀ hq
        have hp_u := qBinomUpper_succ_succ hq u 0
        have hp_v := qBinomUpper_succ_succ hq v 0
        have hd_v :
            qBinomUpper q (v + 1) 1 =
              qBinomUpper q v 1 + q ^ (v - ((0 : ℕ) : ℤ)) * qBinomUpper q v 0 := ih_m 0
        rw [huv, pow_one, qBinomUpper_zero_right] at hp_u
        rw [pow_one, qBinomUpper_zero_right] at hp_v
        rw [Nat.cast_zero, sub_zero, qBinomUpper_zero_right, mul_one] at hd_v
        have hqv : q * q ^ (u - ((0 : ℕ) : ℤ)) = q ^ v := by
          rw [Nat.cast_zero, sub_zero, ← zpow_one_add₀ hq, ← huv, add_comm]
        rw [qBinomUpper_zero_right, mul_one, mul_add, hqv]
        linear_combination hp_u - hp_v + hd_v
      | succ k ih_k =>
        apply mul_left_cancel₀ (pow_ne_zero (k + 2) hq)
        have hp_uk := qBinomUpper_succ_succ hq u k
        have hp_uk1 := qBinomUpper_succ_succ hq u (k + 1)
        have hp_vk1 := qBinomUpper_succ_succ hq v (k + 1)
        have hd_vk1 :
            qBinomUpper q (v + 1) (k + 2) =
              qBinomUpper q v (k + 2) +
                q ^ (v - ((k + 1 : ℕ) : ℤ)) * qBinomUpper q v (k + 1) := ih_m (k + 1)
        rw [huv] at hp_uk hp_uk1
        have hexp_v : (u - (k : ℤ)) + ((k + 1 : ℕ) : ℤ) = v := by omega
        have hexp_vk : v - ((k + 1 : ℕ) : ℤ) = u - (k : ℤ) := by omega
        have hexp_k2 : ((k + 2 : ℕ) : ℤ) + (u - ((k + 1 : ℕ) : ℤ)) = v := by omega
        have hqv_prod : q ^ (u - (k : ℤ)) * q ^ (k + 1) = q ^ v := by
          rw [← zpow_natCast q (k + 1), ← zpow_add₀ hq, hexp_v]
        have hqk2_prod : q ^ (k + 2) * q ^ (u - ((k + 1 : ℕ) : ℤ)) = q ^ v := by
          rw [← zpow_natCast q (k + 2), ← zpow_add₀ hq, hexp_k2]
        have hrel :
            (q ^ (v - ((k + 1 : ℕ) : ℤ)) - 1) * qBinomUpper q v (k + 1) =
              (q ^ v - 1) * qBinomUpper q u (k + 1) := by
          rw [hexp_vk, ← hqv_prod]
          linear_combination q ^ (u - (k : ℤ)) * hp_uk - ih_k
        rw [mul_add, ← mul_assoc, hqk2_prod]
        linear_combination hp_uk1 - hp_vk1 + hd_vk1 + hrel

/-- Multiplicative lower-index step identity
$(1 - q^{k + 1}) \binom{n}{k + 1}_q = (1 - q^{n - k}) \binom{n}{k}_q$ for $q \ne 0$,
$n \in \mathbb{Z}$, and $k \in \mathbb{N}$. -/
theorem one_sub_pow_mul_qBinomUpper_succ {q : K} (hq : q ≠ 0) (n : ℤ) (k : ℕ) :
    (1 - q ^ (k + 1)) * qBinomUpper q n (k + 1) =
      (1 - q ^ (n - (k : ℤ))) * qBinomUpper q n k := by
  linear_combination qBinomUpper_succ_succ hq n k - qBinomUpper_succ_succ' hq n k

/-- Denominator-cleared $q$-Pochhammer identity $\binom{n}{k}_q (q; q)_k = (q^{n - k + 1}; q)_k$
for $q \ne 0$, $n \in \mathbb{Z}$, and $k \in \mathbb{N}$. -/
theorem qBinomUpper_mul_qPochhammer {q : K} (hq : q ≠ 0) (n : ℤ) (k : ℕ) :
    qBinomUpper q n k * TauCeti.qPochhammer q q k =
      TauCeti.qPochhammer (q ^ (n - (k : ℤ) + 1)) q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hexp : n - ((k + 1 : ℕ) : ℤ) + 1 = n - (k : ℤ) := by omega
    calc
      qBinomUpper q n (k + 1) * TauCeti.qPochhammer q q (k + 1)
        = ((1 - q ^ (k + 1)) * qBinomUpper q n (k + 1)) * TauCeti.qPochhammer q q k := by
            rw [TauCeti.qPochhammer_succ, ← pow_succ']
            ring
      _ = (1 - q ^ (n - (k : ℤ))) * (qBinomUpper q n k * TauCeti.qPochhammer q q k) := by
            rw [one_sub_pow_mul_qBinomUpper_succ hq n k, mul_assoc]
      _ = (1 - q ^ (n - (k : ℤ))) * TauCeti.qPochhammer (q ^ (n - (k : ℤ)) * q) q k := by
            rw [ih, zpow_add_one₀ hq]
      _ = TauCeti.qPochhammer (q ^ (n - ((k + 1 : ℕ) : ℤ) + 1)) q (k + 1) := by
            rw [hexp, ← TauCeti.qPochhammer_succ_left]

/-- The two-integer $q$-binomial coefficient $\binom{n}{k}_q$ for $n, k \in \mathbb{Z}$ over a
field `K`, extending `qBinomUpper` to negative lower indices via symmetry $\binom{n}{k}_q =
\binom{n}{n - k}_q$ when $k < 0 \le n - k$ and $0$ when $n < k < 0$. -/
def qBinomInt (q : K) (n k : ℤ) : K :=
  match k with
  | Int.ofNat r => qBinomUpper q n r
  | Int.negSucc _ =>
    match n - k with
    | Int.ofNat r => qBinomUpper q n r
    | Int.negSucc _ => 0

/-- Defining structural formula for `qBinomInt`. -/
theorem qBinomInt_def (q : K) (n k : ℤ) :
    qBinomInt q n k =
      match k with
      | Int.ofNat r => qBinomUpper q n r
      | Int.negSucc _ =>
        match n - k with
        | Int.ofNat r => qBinomUpper q n r
        | Int.negSucc _ => 0 := by rfl

private lemma qBinomInt_negSucc (q : K) (n : ℤ) (s : ℕ) :
    qBinomInt q n (Int.negSucc s) =
      match n - Int.negSucc s with
      | Int.ofNat r => qBinomUpper q n r
      | Int.negSucc _ => 0 := by rfl

/-- At a nonnegative integer lower index $(k : \mathbb{Z})$, `qBinomInt` agrees with
`qBinomUpper`. -/
@[simp, grind =]
theorem qBinomInt_ofNat_right (q : K) (n : ℤ) (k : ℕ) :
    qBinomInt q n (k : ℤ) = qBinomUpper q n k := by rfl

/-- At natural-number arguments $(n : \mathbb{Z})$ and $(k : \mathbb{Z})$, `qBinomInt` agrees with
`QAnalogue.qBinom`. -/
@[grind =]
theorem qBinomInt_natCast (q : K) (n k : ℕ) :
    qBinomInt q (n : ℤ) (k : ℤ) = QAnalogue.qBinom q n k := by rfl

/-- Right-zero boundary value $\binom{n}{0}_q = 1$ for every $n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem qBinomInt_zero_right (q : K) (n : ℤ) : qBinomInt q n 0 = 1 :=
  qBinomUpper_zero_right q n

/-- Diagonal evaluation $\binom{n}{n}_q = 1$ for every $n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem qBinomInt_self (q : K) (n : ℤ) : qBinomInt q n n = 1 := by
  cases n with
  | ofNat r => exact QAnalogue.qBinom_self q r
  | negSucc m =>
    rw [qBinomInt_negSucc, sub_self]
    exact qBinomUpper_zero_right q (Int.negSucc m)

/-- For $k < 0$ and $n - k = (r : \mathbb{Z})$ with $r \in \mathbb{N}$,
$\binom{n}{k}_q = \binom{n}{r}_q$. -/
theorem qBinomInt_of_neg_of_le (q : K) {n k : ℤ} (hk : k < 0) {r : ℕ}
    (hsub : n - k = (r : ℤ)) : qBinomInt q n k = qBinomUpper q n r := by
  cases k with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast] at hk
    omega
  | negSucc m =>
    rw [qBinomInt_negSucc, hsub]

/-- Vanishing $\binom{n}{k}_q = 0$ whenever $n < k < 0$. -/
theorem qBinomInt_eq_zero_of_lt_of_neg (q : K) {n k : ℤ} (hnk : n < k) (hk : k < 0) :
    qBinomInt q n k = 0 := by
  cases k with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast] at hk
    omega
  | negSucc m =>
    rw [qBinomInt_negSucc]
    cases h : n - Int.negSucc m with
    | ofNat r =>
      simp only [Int.ofNat_eq_natCast] at h
      omega
    | negSucc _ => rfl

/-- Symmetry identity $\binom{n}{k}_q = \binom{n}{n - k}_q$ for all $n, k \in \mathbb{Z}$. -/
theorem qBinomInt_symm (q : K) (n k : ℤ) : qBinomInt q n k = qBinomInt q n (n - k) := by
  have hsub_sub : n - (n - k) = k := sub_sub_cancel n k
  cases k with
  | ofNat r =>
    cases hnk : n - Int.ofNat r with
    | ofNat s =>
      have hn : n = ((r + s : ℕ) : ℤ) := by
        simp only [Int.ofNat_eq_natCast] at hnk
        omega
      have hsr : r + s - r = s := by omega
      have hrle : r ≤ r + s := Nat.le_add_right r s
      have hsymm := QAnalogue.qBinom_sub_self q hrle
      rw [hsr] at hsymm
      change qBinomUpper q n r = qBinomUpper q n s
      rw [hn, qBinomUpper_natCast, qBinomUpper_natCast]
      exact hsymm.symm
    | negSucc s =>
      change qBinomUpper q n r = qBinomInt q n (Int.negSucc s)
      rw [qBinomInt_negSucc, ← hnk, hsub_sub]
  | negSucc r =>
    rw [qBinomInt_negSucc]
    cases hnk : n - Int.negSucc r with
    | ofNat s => rfl
    | negSucc s =>
      change 0 = qBinomInt q n (Int.negSucc s)
      rw [qBinomInt_negSucc, ← hnk, hsub_sub]

private lemma prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∏ j ∈ Finset.Icc 1 k, f j = ∏ i ∈ Finset.range k, f (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), Finset.prod_range_succ, ih]

/-- Quotient representation $\binom{n}{k}_q = \frac{(q^{n - k + 1}; q)_k}{(q; q)_k}$ for $q \ne 0$,
$n \in \mathbb{Z}$, and $k \in \mathbb{N}$ with $(q; q)_k \ne 0$. -/
theorem qBinomInt_eq_qPochhammer_div {q : K} (hq : q ≠ 0) (n : ℤ) {k : ℕ}
    (hqk : TauCeti.qPochhammer q q k ≠ 0) :
    qBinomInt q n (k : ℤ) =
      TauCeti.qPochhammer (q ^ (n - (k : ℤ) + 1)) q k / TauCeti.qPochhammer q q k := by
  rw [qBinomInt_ofNat_right]
  exact eq_div_of_mul_eq hqk (qBinomUpper_mul_qPochhammer hq n k)

/-- Finite-product representation $\binom{n}{k}_q = \prod_{j = 1}^k \frac{1 - q^{n - k + j}}{1 -
q^j}$ for $q \ne 0$, $n \in \mathbb{Z}$, and $k \in \mathbb{N}$ with $(q; q)_k \ne 0$. -/
theorem qBinomInt_eq_prod_Icc {q : K} (hq : q ≠ 0) (n : ℤ) {k : ℕ}
    (hqk : TauCeti.qPochhammer q q k ≠ 0) :
    qBinomInt q n (k : ℤ) =
      ∏ j ∈ Finset.Icc 1 k, ((1 - q ^ (n - (k : ℤ) + (j : ℤ))) / (1 - q ^ j)) := by
  rw [qBinomInt_eq_qPochhammer_div hq n hqk, prod_Icc_one_eq_prod_range,
    Finset.prod_div_distrib, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_natCast q i, ← zpow_add₀ hq]
    congr 2
    push_cast
    ring
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [pow_succ']

/-- Shifted finite-product formula $\binom{m + p}{m}_q = \prod_{j = 1}^m \frac{1 - q^{p + j}}{1 -
q^j}$ for $q \ne 0$, $p \in \mathbb{Z}$, and $m \in \mathbb{N}$ with $(q; q)_m \ne 0$. -/
theorem qBinomInt_add_eq_prod_Icc {q : K} (hq : q ≠ 0) (p : ℤ) {m : ℕ}
    (hqm : TauCeti.qPochhammer q q m ≠ 0) :
    qBinomInt q ((m : ℤ) + p) (m : ℤ) =
      ∏ j ∈ Finset.Icc 1 m, ((1 - q ^ (p + (j : ℤ))) / (1 - q ^ j)) := by
  rw [qBinomInt_eq_prod_Icc hq ((m : ℤ) + p) hqm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [add_sub_cancel_left]

private lemma qBinom_mul_qPochhammer_nat (q : K) (p m : ℕ) :
    QAnalogue.qBinom q (m + p) m * TauCeti.qPochhammer q q m =
      TauCeti.qPochhammer (q ^ (p + 1)) q m := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    have hpas :
        (1 - q ^ (m + 1)) * QAnalogue.qBinom q (m + 1 + p) (m + 1) =
          (1 - q ^ (p + 1)) * QAnalogue.qBinom q (m + (p + 1)) m := by
      have h1 := QAnalogue.qBinom_succ_succ q (m + 1 + p) m
      have h2 := QAnalogue.qBinom_succ_succ' q (m + 1 + p) m
      have hsub : m + 1 + p - m = p + 1 := by omega
      have hadd : m + (p + 1) = m + 1 + p := by omega
      rw [hsub] at h2
      rw [hadd]
      linear_combination h1 - h2
    calc
      QAnalogue.qBinom q (m + 1 + p) (m + 1) * TauCeti.qPochhammer q q (m + 1)
        = ((1 - q ^ (m + 1)) * QAnalogue.qBinom q (m + 1 + p) (m + 1)) *
            TauCeti.qPochhammer q q m := by
            rw [TauCeti.qPochhammer_succ, ← pow_succ']
            ring
      _ = (1 - q ^ (p + 1)) * (QAnalogue.qBinom q (m + (p + 1)) m *
            TauCeti.qPochhammer q q m) := by
            rw [hpas, mul_assoc]
      _ = (1 - q ^ (p + 1)) * TauCeti.qPochhammer (q ^ (p + 1) * q) q m := by
            rw [ih (p + 1), pow_succ q (p + 1)]
      _ = TauCeti.qPochhammer (q ^ (p + 1)) q (m + 1) :=
            (TauCeti.qPochhammer_succ_left (q ^ (p + 1)) q m).symm

/-- Natural-number shifted finite-product formula $\binom{m + p}{m}_q =
\prod_{j = 1}^m \frac{1 - q^{p + j}}{1 - q^j}$ for `QAnalogue.qBinom` over a field `K` whenever
$(q; q)_m \ne 0$. -/
theorem qBinom_add_eq_prod_Icc {q : K} (m p : ℕ) (hqm : TauCeti.qPochhammer q q m ≠ 0) :
    QAnalogue.qBinom q (m + p) m =
      ∏ j ∈ Finset.Icc 1 m, ((1 - q ^ (p + j)) / (1 - q ^ j)) := by
  rw [eq_div_of_mul_eq hqm (qBinom_mul_qPochhammer_nat q p m), prod_Icc_one_eq_prod_range,
    Finset.prod_div_distrib, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hexp : (p + 1) + i = p + (i + 1) := by omega
    rw [← pow_add, hexp]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [pow_succ']

/-- Upper-exceeded vanishing $\binom{n}{k}_q = 0$ for integers $0 \le n < k$. -/
theorem qBinomInt_eq_zero_of_gt (q : K) {n k : ℤ} (hn : 0 ≤ n) (hkn : n < k) :
    qBinomInt q n k = 0 := by
  cases n with
  | negSucc _ => omega
  | ofNat m =>
    cases k with
    | negSucc _ => omega
    | ofNat r =>
      simp only [Int.ofNat_eq_natCast] at hkn
      have hmr : m < r := by omega
      exact QAnalogue.qBinom_eq_zero_of_lt q hmr

/-- Negative-lower vanishing $\binom{n}{k}_q = 0$ for integers $0 \le n$ and $k < 0$. -/
theorem qBinomInt_eq_zero_of_neg (q : K) {n k : ℤ} (hn : 0 ≤ n) (hk : k < 0) :
    qBinomInt q n k = 0 := by
  rw [qBinomInt_symm]
  exact qBinomInt_eq_zero_of_gt q hn (by omega)

end IntegerQBinomial

/-- Concrete evaluation witness at a negative upper index: $\binom{-2}{2}_{1/2} = 56$ over
$\mathbb{Q}$, confirming joint consistency of `qBinomInt` and `qBinomInt_eq_prod_Icc`. -/
theorem qBinomInt_neg_two_two_witness :
    qBinomInt (1 / 2 : ℚ) (-2) 2 = 56 := by
  have hpoch : TauCeti.qPochhammer (1 / 2 : ℚ) (1 / 2 : ℚ) 2 ≠ 0 := by
    rw [TauCeti.qPochhammer_def]
    norm_num [Finset.prod_range_succ]
  have hprod := qBinomInt_eq_prod_Icc (q := (1 / 2 : ℚ)) (by norm_num) (-2) (k := 2) hpoch
  have h2 : ((2 : ℕ) : ℤ) = 2 := rfl
  rw [h2] at hprod
  rw [hprod, prod_Icc_one_eq_prod_range]
  norm_num [Finset.prod_range_succ]

end Papers.arxiv_2211_08256

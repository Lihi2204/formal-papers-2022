module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Zhitai Li, Dennis Stanton,
   Ting Xue, Ae Ja Yee, "The Ariki--Koike algebras and Rogers--Ramanujan type partitions",
   arXiv:2209.07713, https://arxiv.org/abs/2209.07713, DOI:
   https://doi.org/10.1007/s10801-024-01340-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Analysis.QCalculus.QGauss
public import PaperLib.Analysis.QCalculus.Summation
public import PaperLib.NumberTheory.QSeries.A2Bailey
import PaperLib.Analysis.QCalculus.AnalyticBailey
import TauCeti.Data.Nat.Choose.Basic

/-!
# Integer $q$-Binomial Coefficients and Confluent Heine Transformations

This module formalizes the $q$-binomial and basic hypergeometric transformation identities from
Sections 2.2 and 2.3 of `arXiv:2209.07713` under standard Lean axioms:

1. **Integer-indexed $q$-binomial coefficients (`qBinomInt`)**: extending `QAnalogue.qBinom` by
   zero outside `0 ≤ M ≤ N`, together with both $q$-Pascal recurrences, the $(1 - q^M)$ absorption
   relation, and bridges to `QSeries.A2Bailey.invQPoch` and `TauCeti.qPochhammerInf`.
2. **Heine's second ${}_2\phi_1$ transformation and its confluent ${}_1\phi_1$ limit**:
   `heine_second_transform` over any complete nontrivially normed field, together with the
   denominator-cleared confluent transformation `tsum_confluent_heine_second` valid without
   nonvanishing restrictions on the denominator or argument parameters.

## Main declarations

- `qBinomInt`, `qBinomInt_pascal_first`, `qBinomInt_pascal_second`, `one_sub_pow_mul_qBinom`,
  `one_sub_pow_mul_qBinom_pred`, `qBinomInt_eq_qPochhammer_mul_invQPoch`,
  `qPochhammerInf_shift_div_eq_invQPoch`.
- `phi21_comm`, `heine_second_transform`, `prod_sub_mul_pow_eq_sum_qBinom`,
  `prod_sub_eq_pow_mul_qPochhammer`, `qPochhammerInf_mul_pow_eq_div`,
  `norm_qPochhammerInf_mul_pow_le`.
- `summable_norm_confluent_heine_lhs`, `summable_norm_confluent_heine_rhs`,
  `tsum_confluent_heine_second`, `tsum_confluent_heine_second_div`.

## Source correspondence

- `main.tex` Section 2.2 (`lines 395–431`), including
  `\eqref{binomtri1}`, `\eqref{binomtri2}`, and `\eqref{eq:q-binomial-trivial}`.
- `main.tex` Section 2.3 (`lines 433–470`), including
  `\eqref{eq:Heine-2}` and its confluent $\tau \to 0$ limit used in Section 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_07713

open scoped BigOperators

/-! ### 1. Integer-indexed $q$-binomial coefficients -/

/-- Integer-indexed Gaussian $q$-binomial coefficient $\begin{bmatrix} N \\ M \end{bmatrix}_q$,
equal to `QAnalogue.qBinom q N.toNat M.toNat` for $0 \le M \le N$ and $0$ otherwise. -/
def qBinomInt {R : Type*} [CommRing R] (q : R) (N M : ℤ) : R :=
  if 0 ≤ M ∧ M ≤ N then QAnalogue.qBinom q N.toNat M.toNat else 0

/-- Definitional expansion of `qBinomInt`. -/
theorem qBinomInt_def {R : Type*} [CommRing R] (q : R) (N M : ℤ) :
    qBinomInt q N M = if 0 ≤ M ∧ M ≤ N then QAnalogue.qBinom q N.toNat M.toNat else 0 := by
  rfl

/-- Agreement of `qBinomInt` with `QAnalogue.qBinom` on natural-number arguments. -/
@[simp, grind =]
theorem qBinomInt_natCast {R : Type*} [CommRing R] (q : R) (N M : ℕ) :
    qBinomInt q N M = QAnalogue.qBinom q N M := by
  rw [qBinomInt_def]
  by_cases h : M ≤ N
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd ⟨Int.natCast_nonneg M, Int.ofNat_le.mpr h⟩ h']
    simp
  · rw [ite_eq_right_iff.mpr fun ⟨_, hMN⟩ ↦ absurd (Int.ofNat_le.mp hMN) h,
      QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_of_not_ge h)]

/-- Vanishing of `qBinomInt q N M` when $M < 0$. -/
@[simp, grind =]
theorem qBinomInt_of_neg_right {R : Type*} [CommRing R] (q : R) {N M : ℤ} (hM : M < 0) :
    qBinomInt q N M = 0 := by
  rw [qBinomInt_def, ite_eq_right_iff.mpr]
  rintro ⟨_, _⟩
  omega

/-- Vanishing of `qBinomInt q N M` when $N < M$. -/
@[simp, grind =]
theorem qBinomInt_of_lt {R : Type*} [CommRing R] (q : R) {N M : ℤ} (hNM : N < M) :
    qBinomInt q N M = 0 := by
  rw [qBinomInt_def, ite_eq_right_iff.mpr]
  rintro ⟨_, _⟩
  omega

/-- Vanishing of `qBinomInt q N M` when $N < 0$. -/
@[simp, grind =]
theorem qBinomInt_of_neg_left {R : Type*} [CommRing R] (q : R) {N M : ℤ} (hN : N < 0) :
    qBinomInt q N M = 0 := by
  rw [qBinomInt_def, ite_eq_right_iff.mpr]
  rintro ⟨_, _⟩
  omega

/-- Boundary value $\begin{bmatrix} N \\ 0 \end{bmatrix}_q = 1$ for $N \ge 0$. -/
@[simp, grind =]
theorem qBinomInt_zero_right {R : Type*} [CommRing R] (q : R) {N : ℤ} (hN : 0 ≤ N) :
    qBinomInt q N 0 = 1 := by
  lift N to ℕ using hN
  exact (qBinomInt_natCast q N 0).trans (QAnalogue.qBinom_zero_right q N)

/-- Boundary value $\begin{bmatrix} N \\ N \end{bmatrix}_q = 1$ for $N \ge 0$. -/
@[simp, grind =]
theorem qBinomInt_self {R : Type*} [CommRing R] (q : R) {N : ℤ} (hN : 0 ≤ N) :
    qBinomInt q N N = 1 := by
  lift N to ℕ using hN
  exact (qBinomInt_natCast q N N).trans (QAnalogue.qBinom_self q N)

/-- Symmetry $\begin{bmatrix} N \\ N - M \end{bmatrix}_q = \begin{bmatrix} N \\ M \end{bmatrix}_q$
for $N \ge 0$ and all $M \in \mathbb{Z}$. -/
@[simp, grind =]
theorem qBinomInt_sub {R : Type*} [CommRing R] (q : R) {N : ℤ} (hN : 0 ≤ N) (M : ℤ) :
    qBinomInt q N (N - M) = qBinomInt q N M := by
  by_cases h0 : M < 0
  · rw [qBinomInt_of_neg_right q h0, qBinomInt_of_lt q (by omega)]
  · by_cases hNM : N < M
    · rw [qBinomInt_of_lt q hNM, qBinomInt_of_neg_right q (by omega)]
    · push Not at h0 hNM
      lift N to ℕ using hN
      lift M to ℕ using h0
      have hcast : (N : ℤ) - (M : ℤ) = ((N - M : ℕ) : ℤ) := by omega
      rw [hcast, qBinomInt_natCast, qBinomInt_natCast,
        QAnalogue.qBinom_sub_self q (Int.ofNat_le.mp hNM)]

/-- Ring homomorphisms commute with `qBinomInt`. -/
theorem map_qBinomInt {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R) (N M : ℤ) :
    f (qBinomInt q N M) = qBinomInt (f q) N M := by
  rw [qBinomInt_def, qBinomInt_def]
  split_ifs
  · exact QAnalogue.map_qBinom f q N.toNat M.toNat
  · exact map_zero f

/-- First $q$-Pascal recurrence: for $N \ge 1$ and all $M \in \mathbb{Z}$,
$\begin{bmatrix} N \\ M \end{bmatrix}_q = \begin{bmatrix} N - 1 \\ M \end{bmatrix}_q +
q^{N - M} \begin{bmatrix} N - 1 \\ M - 1 \end{bmatrix}_q$. -/
theorem qBinomInt_pascal_first {R : Type*} [CommRing R] (q : R) {N : ℤ} (hN : 1 ≤ N) (M : ℤ) :
    qBinomInt q N M =
      qBinomInt q (N - 1) M + q ^ (N - M).toNat * qBinomInt q (N - 1) (M - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = (n : ℤ) + 1 := ⟨(N - 1).toNat, by omega⟩
  by_cases hM0 : M < 0
  · simp [qBinomInt_of_neg_right q hM0, qBinomInt_of_neg_right q (show M - 1 < 0 by omega)]
  · by_cases hM1 : M = 0
    · subst hM1
      rw [qBinomInt_zero_right q (by omega), show (n : ℤ) + 1 - 1 = (n : ℤ) by ring,
        qBinomInt_zero_right q (Int.natCast_nonneg n), qBinomInt_of_neg_right q (by omega)]
      simp
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, M = (m : ℤ) + 1 := ⟨(M - 1).toNat, by omega⟩
      have hn1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      have hm1 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [show ((n : ℤ) + 1 - ((m : ℤ) + 1)).toNat = n - m by omega,
        show (n : ℤ) + 1 - 1 = (n : ℤ) by ring, show (m : ℤ) + 1 - 1 = (m : ℤ) by ring,
        hn1, hm1, qBinomInt_natCast, qBinomInt_natCast, qBinomInt_natCast]
      exact QAnalogue.qBinom_succ_succ' q n m

/-- Second $q$-Pascal recurrence: for $N \ge 1$ and all $M \in \mathbb{Z}$,
$\begin{bmatrix} N \\ M \end{bmatrix}_q = \begin{bmatrix} N - 1 \\ M - 1 \end{bmatrix}_q +
q^M \begin{bmatrix} N - 1 \\ M \end{bmatrix}_q$. -/
theorem qBinomInt_pascal_second {R : Type*} [CommRing R] (q : R) {N : ℤ} (hN : 1 ≤ N) (M : ℤ) :
    qBinomInt q N M =
      qBinomInt q (N - 1) (M - 1) + q ^ M.toNat * qBinomInt q (N - 1) M := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = (n : ℤ) + 1 := ⟨(N - 1).toNat, by omega⟩
  by_cases hM0 : M < 0
  · simp [qBinomInt_of_neg_right q hM0, qBinomInt_of_neg_right q (show M - 1 < 0 by omega)]
  · by_cases hM1 : M = 0
    · subst hM1
      rw [qBinomInt_zero_right q (by omega), show (n : ℤ) + 1 - 1 = (n : ℤ) by ring,
        qBinomInt_of_neg_right q (by omega), qBinomInt_zero_right q (Int.natCast_nonneg n)]
      simp
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, M = (m : ℤ) + 1 := ⟨(M - 1).toNat, by omega⟩
      have hn1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      have hm1 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [show ((m : ℤ) + 1).toNat = m + 1 by omega,
        show (n : ℤ) + 1 - 1 = (n : ℤ) by ring, show (m : ℤ) + 1 - 1 = (m : ℤ) by ring,
        hn1, hm1, qBinomInt_natCast, qBinomInt_natCast, qBinomInt_natCast,
        QAnalogue.qBinom_succ_succ, add_comm]

/-- Absorption identity $(1 - q^M) \begin{bmatrix} N \\ M \end{bmatrix}_q =
(1 - q^N) \begin{bmatrix} N - 1 \\ M - 1 \end{bmatrix}_q$ for all $N, M \in \mathbb{N}$. -/
theorem one_sub_pow_mul_qBinom {R : Type*} [CommRing R] (q : R) (N M : ℕ) :
    (1 - q ^ M) * QAnalogue.qBinom q N M =
      (1 - q ^ N) * qBinomInt q ((N : ℤ) - 1) ((M : ℤ) - 1) := by
  cases M with
  | zero =>
    rw [pow_zero, sub_self, zero_mul, show ((0 : ℕ) : ℤ) - 1 = -1 by ring,
      qBinomInt_of_neg_right q (by omega), mul_zero]
  | succ m =>
    cases N with
    | zero =>
      rw [QAnalogue.qBinom_zero_left_succ, mul_zero, pow_zero, sub_self, zero_mul]
    | succ n =>
      rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring,
        show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, qBinomInt_natCast]
      calc (1 - q ^ (m + 1)) * QAnalogue.qBinom q (n + 1) (m + 1)
          = (1 - q) * (QAnalogue.qBinom q (n + 1) (m + 1) * QAnalogue.qInt q (m + 1)) := by
            rw [← QAnalogue.one_sub_mul_qInt q (m + 1)]; ring
        _ = (1 - q) * (QAnalogue.qInt q (n + 1) * QAnalogue.qBinom q n m) := by
            rw [QAnalogue.qBinom_succ_mul_qInt]
        _ = (1 - q ^ (n + 1)) * QAnalogue.qBinom q n m := by
            rw [← mul_assoc, QAnalogue.one_sub_mul_qInt]

/-- Natural-number absorption identity $(1 - q^M) \begin{bmatrix} N \\ M \end{bmatrix}_q =
(1 - q^N) \begin{bmatrix} N - 1 \\ M - 1 \end{bmatrix}_q$ for $N \ge 1$ and $M \ge 1$. -/
theorem one_sub_pow_mul_qBinom_pred {R : Type*} [CommRing R] (q : R) {N M : ℕ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) :
    (1 - q ^ M) * QAnalogue.qBinom q N M =
      (1 - q ^ N) * QAnalogue.qBinom q (N - 1) (M - 1) := by
  rw [one_sub_pow_mul_qBinom, show ((N : ℤ) - 1) = ((N - 1 : ℕ) : ℤ) by omega,
    show ((M : ℤ) - 1) = ((M - 1 : ℕ) : ℤ) by omega, qBinomInt_natCast]

/-- Factorization of `qBinomInt` via `QSeries.A2Bailey.invQPoch` for $N \ge 0$ and all
$M \in \mathbb{Z}$. -/
theorem qBinomInt_eq_qPochhammer_mul_invQPoch {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) {N : ℤ} (hN : 0 ≤ N) (M : ℤ) :
    qBinomInt q N M =
      TauCeti.qPochhammer q q N.toNat * QSeries.A2Bailey.invQPoch q M *
        QSeries.A2Bailey.invQPoch q (N - M) := by
  by_cases hM0 : M < 0
  · rw [qBinomInt_of_neg_right q hM0, QSeries.A2Bailey.invQPoch_of_neg q hM0, mul_zero, zero_mul]
  · by_cases hNM : N < M
    · rw [qBinomInt_of_lt q hNM, QSeries.A2Bailey.invQPoch_of_neg q (show N - M < 0 by omega),
        mul_zero]
    · push Not at hM0 hNM
      lift N to ℕ using hN
      lift M to ℕ using hM0
      simpa using QSeries.A2Bailey.qBinom_eq_qPochhammer_mul_invQPoch hq N M

/-- Analytic representation of `QSeries.A2Bailey.invQPoch q n` as
$(q^{1 + n}; q)_\infty / (q; q)_\infty$ for all $n \in \mathbb{Z}$ and $0 < \lVert q \rVert < 1$. -/
theorem qPochhammerInf_shift_div_eq_invQPoch {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℤ) :
    TauCeti.qPochhammerInf (q ^ (1 + n)) q / TauCeti.qPochhammerInf q q =
      QSeries.A2Bailey.invQPoch q n := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    have hpow : q ^ (1 + (n : ℤ)) = q * q ^ n := by
      rw [zpow_add₀ hq0, zpow_one, zpow_natCast]
    have hqq_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hfact := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q n
    have hpn_ne : TauCeti.qPochhammer q q n ≠ 0 :=
      fun h0 ↦ hqq_ne (by rw [hfact, h0, zero_mul])
    have hinf_ne : TauCeti.qPochhammerInf (q * q ^ n) q ≠ 0 :=
      fun h0 ↦ hqq_ne (by rw [hfact, h0, mul_zero])
    rw [hpow, QSeries.A2Bailey.invQPoch_natCast, hfact]
    field_simp [hpn_ne, hinf_ne]
  · push Not at hn
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 + n = -(k : ℤ) := ⟨(-(1 + n)).toNat, by omega⟩
    have hzero : TauCeti.qPochhammerInf (q ^ (1 + n)) q = 0 := by
      rw [hk, TauCeti.qPochhammerInf_eq_qPochhammer_mul hq _ (k + 1),
        TauCeti.qPochhammer_succ]
      have h1 : q ^ (-(k : ℤ)) * q ^ k = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
      rw [h1, sub_self, mul_zero, zero_mul]
    rw [hzero, zero_div, QSeries.A2Bailey.invQPoch_of_neg q hn]

/-! ### 2. Heine's second transformation and its confluent ${}_1\phi_1$ limit -/

/-- Symmetry of ${}_2\phi_1(a, b; c \mid q; z)$ in the upper parameters $a$ and $b$. -/
theorem phi21_comm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a b c q z : 𝕜) :
    QCalculus.phi21 a b c q z = QCalculus.phi21 b a c q z := by
  rw [QCalculus.phi21_eq_tsum, QCalculus.phi21_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [mul_comm (TauCeti.qPochhammer a q k) (TauCeti.qPochhammer b q k)]

/-- Heine's second ${}_2\phi_1$ transformation over any complete nontrivially normed field:
${}_2\phi_1(a, b; c \mid q; z) = \frac{(c / b; q)_\infty (b z; q)_\infty}{(c; q)_\infty
(z; q)_\infty} {}_2\phi_1(a b z / c, b; b z \mid q; c / b)$. -/
theorem heine_second_transform {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {b c q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (hb : ‖b‖ < 1) (hcb : ‖c / b‖ < 1)
    (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hc : ∀ k : ℕ, c * q ^ k ≠ 1)
    (haz : ∀ k : ℕ, a * z * q ^ k ≠ 1) (hbz : ∀ k : ℕ, b * z * q ^ k ≠ 1) :
    QCalculus.phi21 a b c q z =
      (TauCeti.qPochhammerInf (c / b) q * TauCeti.qPochhammerInf (b * z) q) /
        (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf z q) *
        QCalculus.phi21 (a * b * z / c) b (b * z) q (c / b) := by
  have hb_inf : TauCeti.qPochhammerInf b q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hb
  have haz_inf : TauCeti.qPochhammerInf (a * z) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq haz
  have hzb : ∀ k : ℕ, z * b * q ^ k ≠ 1 := fun k ↦ by rw [mul_comm z b]; exact hbz k
  rw [QCalculus.heine_first_transform a hq hz hb hb0 hc haz, phi21_comm (c / b) z,
    QCalculus.heine_first_transform z hq hb hcb (div_ne_zero hc0 hb0) haz hzb,
    mul_comm z b, show a * z / (c / b) = a * b * z / c by field_simp [hb0, hc0]]
  have hcancel :
      TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (a * z) q /
          (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf z q) *
        (TauCeti.qPochhammerInf (c / b) q * TauCeti.qPochhammerInf (b * z) q /
          (TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf b q)) =
        (TauCeti.qPochhammerInf (c / b) q * TauCeti.qPochhammerInf (b * z) q) /
          (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf z q) := by
    field_simp [hb_inf, haz_inf]
  rw [← mul_assoc, hcancel]

/-- Homogeneous $q$-binomial expansion of $\prod_{j=0}^{m-1} (c - u q^j)$ over any commutative
ring. -/
theorem prod_sub_mul_pow_eq_sum_qBinom {R : Type*} [CommRing R] (c u q : R) (m : ℕ) :
    (∏ j ∈ Finset.range m, (c - u * q ^ j)) =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : R) ^ k * q ^ k.choose 2 * QAnalogue.qBinom q m k * u ^ k * c ^ (m - k) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, sub_eq_add_neg, mul_add, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m]
    have h0 : (-1 : R) ^ 0 * q ^ Nat.choose 0 2 * QAnalogue.qBinom q m 0 * u ^ 0 * c ^ (m - 0) * c =
        (-1 : R) ^ 0 * q ^ Nat.choose 0 2 * QAnalogue.qBinom q (m + 1) 0 * u ^ 0 *
          c ^ (m + 1 - 0) := by
      simp [pow_succ]
    have hm1 : (-1 : R) ^ m * q ^ m.choose 2 * QAnalogue.qBinom q m m * u ^ m * c ^ (m - m) *
          (-(u * q ^ m)) =
        (-1 : R) ^ (m + 1) * q ^ (m + 1).choose 2 * QAnalogue.qBinom q (m + 1) (m + 1) *
          u ^ (m + 1) * c ^ (m + 1 - (m + 1)) := by
      have hch : (m + 1).choose 2 = m.choose 2 + m := by
        have h : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
        rw [Nat.choose_one_right] at h
        omega
      rw [QAnalogue.qBinom_self, QAnalogue.qBinom_self, Nat.sub_self, Nat.sub_self,
        hch, pow_add, pow_succ (-1 : R), pow_succ u]
      ring
    have hmid :
        (∑ k ∈ Finset.range m,
            (-1 : R) ^ (k + 1) * q ^ (k + 1).choose 2 * QAnalogue.qBinom q m (k + 1) *
              u ^ (k + 1) * c ^ (m - (k + 1)) * c) +
          (∑ k ∈ Finset.range m,
            (-1 : R) ^ k * q ^ k.choose 2 * QAnalogue.qBinom q m k * u ^ k *
              c ^ (m - k) * (-(u * q ^ m))) =
        ∑ k ∈ Finset.range m,
          (-1 : R) ^ (k + 1) * q ^ (k + 1).choose 2 * QAnalogue.qBinom q (m + 1) (k + 1) *
            u ^ (k + 1) * c ^ (m + 1 - (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.mp hk
      have hsub1 : m - (k + 1) + 1 = m - k := by omega
      have hsub2 : m + 1 - (k + 1) = m - k := by omega
      have hch : k.choose 2 + m = (k + 1).choose 2 + (m - k) := by
        have h1 : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
        rw [Nat.choose_one_right] at h1
        omega
      have hc_pow : c ^ (m - (k + 1)) * c = c ^ (m - k) := by rw [← pow_succ, hsub1]
      have hq_pow : q ^ k.choose 2 * q ^ m = q ^ (k + 1).choose 2 * q ^ (m - k) := by
        rw [← pow_add, ← pow_add, hch]
      rw [hsub2, QAnalogue.qBinom_succ_succ', pow_succ (-1 : R), pow_succ u]
      calc (-1 : R) ^ k * -1 * q ^ (k + 1).choose 2 * QAnalogue.qBinom q m (k + 1) *
              (u ^ k * u) * c ^ (m - (k + 1)) * c +
            (-1 : R) ^ k * q ^ k.choose 2 * QAnalogue.qBinom q m k * u ^ k *
              c ^ (m - k) * -(u * q ^ m)
          = (-1 : R) ^ k * -1 * q ^ (k + 1).choose 2 * QAnalogue.qBinom q m (k + 1) *
              (u ^ k * u) * (c ^ (m - (k + 1)) * c) +
            (-1 : R) ^ k * (q ^ k.choose 2 * q ^ m) * QAnalogue.qBinom q m k * u ^ k *
              c ^ (m - k) * -u := by ring
        _ = (-1 : R) ^ k * -1 * q ^ (k + 1).choose 2 * QAnalogue.qBinom q m (k + 1) *
              (u ^ k * u) * c ^ (m - k) +
            (-1 : R) ^ k * (q ^ (k + 1).choose 2 * q ^ (m - k)) * QAnalogue.qBinom q m k *
              u ^ k * c ^ (m - k) * -u := by rw [hc_pow, hq_pow]
        _ = _ := by ring
    rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ m, h0, hm1]
    have hrearr : ∀ x y z w : R, (x + y) + (z + w) = (x + z) + w + y := fun _ _ _ _ ↦ by ring
    rw [hrearr, hmid]

/-- Factorization $\prod_{j=0}^{m-1} (c - u q^j) = c^m (u / c; q)_m$ when $c \ne 0$. -/
theorem prod_sub_eq_pow_mul_qPochhammer {K : Type*} [Field K] {c : K} (hc : c ≠ 0)
    (u q : K) (m : ℕ) :
    (∏ j ∈ Finset.range m, (c - u * q ^ j)) = c ^ m * TauCeti.qPochhammer (u / c) q m := by
  have hcm : c ^ m = ∏ _j ∈ Finset.range m, c := by simp
  rw [TauCeti.qPochhammer_def, hcm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  field_simp [hc]

/-- Quotient representation $(w q^m; q)_\infty = (w; q)_\infty / (w; q)_m$ when
$(w; q)_\infty \ne 0$. -/
theorem qPochhammerInf_mul_pow_eq_div {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q w : 𝕜} (hq : ‖q‖ < 1) (hw : TauCeti.qPochhammerInf w q ≠ 0) (m : ℕ) :
    TauCeti.qPochhammerInf (w * q ^ m) q =
      TauCeti.qPochhammerInf w q / TauCeti.qPochhammer w q m := by
  have hwm : TauCeti.qPochhammer w q m ≠ 0 :=
    QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hw m
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq w m, mul_div_cancel_left₀ _ hwm]

/-- Uniform upper bound on $\lVert (c q^n; q)_\infty \rVert$ independent of $n \in \mathbb{N}$ when
$\lVert q \rVert < 1$. -/
theorem norm_qPochhammerInf_mul_pow_le {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (c : 𝕜) (n : ℕ) :
    ‖TauCeti.qPochhammerInf (c * q ^ n) q‖ ≤
      (1 + ‖c‖) * Real.exp (‖q‖ * ‖c‖ / (1 - ‖q‖)) := by
  have hpow : ‖q ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  have hcn : ‖c * q ^ n‖ ≤ ‖c‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg c) hpow
  have h1 : ‖1 - c * q ^ n‖ ≤ 1 + ‖c‖ :=
    (norm_sub_le 1 (c * q ^ n)).trans (by rw [norm_one]; linarith)
  have hexp : Real.exp (‖q‖ * ‖c * q ^ n‖ / (1 - ‖q‖)) ≤
      Real.exp (‖q‖ * ‖c‖ / (1 - ‖q‖)) :=
    Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcn (norm_nonneg q)) (by linarith)
  exact (TauCeti.norm_qPochhammerInf_le hq (c * q ^ n)).trans
    (mul_le_mul h1 hexp (Real.exp_nonneg _) (by positivity))

private theorem tsum_euler_shift_symm {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (C W : 𝕜) :
    (∑' t : ℕ, (-1 : 𝕜) ^ t * q ^ t.choose 2 * TauCeti.qPochhammerInf (C * q ^ t) q /
        TauCeti.qPochhammer q q t * W ^ t) =
      ∑' s : ℕ, (-1 : 𝕜) ^ s * q ^ s.choose 2 * TauCeti.qPochhammerInf (W * q ^ s) q /
        TauCeti.qPochhammer q q s * C ^ s := by
  set G : ℕ → ℕ → 𝕜 := fun t s ↦
    ((-1 : 𝕜) ^ t * q ^ t.choose 2 * W ^ t / TauCeti.qPochhammer q q t) *
      ((-1 : 𝕜) ^ s * q ^ s.choose 2 * C ^ s / TauCeti.qPochhammer q q s) * q ^ (t * s)
  have hG_sum : Summable (Function.uncurry G) := by
    have hprod := (QCalculus.summable_norm_euler_qPochhammerInf hq W).mul_of_nonneg
      (QCalculus.summable_norm_euler_qPochhammerInf hq C)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine Summable.of_norm_bounded hprod fun p ↦ ?_
    dsimp only [Function.uncurry, G]
    have hqts : ‖q ^ (p.1 * p.2)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg q) hq.le
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_right (by positivity) hqts
  have hLHS : ∀ t : ℕ,
      (-1 : 𝕜) ^ t * q ^ t.choose 2 * TauCeti.qPochhammerInf (C * q ^ t) q /
          TauCeti.qPochhammer q q t * W ^ t =
        ∑' s : ℕ, G t s := fun t ↦ by
    rw [← QCalculus.tsum_euler_qPochhammerInf hq (C * q ^ t)]
    have hpull : ∀ S : 𝕜, (-1 : 𝕜) ^ t * q ^ t.choose 2 * S / TauCeti.qPochhammer q q t * W ^ t =
        ((-1 : 𝕜) ^ t * q ^ t.choose 2 * W ^ t / TauCeti.qPochhammer q q t) * S :=
      fun _ ↦ by ring
    rw [hpull, ← tsum_mul_left]
    refine tsum_congr fun s ↦ ?_
    dsimp only [G]
    rw [mul_pow, ← pow_mul]
    ring
  have hRHS : ∀ s : ℕ,
      (-1 : 𝕜) ^ s * q ^ s.choose 2 * TauCeti.qPochhammerInf (W * q ^ s) q /
          TauCeti.qPochhammer q q s * C ^ s =
        ∑' t : ℕ, G t s := fun s ↦ by
    rw [← QCalculus.tsum_euler_qPochhammerInf hq (W * q ^ s)]
    have hpull : ∀ S : 𝕜, (-1 : 𝕜) ^ s * q ^ s.choose 2 * S / TauCeti.qPochhammer q q s * C ^ s =
        ((-1 : 𝕜) ^ s * q ^ s.choose 2 * C ^ s / TauCeti.qPochhammer q q s) * S :=
      fun _ ↦ by ring
    rw [hpull, ← tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    dsimp only [G]
    rw [mul_pow, ← pow_mul, mul_comm s t]
    ring
  simp_rw [hLHS, hRHS]
  exact hG_sum.tsum_comm.symm

private theorem summable_confluent_heine_double {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (u c w : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      (q ^ (2 * p.1.choose 2) * u ^ p.1 / TauCeti.qPochhammer q q p.1) *
        ((-1 : 𝕜) ^ p.2 * q ^ p.2.choose 2 *
          TauCeti.qPochhammerInf (c * q ^ (p.1 + p.2)) q /
          TauCeti.qPochhammer q q p.2 * (w * q ^ p.1) ^ p.2) := by
  have hu1 := QCalculus.summable_norm_euler_qPochhammerInf hq u
  have hu2 := (QCalculus.summable_norm_euler_qPochhammerInf hq w).mul_left
    ((1 + ‖c‖) * Real.exp (‖q‖ * ‖c‖ / (1 - ‖q‖)))
  have hprod := hu1.mul_of_nonneg hu2 (fun _ ↦ norm_nonneg _)
    (fun _ ↦ mul_nonneg (by positivity) (norm_nonneg _))
  refine Summable.of_norm_bounded hprod fun p ↦ ?_
  have h1 : ‖q ^ (2 * p.1.choose 2) * u ^ p.1 / TauCeti.qPochhammer q q p.1‖ ≤
      ‖(-1 : 𝕜) ^ p.1 * q ^ p.1.choose 2 * u ^ p.1 / TauCeti.qPochhammer q q p.1‖ := by
    simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega))
        (pow_nonneg (norm_nonneg u) _)) (norm_nonneg _)
  have h2 : ‖(-1 : 𝕜) ^ p.2 * q ^ p.2.choose 2 *
        TauCeti.qPochhammerInf (c * q ^ (p.1 + p.2)) q /
        TauCeti.qPochhammer q q p.2 * (w * q ^ p.1) ^ p.2‖ ≤
      ((1 + ‖c‖) * Real.exp (‖q‖ * ‖c‖ / (1 - ‖q‖))) *
        ‖(-1 : 𝕜) ^ p.2 * q ^ p.2.choose 2 * w ^ p.2 / TauCeti.qPochhammer q q p.2‖ := by
    have hinf := norm_qPochhammerInf_mul_pow_le hq c (p.1 + p.2)
    have hwq : ‖(w * q ^ p.1) ^ p.2‖ ≤ ‖w‖ ^ p.2 := by
      rw [norm_pow, norm_mul, norm_pow]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_right (norm_nonneg w) (pow_le_one₀ (norm_nonneg q) hq.le)) p.2
    simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul] at *
    calc ‖q‖ ^ p.2.choose 2 * ‖TauCeti.qPochhammerInf (c * q ^ (p.1 + p.2)) q‖ /
            ‖TauCeti.qPochhammer q q p.2‖ * (‖w‖ * ‖q‖ ^ p.1) ^ p.2
        = ‖TauCeti.qPochhammerInf (c * q ^ (p.1 + p.2)) q‖ *
            (‖q‖ ^ p.2.choose 2 * (‖w‖ * ‖q‖ ^ p.1) ^ p.2 /
              ‖TauCeti.qPochhammer q q p.2‖) := by ring
      _ ≤ ((1 + ‖c‖) * Real.exp (‖q‖ * ‖c‖ / (1 - ‖q‖))) *
            (‖q‖ ^ p.2.choose 2 * ‖w‖ ^ p.2 / ‖TauCeti.qPochhammer q q p.2‖) :=
          mul_le_mul hinf (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hwq (by positivity)) (norm_nonneg _))
            (by positivity) (by positivity)
  rw [norm_mul]
  exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)

/-- Norm-summability of the left-hand side of the confluent ${}_1\phi_1$ Heine transformation. -/
theorem summable_norm_confluent_heine_lhs {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a c w : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun r : ℕ ↦
      ‖(-1 : 𝕜) ^ r * q ^ r.choose 2 * TauCeti.qPochhammer a q r *
        TauCeti.qPochhammerInf (c * q ^ r) q / TauCeti.qPochhammer q q r * w ^ r‖ := by
  set C₀ : ℝ := Real.exp (‖a‖ / (1 - ‖q‖)) * ((1 + ‖c‖) * Real.exp (‖q‖ * ‖c‖ / (1 - ‖q‖)))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
    ((QCalculus.summable_norm_euler_qPochhammerInf hq w).mul_left C₀)
  have hac : ‖TauCeti.qPochhammer a q r‖ * ‖TauCeti.qPochhammerInf (c * q ^ r) q‖ ≤ C₀ :=
    mul_le_mul (QCalculus.norm_qPochhammer_le_exp a hq r)
      (norm_qPochhammerInf_mul_pow_le hq c r) (norm_nonneg _) (Real.exp_nonneg _)
  calc ‖(-1 : 𝕜) ^ r * q ^ r.choose 2 * TauCeti.qPochhammer a q r *
          TauCeti.qPochhammerInf (c * q ^ r) q / TauCeti.qPochhammer q q r * w ^ r‖
      = (‖TauCeti.qPochhammer a q r‖ * ‖TauCeti.qPochhammerInf (c * q ^ r) q‖) *
          ‖(-1 : 𝕜) ^ r * q ^ r.choose 2 * w ^ r / TauCeti.qPochhammer q q r‖ := by
        simp only [norm_mul, norm_div]; ring
    _ ≤ C₀ * ‖(-1 : 𝕜) ^ r * q ^ r.choose 2 * w ^ r / TauCeti.qPochhammer q q r‖ :=
        mul_le_mul_of_nonneg_right hac (norm_nonneg _)

/-- Norm-summability of the right-hand side of the confluent ${}_1\phi_1$ Heine transformation. -/
theorem summable_norm_confluent_heine_rhs {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a c w : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦
      ‖(-1 : 𝕜) ^ m * q ^ m.choose 2 * (∏ j ∈ Finset.range m, (c - a * w * q ^ j)) *
        TauCeti.qPochhammerInf (w * q ^ m) q / TauCeti.qPochhammer q q m‖ := by
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm 𝕜
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖c‖ + ‖a * w‖) hx
  set z : 𝕜 := x ^ N
  have hz : ‖c‖ + ‖a * w‖ ≤ ‖z‖ := by rw [norm_pow]; exact hN.le
  set C₁ : ℝ := (1 + ‖w‖) * Real.exp (‖q‖ * ‖w‖ / (1 - ‖q‖))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((QCalculus.summable_norm_euler_qPochhammerInf hq z).mul_left C₁)
  have hw := norm_qPochhammerInf_mul_pow_le hq w m
  have hprod : ‖∏ j ∈ Finset.range m, (c - a * w * q ^ j)‖ ≤ ‖z‖ ^ m := by
    rw [norm_prod]
    calc (∏ j ∈ Finset.range m, ‖c - a * w * q ^ j‖)
        ≤ ∏ _j ∈ Finset.range m, ‖z‖ := by
          gcongr with j
          have hqj : ‖q ^ j‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
          calc ‖c - a * w * q ^ j‖
              ≤ ‖c‖ + ‖a * w * q ^ j‖ := norm_sub_le _ _
            _ = ‖c‖ + ‖a * w‖ * ‖q ^ j‖ := by rw [norm_mul]
            _ ≤ ‖c‖ + ‖a * w‖ := by
                linarith [mul_le_of_le_one_right (norm_nonneg (a * w)) hqj]
            _ ≤ ‖z‖ := hz
      _ = ‖z‖ ^ m := by simp
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc ‖q‖ ^ m.choose 2 * ‖∏ j ∈ Finset.range m, (c - a * w * q ^ j)‖ *
          ‖TauCeti.qPochhammerInf (w * q ^ m) q‖ / ‖TauCeti.qPochhammer q q m‖
      = ‖TauCeti.qPochhammerInf (w * q ^ m) q‖ *
          (‖q‖ ^ m.choose 2 * ‖∏ j ∈ Finset.range m, (c - a * w * q ^ j)‖ /
            ‖TauCeti.qPochhammer q q m‖) := by ring
    _ ≤ C₁ * (‖q‖ ^ m.choose 2 * ‖z‖ ^ m / ‖TauCeti.qPochhammer q q m‖) :=
        mul_le_mul hw (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod (by positivity)) (norm_nonneg _))
          (by positivity) (by positivity)

private theorem confluent_heine_term_eq {K : Type*} [Field K] {q : K} (u w P : K) {k t : ℕ}
    (hkt : TauCeti.qPochhammer q q (k + t) ≠ 0) :
    (-1 : K) ^ (k + t) * q ^ (k + t).choose 2 *
        ((-1 : K) ^ k * q ^ k.choose 2 *
          (TauCeti.qPochhammer q q (k + t) /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q t)) * u ^ k * w ^ t) *
        (P / TauCeti.qPochhammer q q (k + t)) =
      (q ^ (2 * k.choose 2) * u ^ k / TauCeti.qPochhammer q q k) *
        ((-1 : K) ^ t * q ^ t.choose 2 * P / TauCeti.qPochhammer q q t *
          (w * q ^ k) ^ t) := by
  have hsign : (-1 : K) ^ (k + t) * (-1 : K) ^ k = (-1 : K) ^ t := by
    calc (-1 : K) ^ (k + t) * (-1 : K) ^ k
        = ((-1 : K) ^ 2) ^ k * (-1 : K) ^ t := by rw [pow_add, ← pow_mul]; ring
      _ = (-1 : K) ^ t := by simp
  have hqpow : q ^ (k + t).choose 2 * q ^ k.choose 2 =
      q ^ (2 * k.choose 2) * q ^ t.choose 2 * (q ^ k) ^ t := by
    rw [Nat.add_choose_two k t, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  have hpoch : (TauCeti.qPochhammer q q (k + t) /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q t)) *
      (P / TauCeti.qPochhammer q q (k + t)) =
      P / (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q t) := by
    field_simp [hkt]
  calc (-1 : K) ^ (k + t) * q ^ (k + t).choose 2 *
          ((-1 : K) ^ k * q ^ k.choose 2 *
            (TauCeti.qPochhammer q q (k + t) /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q t)) * u ^ k * w ^ t) *
          (P / TauCeti.qPochhammer q q (k + t))
      = ((-1 : K) ^ (k + t) * (-1 : K) ^ k) * (q ^ (k + t).choose 2 * q ^ k.choose 2) *
          ((TauCeti.qPochhammer q q (k + t) /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q t)) *
            (P / TauCeti.qPochhammer q q (k + t))) * u ^ k * w ^ t := by ring
    _ = (-1 : K) ^ t * (q ^ (2 * k.choose 2) * q ^ t.choose 2 * (q ^ k) ^ t) *
          (P / (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q t)) * u ^ k * w ^ t := by
        rw [hsign, hqpow, hpoch]
    _ = _ := by rw [mul_pow w (q ^ k) t]; ring

/-- Denominator-cleared confluent ${}_1\phi_1$ limit of Heine's second transformation, valid for
all $a, c, w \in \mathbb{K}$ when $\lVert q \rVert < 1$. -/
theorem tsum_confluent_heine_second {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (a c w : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' r : ℕ, (-1 : 𝕜) ^ r * q ^ r.choose 2 * TauCeti.qPochhammer a q r *
        TauCeti.qPochhammerInf (c * q ^ r) q / TauCeti.qPochhammer q q r * w ^ r) =
      ∑' m : ℕ, (-1 : 𝕜) ^ m * q ^ m.choose 2 *
        (∏ j ∈ Finset.range m, (c - a * w * q ^ j)) *
        TauCeti.qPochhammerInf (w * q ^ m) q / TauCeti.qPochhammer q q m := by
  set FL : ℕ → ℕ → 𝕜 := fun r k ↦
    (q ^ (2 * k.choose 2) * (a * w) ^ k / TauCeti.qPochhammer q q k) *
      ((-1 : 𝕜) ^ (r - k) * q ^ (r - k).choose 2 *
        TauCeti.qPochhammerInf (c * q ^ r) q /
        TauCeti.qPochhammer q q (r - k) * (w * q ^ k) ^ (r - k))
  set FR : ℕ → ℕ → 𝕜 := fun m k ↦
    (q ^ (2 * k.choose 2) * (a * w) ^ k / TauCeti.qPochhammer q q k) *
      ((-1 : 𝕜) ^ (m - k) * q ^ (m - k).choose 2 *
        TauCeti.qPochhammerInf (w * q ^ m) q /
        TauCeti.qPochhammer q q (m - k) * (c * q ^ k) ^ (m - k))
  have hFL_sum : Summable fun p : ℕ × ℕ ↦ FL (p.1 + p.2) p.1 :=
    (summable_confluent_heine_double (a * w) c w hq).congr fun p ↦ by
      dsimp only [FL]; rw [Nat.add_sub_cancel_left]
  have hFR_sum : Summable fun p : ℕ × ℕ ↦ FR (p.1 + p.2) p.1 :=
    (summable_confluent_heine_double (a * w) w c hq).congr fun p ↦ by
      dsimp only [FR]; rw [Nat.add_sub_cancel_left]
  have hqq_ne : ∀ n : ℕ, TauCeti.qPochhammer q q n ≠ 0 := fun n ↦
    QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq) n
  have hL_term : ∀ r : ℕ,
      (-1 : 𝕜) ^ r * q ^ r.choose 2 * TauCeti.qPochhammer a q r *
          TauCeti.qPochhammerInf (c * q ^ r) q / TauCeti.qPochhammer q q r * w ^ r =
        ∑ k ∈ Finset.range (r + 1), FL r k := fun r ↦ by
    rw [QCalculus.qPochhammer_eq_sum_qBinom a q r]
    simp only [mul_div_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (Nat.le_add_right k t)]
    dsimp only [FL]
    rw [Nat.add_sub_cancel_left, ← confluent_heine_term_eq (a * w) w _ (hqq_ne (k + t)),
      pow_add w k t, mul_pow a w k]
    ring
  have hR_term : ∀ m : ℕ,
      (-1 : 𝕜) ^ m * q ^ m.choose 2 * (∏ j ∈ Finset.range m, (c - a * w * q ^ j)) *
          TauCeti.qPochhammerInf (w * q ^ m) q / TauCeti.qPochhammer q q m =
        ∑ k ∈ Finset.range (m + 1), FR m k := fun m ↦ by
    rw [prod_sub_mul_pow_eq_sum_qBinom c (a * w) q m]
    simp only [mul_div_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (Nat.le_add_right k s)]
    dsimp only [FR]
    rw [Nat.add_sub_cancel_left, ← confluent_heine_term_eq (a * w) c _ (hqq_ne (k + s))]
  simp_rw [hL_term, hR_term]
  rw [QCalculus.tsum_range_triangular hFL_sum, QCalculus.tsum_range_triangular hFR_sum]
  refine tsum_congr fun k ↦ ?_
  dsimp only [FL, FR]
  simp only [Nat.add_sub_cancel_left]
  rw [tsum_mul_left, tsum_mul_left]
  congr 1
  have h1 : ∀ t : ℕ, c * q ^ (k + t) = c * q ^ k * q ^ t := fun t ↦ by rw [pow_add]; ring
  have h2 : ∀ s : ℕ, w * q ^ (k + s) = w * q ^ k * q ^ s := fun s ↦ by rw [pow_add]; ring
  simp_rw [h1, h2]
  exact tsum_euler_shift_symm hq (c * q ^ k) (w * q ^ k)

/-- Quotient form of the confluent ${}_1\phi_1$ Heine transformation when $c \ne 0$ and
$(w; q)_\infty \ne 0$. -/
theorem tsum_confluent_heine_second_div {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a : 𝕜) {c w q : 𝕜} (hq : ‖q‖ < 1) (hc : c ≠ 0)
    (hw : TauCeti.qPochhammerInf w q ≠ 0) :
    (∑' r : ℕ, (-1 : 𝕜) ^ r * q ^ r.choose 2 * TauCeti.qPochhammer a q r *
        TauCeti.qPochhammerInf (c * q ^ r) q / TauCeti.qPochhammer q q r * w ^ r) =
      TauCeti.qPochhammerInf w q *
        ∑' m : ℕ, (-1 : 𝕜) ^ m * q ^ m.choose 2 * TauCeti.qPochhammer (a * w / c) q m /
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammer w q m) * c ^ m := by
  rw [tsum_confluent_heine_second a c w hq, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [prod_sub_eq_pow_mul_qPochhammer hc (a * w) q m, qPochhammerInf_mul_pow_eq_div hq hw m]
  ring

end Papers.arxiv_2209_07713

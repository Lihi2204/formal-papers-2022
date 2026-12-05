module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vutha Vichhea Chea, Luc Vinet, Meri Zaimi,
   Alexei Zhedanov, "An algebraic treatment of the Pastro polynomials on the real line",
   arXiv:2210.15260v1, https://arxiv.org/abs/2210.15260, DOI: https://doi.org/10.1090/proc/16458.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15260.OperatorsPoly
public import PaperLib.Analysis.QCalculus.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Pastro Polynomials, GEVP Characterization, and Contiguity Shifts

Formalization of the monic Pastro polynomials $P_n(x; a, b; q)$, their ${}_2\phi_1$ evaluation
bridge, the two-term coefficient recurrence, their characterization as normalized polynomial
solutions of $Y P_n = \lambda_n X P_n$, and the $b$-shift contiguity relations for $(X, Y, Z)$,
following Section 3 of V. V. Chea, L. Vinet, M. Zaimi, and
A. Zhedanov, *An algebraic treatment of the Pastro polynomials on the real line*
(`main.tex`, `arXiv:2210.15260v1`).

## Main declarations

* **Eigenvalues, prefactors, and coefficients**: `Papers.arxiv_2210_15260.pastroEigenvalue`,
  `pastroPrefactor`, `pastroCoeff`, `pastroCoeff_zero_right`, `pastroCoeff_eq_Cnk`,
  `pastroCoeff_self`.
* **Pastro polynomials and ${}_2\phi_1$ bridge**: `Papers.arxiv_2210_15260.pastroPoly`,
  `pastroPoly_zero`, `pastroPoly_one`, `coeff_pastroPoly`, `degree_pastroPoly_le`,
  `degree_pastroPoly`, `pastroPoly_monic`, `eval_pastroPoly_eq_phi21`.
* **Recurrence and GEVP characterization**: `Papers.arxiv_2210_15260.pastroCoeff_two_term_rec`,
  `pastroPoly_gevp`, `eq_pastroEigenvalue_of_gevp`, `eq_pastroPoly_of_gevp_of_monic`,
  `pastroPoly_gevp_iff`.
* **Contiguity $b$-shifts and $\mathcal{S}$**: `Papers.arxiv_2210_15260.opZPoly_pastroPoly`,
  `opXPoly_pastroPoly`, `opYPoly_pastroPoly`, `paramShiftS`,
  `opZPoly_pastroPoly_eq_paramShiftS`, `opXPoly_pastroPoly_eq_paramShiftS`,
  `opYPoly_pastroPoly_eq_paramShiftS`.

## Source correspondence

* `main.tex` (`\label{sect Pastro GEVP}`, under standard Lean
  axioms):
  - `\label{lambda}`: `Papers.arxiv_2210_15260.pastroEigenvalue`,
    `eq_pastroEigenvalue_of_gevp`.
  - `\label{exp Pastro}`, `\label{def Pastro}`: `Papers.arxiv_2210_15260.pastroPrefactor`,
    `pastroCoeff`, `pastroPoly`, `eval_pastroPoly_eq_phi21`.
  - `\label{two-term rec}`: `Papers.arxiv_2210_15260.pastroCoeff_two_term_rec`.
  - `\label{Cnk}`: `Papers.arxiv_2210_15260.pastroCoeff_eq_Cnk`.
  - `\label{GEVP XY}`: `Papers.arxiv_2210_15260.pastroPoly_gevp`,
    `eq_pastroPoly_of_gevp_of_monic`, `pastroPoly_gevp_iff`.
  - `\label{ctg rel X}`–`\label{ctg rel Z}`: `Papers.arxiv_2210_15260.opXPoly_pastroPoly`,
    `opYPoly_pastroPoly`, `opZPoly_pastroPoly`.
  - `\label{transf S}`: `Papers.arxiv_2210_15260.paramShiftS` and `*_eq_paramShiftS`.

## Formalization Notes

* For generic $q$, the GEVP characterization of $P_n$ requires parameter non-degeneracy
  $a \ne 0$, $b \ne 0$, $(b; q)_n \ne 0$, and $(a^{-1} b q^{1-n}; q)_n \ne 0$; see Note 1 in
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2210_15260

noncomputable section

section FieldDefinitions

variable {K : Type*} [Field K]

/-! ### 1. Eigenvalues, Prefactors, and Pastro Coefficients -/

/-- The generalized eigenvalue $\lambda_n = -b^{-1} q^n$ of the GEVP $Y P_n = \lambda_n X P_n$. -/
def pastroEigenvalue (b q : K) (n : ℕ) : K := -b⁻¹ * q ^ n

/-- Unfolding identity for `pastroEigenvalue`. -/
theorem pastroEigenvalue_def (b q : K) (n : ℕ) : pastroEigenvalue b q n = -b⁻¹ * q ^ n := rfl

/-- At degree `0`, the generalized eigenvalue is `-b⁻¹`. -/
@[simp, grind =]
theorem pastroEigenvalue_zero (b q : K) : pastroEigenvalue b q 0 = -b⁻¹ := by
  simp [pastroEigenvalue_def]

/-- The constant-term prefactor
$C_{n,0} = \frac{(a^{-1} b q^{1-n}; q)_n (q; q)_n}{(q^{-n}; q)_n (b; q)_n}$
normalizing the degree-$n$ Pastro polynomial to be monic. -/
def pastroPrefactor (a b q : K) (n : ℕ) : K :=
  (TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n * TauCeti.qPochhammer q q n) /
    (TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n * TauCeti.qPochhammer b q n)

/-- Unfolding identity for `pastroPrefactor`. -/
theorem pastroPrefactor_def (a b q : K) (n : ℕ) :
    pastroPrefactor a b q n =
      (TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n * TauCeti.qPochhammer q q n) /
        (TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n * TauCeti.qPochhammer b q n) := rfl

/-- At degree `0`, `pastroPrefactor` evaluates to `1`. -/
@[simp, grind =]
theorem pastroPrefactor_zero (a b q : K) : pastroPrefactor a b q 0 = 1 := by
  simp [pastroPrefactor_def]

/-- The `k`-th monomial coefficient $C_{n,k}$ of the degree-$n$ Pastro polynomial. -/
def pastroCoeff (a b q : K) (n k : ℕ) : K :=
  pastroPrefactor a b q n *
    ((TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k * TauCeti.qPochhammer b q k) /
      (TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q k * TauCeti.qPochhammer q q k))

/-- Unfolding identity for `pastroCoeff`. -/
theorem pastroCoeff_def (a b q : K) (n k : ℕ) :
    pastroCoeff a b q n k =
      pastroPrefactor a b q n *
        ((TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k * TauCeti.qPochhammer b q k) /
          (TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q k *
            TauCeti.qPochhammer q q k)) := rfl

/-- At `k = 0`, `pastroCoeff a b q n 0` equals `pastroPrefactor a b q n`. -/
@[simp, grind =]
theorem pastroCoeff_zero_right (a b q : K) (n : ℕ) :
    pastroCoeff a b q n 0 = pastroPrefactor a b q n := by
  simp [pastroCoeff_def]

/-- Explicit $q$-Pochhammer ratio expressing `pastroCoeff a b q n k` in terms of
`pastroCoeff a b q n 0`. -/
theorem pastroCoeff_eq_Cnk (a b q : K) (n k : ℕ) :
    pastroCoeff a b q n k =
      ((TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k * TauCeti.qPochhammer b q k) /
        (TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q k * TauCeti.qPochhammer q q k)) *
        pastroCoeff a b q n 0 := by
  rw [pastroCoeff_zero_right, pastroCoeff_def, mul_comm]

/-- The leading coefficient `pastroCoeff a b q n n` equals `1` when all four defining
$q$-Pochhammer factors at length `n` are nonzero. -/
theorem pastroCoeff_self {a b q : K} {n : ℕ}
    (h1 : TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n ≠ 0)
    (h2 : TauCeti.qPochhammer b q n ≠ 0)
    (h3 : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (h4 : TauCeti.qPochhammer q q n ≠ 0) :
    pastroCoeff a b q n n = 1 := by
  rw [pastroCoeff_def, pastroPrefactor_def, div_mul_div_comm,
    mul_comm (TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n * TauCeti.qPochhammer q q n),
    div_self (mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4))]

/-! ### 2. Pastro Polynomials and Degree / Monicity Properties -/

/-- The degree-$n$ monic Pastro polynomial $P_n(x; a, b; q) = \sum_{k=0}^n C_{n,k} x^k$. -/
def pastroPoly (a b q : K) (n : ℕ) : Polynomial K :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (pastroCoeff a b q n k) * Polynomial.X ^ k

/-- Unfolding identity for `pastroPoly`. -/
theorem pastroPoly_def (a b q : K) (n : ℕ) :
    pastroPoly a b q n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (pastroCoeff a b q n k) * Polynomial.X ^ k := rfl

/-- At degree `0`, `pastroPoly a b q 0 = 1`. -/
@[simp, grind =]
theorem pastroPoly_zero (a b q : K) : pastroPoly a b q 0 = 1 := by simp [pastroPoly_def]

/-- Explicit linear formula `pastroPoly a b q 1 = X - C (q * (1 - a⁻¹ * b) / (1 - b))` for
$q \ne 0$, $q \ne 1$, $b \ne 1$, and $a^{-1} b \ne 1$. -/
theorem pastroPoly_one {a b q : K} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) (hb : b ≠ 1) (hab : a⁻¹ * b ≠ 1) :
    pastroPoly a b q 1 = Polynomial.X - Polynomial.C (q * (1 - a⁻¹ * b) / (1 - b)) := by
  have h1q : (1 : K) - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  have h1qi : (1 : K) - q⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hq₁).symm
  have h1b : (1 : K) - b ≠ 0 := sub_ne_zero.mpr hb.symm
  have h1ab : (1 : K) - a⁻¹ * b ≠ 0 := sub_ne_zero.mpr hab.symm
  have hpref : pastroPrefactor a b q 1 = -(q * (1 - a⁻¹ * b) / (1 - b)) := by
    rw [pastroPrefactor_def]
    simp only [Nat.cast_one, sub_self, zpow_zero, mul_one, zpow_neg, zpow_one,
      TauCeti.qPochhammer_one]
    field_simp [hq₀, h1q, h1qi, h1b]; ring
  have hself : pastroCoeff a b q 1 1 = 1 := by
    refine pastroCoeff_self ?_ ?_ ?_ ?_ <;>
      simpa [Nat.cast_one, sub_self, zpow_zero, mul_one, zpow_neg, zpow_one,
        TauCeti.qPochhammer_one]
  rw [pastroPoly_def, Finset.sum_range_succ, Finset.sum_range_one, pastroCoeff_zero_right,
    hpref, hself]
  simp only [pow_zero, mul_one, pow_one, map_one, one_mul, map_neg, sub_eq_add_neg, add_comm]

/-- Coefficient extraction for `pastroPoly a b q n`: `pastroCoeff a b q n k` for `k ≤ n`,
and `0` otherwise. -/
theorem coeff_pastroPoly (a b q : K) (n k : ℕ) :
    (pastroPoly a b q n).coeff k = if k ≤ n then pastroCoeff a b q n k else 0 := by
  rw [pastroPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

/-- Degree upper bound `(pastroPoly a b q n).degree ≤ n`. -/
theorem degree_pastroPoly_le (a b q : K) (n : ℕ) :
    (pastroPoly a b q n).degree ≤ (n : WithBot ℕ) := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro k hk
  rw [coeff_pastroPoly, ite_eq_right_iff.mpr fun hkn ↦
    absurd hkn (not_le_of_gt (Nat.cast_lt.mp hk))]

/-- Monicity of `pastroPoly a b q n` when all four defining $q$-Pochhammer factors at length `n`
are nonzero. -/
theorem pastroPoly_monic {a b q : K} {n : ℕ}
    (h1 : TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n ≠ 0)
    (h2 : TauCeti.qPochhammer b q n ≠ 0)
    (h3 : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (h4 : TauCeti.qPochhammer q q n ≠ 0) :
    (pastroPoly a b q n).Monic := by
  refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one n
    (Polynomial.natDegree_le_of_degree_le (degree_pastroPoly_le a b q n)) ?_
  rw [coeff_pastroPoly, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
    pastroCoeff_self h1 h2 h3 h4]

/-- Exact degree `(pastroPoly a b q n).degree = n` when all four defining $q$-Pochhammer factors
at length `n` are nonzero. -/
theorem degree_pastroPoly {a b q : K} {n : ℕ}
    (h1 : TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n ≠ 0)
    (h2 : TauCeti.qPochhammer b q n ≠ 0)
    (h3 : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (h4 : TauCeti.qPochhammer q q n ≠ 0) :
    (pastroPoly a b q n).degree = (n : WithBot ℕ) := by
  refine le_antisymm (degree_pastroPoly_le a b q n) (Polynomial.le_degree_of_ne_zero ?_)
  rw [coeff_pastroPoly, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
    pastroCoeff_self h1 h2 h3 h4]
  exact one_ne_zero

private lemma qPochhammer_ne_zero_of_le {w q : K} {n k : ℕ}
    (h : TauCeti.qPochhammer w q n ≠ 0) (hk : k ≤ n) : TauCeti.qPochhammer w q k ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun j hj ↦
    TauCeti.qPochhammer_ne_zero_iff.mp h j (lt_of_lt_of_le hj hk)

private lemma qPochhammer_zpow_neg_ne_zero_of_self {q : K} (hq : q ≠ 0) {n : ℕ}
    (hqq : TauCeti.qPochhammer q q n ≠ 0) :
    TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n ≠ 0 := by
  refine TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk h1 ↦ ?_
  have hmul : q ^ (-(n : ℤ)) * q ^ k * (q * q ^ (n - 1 - k)) = 1 := by
    rw [← pow_succ' q (n - 1 - k), ← zpow_natCast q k, ← zpow_natCast q (n - 1 - k + 1),
      ← zpow_add₀ hq, ← zpow_add₀ hq,
      show -(n : ℤ) + (k : ℤ) + ((n - 1 - k + 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]
  rw [h1, one_mul] at hmul
  exact TauCeti.qPochhammer_ne_zero_iff.mp hqq (n - 1 - k) (by omega) hmul

end FieldDefinitions

/-! ### 3. Basic Hypergeometric ${}_2\phi_1$ Evaluation Bridge -/

/-- Pointwise evaluation of `pastroPoly a b q n` over a normed field `𝕜` in terms of
`QCalculus.phi21`, for nonzero `a`, `q` and nonvanishing length-`n` $q$-Pochhammer symbols. -/
theorem eval_pastroPoly_eq_phi21 {𝕜 : Type*} [NormedField 𝕜] {a b q : 𝕜} (ha : a ≠ 0)
    (hq : q ≠ 0) {n : ℕ} (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) (x : 𝕜) :
    (pastroPoly a b q n).eval x =
      pastroPrefactor a b q n *
        QCalculus.phi21 (q ^ (-(n : ℤ))) b (a⁻¹ * b * q ^ (1 - (n : ℤ))) q x := by
  have hqn : TauCeti.qPochhammer ((q ^ n)⁻¹) q n ≠ 0 := by
    simpa only [zpow_neg, zpow_natCast] using qPochhammer_zpow_neg_ne_zero_of_self hq hqq
  have hz_div : a⁻¹ * b * q ^ (1 - (n : ℤ)) = (b * q ^ (1 - (n : ℤ))) / a := by
    rw [inv_eq_one_div]; field_simp [ha]
  rw [zpow_neg, zpow_natCast, QCalculus.phi21_inv_pow_eq_sum_range hq,
    pastroPoly_def, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hzk : TauCeti.qPochhammer ((b * q ^ (1 - (n : ℤ))) / a) q k ≠ 0 := by
    rw [← hz_div]; exact qPochhammer_ne_zero_of_le hz hkn
  have hqk : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_ne_zero_of_le hqq hkn
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    pastroCoeff_def, pastroPrefactor_def, zpow_neg, zpow_natCast, hz_div]
  field_simp [hqn, hb, hzk, hqk]

/-! ### 4. Two-Term Coefficient Recurrence and GEVP Characterization -/

section GEVPAndContiguity

variable {K : Type*} [Field K]

private lemma zpow_neg_add_natCast {q : K} (hq : q ≠ 0) (n k : ℕ) :
    q ^ (-(n : ℤ)) * q ^ k = q ^ ((k : ℤ) - n) := by
  rw [← zpow_natCast q k, ← zpow_add₀ hq, neg_add_eq_sub]

private lemma zpow_one_sub_add_natCast {q : K} (hq : q ≠ 0) (n k : ℕ) :
    q ^ (1 - (n : ℤ)) * q ^ k = q ^ ((k : ℤ) + 1 - n) := by
  rw [← zpow_natCast q k, ← zpow_add₀ hq]; congr 1; omega

private lemma one_sub_mul_pow_ne_zero_of_qPochhammer {a q : K} {n k : ℕ}
    (h : TauCeti.qPochhammer a q n ≠ 0) (hk : k < n) : 1 - a * q ^ k ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (TauCeti.qPochhammer_ne_zero_iff.mp h k hk))

private lemma one_sub_mul_qPochhammer_mul (w q : K) (j : ℕ) :
    (1 - w) * TauCeti.qPochhammer (w * q) q j = TauCeti.qPochhammer w q j * (1 - w * q ^ j) := by
  rw [← TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ]

private lemma one_sub_mul_pow_top_ne_zero {w q : K} {m : ℕ}
    (hw : TauCeti.qPochhammer w q (m + 1) ≠ 0) (hwq : TauCeti.qPochhammer (w * q) q (m + 1) ≠ 0) :
    1 - w * q ^ (m + 1) ≠ 0 := by
  have h1w : 1 - w ≠ 0 := by
    simpa using one_sub_mul_pow_ne_zero_of_qPochhammer hw (Nat.succ_pos m)
  intro h0
  have hmul := one_sub_mul_qPochhammer_mul w q (m + 1)
  rw [h0, mul_zero] at hmul
  exact mul_ne_zero h1w hwq hmul

/-- Two-term recurrence relation satisfied by the Pastro coefficients for `k < n` under
non-degenerate parameters (`a ≠ 0`, `q ≠ 0`, and nonvanishing length-`n` $q$-Pochhammer symbols):
$(1 - q^{k-n})(1 - b q^k) C_{n,k} = (1 - a^{-1} b q^{k+1-n})(1 - q^{k+1}) C_{n,k+1}$. -/
theorem pastroCoeff_two_term_rec {a b q : K} (ha : a ≠ 0) (hq : q ≠ 0) {n k : ℕ}
    (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) (hkn : k < n) :
    (1 - q ^ ((k : ℤ) - n)) * (1 - b * q ^ k) * pastroCoeff a b q n k =
      (1 - a⁻¹ * b * q ^ ((k : ℤ) + 1 - n)) * (1 - q ^ (k + 1)) *
        pastroCoeff a b q n (k + 1) := by
  have hqn : TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n ≠ 0 :=
    qPochhammer_zpow_neg_ne_zero_of_self hq hqq
  have hz_succ : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q (k + 1) ≠ 0 :=
    qPochhammer_ne_zero_of_le hz (Nat.succ_le_of_lt hkn)
  have hq_succ : TauCeti.qPochhammer q q (k + 1) ≠ 0 :=
    qPochhammer_ne_zero_of_le hqq (Nat.succ_le_of_lt hkn)
  have hz_k : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q k ≠ 0 :=
    qPochhammer_ne_zero_of_le hz_succ (Nat.le_succ k)
  have hq_k : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_ne_zero_of_le hq_succ (Nat.le_succ k)
  have hfz : 1 - (a⁻¹ * b * q ^ (1 - (n : ℤ))) * q ^ k ≠ 0 :=
    one_sub_mul_pow_ne_zero_of_qPochhammer hz_succ (Nat.lt_succ_self k)
  have hfz' : 1 - q ^ k * (a⁻¹ * b * q ^ (1 - (n : ℤ))) ≠ 0 := by rwa [mul_comm]
  have hfq : 1 - q ^ (k + 1) ≠ 0 := by
    simpa [pow_succ'] using one_sub_mul_pow_ne_zero_of_qPochhammer hq_succ (Nat.lt_succ_self k)
  have hzk_fac : a * (1 - a⁻¹ * b * q ^ ((k : ℤ) + 1 - n)) =
      a * (1 - (a⁻¹ * b * q ^ (1 - (n : ℤ))) * q ^ k) := by
    rw [mul_assoc (a⁻¹ * b), zpow_one_sub_add_natCast hq n k]
  have hfac : 1 - a⁻¹ * b * q ^ ((k : ℤ) + 1 - n) =
      1 - (a⁻¹ * b * q ^ (1 - (n : ℤ))) * q ^ k := mul_left_cancel₀ ha hzk_fac
  rw [hfac, pastroCoeff_def, pastroCoeff_def, pastroPrefactor_def]
  generalize a⁻¹ * b * q ^ (1 - (n : ℤ)) = z at hz_k hfz hfz' ⊢
  rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
    TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, zpow_neg_add_natCast hq n k,
    ← pow_succ' q k]
  field_simp [hqn, hb, hz_k, hq_k, hfz, hfz', hfq]

private lemma sum_C_mul_X_pow_eq_of_degree_le {n : ℕ} {p : Polynomial K}
    (hp : p.degree ≤ (n : WithBot ℕ)) :
    ∑ k ∈ Finset.range (n + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k = p := by
  ext k; rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hk
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_degree_lt
      (hp.trans_lt (Nat.cast_lt.mpr (not_le.mp hk)))).symm

private lemma coeff_succ_opXPoly_of_degree_le (b q : K) {n : ℕ} {p : Polynomial K}
    (hp : p.degree ≤ (n : WithBot ℕ)) :
    (opXPoly b q p).coeff (n + 1) = ((q ^ n)⁻¹ - b) * p.coeff n := by
  conv_lhs => rw [← sum_C_mul_X_pow_eq_of_degree_le hp]
  rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
  · rw [← Polynomial.smul_eq_C_mul, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      opXPoly_X_pow, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_self, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_self n)]
    ring
  · intro k hk hkn
    have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    rw [← Polynomial.smul_eq_C_mul, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      opXPoly_X_pow, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]
    ring
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

private lemma coeff_succ_opYPoly_of_degree_le (a b q : K) {n : ℕ} {p : Polynomial K}
    (hp : p.degree ≤ (n : WithBot ℕ)) :
    (opYPoly a b q p).coeff (n + 1) = (q ^ n - b⁻¹) * p.coeff n := by
  conv_lhs => rw [← sum_C_mul_X_pow_eq_of_degree_le hp]
  rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
  · rw [← Polynomial.smul_eq_C_mul, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      opYPoly_X_pow, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_self, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_self n)]
    ring
  · intro k hk hkn
    have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    rw [← Polynomial.smul_eq_C_mul, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      opYPoly_X_pow, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]
    ring
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-- Any polynomial `p` of degree at most `n` with `p.coeff n ≠ 0` satisfying `Y p = λ X p` has
eigenvalue `λ = pastroEigenvalue b q n`, provided `a ≠ 0`, `b ≠ 0`, `q ≠ 0`, and
`1 - b * q ^ n ≠ 0`. -/
theorem eq_pastroEigenvalue_of_gevp {a b q lam : K} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0)
    {n : ℕ} (hbn : 1 - b * q ^ n ≠ 0) {p : Polynomial K} (hp_deg : p.degree ≤ (n : WithBot ℕ))
    (hp_coeff : p.coeff n ≠ 0) (hp_gevp : opYPoly a b q p = lam • opXPoly b q p) :
    lam = pastroEigenvalue b q n := by
  have hscaled : a • opYPoly a b q p = (a * lam) • opXPoly b q p := by
    rw [hp_gevp, mul_smul]
  have htop := congrArg (fun r : Polynomial K ↦ r.coeff (n + 1)) hscaled
  rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    smul_eq_mul, coeff_succ_opYPoly_of_degree_le a b q hp_deg,
    coeff_succ_opXPoly_of_degree_le b q hp_deg, mul_assoc a lam, ← mul_assoc lam] at htop
  have hrel := mul_right_cancel₀ hp_coeff (mul_left_cancel₀ ha htop)
  have hqn : q ^ n ≠ 0 := pow_ne_zero n hq
  have hden : (q ^ n)⁻¹ - b ≠ 0 := by
    intro h0
    have hm : q ^ n * ((q ^ n)⁻¹ - b) = 0 := by rw [h0, mul_zero]
    rw [mul_sub, mul_inv_cancel₀ hqn, mul_comm (q ^ n) b] at hm
    exact hbn hm
  rw [pastroEigenvalue_def]
  apply mul_right_cancel₀ hden
  rw [← hrel]
  field_simp [hb, hqn]
  ring

private lemma opYPoly_sub_eigenvalue_opXPoly_eq_sum {a b q : K} (hb : b ≠ 0) (hq : q ≠ 0)
    {n : ℕ} {p : Polynomial K} (hp : p.degree ≤ (n : WithBot ℕ)) :
    opYPoly a b q p - pastroEigenvalue b q n • opXPoly b q p =
      ∑ k ∈ Finset.range n,
        Polynomial.C
          (((q ^ k - b⁻¹) - pastroEigenvalue b q n * ((q ^ k)⁻¹ - b)) * p.coeff k +
            (a⁻¹ * q * (1 - q ^ (k + 1)) -
              pastroEigenvalue b q n * (q * (1 - (q ^ (k + 1))⁻¹))) * p.coeff (k + 1)) *
          Polynomial.X ^ (k + 1) := by
  let lam : K := pastroEigenvalue b q n
  let α : ℕ → K := fun k ↦ (q ^ k - b⁻¹) - lam * ((q ^ k)⁻¹ - b)
  let β : ℕ → K := fun k ↦ a⁻¹ * q * (1 - q ^ k) - lam * (q * (1 - (q ^ k)⁻¹))
  have hβ0 : β 0 = 0 := by simp [β]
  have hαn : α n = 0 := by
    dsimp only [α, lam]; rw [pastroEigenvalue_def]; field_simp [hb, pow_ne_zero n hq]; ring
  have hstep : ∀ k : ℕ, Polynomial.C (p.coeff k) *
        (opYPoly a b q (Polynomial.X ^ k) - lam • opXPoly b q (Polynomial.X ^ k)) =
      Polynomial.C (α k * p.coeff k) * Polynomial.X ^ (k + 1) +
        Polynomial.C (β k * p.coeff k) * Polynomial.X ^ k := fun k ↦ by
    rw [opYPoly_X_pow, opXPoly_X_pow, Polynomial.smul_eq_C_mul]
    simp only [α, β, map_sub, map_mul]; ring
  have hlin : opYPoly a b q p - lam • opXPoly b q p =
      ∑ k ∈ Finset.range (n + 1), (Polynomial.C (α k * p.coeff k) * Polynomial.X ^ (k + 1) +
        Polynomial.C (β k * p.coeff k) * Polynomial.X ^ k) := by
    conv_lhs => rw [← sum_C_mul_X_pow_eq_of_degree_le hp]
    rw [map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul, map_smul, map_smul, smul_comm lam, ← smul_sub,
      Polynomial.smul_eq_C_mul, hstep k]
  rw [hlin, Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_range_succ', hαn, hβ0,
    zero_mul, zero_mul, map_zero, zero_mul, zero_mul, add_zero, add_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← add_mul, ← map_add]

private lemma two_term_coeff_mul {a b q : K} (hb : b ≠ 0) (hq : q ≠ 0) (n k : ℕ) (c₀ c₁ : K) :
    b * q ^ ((k : ℤ) - n) *
        (((q ^ k - b⁻¹) - pastroEigenvalue b q n * ((q ^ k)⁻¹ - b)) * c₀ +
          (a⁻¹ * q * (1 - q ^ (k + 1)) -
            pastroEigenvalue b q n * (q * (1 - (q ^ (k + 1))⁻¹))) * c₁) =
      (1 - q ^ ((k : ℤ) - n)) * (1 - b * q ^ k) * c₀ -
        (1 - a⁻¹ * b * q ^ ((k : ℤ) + 1 - n)) * (1 - q ^ (k + 1)) * c₁ := by
  have hqk : q ^ ((k : ℤ) - n) = q ^ k * (q ^ n)⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hq, zpow_natCast, zpow_neg, zpow_natCast]
  have hqk1 : q ^ ((k : ℤ) + 1 - n) = q ^ (k + 1) * (q ^ n)⁻¹ := by
    have hexp : (k : ℤ) + 1 - n = ((k + 1 : ℕ) : ℤ) - n := by push_cast; ring
    rw [hexp, sub_eq_add_neg, zpow_add₀ hq, zpow_natCast, zpow_neg, zpow_natCast]
  rw [pastroEigenvalue_def, hqk, hqk1]
  field_simp [hb, pow_ne_zero k hq, pow_ne_zero (k + 1) hq, pow_ne_zero n hq]; ring

private lemma two_term_rec_of_gevp {a b q : K} (hb : b ≠ 0) (hq : q ≠ 0) {n : ℕ}
    {p : Polynomial K} (hp_deg : p.degree ≤ (n : WithBot ℕ))
    (hp_gevp : opYPoly a b q p = pastroEigenvalue b q n • opXPoly b q p) {k : ℕ} (hk : k < n) :
    (1 - q ^ ((k : ℤ) - n)) * (1 - b * q ^ k) * p.coeff k =
      (1 - a⁻¹ * b * q ^ ((k : ℤ) + 1 - n)) * (1 - q ^ (k + 1)) * p.coeff (k + 1) := by
  have hzero : opYPoly a b q p - pastroEigenvalue b q n • opXPoly b q p = 0 :=
    sub_eq_zero.mpr hp_gevp
  rw [opYPoly_sub_eigenvalue_opXPoly_eq_sum hb hq hp_deg] at hzero
  have hcoeff := congrArg (fun r : Polynomial K ↦ r.coeff (k + 1)) hzero
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Nat.add_right_cancel_iff, Finset.sum_ite_eq, Finset.mem_range,
    ite_eq_left_iff.mpr fun h ↦ absurd hk h] at hcoeff
  have hmul := congrArg (fun t ↦ b * q ^ ((k : ℤ) - n) * t) hcoeff
  rw [two_term_coeff_mul hb hq n k, mul_zero] at hmul
  exact sub_eq_zero.mp hmul

/-- The Pastro polynomial `pastroPoly a b q n` solves the generalized eigenvalue problem
$Y P_n = \lambda_n X P_n$ with eigenvalue `pastroEigenvalue b q n`, under non-degenerate
parameters (`a ≠ 0`, `b ≠ 0`, `q ≠ 0`, and nonvanishing length-`n` $q$-Pochhammer symbols). -/
theorem pastroPoly_gevp {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) :
    opYPoly a b q (pastroPoly a b q n) =
      pastroEigenvalue b q n • opXPoly b q (pastroPoly a b q n) := by
  rw [← sub_eq_zero, opYPoly_sub_eigenvalue_opXPoly_eq_sum hb₀ hq (degree_pastroPoly_le a b q n)]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  have hterm : ((q ^ k - b⁻¹) - pastroEigenvalue b q n * ((q ^ k)⁻¹ - b)) *
        (pastroPoly a b q n).coeff k +
      (a⁻¹ * q * (1 - q ^ (k + 1)) -
        pastroEigenvalue b q n * (q * (1 - (q ^ (k + 1))⁻¹))) *
        (pastroPoly a b q n).coeff (k + 1) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hb₀ (zpow_ne_zero ((k : ℤ) - n) hq))
    rw [two_term_coeff_mul hb₀ hq n k, mul_zero, coeff_pastroPoly, coeff_pastroPoly,
      ite_eq_left_iff.mpr fun h ↦ absurd hkn.le h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_le_of_lt hkn) h,
      pastroCoeff_two_term_rec ha hq hb hz hqq hkn, sub_self]
  rw [hterm, map_zero, zero_mul]

/-- Uniqueness of the GEVP polynomial solution: any polynomial `p` with `p.degree ≤ n`,
`p.coeff n = 1`, and $Y p = \lambda_n X p$ equals `pastroPoly a b q n`, provided $a \ne 0$,
$b \ne 0$, $q \ne 0$, and $(1 - a^{-1} b q^{k+1-n})(1 - q^{k+1}) \ne 0$ for all $k < n$. -/
theorem eq_pastroPoly_of_gevp_of_monic {a b q : K} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0)
    {n : ℕ} {p : Polynomial K} (hp_deg : p.degree ≤ (n : WithBot ℕ)) (hp_coeff : p.coeff n = 1)
    (hp_gevp : opYPoly a b q p = pastroEigenvalue b q n • opXPoly b q p)
    (hden : ∀ k < n, (1 - a⁻¹ * b * q ^ ((k : ℤ) + 1 - n)) * (1 - q ^ (k + 1)) ≠ 0) :
    p = pastroPoly a b q n := by
  have hdown : ∀ m ≤ n, p.coeff (n - m) ≠ 0 ∧
      ∀ j, n - m ≤ j → j < n → (1 - q ^ ((j : ℤ) - n)) * (1 - b * q ^ j) ≠ 0 := by
    intro m; induction m with
    | zero => intro _; refine ⟨by simp [hp_coeff], fun j hj1 hj2 ↦ by omega⟩
    | succ m ih =>
      intro hm
      have ih' := ih (Nat.le_of_succ_le hm)
      set k : ℕ := n - (m + 1)
      have hkn : k < n := by omega
      have hk1 : n - m = k + 1 := by omega
      have hrec := two_term_rec_of_gevp hb hq hp_deg hp_gevp hkn
      have hrhs : (1 - a⁻¹ * b * q ^ ((k : ℤ) + 1 - n)) * (1 - q ^ (k + 1)) * p.coeff (k + 1) ≠ 0 :=
        mul_ne_zero (hden k hkn) (hk1 ▸ ih'.1)
      rw [← hrec] at hrhs
      refine ⟨right_ne_zero_of_mul hrhs, fun j hj1 hj2 ↦ ?_⟩
      rcases eq_or_lt_of_le hj1 with rfl | hlt
      · exact left_ne_zero_of_mul hrhs
      · exact ih'.2 j (by omega) hj2
  have hlhs_ne : ∀ k < n, (1 - q ^ ((k : ℤ) - n)) * (1 - b * q ^ k) ≠ 0 :=
    fun k hk ↦ (hdown n le_rfl).2 k (by omega) hk
  have h1 : TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n ≠ 0 := by
    refine TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk h0 ↦
      left_ne_zero_of_mul (hlhs_ne k hk) ?_
    rw [← zpow_neg_add_natCast hq n k, h0, sub_self]
  have h2 : TauCeti.qPochhammer b q n ≠ 0 := by
    refine TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk h0 ↦
      right_ne_zero_of_mul (hlhs_ne k hk) ?_
    rw [h0, sub_self]
  have h3 : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0 := by
    refine TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk h0 ↦
      left_ne_zero_of_mul (hden k hk) ?_
    rw [← zpow_one_sub_add_natCast hq n k, ← mul_assoc, h0, sub_self]
  have h4 : TauCeti.qPochhammer q q n ≠ 0 := by
    refine TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk h0 ↦
      right_ne_zero_of_mul (hden k hk) ?_
    rw [pow_succ', h0, sub_self]
  have hcoeff_eq : ∀ m ≤ n, p.coeff (n - m) = pastroCoeff a b q n (n - m) := by
    intro m; induction m with
    | zero => intro _; rw [Nat.sub_zero, hp_coeff, pastroCoeff_self h1 h2 h3 h4]
    | succ m ih =>
      intro hm
      set k : ℕ := n - (m + 1)
      have hkn : k < n := by omega
      have ih' := ih (Nat.le_of_succ_le hm)
      rw [show n - m = k + 1 by omega] at ih'
      apply mul_left_cancel₀ (hlhs_ne k hkn)
      rw [two_term_rec_of_gevp hb hq hp_deg hp_gevp hkn,
        pastroCoeff_two_term_rec ha hq h2 h3 h4 hkn, ih']
  ext k
  by_cases hkn : k ≤ n
  · have hkm := hcoeff_eq (n - k) (Nat.sub_le n k)
    rw [show n - (n - k) = k by omega] at hkm
    rw [coeff_pastroPoly, ite_eq_left_iff.mpr fun h ↦ absurd hkn h, hkm]
  · rw [coeff_pastroPoly, ite_eq_right_iff.mpr fun h ↦ absurd h hkn]
    exact Polynomial.coeff_eq_zero_of_degree_lt
      (hp_deg.trans_lt (Nat.cast_lt.mpr (Nat.lt_of_not_ge hkn)))

/-- Complete characterization of monic degree-`n` polynomial solutions of the GEVP
$Y p = \lambda X p$: under non-degeneracy (`a ≠ 0`, `b ≠ 0`, `q ≠ 0`, `(b; q)_{n+1} ≠ 0`,
`(a⁻¹ b q^{1-n}; q)_n ≠ 0`, `(q; q)_n ≠ 0`), `p` is monic of degree `n` solving
`opYPoly a b q p = lam • opXPoly b q p` if and only if `lam = pastroEigenvalue b q n` and
`p = pastroPoly a b q n`. -/
theorem pastroPoly_gevp_iff {a b q lam : K} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) (p : Polynomial K) :
    (p.Monic ∧ p.natDegree = n ∧ opYPoly a b q p = lam • opXPoly b q p) ↔
      lam = pastroEigenvalue b q n ∧ p = pastroPoly a b q n := by
  have hb_n : TauCeti.qPochhammer b q n ≠ 0 := qPochhammer_ne_zero_of_le hb (Nat.le_succ n)
  have hbn : 1 - b * q ^ n ≠ 0 := one_sub_mul_pow_ne_zero_of_qPochhammer hb (Nat.lt_succ_self n)
  have hqn : TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n ≠ 0 :=
    qPochhammer_zpow_neg_ne_zero_of_self hq hqq
  constructor
  · rintro ⟨hp_monic, hp_nat, hgevp⟩
    have hp_deg : p.degree ≤ (n : WithBot ℕ) := hp_nat ▸ Polynomial.degree_le_natDegree
    have hp_coeff : p.coeff n = 1 := by
      rw [← hp_nat, ← Polynomial.leadingCoeff, hp_monic.leadingCoeff]
    have hden : ∀ k < n, (1 - a⁻¹ * b * q ^ ((k : ℤ) + 1 - n)) * (1 - q ^ (k + 1)) ≠ 0 := by
      intro k hkn
      have hzk : 1 - a⁻¹ * b * q ^ ((k : ℤ) + 1 - n) ≠ 0 := by
        rw [← zpow_one_sub_add_natCast hq n k, ← mul_assoc]
        exact one_sub_mul_pow_ne_zero_of_qPochhammer hz hkn
      have hqk1 : 1 - q ^ (k + 1) ≠ 0 := by
        simpa [pow_succ'] using one_sub_mul_pow_ne_zero_of_qPochhammer hqq hkn
      exact mul_ne_zero hzk hqk1
    have hlam : lam = pastroEigenvalue b q n :=
      eq_pastroEigenvalue_of_gevp ha hb₀ hq hbn hp_deg (by rw [hp_coeff]; exact one_ne_zero) hgevp
    rw [hlam] at hgevp
    exact ⟨hlam, eq_pastroPoly_of_gevp_of_monic ha hb₀ hq hp_deg hp_coeff hgevp hden⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨pastroPoly_monic hqn hb_n hz hqq,
      Polynomial.natDegree_eq_of_degree_eq_some (degree_pastroPoly hqn hb_n hz hqq),
      pastroPoly_gevp ha hb₀ hq hb_n hz hqq⟩

/-! ### 5. Contiguity $b$-Shift Relations and Parameter Shift $\mathcal{S}$ -/

private lemma coeff_opZPoly (b q : K) (p : Polynomial K) (k : ℕ) :
    (opZPoly b q p).coeff k =
      ((q ^ k)⁻¹ - b) * p.coeff k + q * (1 - (q ^ (k + 1))⁻¹) * p.coeff (k + 1) := by
  induction p using Polynomial.induction_on' generalizing k with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, hp₁, hp₂]; ring
  | monomial m r =>
    have hmon : Polynomial.monomial m r = r • (Polynomial.X ^ m : Polynomial K) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
    rw [hmon, map_smul, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    cases m with
    | zero =>
      rw [pow_zero, opZPoly_one, Polynomial.coeff_C]
      rcases k with _ | k
      · rw [AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_eq_zero_of_degree_lt
          (Polynomial.degree_one_le.trans_lt (Nat.cast_pos.mpr Nat.one_pos)),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        ring
      · rw [Polynomial.coeff_eq_zero_of_degree_lt
          (Polynomial.degree_one_le.trans_lt (Nat.cast_pos.mpr (Nat.succ_pos k))),
          Polynomial.coeff_eq_zero_of_degree_lt
            (Polynomial.degree_one_le.trans_lt (Nat.cast_pos.mpr (Nat.succ_pos (k + 1)))),
          ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
        ring
    | succ j =>
      rw [opZPoly_X_pow_succ, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
        Polynomial.coeff_X_pow]
      by_cases hkj1 : k = j + 1
      · rw [hkj1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]
        ring
      · by_cases hkj : k = j
        · rw [hkj, ite_eq_right_iff.mpr fun h ↦ by omega,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkj1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hkj,
            ite_eq_right_iff.mpr fun h ↦ by omega]
          ring

private lemma pastroCoeff_b_shift_rel {a b q : K} {m k : ℕ} (hk : k < m + 1)
    (hb : TauCeti.qPochhammer b q (m + 1) ≠ 0)
    (hbq : TauCeti.qPochhammer (b * q) q (m + 1) ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - ((m + 1 : ℕ) : ℤ))) q (m + 1) ≠ 0)
    (hqn : TauCeti.qPochhammer (q ^ (-((m + 1 : ℕ) : ℤ))) q (m + 1) ≠ 0)
    (hqq : TauCeti.qPochhammer q q (m + 1) ≠ 0) :
    (1 - b * q ^ (m + 1)) * (1 - a⁻¹ * b * q ^ (1 - ((m + 1 : ℕ) : ℤ)) * q ^ k) *
        pastroCoeff a (b * q) q (m + 1) k =
      (1 - b * q ^ k) * (1 - a⁻¹ * b * q ^ (1 - ((m + 1 : ℕ) : ℤ)) * q ^ (m + 1)) *
        pastroCoeff a b q (m + 1) k := by
  have hzq_eq :
      a⁻¹ * (b * q) * q ^ (1 - ((m + 1 : ℕ) : ℤ)) =
        (a⁻¹ * b * q ^ (1 - ((m + 1 : ℕ) : ℤ))) * q := by ring
  rw [pastroCoeff_def, pastroPrefactor_def, pastroCoeff_def, pastroPrefactor_def, hzq_eq]
  generalize a⁻¹ * b * q ^ (1 - ((m + 1 : ℕ) : ℤ)) = z at hz ⊢
  have h1bn := one_sub_mul_pow_top_ne_zero hb hbq
  set n : ℕ := m + 1
  change 1 - b * q ^ n ≠ 0 at h1bn
  have h1b : 1 - b ≠ 0 := by simpa using one_sub_mul_pow_ne_zero_of_qPochhammer hb (Nat.succ_pos m)
  have h1z : 1 - z ≠ 0 := by simpa using one_sub_mul_pow_ne_zero_of_qPochhammer hz (Nat.succ_pos m)
  have hbk := qPochhammer_ne_zero_of_le hb hk.le
  have hzk := qPochhammer_ne_zero_of_le hz hk.le
  have hqq_k := qPochhammer_ne_zero_of_le hqq hk.le
  have hqn_k := qPochhammer_ne_zero_of_le hqn hk.le
  have h1zk := one_sub_mul_pow_ne_zero_of_qPochhammer hz hk
  have hsz_n : TauCeti.qPochhammer (z * q) q n =
      (TauCeti.qPochhammer z q n * (1 - z * q ^ n)) / (1 - z) := by
    rw [← one_sub_mul_qPochhammer_mul, mul_div_cancel_left₀ _ h1z]
  have hsz_k : TauCeti.qPochhammer (z * q) q k =
      (TauCeti.qPochhammer z q k * (1 - z * q ^ k)) / (1 - z) := by
    rw [← one_sub_mul_qPochhammer_mul, mul_div_cancel_left₀ _ h1z]
  have hsb_n : TauCeti.qPochhammer (b * q) q n =
      (TauCeti.qPochhammer b q n * (1 - b * q ^ n)) / (1 - b) := by
    rw [← one_sub_mul_qPochhammer_mul, mul_div_cancel_left₀ _ h1b]
  have hsb_k : TauCeti.qPochhammer (b * q) q k =
      (TauCeti.qPochhammer b q k * (1 - b * q ^ k)) / (1 - b) := by
    rw [← one_sub_mul_qPochhammer_mul, mul_div_cancel_left₀ _ h1b]
  rw [hsz_n, hsz_k, hsb_n, hsb_k]
  field_simp [hb, hbk, hz, hzk, hqn, hqn_k, hqq, hqq_k, h1b, h1z, h1bn, h1zk]

/-- Contiguity $b$-shift relation for `opZPoly`:
$Z P_n(x; a, b; q) = q^{-n}(1 - b q^n) P_n(x; a, b q; q)$. -/
theorem opZPoly_pastroPoly {a b q : K} (ha : a ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hbq : TauCeti.qPochhammer (b * q) q n ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hzq : TauCeti.qPochhammer (a⁻¹ * (b * q) * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) :
    opZPoly b q (pastroPoly a b q n) =
      (q ^ (-(n : ℤ)) * (1 - b * q ^ n)) • pastroPoly a (b * q) q n := by
  cases n with
  | zero =>
    rw [pastroPoly_zero, pastroPoly_zero, opZPoly_one, Nat.cast_zero, neg_zero, zpow_zero,
      pow_zero, mul_one, one_mul, Polynomial.smul_eq_C_mul, mul_one]
  | succ m =>
    set n : ℕ := m + 1
    have hqn : TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n ≠ 0 :=
      qPochhammer_zpow_neg_ne_zero_of_self hq hqq
    ext k
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_opZPoly]
    by_cases hkn : k < n
    · rw [coeff_pastroPoly, coeff_pastroPoly, coeff_pastroPoly,
        ite_eq_left_iff.mpr fun h ↦ absurd hkn.le h,
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_le_of_lt hkn) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hkn.le h]
      set z : K := a⁻¹ * b * q ^ (1 - (n : ℤ))
      have hzk_eq : z * q ^ k = a⁻¹ * b * q ^ ((k : ℤ) + 1 - n) := by
        dsimp only [z]; rw [mul_assoc, zpow_one_sub_add_natCast hq n k]
      have h1zk := one_sub_mul_pow_ne_zero_of_qPochhammer hz hkn
      have h1qk1 : 1 - q ^ (k + 1) ≠ 0 := by
        simpa [pow_succ'] using one_sub_mul_pow_ne_zero_of_qPochhammer hqq hkn
      have h1bn : 1 - b * q ^ n ≠ 0 := one_sub_mul_pow_top_ne_zero hb hbq
      have hrec := pastroCoeff_two_term_rec ha hq hb hz hqq hkn
      rw [← hzk_eq, ← zpow_neg_add_natCast hq n k, zpow_neg, zpow_natCast] at hrec
      have hbshift := pastroCoeff_b_shift_rel hkn hb hbq hz hqn hqq
      change (1 - b * q ^ n) * (1 - z * q ^ k) * pastroCoeff a (b * q) q n k =
        (1 - b * q ^ k) * (1 - z * q ^ n) * pastroCoeff a b q n k at hbshift
      have hc1 : pastroCoeff a b q n (k + 1) =
          ((1 - (q ^ n)⁻¹ * q ^ k) * (1 - b * q ^ k)) / ((1 - z * q ^ k) * (1 - q ^ (k + 1))) *
            pastroCoeff a b q n k := by
        rw [div_mul_eq_mul_div]
        exact eq_div_of_mul_eq (mul_ne_zero h1zk h1qk1) (by linear_combination -hrec)
      have hcbq : pastroCoeff a (b * q) q n k =
          ((1 - b * q ^ k) * (1 - z * q ^ n)) / ((1 - b * q ^ n) * (1 - z * q ^ k)) *
            pastroCoeff a b q n k := by
        rw [div_mul_eq_mul_div]
        exact eq_div_of_mul_eq (mul_ne_zero h1bn h1zk) (by linear_combination hbshift)
      have h1zk' : 1 - q ^ k * z ≠ 0 := by rwa [mul_comm]
      rw [hc1, hcbq, zpow_neg, zpow_natCast]
      field_simp [pow_ne_zero k hq, pow_ne_zero (k + 1) hq, pow_ne_zero n hq, h1zk, h1zk',
        h1qk1, h1bn]
      ring
    · by_cases heq : k = n
      · subst heq
        rw [coeff_pastroPoly, coeff_pastroPoly, coeff_pastroPoly,
          ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_succ_le_self n),
          ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
          pastroCoeff_self hqn hb hz hqq, pastroCoeff_self hqn hbq hzq hqq, zpow_neg, zpow_natCast]
        field_simp [pow_ne_zero n hq]; ring
      · have hgt : n < k := Nat.lt_of_le_of_ne (not_lt.mp hkn) (Ne.symm heq)
        rw [coeff_pastroPoly, coeff_pastroPoly, coeff_pastroPoly,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ k + 1 ≤ n),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt),
          mul_zero, mul_zero, add_zero, mul_zero]

/-- Contiguity $b$-shift relation for `opXPoly`:
$X P_n(x; a, b; q) = q^{-n}(1 - b q^n) x P_n(x; a, b q; q)$. -/
theorem opXPoly_pastroPoly {a b q : K} (ha : a ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hbq : TauCeti.qPochhammer (b * q) q n ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hzq : TauCeti.qPochhammer (a⁻¹ * (b * q) * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) :
    opXPoly b q (pastroPoly a b q n) =
      (q ^ (-(n : ℤ)) * (1 - b * q ^ n)) • (Polynomial.X * pastroPoly a (b * q) q n) := by
  rw [← X_mul_opZPoly, opZPoly_pastroPoly ha hq hb hbq hz hzq hqq, mul_smul_comm]

/-- Contiguity $b$-shift relation for `opYPoly`:
$Y P_n(x; a, b; q) = -b^{-1}(1 - b q^n) x P_n(x; a, b q; q)$. -/
theorem opYPoly_pastroPoly {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hbq : TauCeti.qPochhammer (b * q) q n ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hzq : TauCeti.qPochhammer (a⁻¹ * (b * q) * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) :
    opYPoly a b q (pastroPoly a b q n) =
      (-b⁻¹ * (1 - b * q ^ n)) • (Polynomial.X * pastroPoly a (b * q) q n) := by
  rw [pastroPoly_gevp ha hb₀ hq hb hz hqq, opXPoly_pastroPoly ha hq hb hbq hz hzq hqq,
    pastroEigenvalue_def, smul_smul]
  congr 1
  rw [zpow_neg, zpow_natCast]
  field_simp [pow_ne_zero n hq]

/-- The parameter $q$-shift transformation $\mathcal{S} : b \mapsto b q$ acting on a
$b$-dependent family `f : K → α`. -/
def paramShiftS {α : Type*} (q : K) (f : K → α) (b : K) : α := f (b * q)

/-- Unfolding identity for `paramShiftS`. -/
theorem paramShiftS_def {α : Type*} (q : K) (f : K → α) (b : K) :
    paramShiftS q f b = f (b * q) := rfl

/-- Evaluation of `paramShiftS q f` at `b`. -/
@[simp, grind =]
theorem paramShiftS_apply {α : Type*} (q : K) (f : K → α) (b : K) :
    paramShiftS q f b = f (b * q) := rfl

/-- Contiguity $b$-shift relation for `opZPoly` written with `paramShiftS`. -/
theorem opZPoly_pastroPoly_eq_paramShiftS {a b q : K} (ha : a ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hbq : TauCeti.qPochhammer (b * q) q n ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hzq : TauCeti.qPochhammer (a⁻¹ * (b * q) * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) :
    opZPoly b q (pastroPoly a b q n) =
      (q ^ (-(n : ℤ)) * (1 - b * q ^ n)) •
        paramShiftS q (fun b' ↦ pastroPoly a b' q n) b := by
  rw [paramShiftS_apply, opZPoly_pastroPoly ha hq hb hbq hz hzq hqq]

/-- Contiguity $b$-shift relation for `opXPoly` written with `paramShiftS`. -/
theorem opXPoly_pastroPoly_eq_paramShiftS {a b q : K} (ha : a ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hbq : TauCeti.qPochhammer (b * q) q n ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hzq : TauCeti.qPochhammer (a⁻¹ * (b * q) * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) :
    opXPoly b q (pastroPoly a b q n) =
      (q ^ (-(n : ℤ)) * (1 - b * q ^ n)) •
        (Polynomial.X * paramShiftS q (fun b' ↦ pastroPoly a b' q n) b) := by
  rw [paramShiftS_apply, opXPoly_pastroPoly ha hq hb hbq hz hzq hqq]

/-- Contiguity $b$-shift relation for `opYPoly` written with `paramShiftS`. -/
theorem opYPoly_pastroPoly_eq_paramShiftS {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq : q ≠ 0)
    {n : ℕ} (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hbq : TauCeti.qPochhammer (b * q) q n ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hzq : TauCeti.qPochhammer (a⁻¹ * (b * q) * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) :
    opYPoly a b q (pastroPoly a b q n) =
      (-b⁻¹ * (1 - b * q ^ n)) •
        (Polynomial.X * paramShiftS q (fun b' ↦ pastroPoly a b' q n) b) := by
  rw [paramShiftS_apply, opYPoly_pastroPoly ha hb₀ hq hb hbq hz hzq hqq]

end GEVPAndContiguity

end

end Papers.arxiv_2210_15260

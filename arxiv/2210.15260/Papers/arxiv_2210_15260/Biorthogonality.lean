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

public import Papers.arxiv_2210_15260.Bispectrality
public import Papers.arxiv_2210_15260.PastroPartners
public import PaperLib.Analysis.QCalculus.QGauss
public import Mathlib.Basic.Real.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Discrete Biorthogonality of the Pastro Polynomials via Baxter's Recurrence System

Formalization of the Section 5.1 derivation and Proposition 5.1 of
V. V. Chea, L. Vinet, M. Zaimi, and A. Zhedanov, *An algebraic treatment of the Pastro polynomials
on the real line* (`main.tex`, `arXiv:2210.15260v1`), under
standard Lean axioms.

We establish:
1. Matching of the explicit Baxter recurrence coefficients $(\alpha_n, \beta_n)$ to the three-term
   recurrence coefficients $(\mu_n^{(1)}, \mu_n^{(2)})$, and that $(P_n, Q_n)$ satisfies Baxter's
   recurrence system.
2. Exact algebraic identification of the explicit ${}_2\phi_1$ Laurent partner polynomial $R_n(x)$
   with the inverted Baxter partner $Q_n(x^{-1})$.
3. The terminating $q$-binomial theorem ${}_1\phi_0(q^{-n}; -; q, z) = (q^{-n} z; q)_n$, the linear
   factorization of $P_N(x)$ at $a = q^{1 - N}$ over the $q$-grid $x_s = q^{s + 1}$, and simplicity
   of its roots.
4. Discrete moment evaluation, weight normalization $\sum_{s = 0}^{N - 1} w_s = 1$, identification
   of the Baxter quadrature weight with $w_s$, and Proposition 5.1 discrete biorthogonality over an
   arbitrary field `K` and over `ℝ` under sharp finite-level non-degeneracy hypotheses.

## Main declarations

* **Baxter recurrence matching**: `Papers.arxiv_2210_15260.pastroBaxterAlpha_succ`,
  `Papers.arxiv_2210_15260.pastroBaxterBeta_eq`,
  `Papers.arxiv_2210_15260.satisfiesBaxterRecurrence_pastroPoly`.
* **Partner identification $R_n(x) = Q_n(x^{-1})$**:
  `Papers.arxiv_2210_15260.pastroPrefactor_succ_eq_neg_pastroBaxterAlpha`,
  `Papers.arxiv_2210_15260.pastroPartnerQ_coeff`,
  `Papers.arxiv_2210_15260.pastroPartnerQ_eq_sum_pastroPartnerCoeff`,
  `Papers.arxiv_2210_15260.pastroPartnerLaurent_eq_invert_toLaurent_pastroPartnerQ`,
  `Papers.arxiv_2210_15260.evalLaurent_pastroPartnerLaurent_eq_eval_inv_pastroPartnerQ`.
* **Terminating $q$-binomial theorem and roots of $P_N$**:
  `Papers.arxiv_2210_15260.sum_qBinomial_terminating`,
  `Papers.arxiv_2210_15260.basicHypergeom_inv_pow_one_zero`,
  `Papers.arxiv_2210_15260.pastroPoly_trunc_eq_prod_qGrid`,
  `Papers.arxiv_2210_15260.eval_pastroPoly_trunc_qGrid_eq_zero`,
  `Papers.arxiv_2210_15260.derivative_pastroPoly_trunc_eval_qGrid_ne_zero`.
* **Weight normalization, Baxter weight matching, and Proposition 5.1**:
  `Papers.arxiv_2210_15260.sum_pastroWeight_mul_qGrid_pow`,
  `Papers.arxiv_2210_15260.sum_pastroWeight_eq_one`,
  `Papers.arxiv_2210_15260.sum_pastroWeight_mul_eval_pastroPoly`,
  `Papers.arxiv_2210_15260.baxterWeight_pastro_eq_pastroWeight`,
  `Papers.arxiv_2210_15260.pastro_biorthogonality`,
  `Papers.arxiv_2210_15260.pastro_biorthogonality_real`.

## Source correspondence

* `main.tex` (`\label{sect biorth}`, under
  standard Lean axioms):
  - `\label{rec coeff alpha}`, `\label{rec coeff beta}`: `pastroBaxterAlpha_succ`,
    `pastroBaxterBeta_eq`, `satisfiesBaxterRecurrence_pastroPoly`.
  - `\label{poly Q}` = `\label{full poly Q}`: `pastroPartnerQ_coeff`,
    `pastroPartnerLaurent_eq_invert_toLaurent_pastroPartnerQ`,
    `evalLaurent_pastroPartnerLaurent_eq_eval_inv_pastroPartnerQ`.
  - `\label{bin trm}`: `sum_qBinomial_terminating`, `basicHypergeom_inv_pow_one_zero`.
  - `\label{cond 2}`: `pastroPoly_trunc_eq_prod_qGrid`, `eval_pastroPoly_trunc_qGrid_eq_zero`,
    `derivative_pastroPoly_trunc_eval_qGrid_ne_zero`.
  - `\label{eq weight}` = `\label{full eq weight}`: `baxterWeight_pastro_eq_pastroWeight`,
    `sum_pastroWeight_eq_one`.
  - `\label{prop:biorth}`: `pastro_biorthogonality`,
    `pastro_biorthogonality_real`.

## Formalization Notes

* Equation `\eqref{bin trm}` in `arXiv:2210.15260v1` prints the upper parameter as $q^n$ instead of
  $q^{-n}$; `sum_qBinomial_terminating` and `basicHypergeom_inv_pow_one_zero` formalize the true
  terminating identity ${}_1\phi_0(q^{-n}; -; q, z) = (q^{-n} z; q)_n$.
-/

public section

namespace Papers.arxiv_2210_15260

noncomputable section

section BaxterMatching

variable {K : Type*} [Field K]

private lemma qPochhammer_inv_mul_zpow_ne_zero {u q : K} (hq : q ≠ 0) (hu : u ≠ 0) {m : ℕ}
    (h : TauCeti.qPochhammer u q m ≠ 0) :
    TauCeti.qPochhammer (u⁻¹ * q ^ (1 - (m : ℤ))) q m ≠ 0 := by
  rw [qPochhammer_inv_mul_zpow hq hu m]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))
      (zpow_ne_zero _ hu)) (zpow_ne_zero _ hq)) h

private lemma qPochhammer_z_succ_ne_zero {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq : q ≠ 0)
    {n : ℕ} (hab : TauCeti.qPochhammer (a * b⁻¹) q (n + 1) ≠ 0) :
    TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (n + 1) ≠ 0 := by
  have h := qPochhammer_inv_mul_zpow_ne_zero hq (mul_ne_zero ha (inv_ne_zero hb₀)) hab
  rwa [mul_inv, inv_inv, show (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) by omega] at h

private lemma qPochhammer_zpow_neg_ne_zero_of_self {q : K} (hq : q ≠ 0) {n : ℕ}
    (hqq : TauCeti.qPochhammer q q n ≠ 0) :
    TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n ≠ 0 := by
  have h := qPochhammer_inv_mul_zpow_ne_zero hq hq hqq
  have hexp : q⁻¹ * q ^ (1 - (n : ℤ)) = q ^ (-(n : ℤ)) := by
    rw [← zpow_neg_one q, ← zpow_add₀ hq]; congr 1; ring
  rwa [hexp] at h

private lemma one_sub_mul_pow_ne_zero_of_poch {u q : K} {n k : ℕ}
    (h : TauCeti.qPochhammer u q n ≠ 0) (hk : k < n) : 1 - u * q ^ k ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (TauCeti.qPochhammer_ne_zero_iff.mp h k hk))

/-- Two-term recurrence satisfied by the explicit Baxter coefficient `pastroBaxterAlpha`:
$\alpha_{n+1} = -\alpha_n \mu_{n+1}^{(1)}$ for `a ≠ 0` and `b ≠ 0`. -/
theorem pastroBaxterAlpha_succ {a b : K} (ha : a ≠ 0) (hb₀ : b ≠ 0) (q : K) (n : ℕ) :
    pastroBaxterAlpha a b q (n + 1) = -pastroBaxterAlpha a b q n * pastroMu₁ a b q (n + 1) := by
  rw [pastroBaxterAlpha_def, pastroBaxterAlpha_def, pastroMu₁_def,
    TauCeti.qPochhammer_succ (a * b⁻¹) q (n + 1), TauCeti.qPochhammer_succ b q (n + 1),
    pow_succ (a⁻¹ * b * q) (n + 1), mul_div_mul_comm]
  have hfac : -(a⁻¹ * b * q) * ((1 - a * b⁻¹ * q ^ (n + 1)) / (1 - b * q ^ (n + 1))) =
      -(q * (b - a * q ^ (n + 1))) / (a * (1 - b * q ^ (n + 1))) := by
    rw [← mul_div_assoc, div_mul_eq_div_div]
    congr 1; field_simp [ha, hb₀]
  calc
    -((a⁻¹ * b * q) ^ (n + 1) * (a⁻¹ * b * q)) *
        (TauCeti.qPochhammer (a * b⁻¹) q (n + 1) / TauCeti.qPochhammer b q (n + 1) *
          ((1 - a * b⁻¹ * q ^ (n + 1)) / (1 - b * q ^ (n + 1))))
      = (a⁻¹ * b * q) ^ (n + 1) *
          (TauCeti.qPochhammer (a * b⁻¹) q (n + 1) / TauCeti.qPochhammer b q (n + 1)) *
          (-(a⁻¹ * b * q) * ((1 - a * b⁻¹ * q ^ (n + 1)) / (1 - b * q ^ (n + 1)))) := by ring
    _ = -(-((a⁻¹ * b * q) ^ (n + 1)) *
          (TauCeti.qPochhammer (a * b⁻¹) q (n + 1) / TauCeti.qPochhammer b q (n + 1))) *
          (-(q * (b - a * q ^ (n + 1))) / (a * (1 - b * q ^ (n + 1)))) := by rw [hfac]; ring

/-- Recurrence identity for the explicit Baxter coefficient `pastroBaxterBeta`:
$\beta_n = (\mu_{n+1}^{(2)} - \mu_{n+1}^{(1)}) / \alpha_{n+1}$. -/
theorem pastroBaxterBeta_eq {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 2) ≠ 0)
    (hab : TauCeti.qPochhammer (a * b⁻¹) q (n + 2) ≠ 0) :
    pastroBaxterBeta a b q n =
      (pastroMu₂ a b q (n + 1) - pastroMu₁ a b q (n + 1)) /
        pastroBaxterAlpha a b q (n + 1) := by
  have h1bn : 1 - b * q ^ n ≠ 0 := one_sub_mul_pow_ne_zero_of_poch hb (by omega)
  have h1bn1 : 1 - b * q ^ (n + 1) ≠ 0 := one_sub_mul_pow_ne_zero_of_poch hb (by omega)
  have h1ab : 1 - a * b⁻¹ ≠ 0 := by
    rw [TauCeti.qPochhammer_succ_left] at hab; exact left_ne_zero_of_mul hab
  have habq : TauCeti.qPochhammer (a * b⁻¹ * q) q (n + 1) ≠ 0 := by
    rw [TauCeti.qPochhammer_succ_left] at hab; exact right_ne_zero_of_mul hab
  have hbn : TauCeti.qPochhammer b q n ≠ 0 := qPochhammer_ne_zero_of_le hb (by omega)
  have hdiff : pastroMu₂ a b q (n + 1) - pastroMu₁ a b q (n + 1) =
      b * q ^ (n + 2) * (1 - a * b⁻¹) * (1 - b * q⁻¹) /
        (a * (1 - b * q ^ (n + 1)) * (1 - b * q ^ n)) := by
    rw [pastroMu₂_succ, pastroMu₁_def, pow_succ q (n + 1), pow_succ q n]
    field_simp [ha, hb₀, hq, h1bn, h1bn1]; ring
  have hα : pastroBaxterAlpha a b q (n + 1) =
      -((a⁻¹ * b * q) ^ (n + 2)) *
        (((1 - a * b⁻¹) * TauCeti.qPochhammer (a * b⁻¹ * q) q (n + 1)) /
          (TauCeti.qPochhammer b q n * (1 - b * q ^ n) * (1 - b * q ^ (n + 1)))) := by
    rw [pastroBaxterAlpha_def, TauCeti.qPochhammer_succ_left (a * b⁻¹) q (n + 1),
      TauCeti.qPochhammer_succ b q (n + 1), TauCeti.qPochhammer_succ b q n]
  have hbq : TauCeti.qPochhammer (b * q⁻¹) q (n + 1) =
      (1 - b * q⁻¹) * TauCeti.qPochhammer b q n := by
    rw [TauCeti.qPochhammer_succ_left, inv_mul_cancel_right₀ hq]
  have hα_ne : pastroBaxterAlpha a b q (n + 1) ≠ 0 :=
    pastroBaxterAlpha_ne_zero ha hb₀ hq hab hb
  rw [eq_div_iff hα_ne, hdiff, hα, pastroBaxterBeta_def, hbq, zpow_neg, zpow_natCast,
    mul_pow (a⁻¹ * b) q (n + 2), pow_succ (a⁻¹ * b) (n + 1)]
  have hab_pow : (a⁻¹ * b) ^ (n + 1) ≠ 0 := pow_ne_zero _ (mul_ne_zero (inv_ne_zero ha) hb₀)
  generalize TauCeti.qPochhammer (a * b⁻¹ * q) q (n + 1) = Pabq at habq ⊢
  generalize TauCeti.qPochhammer b q n = Pbn at hbn ⊢
  field_simp [ha, hb₀, hq, h1bn, h1bn1, h1ab, habq, hbn, hab_pow]

/-- The Pastro polynomial sequence `pastroPoly a b q` and its Baxter partner sequence
`pastroPartnerQ a b q` satisfy Baxter's recurrence system with coefficients
`(pastroBaxterAlpha a b q, pastroBaxterBeta a b q)` whenever all defining $q$-Pochhammer symbols
are nonzero. -/
theorem satisfiesBaxterRecurrence_pastroPoly {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq : q ≠ 0)
    (hqq : ∀ n, TauCeti.qPochhammer q q n ≠ 0)
    (hb : ∀ n, TauCeti.qPochhammer b q n ≠ 0)
    (hab : ∀ n, TauCeti.qPochhammer (a * b⁻¹) q n ≠ 0) :
    SatisfiesBaxterRecurrence (pastroPoly a b q) (pastroPartnerQ a b q)
      (pastroBaxterAlpha a b q) (pastroBaxterBeta a b q) := by
  have hq₁ : q ≠ 1 := by
    have h := hqq 1; rw [TauCeti.qPochhammer_one] at h; exact (sub_ne_zero.mp h).symm
  have hb₁ : b ≠ 1 := by
    have h := hb 1; rw [TauCeti.qPochhammer_one] at h; exact (sub_ne_zero.mp h).symm
  have hab₁ : a⁻¹ * b ≠ 1 := by
    have h := qPochhammer_z_succ_ne_zero ha hb₀ hq (hab 1)
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, zero_add, TauCeti.qPochhammer_one] at h
    exact (sub_ne_zero.mp h).symm
  refine satisfiesBaxterRecurrence_of_three_term_recurrence (pastroPoly_zero a b q)
    (pastroPoly_one_eq_X_sub_pastroBaxterAlpha_zero ha hb₀ hq hq₁ hb₁ hab₁)
    (fun n ↦ pastroPoly_three_term_rec_succ ha hq (hb (n + 2))
      (qPochhammer_z_succ_ne_zero ha hb₀ hq (hab (n + 2))) (hqq (n + 2)))
    (fun n ↦ pastroBaxterAlpha_ne_zero ha hb₀ hq (hab (n + 1)) (hb (n + 1)))
    (fun n ↦ pastroBaxterAlpha_succ ha hb₀ q n)
    (fun n ↦ pastroBaxterBeta_eq ha hb₀ hq (hb (n + 2)) (hab (n + 2)))

end BaxterMatching

/-! ### 2. Identification of the Laurent Partner $R_n(x)$ with $Q_n(x^{-1})$ -/

section PartnerIdentification

variable {K : Type*} [Field K]

/-- The constant-term prefactor $C_{n+1, 0}$ of $P_{n+1}$ equals $-\alpha_n$ whenever `a ≠ 0`,
`b ≠ 0`, `q ≠ 0`, and `(q; q)_{n + 1} ≠ 0`. -/
theorem pastroPrefactor_succ_eq_neg_pastroBaxterAlpha {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0)
    (hq : q ≠ 0) {n : ℕ} (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) :
    pastroPrefactor a b q (n + 1) = -pastroBaxterAlpha a b q n := by
  have hab_rev := qPochhammer_inv_mul_zpow hq (mul_ne_zero ha (inv_ne_zero hb₀)) (n + 1)
  rw [mul_inv, inv_inv, show (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) by omega] at hab_rev
  have hq_rev := qPochhammer_inv_mul_zpow hq hq (n + 1)
  rw [show q⁻¹ * q ^ (1 - ((n + 1 : ℕ) : ℤ)) = q ^ (-((n + 1 : ℕ) : ℤ)) by
    rw [← zpow_neg_one q, ← zpow_add₀ hq]; congr 1; omega] at hq_rev
  have hpow : (a * b⁻¹) ^ (-((n + 1 : ℕ) : ℤ)) / q ^ (-((n + 1 : ℕ) : ℤ)) =
      (a⁻¹ * b * q) ^ (n + 1) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_pow, inv_pow, mul_inv, inv_inv,
      div_inv_eq_mul, mul_pow, mul_pow, inv_pow]
  rw [pastroPrefactor_def, pastroBaxterAlpha_def, show (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) by
    omega, hab_rev, hq_rev, neg_mul, neg_neg]
  have h1 : (-1 : K) ^ (n + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hq2 : q ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hq
  have hqpow : q ^ (-((n + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hq
  calc
    ((-1 : K) ^ (n + 1) * (a * b⁻¹) ^ (-((n + 1 : ℕ) : ℤ)) *
          q ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) * TauCeti.qPochhammer (a * b⁻¹) q (n + 1) *
          TauCeti.qPochhammer q q (n + 1)) /
        ((-1 : K) ^ (n + 1) * q ^ (-((n + 1 : ℕ) : ℤ)) *
          q ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) * TauCeti.qPochhammer q q (n + 1) *
          TauCeti.qPochhammer b q (n + 1))
      = ((a * b⁻¹) ^ (-((n + 1 : ℕ) : ℤ)) / q ^ (-((n + 1 : ℕ) : ℤ))) *
          (TauCeti.qPochhammer (a * b⁻¹) q (n + 1) / TauCeti.qPochhammer b q (n + 1)) := by
        field_simp [h1, hq2, hqpow, hqq]
    _ = _ := by rw [hpow]

private lemma degree_X_mul_pastroPoly_sub_succ_le {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0)
    (hq : q ≠ 0) {n : ℕ} (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0)
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hab : TauCeti.qPochhammer (a * b⁻¹) q (n + 1) ≠ 0) :
    (Polynomial.X * pastroPoly a b q n - pastroPoly a b q (n + 1)).degree ≤ (n : WithBot ℕ) := by
  have hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (n + 1) ≠ 0 :=
    qPochhammer_z_succ_ne_zero ha hb₀ hq hab
  have hzn : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0 := by
    rw [show a⁻¹ * b * q ^ (1 - (n : ℤ)) = a⁻¹ * b * q ^ (-(n : ℤ)) * q by
      rw [mul_assoc (a⁻¹ * b), ← zpow_add_one₀ hq]; congr 2; omega]
    rw [TauCeti.qPochhammer_succ_left] at hz; exact right_ne_zero_of_mul hz
  have hself_n : pastroCoeff a b q n n = 1 :=
    pastroCoeff_self (qPochhammer_zpow_neg_ne_zero_of_self hq
      (qPochhammer_ne_zero_of_le hqq (Nat.le_succ n)))
      (qPochhammer_ne_zero_of_le hb (Nat.le_succ n)) hzn
      (qPochhammer_ne_zero_of_le hqq (Nat.le_succ n))
  have hself_n1 : pastroCoeff a b q (n + 1) (n + 1) = 1 :=
    pastroCoeff_self (qPochhammer_zpow_neg_ne_zero_of_self hq hqq) hb
      (by rwa [show (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) by omega]) hqq
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro k hk
  have hkn : n < k := Nat.cast_lt.mp hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul, coeff_pastroPoly, coeff_pastroPoly]
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkn) with rfl | hlt
  · simp [hself_n, hself_n1]
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), sub_self]

private lemma coeff_reflect_of_degree_le {n : ℕ} {p : Polynomial K}
    (hp : p.degree ≤ (n : WithBot ℕ)) (k : ℕ) :
    (p.reflect n).coeff k = if k ≤ n then p.coeff (n - k) else 0 := by
  rw [Polynomial.coeff_reflect]
  split_ifs with hk
  · rw [Polynomial.revAt_le hk]
  · have hnk : n < k := not_le.mp hk
    rw [Polynomial.revAt_eq_self_of_lt hnk]
    exact Polynomial.coeff_eq_zero_of_degree_lt (hp.trans_lt (Nat.cast_lt.mpr hnk))

private lemma pastroPartnerQ_coeff_rev {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq : q ≠ 0)
    {n j : ℕ} (hjn : j ≤ n) (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0)
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hab : TauCeti.qPochhammer (a * b⁻¹) q (n + 1) ≠ 0) :
    (pastroPartnerQ a b q n).coeff (n - j) =
      (TauCeti.qPochhammer (q ^ (-(n : ℤ))) q j * TauCeti.qPochhammer (b * q⁻¹) q j) /
        (TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q j * TauCeti.qPochhammer q q j) := by
  have hdeg := degree_X_mul_pastroPoly_sub_succ_le ha hb₀ hq hqq hb hab
  have hα_ne : pastroBaxterAlpha a b q n ≠ 0 := pastroBaxterAlpha_ne_zero ha hb₀ hq hab hb
  have hpref : pastroPrefactor a b q (n + 1) = -pastroBaxterAlpha a b q n :=
    pastroPrefactor_succ_eq_neg_pastroBaxterAlpha ha hb₀ hq hqq
  rw [pastroPartnerQ_def, baxterPartnerFromRecurrence_def, Polynomial.coeff_C_mul,
    coeff_reflect_of_degree_le hdeg (n - j),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_le n j) h), Nat.sub_sub_self hjn]
  cases j with
  | zero =>
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, coeff_pastroPoly,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le _) h), pastroCoeff_zero_right, hpref]
    simp [inv_mul_cancel₀ hα_ne]
  | succ m =>
    have hmn : m < n := Nat.lt_of_succ_le hjn
    have hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (n + 1) ≠ 0 :=
      qPochhammer_z_succ_ne_zero ha hb₀ hq hab
    have h1z : 1 - a⁻¹ * b * q ^ (-(n : ℤ)) ≠ 0 := by
      rw [TauCeti.qPochhammer_succ_left] at hz; exact left_ne_zero_of_mul hz
    have hzn : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0 := by
      rw [show a⁻¹ * b * q ^ (1 - (n : ℤ)) = a⁻¹ * b * q ^ (-(n : ℤ)) * q by
        rw [mul_assoc (a⁻¹ * b), ← zpow_add_one₀ hq]; congr 2; omega]
      rw [TauCeti.qPochhammer_succ_left] at hz; exact right_ne_zero_of_mul hz
    have hqn1 : TauCeti.qPochhammer (q ^ (-((n + 1 : ℕ) : ℤ))) q (n + 1) ≠ 0 :=
      qPochhammer_zpow_neg_ne_zero_of_self hq hqq
    have h1qneg : 1 - q ^ (-((n + 1 : ℕ) : ℤ)) ≠ 0 := by
      rw [TauCeti.qPochhammer_succ_left] at hqn1; exact left_ne_zero_of_mul hqn1
    have hqn : TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n ≠ 0 :=
      qPochhammer_zpow_neg_ne_zero_of_self hq (qPochhammer_ne_zero_of_le hqq (Nat.le_succ n))
    have h1qn1 : 1 - q ^ (n + 1) ≠ 0 := by
      have h := one_sub_mul_pow_ne_zero_of_poch hqq (Nat.lt_succ_self n)
      rwa [← pow_succ' q n] at h
    have h1qm1 : 1 - q ^ (m + 1) ≠ 0 := by
      have h := one_sub_mul_pow_ne_zero_of_poch hqq (by omega : m < n + 1)
      rwa [← pow_succ' q m] at h
    have h1bn : 1 - b * q ^ n ≠ 0 := one_sub_mul_pow_ne_zero_of_poch hb (Nat.lt_succ_self n)
    have hbn : TauCeti.qPochhammer b q n ≠ 0 := qPochhammer_ne_zero_of_le hb (Nat.le_succ n)
    have hqqn : TauCeti.qPochhammer q q n ≠ 0 := qPochhammer_ne_zero_of_le hqq (Nat.le_succ n)
    have hqqm : TauCeti.qPochhammer q q m ≠ 0 := qPochhammer_ne_zero_of_le hqq (by omega)
    have hzm : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q m ≠ 0 :=
      qPochhammer_ne_zero_of_le hzn (by omega)
    have hq_shift : q ^ (-((n + 1 : ℕ) : ℤ)) * q = q ^ (-(n : ℤ)) := by
      rw [← zpow_add_one₀ hq]; congr 1; omega
    have hz_shift : a⁻¹ * b * q ^ (-(n : ℤ)) * q = a⁻¹ * b * q ^ (1 - (n : ℤ)) := by
      rw [mul_assoc (a⁻¹ * b), ← zpow_add_one₀ hq]; congr 2; omega
    have hpref_ratio : pastroPrefactor a b q n =
        pastroPrefactor a b q (n + 1) *
          (((1 - q ^ (-((n + 1 : ℕ) : ℤ))) * (1 - b * q ^ n)) /
            ((1 - a⁻¹ * b * q ^ (-(n : ℤ))) * (1 - q ^ (n + 1)))) := by
      rw [pastroPrefactor_def, pastroPrefactor_def,
        show (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) by omega,
        TauCeti.qPochhammer_succ_left (a⁻¹ * b * q ^ (-(n : ℤ))) q n, hz_shift,
        TauCeti.qPochhammer_succ_left (q ^ (-((n + 1 : ℕ) : ℤ))) q n, hq_shift,
        TauCeti.qPochhammer_succ q q n, ← pow_succ' q n, TauCeti.qPochhammer_succ b q n]
      generalize TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n = Pzn at hzn ⊢
      generalize TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n = Pqn at hqn ⊢
      generalize 1 - a⁻¹ * b * q ^ (-(n : ℤ)) = Fz at h1z ⊢
      generalize 1 - q ^ (-((n + 1 : ℕ) : ℤ)) = Fq at h1qneg ⊢
      field_simp [h1z, hzn, hqqn, h1qn1, h1qneg, hqn, hbn, h1bn]
    have hCnm : pastroCoeff a b q n m =
        -pastroBaxterAlpha a b q n *
          ((TauCeti.qPochhammer (q ^ (-((n + 1 : ℕ) : ℤ))) q (m + 1) *
            TauCeti.qPochhammer b q m) /
            (TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (m + 1) *
              TauCeti.qPochhammer q q m)) * ((1 - b * q ^ n) / (1 - q ^ (n + 1))) := by
      rw [pastroCoeff_def, hpref_ratio, hpref,
        TauCeti.qPochhammer_succ_left (q ^ (-((n + 1 : ℕ) : ℤ))) q m, hq_shift,
        TauCeti.qPochhammer_succ_left (a⁻¹ * b * q ^ (-(n : ℤ))) q m, hz_shift]
      generalize TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q m = Pzm at hzm ⊢
      generalize 1 - a⁻¹ * b * q ^ (-(n : ℤ)) = Fz at h1z ⊢
      field_simp [h1z, hzm, hqqm, h1qn1]
    have hCn1m1 : pastroCoeff a b q (n + 1) (m + 1) =
        -pastroBaxterAlpha a b q n *
          ((TauCeti.qPochhammer (q ^ (-((n + 1 : ℕ) : ℤ))) q (m + 1) *
            TauCeti.qPochhammer b q m) /
            (TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (m + 1) *
              TauCeti.qPochhammer q q m)) * ((1 - b * q ^ m) / (1 - q ^ (m + 1))) := by
      rw [pastroCoeff_def, hpref, show (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) by omega,
        TauCeti.qPochhammer_succ b q m, TauCeti.qPochhammer_succ q q m, ← pow_succ' q m]
      generalize TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (m + 1) = Pzm1
      field_simp [hqqm, h1qm1]
    have hbrack : (1 - b * q ^ n) / (1 - q ^ (n + 1)) - (1 - b * q ^ m) / (1 - q ^ (m + 1)) =
        -q ^ (m + 1) * (1 - b * q⁻¹) * (1 - q ^ (n - m)) /
          ((1 - q ^ (n + 1)) * (1 - q ^ (m + 1))) := by
      have hexp1 : q ^ n = q ^ m * q ^ (n - m) := by rw [← pow_add, Nat.add_sub_of_le hmn.le]
      have hexp2 : q ^ (n + 1) = q ^ (m + 1) * q ^ (n - m) := by
        rw [← pow_add]; congr 1; omega
      field_simp [hq, h1qn1, h1qm1]
      rw [hexp1, hexp2, pow_succ q m]; ring
    have hqstep : q ^ (m + 1) * (1 - q ^ (n - m)) *
        TauCeti.qPochhammer (q ^ (-((n + 1 : ℕ) : ℤ))) q (m + 1) =
        (1 - q ^ (n + 1)) * TauCeti.qPochhammer (q ^ (-(n : ℤ))) q (m + 1) := by
      rw [TauCeti.qPochhammer_succ_left (q ^ (-((n + 1 : ℕ) : ℤ))) q m, hq_shift,
        TauCeti.qPochhammer_succ (q ^ (-(n : ℤ))) q m]
      suffices hfac : q ^ (m + 1) * (1 - q ^ (n - m)) * (1 - q ^ (-((n + 1 : ℕ) : ℤ))) =
          (1 - q ^ (n + 1)) * (1 - q ^ (-(n : ℤ)) * q ^ m) by
        calc
          q ^ (m + 1) * (1 - q ^ (n - m)) *
              ((1 - q ^ (-((n + 1 : ℕ) : ℤ))) * TauCeti.qPochhammer (q ^ (-(n : ℤ))) q m)
            = (q ^ (m + 1) * (1 - q ^ (n - m)) * (1 - q ^ (-((n + 1 : ℕ) : ℤ)))) *
                TauCeti.qPochhammer (q ^ (-(n : ℤ))) q m := by ring
          _ = _ := by rw [hfac]; ring
      have hn_split : q ^ (n + 1) = q ^ (m + 1) * q ^ (n - m) := by
        rw [← pow_add]; congr 1; omega
      have hqm : q ^ (-(n : ℤ)) * q ^ m = (q ^ (n - m))⁻¹ := by
        rw [zpow_neg, zpow_natCast,
          show q ^ n = q ^ m * q ^ (n - m) by rw [← pow_add, Nat.add_sub_of_le hmn.le],
          mul_inv, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero m hq), one_mul]
      rw [hqm, zpow_neg, zpow_natCast, hn_split]
      field_simp [pow_ne_zero (m + 1) hq, pow_ne_zero (n - m) hq]; ring
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul, coeff_pastroPoly, coeff_pastroPoly,
      ite_eq_left_iff.mpr (fun h ↦ absurd hmn.le h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_succ_of_le hjn) h), hCnm, hCn1m1, ← mul_sub,
      hbrack, TauCeti.qPochhammer_succ_left (b * q⁻¹) q m, inv_mul_cancel_right₀ hq,
      TauCeti.qPochhammer_succ q q m, ← pow_succ' q m]
    have hz_m1 : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (m + 1) ≠ 0 :=
      qPochhammer_ne_zero_of_le hz (by omega)
    calc
      (pastroBaxterAlpha a b q n)⁻¹ *
          (-pastroBaxterAlpha a b q n *
            (TauCeti.qPochhammer (q ^ (-((n + 1 : ℕ) : ℤ))) q (m + 1) *
              TauCeti.qPochhammer b q m /
              (TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (m + 1) *
                TauCeti.qPochhammer q q m)) *
            (-q ^ (m + 1) * (1 - b * q⁻¹) * (1 - q ^ (n - m)) /
              ((1 - q ^ (n + 1)) * (1 - q ^ (m + 1)))))
        = (q ^ (m + 1) * (1 - q ^ (n - m)) *
            TauCeti.qPochhammer (q ^ (-((n + 1 : ℕ) : ℤ))) q (m + 1)) *
            ((1 - b * q⁻¹) * TauCeti.qPochhammer b q m) /
            ((1 - q ^ (n + 1)) *
              (TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (m + 1) *
                (TauCeti.qPochhammer q q m * (1 - q ^ (m + 1))))) := by
          generalize TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (m + 1) = Pzm1 at hz_m1 ⊢
          field_simp [hα_ne, hz_m1, hqqm, h1qn1, h1qm1]
      _ = _ := by
          rw [hqstep]
          generalize TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (m + 1) = Pzm1 at hz_m1 ⊢
          field_simp [h1qn1, hz_m1, hqqm, h1qm1]

private lemma pastroPartnerCoeff_eq_rev {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq : q ≠ 0)
    {n k : ℕ} (hkn : k ≤ n) (hqq : TauCeti.qPochhammer q q n ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q n ≠ 0)
    (hdenR : TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (n : ℤ))) q n ≠ 0) :
    pastroPartnerCoeff a b q n k =
      (TauCeti.qPochhammer (q ^ (-(n : ℤ))) q (n - k) *
        TauCeti.qPochhammer (b * q⁻¹) q (n - k)) /
        (TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (n - k) *
          TauCeti.qPochhammer q q (n - k)) := by
  have hsplit : ∀ u : K, TauCeti.qPochhammer u q n =
      TauCeti.qPochhammer u q (n - k) * TauCeti.qPochhammer (u * q ^ (n - k)) q k := fun u ↦ by
    conv_lhs => rw [← Nat.sub_add_cancel hkn, TauCeti.qPochhammer_add]
  have h1 : TauCeti.qPochhammer (q ^ (-(n : ℤ)) * q ^ (n - k)) q k =
      (-1 : K) ^ k * q ^ (-(k : ℤ)) * q ^ (-((k.choose 2 : ℕ) : ℤ)) *
        TauCeti.qPochhammer q q k := by
    have hr := qPochhammer_inv_mul_zpow hq hq k
    rwa [show q⁻¹ * q ^ (1 - (k : ℤ)) = q ^ (-(n : ℤ)) * q ^ (n - k) by
      rw [← zpow_neg_one q, ← zpow_natCast q (n - k), ← zpow_add₀ hq, ← zpow_add₀ hq]
      congr 1; omega] at hr
  have h2 : TauCeti.qPochhammer (b * q⁻¹ * q ^ (n - k)) q k =
      (-1 : K) ^ k * (b⁻¹ * q ^ (2 - (n : ℤ))) ^ (-(k : ℤ)) * q ^ (-((k.choose 2 : ℕ) : ℤ)) *
        TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (n : ℤ))) q k := by
    have hr := qPochhammer_inv_mul_zpow hq
      (mul_ne_zero (inv_ne_zero hb₀) (zpow_ne_zero (2 - (n : ℤ)) hq)) k
    rwa [show (b⁻¹ * q ^ (2 - (n : ℤ)))⁻¹ * q ^ (1 - (k : ℤ)) = b * q⁻¹ * q ^ (n - k) by
      rw [mul_inv, inv_inv, ← zpow_neg, mul_assoc, ← zpow_add₀ hq, mul_assoc b, ← zpow_neg_one q,
        ← zpow_natCast q (n - k), ← zpow_add₀ hq]
      congr 2; omega] at hr
  have h3 : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ)) * q ^ (n - k)) q k =
      (-1 : K) ^ k * (a * b⁻¹ * q) ^ (-(k : ℤ)) * q ^ (-((k.choose 2 : ℕ) : ℤ)) *
        TauCeti.qPochhammer (a * b⁻¹ * q) q k := by
    have hr :=
      qPochhammer_inv_mul_zpow hq (mul_ne_zero (mul_ne_zero ha (inv_ne_zero hb₀)) hq) k
    rwa [show (a * b⁻¹ * q)⁻¹ * q ^ (1 - (k : ℤ)) = a⁻¹ * b * q ^ (-(n : ℤ)) * q ^ (n - k) by
      rw [mul_inv, mul_inv, inv_inv, mul_assoc, ← zpow_neg_one q, ← zpow_add₀ hq,
        mul_assoc (a⁻¹ * b), ← zpow_natCast q (n - k), ← zpow_add₀ hq]
      congr 2; omega] at hr
  have h4 : TauCeti.qPochhammer (q * q ^ (n - k)) q k =
      (-1 : K) ^ k * (q ^ (-(n : ℤ))) ^ (-(k : ℤ)) * q ^ (-((k.choose 2 : ℕ) : ℤ)) *
        TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k := by
    have hr := qPochhammer_inv_mul_zpow hq (zpow_ne_zero (-(n : ℤ)) hq) k
    rwa [show (q ^ (-(n : ℤ)))⁻¹ * q ^ (1 - (k : ℤ)) = q * q ^ (n - k) by
      rw [← zpow_neg, neg_neg, ← zpow_add₀ hq, ← zpow_natCast q (n - k), ← zpow_one_add₀ hq]
      congr 1; omega] at hr
  have h4_ne : TauCeti.qPochhammer (q * q ^ (n - k)) q k ≠ 0 := by
    rw [hsplit q] at hqq; exact right_ne_zero_of_mul hqq
  have h3_ne : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ)) * q ^ (n - k)) q k ≠ 0 := by
    rw [hsplit (a⁻¹ * b * q ^ (-(n : ℤ)))] at hz; exact right_ne_zero_of_mul hz
  have hqn_k_ne : TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k ≠ 0 := by
    rw [h4] at h4_ne; exact right_ne_zero_of_mul h4_ne
  have habq_k_ne : TauCeti.qPochhammer (a * b⁻¹ * q) q k ≠ 0 := by
    rw [h3] at h3_ne; exact right_ne_zero_of_mul h3_ne
  have hqq_k_ne : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_ne_zero_of_le hqq hkn
  have hdenR_k_ne : TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (n : ℤ))) q k ≠ 0 :=
    qPochhammer_ne_zero_of_le hdenR hkn
  have hpow : q ^ (-(k : ℤ)) * (b⁻¹ * q ^ (2 - (n : ℤ))) ^ (-(k : ℤ)) * (q ^ 2 * a⁻¹) ^ k =
      (a * b⁻¹ * q) ^ (-(k : ℤ)) * (q ^ (-(n : ℤ))) ^ (-(k : ℤ)) := by
    have hq_eq : q ^ (-(k : ℤ)) * q ^ ((2 - (n : ℤ)) * -(k : ℤ)) * q ^ ((2 * k : ℕ) : ℤ) =
        q ^ (-(k : ℤ)) * q ^ (-(n : ℤ) * -(k : ℤ)) := by
      rw [← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; push_cast; ring
    have hLHS : q ^ (-(k : ℤ)) * (b⁻¹ * q ^ (2 - (n : ℤ))) ^ (-(k : ℤ)) * (q ^ 2 * a⁻¹) ^ k =
        (q ^ (-(k : ℤ)) * q ^ ((2 - (n : ℤ)) * -(k : ℤ)) * q ^ ((2 * k : ℕ) : ℤ)) *
          b ^ (k : ℤ) * (a ^ k)⁻¹ := by
      rw [mul_zpow b⁻¹, inv_zpow, zpow_neg b, inv_inv, ← zpow_mul, mul_pow, ← pow_mul, inv_pow,
        ← zpow_natCast q (2 * k)]
      ring
    have hRHS : (a * b⁻¹ * q) ^ (-(k : ℤ)) * (q ^ (-(n : ℤ))) ^ (-(k : ℤ)) =
        (q ^ (-(k : ℤ)) * q ^ (-(n : ℤ) * -(k : ℤ))) * b ^ (k : ℤ) * (a ^ k)⁻¹ := by
      rw [mul_zpow, mul_zpow a b⁻¹, inv_zpow, zpow_neg b, inv_inv, zpow_neg a, zpow_natCast a,
        ← zpow_mul]
      ring
    rw [hLHS, hRHS, hq_eq]
  rw [pastroPartnerCoeff_def, pastroPartnerPrefactor_def, hsplit (q ^ (-(n : ℤ))),
    hsplit (b * q⁻¹), hsplit (a⁻¹ * b * q ^ (-(n : ℤ))), hsplit q, h1, h2, h3, h4]
  have hneg : (-1 : K) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)
  have hqch : q ^ (-((k.choose 2 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hq
  have hzm_ne : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (n - k) ≠ 0 :=
    qPochhammer_ne_zero_of_le hz (Nat.sub_le n k)
  have hqqm_ne : TauCeti.qPochhammer q q (n - k) ≠ 0 :=
    qPochhammer_ne_zero_of_le hqq (Nat.sub_le n k)
  have hab_pow : (a * b⁻¹ * q) ^ (-(k : ℤ)) ≠ 0 :=
    zpow_ne_zero _ (mul_ne_zero (mul_ne_zero ha (inv_ne_zero hb₀)) hq)
  have hqn_pow : (q ^ (-(n : ℤ))) ^ (-(k : ℤ)) ≠ 0 := zpow_ne_zero _ (zpow_ne_zero _ hq)
  generalize TauCeti.qPochhammer (q ^ (-(n : ℤ))) q (n - k) = P1
  generalize TauCeti.qPochhammer (b * q⁻¹) q (n - k) = P2
  generalize TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (n - k) = P3 at hzm_ne ⊢
  generalize TauCeti.qPochhammer q q (n - k) = P4 at hqqm_ne ⊢
  generalize TauCeti.qPochhammer q q k = Q1 at hqq_k_ne ⊢
  generalize TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (n : ℤ))) q k = Q2 at hdenR_k_ne ⊢
  generalize TauCeti.qPochhammer (a * b⁻¹ * q) q k = Q3 at habq_k_ne ⊢
  generalize TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k = Q4 at hqn_k_ne ⊢
  generalize (-1 : K) ^ k = S at hneg ⊢
  generalize q ^ (-((k.choose 2 : ℕ) : ℤ)) = C at hqch ⊢
  generalize q ^ (-(k : ℤ)) = A1 at hpow ⊢
  generalize (b⁻¹ * q ^ (2 - (n : ℤ))) ^ (-(k : ℤ)) = A2 at hpow ⊢
  generalize (q ^ 2 * a⁻¹) ^ k = A3 at hpow ⊢
  generalize (a * b⁻¹ * q) ^ (-(k : ℤ)) = B1 at hpow hab_pow ⊢
  generalize (q ^ (-(n : ℤ))) ^ (-(k : ℤ)) = B2 at hpow hqn_pow ⊢
  field_simp [hneg, hqch, hqn_k_ne, habq_k_ne, hqq_k_ne, hdenR_k_ne, hzm_ne, hqqm_ne, hab_pow,
    hqn_pow]
  linear_combination (P1 * P2) * hpow

/-- Coefficient identification for `pastroPartnerQ`: `(pastroPartnerQ a b q n).coeff k` equals
`pastroPartnerCoeff a b q n k` for `k ≤ n` and `0` for `k > n`. -/
theorem pastroPartnerQ_coeff {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hab : TauCeti.qPochhammer (a * b⁻¹) q (n + 1) ≠ 0)
    (hdenR : TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (n : ℤ))) q n ≠ 0) (k : ℕ) :
    (pastroPartnerQ a b q n).coeff k = if k ≤ n then pastroPartnerCoeff a b q n k else 0 := by
  have hdeg := degree_X_mul_pastroPoly_sub_succ_le ha hb₀ hq hqq hb hab
  split_ifs with hkn
  · have hrev := pastroPartnerQ_coeff_rev ha hb₀ hq (Nat.sub_le n k) hqq hb hab
    rw [Nat.sub_sub_self hkn] at hrev
    have hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q n ≠ 0 :=
      qPochhammer_ne_zero_of_le (qPochhammer_z_succ_ne_zero ha hb₀ hq hab) (Nat.le_succ n)
    rw [hrev, pastroPartnerCoeff_eq_rev ha hb₀ hq hkn
      (qPochhammer_ne_zero_of_le hqq (Nat.le_succ n)) hz hdenR]
  · rw [pastroPartnerQ_def, baxterPartnerFromRecurrence_def, Polynomial.coeff_C_mul,
      coeff_reflect_of_degree_le hdeg k, ite_eq_right_iff.mpr (fun h ↦ absurd h hkn), mul_zero]

/-- Explicit monomial expansion of `pastroPartnerQ a b q n` in terms of `pastroPartnerCoeff`. -/
theorem pastroPartnerQ_eq_sum_pastroPartnerCoeff {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0)
    (hq : q ≠ 0) {n : ℕ} (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0)
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hab : TauCeti.qPochhammer (a * b⁻¹) q (n + 1) ≠ 0)
    (hdenR : TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (n : ℤ))) q n ≠ 0) :
    pastroPartnerQ a b q n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (pastroPartnerCoeff a b q n k) * Polynomial.X ^ k := by
  ext k
  rw [pastroPartnerQ_coeff ha hb₀ hq hqq hb hab hdenR k, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

/-- Exact Laurent-polynomial identification of `pastroPartnerLaurent` with the inversion of
`(pastroPartnerQ a b q n).toLaurent`. -/
theorem pastroPartnerLaurent_eq_invert_toLaurent_pastroPartnerQ {a b q : K} (ha : a ≠ 0)
    (hb₀ : b ≠ 0) (hq : q ≠ 0) {n : ℕ} (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0)
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hab : TauCeti.qPochhammer (a * b⁻¹) q (n + 1) ≠ 0)
    (hdenR : TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (n : ℤ))) q n ≠ 0) :
    pastroPartnerLaurent a b q n = LaurentPolynomial.invert (pastroPartnerQ a b q n).toLaurent := by
  rw [pastroPartnerQ_eq_sum_pastroPartnerCoeff ha hb₀ hq hqq hb hab hdenR, map_sum, map_sum,
    pastroPartnerLaurent_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.toLaurent_C_mul_X_pow, map_mul, LaurentPolynomial.invert_C,
    LaurentPolynomial.invert_T]

/-- Pointwise identification $R_n(x) = Q_n(x^{-1})$ at every nonzero `x : K`. -/
theorem evalLaurent_pastroPartnerLaurent_eq_eval_inv_pastroPartnerQ {a b q : K} (ha : a ≠ 0)
    (hb₀ : b ≠ 0) (hq : q ≠ 0) {n : ℕ} (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0)
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hab : TauCeti.qPochhammer (a * b⁻¹) q (n + 1) ≠ 0)
    (hdenR : TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (n : ℤ))) q n ≠ 0) {x : K} (hx : x ≠ 0) :
    evalLaurent x (pastroPartnerLaurent a b q n) = (pastroPartnerQ a b q n).eval x⁻¹ := by
  rw [pastroPartnerLaurent_eq_invert_toLaurent_pastroPartnerQ ha hb₀ hq hqq hb hab hdenR,
    evalLaurent_invert hx, evalLaurent_toLaurent]

end PartnerIdentification

/-! ### 3. Terminating $q$-Binomial Theorem and Roots of $P_N$ -/

section TerminatingQBinomialAndRoots

/-- Terminating $q$-binomial theorem over an arbitrary field `K`: for `q ≠ 0` and `(q; q)_n ≠ 0`,
$\sum_{k = 0}^n \frac{(q^{-n}; q)_k}{(q; q)_k} z^k = (q^{-n} z; q)_n$. -/
theorem sum_qBinomial_terminating {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {n : ℕ}
    (hqq : TauCeti.qPochhammer q q n ≠ 0) (z : K) :
    ∑ k ∈ Finset.range (n + 1),
        (TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k / TauCeti.qPochhammer q q k) * z ^ k =
      TauCeti.qPochhammer (q ^ (-(n : ℤ)) * z) q n := by
  rw [zpow_neg, zpow_natCast]
  have hsum : ∑ k ∈ Finset.range (n + 1),
      (TauCeti.qPochhammer ((q ^ n)⁻¹) q k / TauCeti.qPochhammer q q k) * z ^ k =
      TauCeti.qPochhammer q q n *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : K) ^ k * q ^ (k.choose 2) * ((q ^ n)⁻¹ * z) ^ k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hnk : TauCeti.qPochhammer q q (n - k) ≠ 0 :=
      qPochhammer_ne_zero_of_le hqq (Nat.sub_le n k)
    rw [QCalculus.qPochhammer_inv_pow_eq hq hkn hnk, mul_pow, inv_pow, ← pow_mul]
    ring
  rw [hsum, QCalculus.sum_qBinomial_finite ((q ^ n)⁻¹ * z) hqq, mul_div_cancel₀ _ hqq]

/-- Basic hypergeometric ${}_1\phi_0$ form of the terminating $q$-binomial theorem over a normed
field `𝕜`: ${}_1\phi_0(q^{-n}; -; q, z) = (q^{-n} z; q)_n$. -/
theorem basicHypergeom_inv_pow_one_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : q ≠ 0) {n : ℕ}
    (hqq : TauCeti.qPochhammer q q n ≠ 0) (z : 𝕜) :
    QCalculus.basicHypergeom ![q ^ (-(n : ℤ))] ![] q z =
      TauCeti.qPochhammer (q ^ (-(n : ℤ)) * z) q n := by
  have hterm : ∀ k : ℕ, QCalculus.basicHypergeomTerm ![q ^ (-(n : ℤ))] ![] q z k =
      (TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k / TauCeti.qPochhammer q q k) * z ^ k := fun k ↦ by
    rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_zero,
      Matrix.cons_val_zero, mul_one, show (1 : ℤ) + (0 : ℕ) - (1 : ℕ) = 0 by rfl, zpow_zero,
      mul_one]
  rw [QCalculus.basicHypergeom_eq_sum_range_of_inv_pow ![] hq z n 0
      (by simp [zpow_neg, zpow_natCast]),
    Finset.sum_congr rfl fun k _ ↦ hterm k, sum_qBinomial_terminating hq hqq z]

variable {K : Type*} [Field K]

private lemma qBinom_C (q : K) :
    ∀ n k, QAnalogue.qBinom (Polynomial.C q) n k = Polynomial.C (QAnalogue.qBinom q n k)
  | _, 0 => by simp [QAnalogue.qBinom_zero_right]
  | 0, k + 1 => by simp
  | n + 1, k + 1 => by
    rw [QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_succ_succ, qBinom_C q n (k + 1),
      qBinom_C q n k, ← map_pow, ← map_mul, ← map_add]

private lemma prod_neg_q_sub (q : K) (N : ℕ) :
    ∏ j ∈ Finset.range N, (-(q ^ (N - j))) = (-1 : K) ^ N * q ^ (N + N.choose 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ' _ N, Nat.sub_zero, Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [Nat.succ_sub_succ]
    rw [ih, pow_succ (-1 : K) N, show N + 1 + (N + N.choose 2) = (N + 1) + (N + N.choose 2) by
      omega, pow_add q (N + 1) (N + N.choose 2)]
    ring

/-- At truncation $a = q^{1 - N}$, the degree-$N$ Pastro polynomial factors completely over the
$N$-point $q$-grid `qGrid q`:
$P_N(X; q^{1 - N}, b; q) = \prod_{s : \mathrm{Fin}\, N} (X - q^{s + 1})$. -/
theorem pastroPoly_trunc_eq_prod_qGrid {b q : K} {N : ℕ} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb : TauCeti.qPochhammer b q N ≠ 0) :
    pastroPoly (q ^ (1 - (N : ℤ))) b q N =
      ∏ s : Fin N, (Polynomial.X - Polynomial.C (qGrid q s)) := by
  have hcancel : (q ^ (1 - (N : ℤ)))⁻¹ * b * q ^ (1 - (N : ℤ)) = b := by
    rw [mul_right_comm, inv_mul_cancel₀ (zpow_ne_zero _ hq₀), one_mul]
  have hq_rev := qPochhammer_inv_mul_zpow hq₀ hq₀ N
  rw [show q⁻¹ * q ^ (1 - (N : ℤ)) = q ^ (-(N : ℤ)) by
    rw [← zpow_neg_one q, ← zpow_add₀ hq₀]; congr 1; ring] at hq_rev
  have hpref : pastroPrefactor (q ^ (1 - (N : ℤ))) b q N =
      (-1 : K) ^ N * q ^ (N + N.choose 2) := by
    rw [pastroPrefactor_def, hcancel, hq_rev, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      pow_add]
    have h1 : (-1 : K) ^ N ≠ 0 := pow_ne_zero N (neg_ne_zero.mpr one_ne_zero)
    field_simp [hb, hqq, h1, pow_ne_zero N hq₀, pow_ne_zero (N.choose 2) hq₀]
    rw [pow_right_comm, neg_one_sq, one_pow]
  have hpoly : Polynomial.C ((-1 : K) ^ N * q ^ (N + N.choose 2)) *
      TauCeti.qPochhammer (Polynomial.C (q ^ (-(N : ℤ))) * Polynomial.X) (Polynomial.C q) N =
      ∏ s : Fin N, (Polynomial.X - Polynomial.C (qGrid q s)) := by
    rw [TauCeti.qPochhammer_def, ← prod_neg_q_sub q N, map_prod, ← Finset.prod_mul_distrib]
    have hterm : ∀ j ∈ Finset.range N,
        Polynomial.C (-(q ^ (N - j))) *
            (1 - Polynomial.C (q ^ (-(N : ℤ))) * Polynomial.X * Polynomial.C q ^ j) =
          Polynomial.X - Polynomial.C (q ^ (N - j)) := by
      intro j hj; rw [Finset.mem_range] at hj
      have hexp : -(q ^ (N - j)) * (q ^ (-(N : ℤ)) * q ^ j) = -1 := by
        rw [← zpow_natCast q j, ← zpow_natCast q (N - j), ← zpow_add₀ hq₀, neg_mul,
          ← zpow_add₀ hq₀, show ((N - j : ℕ) : ℤ) + (-(N : ℤ) + (j : ℤ)) = 0 by omega, zpow_zero]
      rw [mul_sub, mul_one, ← map_pow, show Polynomial.C (-(q ^ (N - j))) *
          (Polynomial.C (q ^ (-(N : ℤ))) * Polynomial.X * Polynomial.C (q ^ j)) =
          Polynomial.C (-(q ^ (N - j)) * (q ^ (-(N : ℤ)) * q ^ j)) * Polynomial.X by
        simp only [map_mul]; ring, hexp]
      simp only [map_neg, map_one]
      ring
    rw [Finset.prod_congr rfl hterm, ← Fin.prod_univ_eq_prod_range,
      ← Equiv.prod_comp (Equiv.ofBijective (gridRev (N := N)) gridRev_bijective)]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hs := s.isLt
    simp only [Equiv.ofBijective_apply, coe_gridRev, qGrid_apply]
    congr 3; omega
  rw [← hpoly, QCalculus.qPochhammer_eq_sum_qBinom, Finset.mul_sum, pastroPoly_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hbk : TauCeti.qPochhammer b q k ≠ 0 := qPochhammer_ne_zero_of_le hb hkn
  have hqqk : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_ne_zero_of_le hqq hkn
  have hqqnk : TauCeti.qPochhammer q q (N - k) ≠ 0 :=
    qPochhammer_ne_zero_of_le hqq (Nat.sub_le N k)
  have hcoeff : pastroCoeff (q ^ (1 - (N : ℤ))) b q N k =
      (-1 : K) ^ N * q ^ (N + N.choose 2) *
        ((-1 : K) ^ k * q ^ (k.choose 2) * QAnalogue.qBinom q N k * (q ^ (-(N : ℤ))) ^ k) := by
    rw [pastroCoeff_def, hpref, hcancel, zpow_neg, zpow_natCast,
      QCalculus.qPochhammer_inv_pow_eq hq₀ hkn hqqnk,
      QCalculus.qBinom_eq_qPochhammer_div hkn hqqk hqqnk, inv_pow, ← pow_mul]
    field_simp [hbk, hqqk, hqqnk]
  rw [hcoeff, qBinom_C, mul_pow]
  simp only [map_mul, map_pow, map_neg, map_one]; ring

/-- Every $q$-grid node `qGrid q s` is a root of the truncated Pastro polynomial
`pastroPoly (q ^ (1 - N)) b q N`. -/
theorem eval_pastroPoly_trunc_qGrid_eq_zero {b q : K} {N : ℕ} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb : TauCeti.qPochhammer b q N ≠ 0) (s : Fin N) :
    (pastroPoly (q ^ (1 - (N : ℤ))) b q N).eval (qGrid q s) = 0 := by
  rw [pastroPoly_trunc_eq_prod_qGrid hq₀ hqq hb, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp)

/-- Root simplicity: the derivative of `pastroPoly (q ^ (1 - N)) b q N` does not vanish at any
$q$-grid node `qGrid q s`. -/
theorem derivative_pastroPoly_trunc_eval_qGrid_ne_zero {b q : K} {N : ℕ} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb : TauCeti.qPochhammer b q N ≠ 0) (s : Fin N) :
    (Polynomial.derivative (pastroPoly (q ^ (1 - (N : ℤ))) b q N)).eval (qGrid q s) ≠ 0 := by
  classical
  have hfac : pastroPoly (q ^ (1 - (N : ℤ))) b q N =
      (Polynomial.X - Polynomial.C (qGrid q s)) *
        ∏ t ∈ Finset.univ.erase s, (Polynomial.X - Polynomial.C (qGrid q t)) := by
    rw [pastroPoly_trunc_eq_prod_qGrid hq₀ hqq hb,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
    Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro t ht
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
  exact (qGrid_injective hq₀ hqq).ne (Finset.ne_of_mem_erase ht).symm

end TerminatingQBinomialAndRoots

/-! ### 4. Moments, Explicit Weight Matching, and Proposition 5.1 -/

section DiscreteBiorthogonality

variable {K : Type*} [Field K]

/-- Explicit $k$-th power moment of the discrete Pastro weight `pastroWeight N b q` on `qGrid q`:
$\sum_{s = 0}^{N - 1} w_s x_s^k = q^k \frac{(b q^k; q)_{N - 1}}{(b; q)_{N - 1}}$. -/
theorem sum_pastroWeight_mul_qGrid_pow {N : ℕ} {b q : K} (hN : 0 < N) (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q (N - 1) ≠ 0) (k : ℕ) :
    ∑ s : Fin N, pastroWeight N b q s * (qGrid q s) ^ k =
      q ^ k * (TauCeti.qPochhammer (b * q ^ k) q (N - 1) / TauCeti.qPochhammer b q (N - 1)) := by
  set M : ℕ := N - 1
  have hNM : N = M + 1 := (Nat.sub_add_cancel hN).symm
  have h1N : 1 - (N : ℤ) = -(M : ℤ) := by omega
  have hN1 : (N : ℤ) - 1 = (M : ℤ) := by omega
  have hsum : ∑ s : Fin N, pastroWeight N b q s * (qGrid q s) ^ k =
      (TauCeti.qPochhammer b q M)⁻¹ * q ^ k *
        ∑ s ∈ Finset.range (M + 1),
          (TauCeti.qPochhammer (q ^ (-(M : ℤ))) q s / TauCeti.qPochhammer q q s) *
            (b * q ^ (M : ℤ) * q ^ k) ^ s := by
    rw [Finset.mul_sum, ← hNM]
    have hstep : ∀ s : Fin N, pastroWeight N b q s * (qGrid q s) ^ k =
        (TauCeti.qPochhammer b q M)⁻¹ * q ^ k *
          ((TauCeti.qPochhammer (q ^ (-(M : ℤ))) q (s : ℕ) / TauCeti.qPochhammer q q (s : ℕ)) *
            (b * q ^ (M : ℤ) * q ^ k) ^ (s : ℕ)) := fun s ↦ by
      rw [pastroWeight_def, qGrid_apply, h1N, hN1]
      have hqpow : (q ^ ((s : ℕ) + 1)) ^ k = q ^ k * (q ^ k) ^ (s : ℕ) := by
        rw [pow_succ, mul_pow, ← pow_mul, ← pow_mul, mul_comm (s : ℕ) k, mul_comm]
      rw [hqpow, mul_pow (b * q ^ (M : ℤ)) (q ^ k) (s : ℕ)]
      ring
    rw [Finset.sum_congr rfl fun s _ ↦ hstep s,
      Fin.sum_univ_eq_sum_range (fun s : ℕ ↦ (TauCeti.qPochhammer b q M)⁻¹ * q ^ k *
        ((TauCeti.qPochhammer (q ^ (-(M : ℤ))) q s / TauCeti.qPochhammer q q s) *
          (b * q ^ (M : ℤ) * q ^ k) ^ s))]
  rw [hsum, sum_qBinomial_terminating hq₀ hqq (b * q ^ (M : ℤ) * q ^ k)]
  have harg : q ^ (-(M : ℤ)) * (b * q ^ (M : ℤ) * q ^ k) = b * q ^ k := by
    rw [show q ^ (-(M : ℤ)) * (b * q ^ (M : ℤ) * q ^ k) =
      (q ^ (-(M : ℤ)) * q ^ (M : ℤ)) * (b * q ^ k) by ring,
      ← zpow_add₀ hq₀, neg_add_cancel, zpow_zero, one_mul]
  rw [harg, div_eq_mul_inv]; ring

/-- Normalization of the discrete Pastro weight function: $\sum_{s = 0}^{N - 1} w_s = 1$. -/
theorem sum_pastroWeight_eq_one {N : ℕ} {b q : K} (hN : 0 < N) (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q (N - 1) ≠ 0)
    (hb : TauCeti.qPochhammer b q (N - 1) ≠ 0) :
    ∑ s : Fin N, pastroWeight N b q s = 1 := by
  have h := sum_pastroWeight_mul_qGrid_pow hN hq₀ hqq (b := b) 0
  simpa [div_self hb] using h

/-- Orthogonality of the discrete Pastro weights against `pastroPoly (q ^ (1 - N)) b q n` for all
`n < N`: $\sum_{s = 0}^{N - 1} w_s P_n(x_s) = \delta_{n, 0}$. -/
theorem sum_pastroWeight_mul_eval_pastroPoly {N : ℕ} {b q : K} (hN : 0 < N) (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb : TauCeti.qPochhammer b q N ≠ 0)
    {n : ℕ} (hn : n < N) :
    ∑ s : Fin N,
        pastroWeight N b q s * (pastroPoly (q ^ (1 - (N : ℤ))) b q n).eval (qGrid q s) =
      if n = 0 then 1 else 0 := by
  have hqqN1 : TauCeti.qPochhammer q q (N - 1) ≠ 0 :=
    qPochhammer_ne_zero_of_le hqq (Nat.sub_le N 1)
  have hbN1 : TauCeti.qPochhammer b q (N - 1) ≠ 0 :=
    qPochhammer_ne_zero_of_le hb (Nat.sub_le N 1)
  have hparam : (q ^ (1 - (N : ℤ)))⁻¹ * b * q ^ (1 - (n : ℤ)) = b * q ^ (N - n) := by
    rw [← zpow_neg, mul_right_comm, ← zpow_add₀ hq₀, mul_comm, ← zpow_natCast q (N - n)]
    congr 2; omega
  have hcn : TauCeti.qPochhammer (b * q ^ (N - n)) q n ≠ 0 := by
    have hsplit : TauCeti.qPochhammer b q N =
        TauCeti.qPochhammer b q (N - n) * TauCeti.qPochhammer (b * q ^ (N - n)) q n := by
      conv_lhs => rw [← Nat.sub_add_cancel hn.le, TauCeti.qPochhammer_add]
    exact right_ne_zero_of_mul (hsplit ▸ hb)
  have hswap : ∑ s : Fin N,
        pastroWeight N b q s * (pastroPoly (q ^ (1 - (N : ℤ))) b q n).eval (qGrid q s) =
      pastroPrefactor (q ^ (1 - (N : ℤ))) b q n *
        ∑ k ∈ Finset.range (n + 1),
          TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer (b * q ^ (N - 1)) q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (b * q ^ (N - n)) q k) * q ^ k := by
    have hexpand : ∀ s : Fin N,
        pastroWeight N b q s * (pastroPoly (q ^ (1 - (N : ℤ))) b q n).eval (qGrid q s) =
          ∑ k ∈ Finset.range (n + 1),
            pastroCoeff (q ^ (1 - (N : ℤ))) b q n k *
              (pastroWeight N b q s * (qGrid q s) ^ k) := fun s ↦ by
      rw [pastroPoly_def, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [Finset.sum_congr rfl fun s _ ↦ hexpand s, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, sum_pastroWeight_mul_qGrid_pow hN hq₀ hqqN1 k, pastroCoeff_def, hparam,
      zpow_neg, zpow_natCast]
    have hpoch : TauCeti.qPochhammer b q k * TauCeti.qPochhammer (b * q ^ k) q (N - 1) =
        TauCeti.qPochhammer b q (N - 1) * TauCeti.qPochhammer (b * q ^ (N - 1)) q k := by
      rw [← TauCeti.qPochhammer_add, ← TauCeti.qPochhammer_add, Nat.add_comm]
    calc
      pastroPrefactor (q ^ (1 - (N : ℤ))) b q n *
          (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer b q k /
            (TauCeti.qPochhammer (b * q ^ (N - n)) q k * TauCeti.qPochhammer q q k)) *
          (q ^ k * (TauCeti.qPochhammer (b * q ^ k) q (N - 1) / TauCeti.qPochhammer b q (N - 1)))
        = pastroPrefactor (q ^ (1 - (N : ℤ))) b q n *
            (TauCeti.qPochhammer ((q ^ n)⁻¹) q k *
              (TauCeti.qPochhammer b q k * TauCeti.qPochhammer (b * q ^ k) q (N - 1)) /
              (TauCeti.qPochhammer b q (N - 1) *
                (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (b * q ^ (N - n)) q k)) *
              q ^ k) := by ring
      _ = pastroPrefactor (q ^ (1 - (N : ℤ))) b q n *
            (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer (b * q ^ (N - 1)) q k /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (b * q ^ (N - n)) q k) *
              q ^ k) := by
          rw [hpoch, ← mul_assoc (TauCeti.qPochhammer ((q ^ n)⁻¹) q k),
            mul_comm (TauCeti.qPochhammer ((q ^ n)⁻¹) q k) (TauCeti.qPochhammer b q (N - 1)),
            mul_assoc (TauCeti.qPochhammer b q (N - 1)), mul_div_mul_left _ _ hbN1]
  rw [hswap, QCalculus.sum_qChuVandermonde_right hq₀ (b * q ^ (N - 1)) (b * q ^ (N - n))
    (qPochhammer_ne_zero_of_le hqq hn.le) hcn]
  cases n with
  | zero => simp
  | succ m =>
    have hzero : ∏ j ∈ Finset.range (m + 1),
        (b * q ^ (N - 1) - b * q ^ (N - (m + 1)) * q ^ j) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self m)) ?_
      rw [mul_assoc, ← pow_add, show N - (m + 1) + m = N - 1 by omega, sub_self]
    simp [hzero]

private def truncAlpha (N : ℕ) (b q : K) (k : ℕ) : K :=
  if k < N then pastroBaxterAlpha (q ^ (1 - (N : ℤ))) b q k else 1

private def truncBeta (N : ℕ) (b q : K) (k : ℕ) : K :=
  if k < N then pastroBaxterBeta (q ^ (1 - (N : ℤ))) b q k else 0

private def truncBaxterPair (N : ℕ) (b q : K) : ℕ → Polynomial K × Polynomial K
  | 0 => (1, 1)
  | k + 1 =>
    let pq := truncBaxterPair N b q k
    (Polynomial.X * pq.1 - Polynomial.C (truncAlpha N b q k) * pq.2.reflect k,
      Polynomial.X * pq.2 - Polynomial.C (truncBeta N b q k) * pq.1.reflect k)

private def truncP (N : ℕ) (b q : K) (k : ℕ) : Polynomial K := (truncBaxterPair N b q k).1

private def truncQ (N : ℕ) (b q : K) (k : ℕ) : Polynomial K := (truncBaxterPair N b q k).2

private lemma truncBaxter_satisfies (N : ℕ) (b q : K) :
    SatisfiesBaxterRecurrence (truncP N b q) (truncQ N b q)
      (truncAlpha N b q) (truncBeta N b q) :=
  ⟨rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma qPochhammer_trunc_ab_ne_zero {N : ℕ} {b q : K} (hq₀ : q ≠ 0) (hb₀ : b ≠ 0)
    (hb : TauCeti.qPochhammer b q N ≠ 0) :
    TauCeti.qPochhammer (q ^ (1 - (N : ℤ)) * b⁻¹) q N ≠ 0 := by
  rw [mul_comm]
  exact qPochhammer_inv_mul_zpow_ne_zero hq₀ hb₀ hb

private lemma truncP_eq_pastroPoly_aux {N : ℕ} {b q : K} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb₀ : b ≠ 0) (hb : TauCeti.qPochhammer b q N ≠ 0) :
    ∀ k, (k ≤ N → truncP N b q k = pastroPoly (q ^ (1 - (N : ℤ))) b q k) ∧
      (k + 1 ≤ N → truncP N b q (k + 1) = pastroPoly (q ^ (1 - (N : ℤ))) b q (k + 1))
  | 0 => by
    refine ⟨fun _ ↦ by rw [pastroPoly_zero]; rfl, fun h1N ↦ ?_⟩
    have ha : q ^ (1 - (N : ℤ)) ≠ 0 := zpow_ne_zero _ hq₀
    have habN := qPochhammer_trunc_ab_ne_zero hq₀ hb₀ hb
    have hq₁ : q ≠ 1 := by
      have h := qPochhammer_ne_zero_of_le hqq h1N
      rw [TauCeti.qPochhammer_one] at h; exact (sub_ne_zero.mp h).symm
    have hb₁ : b ≠ 1 := by
      have h := qPochhammer_ne_zero_of_le hb h1N
      rw [TauCeti.qPochhammer_one] at h; exact (sub_ne_zero.mp h).symm
    have hab₁ : (q ^ (1 - (N : ℤ)))⁻¹ * b ≠ 1 := by
      have h := qPochhammer_z_succ_ne_zero ha hb₀ hq₀ (qPochhammer_ne_zero_of_le habN h1N)
      simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, zero_add,
        TauCeti.qPochhammer_one] at h
      exact (sub_ne_zero.mp h).symm
    have hB := truncBaxter_satisfies N b q
    rw [hB.one_left, truncAlpha, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 < N) h),
      pastroPoly_one_eq_X_sub_pastroBaxterAlpha_zero ha hb₀ hq₀ hq₁ hb₁ hab₁]
  | k + 1 => by
    obtain ⟨ihk, ihk1⟩ := truncP_eq_pastroPoly_aux hq₀ hqq hb₀ hb k
    refine ⟨ihk1, fun hk2 ↦ ?_⟩
    have ha : q ^ (1 - (N : ℤ)) ≠ 0 := zpow_ne_zero _ hq₀
    have habN := qPochhammer_trunc_ab_ne_zero hq₀ hb₀ hb
    have hb_k2 : TauCeti.qPochhammer b q (k + 2) ≠ 0 := qPochhammer_ne_zero_of_le hb hk2
    have hab_k2 : TauCeti.qPochhammer (q ^ (1 - (N : ℤ)) * b⁻¹) q (k + 2) ≠ 0 :=
      qPochhammer_ne_zero_of_le habN hk2
    have hqq_k2 : TauCeti.qPochhammer q q (k + 2) ≠ 0 := qPochhammer_ne_zero_of_le hqq hk2
    have hαk : pastroBaxterAlpha (q ^ (1 - (N : ℤ))) b q k ≠ 0 :=
      pastroBaxterAlpha_ne_zero ha hb₀ hq₀
        (qPochhammer_ne_zero_of_le hab_k2 (Nat.le_succ _))
        (qPochhammer_ne_zero_of_le hb_k2 (Nat.le_succ _))
    have hαk1 : pastroBaxterAlpha (q ^ (1 - (N : ℤ))) b q (k + 1) ≠ 0 :=
      pastroBaxterAlpha_ne_zero ha hb₀ hq₀ hab_k2 hb_k2
    have hα'_k : truncAlpha N b q k = pastroBaxterAlpha (q ^ (1 - (N : ℤ))) b q k := by
      rw [truncAlpha, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    have hα'_k1 : truncAlpha N b q (k + 1) = pastroBaxterAlpha (q ^ (1 - (N : ℤ))) b q (k + 1) := by
      rw [truncAlpha, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    have hβ'_k : truncBeta N b q k = pastroBaxterBeta (q ^ (1 - (N : ℤ))) b q k := by
      rw [truncBeta, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    have hB := truncBaxter_satisfies N b q
    have hrecB := hB.three_term_recurrence_succ (n := k) (hα'_k ▸ hαk)
    rw [hα'_k, hα'_k1, hβ'_k, ihk (by omega), ihk1 (by omega)] at hrecB
    have hμ₁ : -(pastroBaxterAlpha (q ^ (1 - (N : ℤ))) b q (k + 1) /
        pastroBaxterAlpha (q ^ (1 - (N : ℤ))) b q k) =
        pastroMu₁ (q ^ (1 - (N : ℤ))) b q (k + 1) := by
      rw [pastroBaxterAlpha_succ ha hb₀ q k]; field_simp [hαk]
    have hμ₂ : pastroBaxterAlpha (q ^ (1 - (N : ℤ))) b q (k + 1) *
        pastroBaxterBeta (q ^ (1 - (N : ℤ))) b q k -
        pastroBaxterAlpha (q ^ (1 - (N : ℤ))) b q (k + 1) /
        pastroBaxterAlpha (q ^ (1 - (N : ℤ))) b q k =
        pastroMu₂ (q ^ (1 - (N : ℤ))) b q (k + 1) := by
      rw [pastroBaxterBeta_eq ha hb₀ hq₀ hb_k2 hab_k2, mul_div_cancel₀ _ hαk1]
      linear_combination hμ₁
    have hrecP := pastroPoly_three_term_rec_succ ha hq₀ hb_k2
      (qPochhammer_z_succ_ne_zero ha hb₀ hq₀ hab_k2) hqq_k2
    have hneg : Polynomial.C (pastroBaxterAlpha (q ^ (1 - (N : ℤ))) b q (k + 1) /
        pastroBaxterAlpha (q ^ (1 - (N : ℤ))) b q k) =
        -Polynomial.C (pastroMu₁ (q ^ (1 - (N : ℤ))) b q (k + 1)) := by
      rw [← map_neg, neg_eq_iff_eq_neg.mp hμ₁]
    rw [hneg, hμ₂] at hrecB
    linear_combination hrecB - hrecP

private lemma truncP_eq_pastroPoly {N : ℕ} {b q : K} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb₀ : b ≠ 0) (hb : TauCeti.qPochhammer b q N ≠ 0)
    {k : ℕ} (hk : k ≤ N) :
    truncP N b q k = pastroPoly (q ^ (1 - (N : ℤ))) b q k :=
  (truncP_eq_pastroPoly_aux hq₀ hqq hb₀ hb k).1 hk

private lemma truncQ_eq_pastroPartnerQ {N : ℕ} {b q : K} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb₀ : b ≠ 0) (hb : TauCeti.qPochhammer b q N ≠ 0)
    {m : ℕ} (hm : m < N) :
    truncQ N b q m = pastroPartnerQ (q ^ (1 - (N : ℤ))) b q m := by
  have ha : q ^ (1 - (N : ℤ)) ≠ 0 := zpow_ne_zero _ hq₀
  have habN := qPochhammer_trunc_ab_ne_zero hq₀ hb₀ hb
  have hαm : pastroBaxterAlpha (q ^ (1 - (N : ℤ))) b q m ≠ 0 :=
    pastroBaxterAlpha_ne_zero ha hb₀ hq₀
      (qPochhammer_ne_zero_of_le habN hm) (qPochhammer_ne_zero_of_le hb hm)
  have hα'_m : truncAlpha N b q m = pastroBaxterAlpha (q ^ (1 - (N : ℤ))) b q m := by
    rw [truncAlpha, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
  have hB := truncBaxter_satisfies N b q
  rw [hB.right_eq_of_ne_zero (hα'_m ▸ hαm), hα'_m,
    truncP_eq_pastroPoly hq₀ hqq hb₀ hb hm.le, truncP_eq_pastroPoly hq₀ hqq hb₀ hb hm,
    pastroPartnerQ_def, baxterPartnerFromRecurrence_def]

private lemma baxterNorm_trunc_eq_pastroNorm {N : ℕ} {b q : K} (hq₀ : q ≠ 0) (hb₀ : b ≠ 0)
    (hb_ext : TauCeti.qPochhammer (b * q⁻¹) q (N + 1) ≠ 0) {k : ℕ} (hk : k ≤ N) :
    baxterNorm (truncAlpha N b q) (truncBeta N b q) k =
      pastroNorm (q ^ (1 - (N : ℤ))) b q k := by
  have hprod : baxterNorm (truncAlpha N b q) (truncBeta N b q) k =
      baxterNorm (pastroBaxterAlpha (q ^ (1 - (N : ℤ))) b q)
        (pastroBaxterBeta (q ^ (1 - (N : ℤ))) b q) k := by
    rw [baxterNorm_def, baxterNorm_def]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
    rw [truncAlpha, truncBeta, ite_eq_left_iff.mpr (fun h ↦ absurd hjN h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hjN h)]
  rw [hprod, baxterNorm_pastro_eq_pastroNorm (zpow_ne_zero _ hq₀) hb₀ hq₀
    (qPochhammer_ne_zero_of_le (qPochhammer_ne_zero_of_mul_inv_succ hq₀ hb_ext) hk)
    (qPochhammer_ne_zero_of_le (qPochhammer_trunc_div_top_ne_zero hq₀ hb_ext) hk)]

private lemma baxterWeight_trunc_eq_pastroWeight {N : ℕ} {b q : K} (hN : 0 < N) (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb₀ : b ≠ 0)
    (hb_ext : TauCeti.qPochhammer (b * q⁻¹) q (N + 1) ≠ 0) (s : Fin N) :
    baxterWeight (truncP N b q) (truncQ N b q) (truncAlpha N b q) (truncBeta N b q) N (qGrid q s) =
      pastroWeight N b q s := by
  have hbN : TauCeti.qPochhammer b q N ≠ 0 := qPochhammer_ne_zero_of_mul_inv_succ hq₀ hb_ext
  have hbN1 : TauCeti.qPochhammer b q (N - 1) ≠ 0 :=
    qPochhammer_pred_ne_zero_of_mul_inv_succ hq₀ hb_ext
  have hB := truncBaxter_satisfies N b q
  have hh_ne : ∀ k < N, baxterNorm (truncAlpha N b q) (truncBeta N b q) k ≠ 0 := fun k hk ↦ by
    rw [baxterNorm_trunc_eq_pastroNorm hq₀ hb₀ hb_ext hk.le]
    exact pastroNorm_trunc_ne_zero hq₀ hqq hbN1 hk
  have hh_zero : baxterNorm (truncAlpha N b q) (truncBeta N b q) N = 0 := by
    rw [baxterNorm_trunc_eq_pastroNorm hq₀ hb₀ hb_ext le_rfl]
    exact pastroNorm_trunc_eq_zero hN hq₀
  have hx_inj : Function.Injective (qGrid q (N := N)) := qGrid_injective hq₀ hqq
  have hx_root : ∀ t : Fin N, (truncP N b q N).eval (qGrid q t) = 0 := fun t ↦ by
    rw [truncP_eq_pastroPoly hq₀ hqq hb₀ hbN le_rfl]
    exact eval_pastroPoly_trunc_qGrid_eq_zero hq₀ hqq hbN t
  let M : Matrix (Fin N) (Fin N) K := Matrix.of fun n t ↦ (truncP N b q n).eval (qGrid q t)
  let R : Matrix (Fin N) (Fin N) K := Matrix.of fun t m ↦
    baxterWeight (truncP N b q) (truncQ N b q) (truncAlpha N b q) (truncBeta N b q) N (qGrid q t) *
      ((truncQ N b q m).eval (qGrid q t)⁻¹ / baxterNorm (truncAlpha N b q) (truncBeta N b q) m)
  have hMR : M * R = 1 := by
    ext n m
    rw [Matrix.mul_apply, Matrix.one_apply]
    dsimp only [M, R, Matrix.of_apply]
    have hhm : baxterNorm (truncAlpha N b q) (truncBeta N b q) m ≠ 0 := hh_ne m m.isLt
    have hbio := baxter_quadrature_biorthogonality_fin hB hN hh_ne hh_zero hx_inj hx_root n m
    have hsum : ∑ t : Fin N,
          (truncP N b q n).eval (qGrid q t) *
            (baxterWeight (truncP N b q) (truncQ N b q) (truncAlpha N b q) (truncBeta N b q) N
              (qGrid q t) *
              ((truncQ N b q m).eval (qGrid q t)⁻¹ /
                baxterNorm (truncAlpha N b q) (truncBeta N b q) m)) =
        (∑ t : Fin N,
          baxterWeight (truncP N b q) (truncQ N b q) (truncAlpha N b q) (truncBeta N b q) N
            (qGrid q t) *
            (truncP N b q n).eval (qGrid q t) * (truncQ N b q m).eval (qGrid q t)⁻¹) /
          baxterNorm (truncAlpha N b q) (truncBeta N b q) m := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hsum, hbio]
    split_ifs with hnm hval hval
    · rw [hnm, div_self hhm]
    · exact absurd (Fin.ext hnm) hval
    · exact absurd (congrArg Fin.val hval) hnm
    · exact zero_div _
  have hRM : R * M = 1 := mul_eq_one_comm.mp hMR
  let v : Fin N → K := fun t ↦
    baxterWeight (truncP N b q) (truncQ N b q) (truncAlpha N b q) (truncBeta N b q) N (qGrid q t) -
      pastroWeight N b q t
  have hMv : Matrix.mulVec M v = 0 := by
    ext n
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    dsimp only [M, v, Matrix.of_apply]
    have hbio0 := baxter_quadrature_biorthogonality_fin hB hN hh_ne hh_zero hx_inj hx_root
      n ⟨0, hN⟩
    simp only [hB.zero_right, Polynomial.eval_one, mul_one] at hbio0
    have horth := sum_pastroWeight_mul_eval_pastroPoly hN hq₀ hqq hbN n.isLt
    rw [← truncP_eq_pastroPoly hq₀ hqq hb₀ hbN n.isLt.le] at horth
    have hsplit : ∑ t : Fin N, (truncP N b q n).eval (qGrid q t) *
          (baxterWeight (truncP N b q) (truncQ N b q) (truncAlpha N b q) (truncBeta N b q) N
            (qGrid q t) - pastroWeight N b q t) =
        (∑ t : Fin N, baxterWeight (truncP N b q) (truncQ N b q) (truncAlpha N b q)
            (truncBeta N b q) N (qGrid q t) * (truncP N b q n).eval (qGrid q t)) -
          ∑ t : Fin N, pastroWeight N b q t * (truncP N b q n).eval (qGrid q t) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hsplit, hbio0, horth]
    split_ifs with h0
    · rw [h0, baxterNorm_zero, sub_self]
    · exact sub_self 0
  have hv0 : v = 0 := by
    calc
      v = Matrix.mulVec (1 : Matrix (Fin N) (Fin N) K) v := (Matrix.one_mulVec v).symm
      _ = Matrix.mulVec (R * M) v := by rw [hRM]
      _ = Matrix.mulVec R (Matrix.mulVec M v) := (Matrix.mulVec_mulVec v R M).symm
      _ = Matrix.mulVec R 0 := by rw [hMv]
      _ = 0 := Matrix.mulVec_zero R
  exact sub_eq_zero.mp (congr_fun hv0 s)

/-- Identification of the Baxter quadrature weight with the explicit discrete Pastro weight at
every $q$-grid node `qGrid q s`. -/
theorem baxterWeight_pastro_eq_pastroWeight {N : ℕ} {b q : K} (hN : 0 < N) (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb₀ : b ≠ 0)
    (hb_ext : TauCeti.qPochhammer (b * q⁻¹) q (N + 1) ≠ 0) (s : Fin N) :
    baxterWeight (pastroPoly (q ^ (1 - (N : ℤ))) b q)
        (pastroPartnerQ (q ^ (1 - (N : ℤ))) b q)
        (pastroBaxterAlpha (q ^ (1 - (N : ℤ))) b q)
        (pastroBaxterBeta (q ^ (1 - (N : ℤ))) b q) N (qGrid q s) =
      pastroWeight N b q s := by
  have hbN : TauCeti.qPochhammer b q N ≠ 0 := qPochhammer_ne_zero_of_mul_inv_succ hq₀ hb_ext
  have h1 := baxterWeight_trunc_eq_pastroWeight hN hq₀ hqq hb₀ hb_ext s
  rw [baxterWeight_def, truncP_eq_pastroPoly hq₀ hqq hb₀ hbN le_rfl,
    truncQ_eq_pastroPartnerQ hq₀ hqq hb₀ hbN (Nat.sub_lt hN zero_lt_one),
    baxterNorm_trunc_eq_pastroNorm hq₀ hb₀ hb_ext (Nat.sub_le N 1),
    ← baxterNorm_pastro_eq_pastroNorm (zpow_ne_zero _ hq₀) hb₀ hq₀
      (qPochhammer_ne_zero_of_le hbN (Nat.sub_le N 1))
      (qPochhammer_ne_zero_of_le (qPochhammer_trunc_div_top_ne_zero hq₀ hb_ext)
        (Nat.sub_le N 1))] at h1
  rwa [baxterWeight_def]

/-- Discrete biorthogonality of the truncated Pastro polynomials: under $a = q^{1 - N}$ (`0 < N`)
and sharp finite-level non-degeneracy (`q ≠ 0`, `(q; q)_N ≠ 0`, `b ≠ 0`, `(b q⁻¹; q)_{N + 1} ≠ 0`),
the Pastro polynomials $P_n$ and explicit Laurent partners $R_m$ satisfy
$\sum_{s = 0}^{N - 1} w_s P_n(x_s) R_m(x_s) = h_n \delta_{n m}$ on `qGrid q` for all $m, n < N$. -/
theorem pastro_biorthogonality {N : ℕ} {b q : K} (hN : 0 < N) (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb₀ : b ≠ 0)
    (hb_ext : TauCeti.qPochhammer (b * q⁻¹) q (N + 1) ≠ 0)
    {m n : ℕ} (hm : m < N) (hn : n < N) :
    ∑ s : Fin N,
        pastroWeight N b q s *
          (pastroPoly (q ^ (1 - (N : ℤ))) b q n).eval (qGrid q s) *
          evalLaurent (qGrid q s) (pastroPartnerLaurent (q ^ (1 - (N : ℤ))) b q m) =
      if n = m then pastroNorm (q ^ (1 - (N : ℤ))) b q n else 0 := by
  have ha : q ^ (1 - (N : ℤ)) ≠ 0 := zpow_ne_zero _ hq₀
  have hbN : TauCeti.qPochhammer b q N ≠ 0 := qPochhammer_ne_zero_of_mul_inv_succ hq₀ hb_ext
  have hbN1 : TauCeti.qPochhammer b q (N - 1) ≠ 0 :=
    qPochhammer_pred_ne_zero_of_mul_inv_succ hq₀ hb_ext
  have habN : TauCeti.qPochhammer (q ^ (1 - (N : ℤ)) * b⁻¹) q N ≠ 0 :=
    qPochhammer_trunc_ab_ne_zero hq₀ hb₀ hbN
  have hdenR : TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (m : ℤ))) q m ≠ 0 := by
    have h := qPochhammer_inv_mul_zpow_ne_zero hq₀ (mul_ne_zero hb₀ (inv_ne_zero hq₀))
      (qPochhammer_ne_zero_of_le hb_ext (by omega : m ≤ N + 1))
    rwa [mul_inv, inv_inv, mul_assoc, ← zpow_one_add₀ hq₀,
      show (1 : ℤ) + (1 - (m : ℤ)) = 2 - (m : ℤ) by omega] at h
  have hB := truncBaxter_satisfies N b q
  have hh_ne : ∀ k < N, baxterNorm (truncAlpha N b q) (truncBeta N b q) k ≠ 0 := fun k hk ↦ by
    rw [baxterNorm_trunc_eq_pastroNorm hq₀ hb₀ hb_ext hk.le]
    exact pastroNorm_trunc_ne_zero hq₀ hqq hbN1 hk
  have hh_zero : baxterNorm (truncAlpha N b q) (truncBeta N b q) N = 0 := by
    rw [baxterNorm_trunc_eq_pastroNorm hq₀ hb₀ hb_ext le_rfl]
    exact pastroNorm_trunc_eq_zero hN hq₀
  have hbio := baxter_quadrature_biorthogonality hB hN hh_ne hh_zero (qGrid_injective hq₀ hqq)
    (fun s ↦ by
      rw [truncP_eq_pastroPoly hq₀ hqq hb₀ hbN le_rfl]
      exact eval_pastroPoly_trunc_qGrid_eq_zero hq₀ hqq hbN s) hm hn
  rw [baxterNorm_trunc_eq_pastroNorm hq₀ hb₀ hb_ext hn.le] at hbio
  rw [← hbio]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [baxterWeight_trunc_eq_pastroWeight hN hq₀ hqq hb₀ hb_ext s,
    truncP_eq_pastroPoly hq₀ hqq hb₀ hbN hn.le,
    truncQ_eq_pastroPartnerQ hq₀ hqq hb₀ hbN hm,
    evalLaurent_pastroPartnerLaurent_eq_eval_inv_pastroPartnerQ ha hb₀ hq₀
      (qPochhammer_ne_zero_of_le hqq hm) (qPochhammer_ne_zero_of_le hbN hm)
      (qPochhammer_ne_zero_of_le habN hm) hdenR (qGrid_ne_zero hq₀ s)]

/-- Real-line discrete biorthogonality of the truncated Pastro polynomials and explicit Laurent
partners on the finite real $q$-grid `qGrid q : Fin N → ℝ`. -/
theorem pastro_biorthogonality_real {N : ℕ} {b q : ℝ} (hN : 0 < N) (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb₀ : b ≠ 0)
    (hb_ext : TauCeti.qPochhammer (b * q⁻¹) q (N + 1) ≠ 0)
    {m n : ℕ} (hm : m < N) (hn : n < N) :
    ∑ s : Fin N,
        pastroWeight N b q s *
          (pastroPoly (q ^ (1 - (N : ℤ))) b q n).eval (qGrid q s) *
          evalLaurent (qGrid q s) (pastroPartnerLaurent (q ^ (1 - (N : ℤ))) b q m) =
      if n = m then pastroNorm (q ^ (1 - (N : ℤ))) b q n else 0 :=
  pastro_biorthogonality hN hq₀ hqq hb₀ hb_ext hm hn

end DiscreteBiorthogonality

end

end Papers.arxiv_2210_15260

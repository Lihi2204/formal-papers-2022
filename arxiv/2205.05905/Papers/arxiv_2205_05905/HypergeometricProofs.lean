module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun K. Rathie, John M. Campbell,
   "Generalizations and variants of Knuth's old sum", arXiv:2205.05905 (v1),
   https://arxiv.org/abs/2205.05905. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import PaperLib.Analysis.SpecialFunctions.GaussSecond
public import Papers.arxiv_2205_05905.ComplexGammaBinomial

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous

/-!
# Hypergeometric Generalizations of Knuth's Old Sum (`arXiv:2205.05905v1`, §§1–2)

This module formalizes under standard Lean axioms the hypergeometric identities, proofs, and
Section 2 proof-body statement discrepancies from Sections 1 and 2 of Arjun K. Rathie and John M.
Campbell, *Generalizations and variants of Knuth's old sum* (`arXiv:2205.05905v1`). The
Wilf–Zeilberger proof certificates of Remark 1 (`\eqref{mainFnk}`) are formalized in the companion
module `Papers.arxiv_2205_05905.WilfZeilberger`.

## Main declarations

* `Papers.arxiv_2205_05905.reedDawson_knuthOldSum`: Knuth's old sum / Reed Dawson identity over
  any characteristic-zero field `K`.
* `Papers.arxiv_2205_05905.prop1_knuthOldSum_gammaChoose`,
  `Papers.arxiv_2205_05905.prop1_knuthOldSum_gammaChoose_second_proof`,
  `Papers.arxiv_2205_05905.prop1_knuthOldSum_of_norm_lt`,
  `Papers.arxiv_2205_05905.prop1_knuthOldSum_ringChoose`: Proposition 1 in Gamma-binomial,
  bounded-disk, and algebraic `Ring.choose` forms, with both hypergeometric proofs from Section 2.
* `Papers.arxiv_2205_05905.prop2_knuthOldSum_ratio_gammaChoose`,
  `Papers.arxiv_2205_05905.prop2_knuthOldSum_ratio_of_norm_lt`: Proposition 2 and its
  bounded-disk specialization.
* `Papers.arxiv_2205_05905.prop1_prop2_joint_witness`: concrete joint evaluation check on a
  non-degenerate parameter pair (`n = 2, ℓ = 1 / 4`, with `‖ℓ‖ < 1 / 2`).
* `Papers.arxiv_2205_05905.erratum_firstProof_2F1_counterexample`,
  `Papers.arxiv_2205_05905.erratum_secondProof_gamma_counterexample`,
  `Papers.arxiv_2205_05905.prop1_secondProof_repaired_gamma`,
  `Papers.arxiv_2205_05905.prop1_secondProof_repaired_gamma_of_norm_lt`: counterexamples and
  repaired Gamma identities for Section 2 intermediate formulas.

## Source correspondence

* `main.tex`, `\eqref{Knuthold}` (lines 62–68):
  `Papers.arxiv_2205_05905.reedDawson_knuthOldSum`.
* `main.tex`, Proposition 1 (`\label{mainproposition}`,
  `\eqref{mainresult}`, lines 81–90) and First Proof (lines 148–182):
  `Papers.arxiv_2205_05905.prop1_knuthOldSum_gammaChoose`,
  `Papers.arxiv_2205_05905.prop1_knuthOldSum_of_norm_lt`,
  `Papers.arxiv_2205_05905.prop1_knuthOldSum_ringChoose`.
* `main.tex`, Second Proof of Proposition 1 (lines 202–231):
  `Papers.arxiv_2205_05905.prop1_knuthOldSum_gammaChoose_second_proof`,
  `Papers.arxiv_2205_05905.prop1_secondProof_repaired_gamma`,
  `Papers.arxiv_2205_05905.prop1_secondProof_repaired_gamma_of_norm_lt`.
* `main.tex`, Proposition 2 (`\label{202204161258AM1A}`, lines
  92–102 & 235–243): `Papers.arxiv_2205_05905.prop2_knuthOldSum_ratio_gammaChoose`,
  `Papers.arxiv_2205_05905.prop2_knuthOldSum_ratio_of_norm_lt`.

## Formalization Notes

Two proof-body statement discrepancies in Section 2 of `main.tex`
(neither affecting the main Proposition 1 or Proposition 2 statements) are recorded with explicit
counterexamples and repaired formulas:

1. **First Proof (`main.tex`, lines 166–181)**: line 166 reverses "odd/even `n`", and lines 176–180
   print `₂F₁(-2n, a; 2a + 1; 2) = 0` in place of `₂F₁(-(2n + 1), a; 2a; 2) = 0`
   (`Papers.arxiv_2205_05905.erratum_firstProof_2F1_counterexample`).
2. **Second Proof (`main.tex`, lines 226–230)**: the displayed simplification after applying
   `\eqref{Gausssecond}` omits `(-1)^n`, replaces `Γ(n + ℓ + 1 / 2) * Γ(1 / 2 - n - ℓ)` by
   `Γ(1 / 2 - n)`, and writes `+n / 2` in place of `-n / 2` inside `Γ(-n / 2 - ℓ + 1 / 2)`
   (`Papers.arxiv_2205_05905.erratum_secondProof_gamma_counterexample` and
   `Papers.arxiv_2205_05905.prop1_secondProof_repaired_gamma`).
-/

public section

namespace Papers.arxiv_2205_05905

open Finset Hypergeometric Polynomial
open scoped Nat

/-! ### Non-pole and Pochhammer helper lemmas -/

private lemma two_mul_add_one_ne_neg_nat_of_norm_lt {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 2) (m : ℕ) :
    2 * ℓ + 1 ≠ -(m : ℂ) := by
  intro hm
  have h1 : ‖(1 : ℂ) + (m : ℂ)‖ ≤ 2 * ‖ℓ‖ := by
    have heq : (1 : ℂ) + (m : ℂ) = -(2 * ℓ) := by linear_combination hm
    rw [heq, norm_neg, norm_mul, Complex.norm_ofNat]
  have hre : (1 : ℝ) + (m : ℝ) ≤ ‖(1 : ℂ) + (m : ℂ)‖ := by
    simpa using Complex.re_le_norm ((1 : ℂ) + (m : ℂ))
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma two_mul_sub_one_ne_nat_of_norm_lt {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 2) (m : ℕ) :
    2 * ℓ - 1 ≠ (m : ℂ) := by
  intro hm
  have h1 : ‖(1 : ℂ) + (m : ℂ)‖ ≤ 2 * ‖ℓ‖ := by
    have heq : (1 : ℂ) + (m : ℂ) = 2 * ℓ := by linear_combination -hm
    rw [heq, norm_mul, Complex.norm_ofNat]
  have hre : (1 : ℝ) + (m : ℝ) ≤ ‖(1 : ℂ) + (m : ℂ)‖ := by
    simpa using Complex.re_le_norm ((1 : ℂ) + (m : ℂ))
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma add_one_ne_neg_nat {ℓ : ℂ} (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) (m : ℕ) :
    ℓ + 1 ≠ -(m : ℂ) := fun h ↦
  hℓ (2 * m + 1) (by push_cast; linear_combination 2 * h)

private lemma nat_add_add_one_ne_neg_nat {ℓ : ℂ} (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) (n m : ℕ) :
    (n : ℂ) + ℓ + 1 ≠ -(m : ℂ) := fun h ↦
  add_one_ne_neg_nat hℓ (n + m) (by push_cast; linear_combination h)

private lemma nat_add_two_mul_add_one_ne_neg_nat {ℓ : ℂ} (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ))
    (n m : ℕ) : (n : ℂ) + 2 * ℓ + 1 ≠ -(m : ℂ) := fun h ↦
  hℓ (n + m) (by push_cast; linear_combination h)

private lemma ascPochhammer_eval_ne_zero_of_ne_neg_nat {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ))
    (k : ℕ) : (ascPochhammer ℂ k).eval z ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨m, _, hm⟩
  exact hz m (by linear_combination hm)

private lemma ascPochhammer_two_mul_add_one_ne_zero {ℓ : ℂ} (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ))
    (n : ℕ) : (ascPochhammer ℂ n).eval (2 * ℓ + 1) ≠ 0 :=
  ascPochhammer_eval_ne_zero_of_ne_neg_nat hℓ n

private lemma ascPochhammer_half_sub_nat_ne_zero (n : ℕ) {ℓ : ℂ}
    (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) :
    (ascPochhammer ℂ n).eval (1 / 2 - (n : ℂ) - ℓ) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hkn⟩
  exact hℓ (2 * (n - k) - 2) (by
    have h2 : (2 * (n - k) - 2) + 2 = 2 * (n - k) := by omega
    have hcast : ((2 * (n - k) - 2 : ℕ) : ℂ) + 2 = 2 * ((n : ℂ) - (k : ℂ)) := by
      have hc : (((2 * (n - k) - 2) + 2 : ℕ) : ℂ) = ((2 * (n - k) : ℕ) : ℂ) :=
        congrArg Nat.cast h2
      rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hk.le] at hc
      exact hc
    linear_combination -2 * hkn + hcast)

private lemma prop1_summand_eq_pochhammer {n k : ℕ} (hkn : k ≤ n) {ℓ : ℂ}
    (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) :
    (-1 / 2 : ℂ) ^ k * gammaChoose ((n : ℂ) + ℓ) ((k : ℂ) + ℓ) *
        gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) =
      gammaChoose ((n : ℂ) + ℓ) ℓ *
        ((k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (-(n : ℂ)) *
          (ascPochhammer ℂ k).eval (ℓ + 1 / 2) *
          ((ascPochhammer ℂ k).eval (2 * ℓ + 1))⁻¹) *
        (2 : ℂ) ^ k := by
  have hℓ1 : ∀ m : ℕ, ℓ + 1 ≠ -(m : ℂ) := add_one_ne_neg_nat hℓ
  have hGℓ : Complex.Gamma (ℓ + 1) ≠ 0 := Complex.Gamma_ne_zero hℓ1
  have hGkℓ : Complex.Gamma ((k : ℂ) + ℓ + 1) =
      (ascPochhammer ℂ k).eval (ℓ + 1) * Complex.Gamma (ℓ + 1) := by
    have h := Complex.Gamma_add_nat_div_Gamma_eq (n := k) (ℓ + 1) hℓ1
    rw [show ℓ + 1 + (k : ℂ) = (k : ℂ) + ℓ + 1 by ring] at h
    exact (div_eq_iff hGℓ).1 h
  have hpoch1 : (ascPochhammer ℂ k).eval (ℓ + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_ne_neg_nat hℓ1 k
  have hpoch2 : (ascPochhammer ℂ k).eval (2 * ℓ + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_ne_neg_nat hℓ k
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hneg : (ascPochhammer ℂ k).eval (-(n : ℂ)) =
      (-1 : ℂ) ^ k * ((n ! : ℂ) / ((n - k)! : ℂ)) := by
    have h := (div_eq_iff hk_ne).1 (ascPochhammer_eval_neg_natCast_div_factorial (K := ℂ) n k)
    have hfac : (n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) = (n ! : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    rw [h, ← hfac]
    field_simp [hk_ne, hnk_ne]
  have hlhs_binom : gammaChoose ((n : ℂ) + ℓ) ((k : ℂ) + ℓ) =
      gammaChoose ((n : ℂ) + ℓ) ℓ * (n ! : ℂ) /
        ((ascPochhammer ℂ k).eval (ℓ + 1) * ((n - k)! : ℂ)) := by
    rw [gammaChoose_def, gammaChoose_def,
      show (n : ℂ) + ℓ - ((k : ℂ) + ℓ) + 1 = ((n - k : ℕ) : ℂ) + 1 by
        rw [Nat.cast_sub hkn]; ring,
      show (n : ℂ) + ℓ - ℓ + 1 = (n : ℂ) + 1 by ring,
      Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial, hGkℓ]
    field_simp [hGℓ, hpoch1, hnk_ne, hn_ne]
  rw [hlhs_binom, gammaChoose_two_mul_add_two_mul k hℓ, hneg,
    show (-1 / 2 : ℂ) ^ k = (-1 : ℂ) ^ k / (2 : ℂ) ^ k by rw [div_pow],
    show (2 : ℂ) ^ (2 * k) = (2 : ℂ) ^ k * (2 : ℂ) ^ k by rw [← pow_add, two_mul]]
  have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  field_simp [hpoch1, hpoch2, hk_ne, hnk_ne, h2k]

private lemma prop1_even_rhs_absorption (m : ℕ) {ℓ : ℂ} (hℓ : ∀ k : ℕ, ℓ + 1 ≠ -(k : ℂ)) :
    gammaChoose (2 * (m : ℂ) + ℓ) ℓ *
        ((ascPochhammer ℂ m).eval (1 / 2) / (ascPochhammer ℂ m).eval (ℓ + 1)) =
      (2⁻¹ : ℂ) ^ (2 * m) * gammaChoose (2 * (m : ℂ) + ℓ) (m : ℂ) := by
  have hGℓ : Complex.Gamma (ℓ + 1) ≠ 0 := Complex.Gamma_ne_zero hℓ
  have hGmℓ : Complex.Gamma ((m : ℂ) + ℓ + 1) =
      (ascPochhammer ℂ m).eval (ℓ + 1) * Complex.Gamma (ℓ + 1) := by
    have h := Complex.Gamma_add_nat_div_Gamma_eq (n := m) (ℓ + 1) hℓ
    rw [show ℓ + 1 + (m : ℂ) = (m : ℂ) + ℓ + 1 by ring] at h
    exact (div_eq_iff hGℓ).1 h
  have hpoch1 : (ascPochhammer ℂ m).eval (ℓ + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_ne_neg_nat hℓ m
  have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2m_ne : ((2 * m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
  have h2pow : (2 : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero (2 * m) two_ne_zero
  have hfac2m : ((2 * m)! : ℂ) =
      (2 : ℂ) ^ (2 * m) * (ascPochhammer ℂ m).eval (1 / 2) * (m ! : ℂ) := by
    simpa only [mul_zero, zero_add, ascPochhammer_eval_one] using
      ascPochhammer_two_mul_add_one (K := ℂ) m 0
  have hhalf_ne : (ascPochhammer ℂ m).eval (1 / 2) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (hfac2m ▸ h2m_ne))
  rw [gammaChoose_def, gammaChoose_def,
    show 2 * (m : ℂ) + ℓ - ℓ + 1 = ((2 * m : ℕ) : ℂ) + 1 by push_cast; ring,
    show 2 * (m : ℂ) + ℓ - (m : ℂ) + 1 = (m : ℂ) + ℓ + 1 by ring,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial, hGmℓ, inv_pow, hfac2m]
  field_simp [hGℓ, hpoch1, hm_ne, h2pow, hhalf_ne]

/-! ### 1. Proposition 1 (First Proof) and Bounded-Disk Specialization -/

/-- **Proposition 1 of Rathie–Campbell (`arXiv:2205.05905v1`, `\eqref{mainresult}`) — First
Proof**: for every `n : ℕ` and `ℓ : ℂ` with `2 * ℓ + 1 ∉ -ℕ`,
`∑_{k=0}^n (-1/2)^k * (n + ℓ choose k + ℓ) * (2k + 2ℓ choose k)` equals
`(n + ℓ choose n / 2) / 2 ^ n` when `n` is even and `0` when `n` is odd. -/
theorem prop1_knuthOldSum_gammaChoose (n : ℕ) {ℓ : ℂ} (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ range (n + 1),
        (-1 / 2 : ℂ) ^ k * gammaChoose ((n : ℂ) + ℓ) ((k : ℂ) + ℓ) *
          gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) =
      if Even n then
        gammaChoose ((n : ℂ) + ℓ) ((n / 2 : ℕ) : ℂ) / (2 : ℂ) ^ n
      else 0 := by
  have hsum :
      ∑ k ∈ range (n + 1),
          (-1 / 2 : ℂ) ^ k * gammaChoose ((n : ℂ) + ℓ) ((k : ℂ) + ℓ) *
            gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) =
        gammaChoose ((n : ℂ) + ℓ) ℓ *
          ordinaryHypergeometric (-(n : ℂ)) (ℓ + 1 / 2) (2 * ℓ + 1) (2 : ℂ) := by
    rw [ordinaryHypergeometric_neg_natCast_eq_sum, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [prop1_summand_eq_pochhammer (Nat.lt_succ_iff.mp (mem_range.mp hk)) hℓ]
    simp only [ordinaryHypergeometricCoefficient]; ring
  rw [hsum]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hev : Even (2 * m) := even_two_mul m
    have hc : (ascPochhammer ℂ (2 * m)).eval (2 * (ℓ + 1 / 2)) ≠ 0 := by
      simpa only [show 2 * (ℓ + 1 / 2) = 2 * ℓ + 1 by ring] using
        ascPochhammer_two_mul_add_one_ne_zero hℓ (2 * m)
    have hgs := ordinaryHypergeometric_neg_two_mul_two (K := ℂ) m (ℓ + 1 / 2) hc
    rw [show 2 * (ℓ + 1 / 2) = 2 * ℓ + 1 by ring,
      show ℓ + 1 / 2 + 1 / 2 = ℓ + 1 by ring] at hgs
    rw [ite_eq_left_iff.mpr fun h ↦ (h hev).elim, Nat.mul_div_right m two_pos, hgs,
      show ((2 * m : ℕ) : ℂ) = 2 * (m : ℂ) by push_cast; ring,
      prop1_even_rhs_absorption m (add_one_ne_neg_nat hℓ),
      inv_pow, inv_mul_eq_div, mul_comm]
  · have hodd : ¬Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    have hc : (ascPochhammer ℂ (2 * m + 1)).eval (2 * (ℓ + 1 / 2)) ≠ 0 := by
      simpa only [show 2 * (ℓ + 1 / 2) = 2 * ℓ + 1 by ring] using
        ascPochhammer_two_mul_add_one_ne_zero hℓ (2 * m + 1)
    have hgs := ordinaryHypergeometric_neg_two_mul_add_one_two (K := ℂ) m (ℓ + 1 / 2) hc
    rw [show 2 * (ℓ + 1 / 2) = 2 * ℓ + 1 by ring] at hgs
    rw [ite_eq_right_iff.mpr fun h ↦ (hodd h).elim, hgs, mul_zero]

/-- Bounded-disk specialization of Proposition 1 (`‖ℓ‖ < 1 / 2`). -/
theorem prop1_knuthOldSum_of_norm_lt (n : ℕ) {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 2) :
    ∑ k ∈ range (n + 1),
        (-1 / 2 : ℂ) ^ k * gammaChoose ((n : ℂ) + ℓ) ((k : ℂ) + ℓ) *
          gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) =
      if Even n then
        gammaChoose ((n : ℂ) + ℓ) ((n / 2 : ℕ) : ℂ) / (2 : ℂ) ^ n
      else 0 :=
  prop1_knuthOldSum_gammaChoose n (two_mul_add_one_ne_neg_nat_of_norm_lt hℓ)

/-! ### 2. Algebraic `Ring.choose` Generalization and Knuth's Old Sum over General Fields -/

private lemma eval_map_ringChoose_poly {F : Type*} [Field F] [CharZero F] (n : ℕ) (x : F) :
    ((∑ k ∈ range (n + 1),
        C ((-1 / 2 : ℚ) ^ k) * Ring.choose (C (n : ℚ) + X) (n - k) *
          Ring.choose (C (2 * (k : ℚ)) + C 2 * X) k : ℚ[X]).map (algebraMap ℚ F)).eval x =
      ∑ k ∈ range (n + 1),
        (-1 / 2 : F) ^ k * Ring.choose ((n : F) + x) (n - k) *
          Ring.choose (2 * (k : F) + 2 * x) k := by
  rw [eval_map_algebraMap, map_sum]; refine sum_congr rfl fun k _ ↦ ?_
  have h1 := Ring.map_choose (aeval x) (C (n : ℚ) + X : ℚ[X]) (n - k)
  have h2 := Ring.map_choose (aeval x) (C (2 * (k : ℚ)) + C 2 * X : ℚ[X]) k
  simp only [map_add, map_mul, aeval_C, aeval_X, eq_ratCast, Rat.cast_natCast,
    Rat.cast_ofNat] at h1 h2
  simp only [map_mul, aeval_C, eq_ratCast, Rat.cast_pow, Rat.cast_div, Rat.cast_neg, Rat.cast_one,
    Rat.cast_ofNat]
  rw [h1, h2]

private lemma eval_map_ringChoose_rhs {F : Type*} [Field F] [CharZero F] (n : ℕ) (x : F) :
    ((if Even n then C ((2 : ℚ) ^ n)⁻¹ * Ring.choose (C (n : ℚ) + X) (n / 2) else 0 : ℚ[X]).map
        (algebraMap ℚ F)).eval x =
      if Even n then Ring.choose ((n : F) + x) (n / 2) / (2 : F) ^ n else 0 := by
  rw [eval_map_algebraMap]
  split_ifs
  · have h1 := Ring.map_choose (aeval x) (C (n : ℚ) + X : ℚ[X]) (n / 2)
    simp only [map_add, aeval_C, aeval_X, eq_ratCast, Rat.cast_natCast] at h1
    simp only [map_mul, aeval_C, eq_ratCast, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat]
    rw [h1, div_eq_inv_mul]
  · exact map_zero (aeval x)

/-- **Algebraic `Ring.choose` generalization of Proposition 1 (`\eqref{mainresult}`)**: over any
characteristic-zero field `K` and for *every* `ℓ : K` (with no pole restriction),
`∑_{k=0}^n (-1/2)^k * Ring.choose (n + ℓ) (n - k) * Ring.choose (2k + 2ℓ) k` equals
`Ring.choose (n + ℓ) (n / 2) / 2 ^ n` when `n` is even and `0` when `n` is odd. -/
theorem prop1_knuthOldSum_ringChoose {K : Type*} [Field K] [CharZero K] (n : ℕ) (ℓ : K) :
    ∑ k ∈ range (n + 1),
        (-1 / 2 : K) ^ k * Ring.choose ((n : K) + ℓ) (n - k) *
          Ring.choose (2 * (k : K) + 2 * ℓ) k =
      if Even n then Ring.choose ((n : K) + ℓ) (n / 2) / (2 : K) ^ n else 0 := by
  let Pℚ : ℚ[X] := ∑ k ∈ range (n + 1),
    C ((-1 / 2 : ℚ) ^ k) * Ring.choose (C (n : ℚ) + X) (n - k) *
      Ring.choose (C (2 * (k : ℚ)) + C 2 * X) k
  let Qℚ : ℚ[X] :=
    if Even n then C ((2 : ℚ) ^ n)⁻¹ * Ring.choose (C (n : ℚ) + X) (n / 2) else 0
  have hPQ : Pℚ = Qℚ := by
    refine Polynomial.eq_of_infinite_eval_eq Pℚ Qℚ ?_
    refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ ↦ (j : ℚ)) Nat.cast_injective
      fun j ↦ ?_
    rw [Set.mem_ofPred_eq]
    have hj : ∀ m : ℕ, 2 * (j : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
      have h0 : 2 * j + 1 + m = 0 := by
        exact_mod_cast (by push_cast; linear_combination hm : ((2 * j + 1 + m : ℕ) : ℂ) = 0)
      omega
    have hC : (Pℚ.map (algebraMap ℚ ℂ)).eval (j : ℂ) = (Qℚ.map (algebraMap ℚ ℂ)).eval (j : ℂ) := by
      rw [eval_map_ringChoose_poly (F := ℂ) n (j : ℂ), eval_map_ringChoose_rhs (F := ℂ) n (j : ℂ)]
      have hsum_eq :
          (∑ k ∈ range (n + 1), (-1 / 2 : ℂ) ^ k * Ring.choose ((n : ℂ) + (j : ℂ)) (n - k) *
              Ring.choose (2 * (k : ℂ) + 2 * (j : ℂ)) k) =
            ∑ k ∈ range (n + 1), (-1 / 2 : ℂ) ^ k *
              gammaChoose ((n : ℂ) + (j : ℂ)) ((k : ℂ) + (j : ℂ)) *
              gammaChoose (2 * (k : ℂ) + 2 * (j : ℂ)) (k : ℂ) :=
        sum_congr rfl fun k hk ↦ by
          rw [gammaChoose_add_natCast_eq_ringChoose (Nat.lt_succ_iff.mp (mem_range.mp hk))
              (add_one_ne_neg_nat hj),
            show 2 * (k : ℂ) + 2 * (j : ℂ) = ((2 * k : ℕ) : ℂ) + 2 * (j : ℂ) by push_cast; ring,
            gammaChoose_natCast_right_eq_ringChoose
              (nat_add_two_mul_add_one_ne_neg_nat hj (2 * k)) k]
      rw [hsum_eq, prop1_knuthOldSum_gammaChoose n hj]
      split_ifs
      · rw [gammaChoose_natCast_right_eq_ringChoose
          (nat_add_add_one_ne_neg_nat hj n) (n / 2)]
      · rfl
    have hmap : ∀ R : ℚ[X], (R.map (algebraMap ℚ ℂ)).eval (j : ℂ) =
        algebraMap ℚ ℂ (R.eval (j : ℚ)) := fun R ↦ by
      rw [show (j : ℂ) = algebraMap ℚ ℂ (j : ℚ) by simp, eval_map, eval₂_at_apply]
    rw [hmap Pℚ, hmap Qℚ] at hC
    exact RingHom.injective (algebraMap ℚ ℂ) hC
  have hK : (Pℚ.map (algebraMap ℚ K)).eval ℓ = (Qℚ.map (algebraMap ℚ K)).eval ℓ := by rw [hPQ]
  rwa [eval_map_ringChoose_poly (F := K) n ℓ, eval_map_ringChoose_rhs (F := K) n ℓ] at hK

/-- **Knuth's old sum / Reed Dawson identity (`\eqref{Knuthold}`)**: over any characteristic-zero
field `K`, `∑_{k=0}^n (-1 / 2) ^ k * (n choose k) * (2k choose k)` equals
`2⁻¹ ^ n * (n choose n / 2)` when `n` is even and `0` when `n` is odd. -/
theorem reedDawson_knuthOldSum {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 / 2 : K) ^ k * (n.choose k : K) * ((2 * k).choose k : K) =
      if Even n then (2 : K)⁻¹ ^ n * (n.choose (n / 2) : K) else 0 := by
  have h := prop1_knuthOldSum_ringChoose (K := K) n 0
  simp only [add_zero, mul_zero] at h
  have hsum :
      (∑ k ∈ range (n + 1), (-1 / 2 : K) ^ k * (n.choose k : K) * ((2 * k).choose k : K)) =
        ∑ k ∈ range (n + 1),
          (-1 / 2 : K) ^ k * Ring.choose (n : K) (n - k) * Ring.choose (2 * (k : K)) k := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [Ring.choose_natCast, Nat.choose_symm hkn,
      show (2 * (k : K)) = ((2 * k : ℕ) : K) by push_cast; ring, Ring.choose_natCast]
  rw [hsum, h]
  split_ifs
  · rw [Ring.choose_natCast, inv_pow, div_eq_inv_mul]
  · rfl

/-! ### 3. Second Proof of Proposition 1 and Repaired Gamma Formula -/

private lemma complex_gamma_duplication_odd (z : ℂ) :
    Complex.Gamma (2 * z + 1) =
      (2 : ℂ) ^ (2 * z) / (Real.sqrt Real.pi : ℂ) *
        Complex.Gamma (z + 1 / 2) * Complex.Gamma (z + 1) := by
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2p : (2 : ℂ) ^ (2 * z) ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; norm_num
  have hd := Complex.Gamma_mul_Gamma_add_half (z + 1 / 2)
  rw [show z + 1 / 2 + 1 / 2 = z + 1 by ring, show 2 * (z + 1 / 2) = 2 * z + 1 by ring,
    show 1 - (2 * z + 1) = -(2 * z) by ring, Complex.cpow_neg] at hd
  apply mul_left_cancel₀ hsqrt_ne; apply mul_left_cancel₀ h2p
  calc (2 : ℂ) ^ (2 * z) * ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (2 * z + 1))
      = (2 : ℂ) ^ (2 * z) *
          (Complex.Gamma (2 * z + 1) * ((2 : ℂ) ^ (2 * z) * ((2 : ℂ) ^ (2 * z))⁻¹) *
            (Real.sqrt Real.pi : ℂ)) := by rw [mul_inv_cancel₀ h2p, mul_one]; ring
    _ = (2 : ℂ) ^ (2 * z) * ((2 : ℂ) ^ (2 * z) *
          (Complex.Gamma (2 * z + 1) * ((2 : ℂ) ^ (2 * z))⁻¹ * (Real.sqrt Real.pi : ℂ))) := by
        ring
    _ = (2 : ℂ) ^ (2 * z) * ((2 : ℂ) ^ (2 * z) *
          (Complex.Gamma (z + 1 / 2) * Complex.Gamma (z + 1))) := by rw [← hd]
    _ = _ := by field_simp [hsqrt_ne]

private lemma pochhammer_gamma_step {n k : ℕ} (hkn : k ≤ n) {w : ℂ}
    (hw : ∀ m : ℕ, ((n - k : ℕ) : ℂ) + w ≠ -(m : ℂ)) :
    Complex.Gamma ((n : ℂ) + w) =
      (ascPochhammer ℂ k).eval (((n - k : ℕ) : ℂ) + w) *
        Complex.Gamma (((n - k : ℕ) : ℂ) + w) ∧
      (ascPochhammer ℂ k).eval (1 - (n : ℂ) - w) =
        (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (((n - k : ℕ) : ℂ) + w) := by
  have hG_ne : Complex.Gamma (((n - k : ℕ) : ℂ) + w) ≠ 0 := Complex.Gamma_ne_zero hw
  have h1 := Complex.Gamma_add_nat_div_Gamma_eq (n := k) (((n - k : ℕ) : ℂ) + w) hw
  rw [show ((n - k : ℕ) : ℂ) + w + (k : ℂ) = (n : ℂ) + w by rw [Nat.cast_sub hkn]; ring] at h1
  have h2 := ascPochhammer_eval_one_sub_sub_nat (R := ℂ) k (((n - k : ℕ) : ℂ) + w)
  rw [show 1 - (((n - k : ℕ) : ℂ) + w) - (k : ℂ) = 1 - (n : ℂ) - w by
    rw [Nat.cast_sub hkn]; ring] at h2
  exact ⟨(div_eq_iff hG_ne).1 h1, h2⟩

private lemma secondProof_prefactor_mul_hypergeom (n : ℕ) {ℓ : ℂ}
    (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ range (n + 1),
        (-1 / 2 : ℂ) ^ k * gammaChoose ((n : ℂ) + ℓ) ((k : ℂ) + ℓ) *
          gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) =
      ((-1 : ℂ) ^ n * (2 : ℂ) ^ ((n : ℂ) + 2 * ℓ) * Complex.Gamma ((n : ℂ) + ℓ + 1 / 2) *
          Complex.Gamma ((n : ℂ) + ℓ + 1) /
          ((Real.sqrt Real.pi : ℂ) * Complex.Gamma ((n : ℂ) + 1) *
            Complex.Gamma ((n : ℂ) + 2 * ℓ + 1))) *
        ordinaryHypergeometric (-(n : ℂ)) (-(n : ℂ) - 2 * ℓ)
          (1 / 2 - (n : ℂ) - ℓ) (1 / 2 : ℂ) := by
  rw [← sum_range_reflect, ordinaryHypergeometric_neg_natCast_eq_sum_ascPochhammer, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hG_nkℓ_ne : Complex.Gamma (((n - k : ℕ) : ℂ) + ℓ + 1) ≠ 0 :=
    Complex.Gamma_ne_zero (nat_add_add_one_ne_neg_nat hℓ (n - k))
  obtain ⟨hstep1, _⟩ := pochhammer_gamma_step hkn (w := ℓ + 1)
    (fun m hm ↦ nat_add_add_one_ne_neg_nat hℓ (n - k) m (by linear_combination hm))
  have hdup : Complex.Gamma (2 * ((n - k : ℕ) : ℂ) + 2 * ℓ + 1) =
      (2 : ℂ) ^ (2 * ((n - k : ℕ) : ℂ) + 2 * ℓ) / (Real.sqrt Real.pi : ℂ) *
        Complex.Gamma (((n - k : ℕ) : ℂ) + ℓ + 1 / 2) *
        Complex.Gamma (((n - k : ℕ) : ℂ) + ℓ + 1) := by
    simpa only [mul_add] using complex_gamma_duplication_odd (((n - k : ℕ) : ℂ) + ℓ)
  obtain ⟨hstep_half, href_half⟩ := pochhammer_gamma_step hkn (w := ℓ + 1 / 2)
    (fun m hm ↦ hℓ (2 * (n - k) + 2 * m) (by push_cast; linear_combination 2 * hm))
  have hG_nk2ℓ_ne : Complex.Gamma (((n - k : ℕ) : ℂ) + 2 * ℓ + 1) ≠ 0 :=
    Complex.Gamma_ne_zero (nat_add_two_mul_add_one_ne_neg_nat hℓ (n - k))
  obtain ⟨hstep_2ℓ, href_2ℓ⟩ := pochhammer_gamma_step hkn (w := 2 * ℓ + 1)
    (fun m hm ↦ nat_add_two_mul_add_one_ne_neg_nat hℓ (n - k) m (by linear_combination hm))
  rw [show (n : ℂ) + (ℓ + 1) = (n : ℂ) + ℓ + 1 by ring,
    show ((n - k : ℕ) : ℂ) + (ℓ + 1) = ((n - k : ℕ) : ℂ) + ℓ + 1 by ring] at hstep1
  rw [show (n : ℂ) + (ℓ + 1 / 2) = (n : ℂ) + ℓ + 1 / 2 by ring,
    show ((n - k : ℕ) : ℂ) + (ℓ + 1 / 2) = ((n - k : ℕ) : ℂ) + ℓ + 1 / 2 by ring] at hstep_half
  rw [show 1 - (n : ℂ) - (ℓ + 1 / 2) = 1 / 2 - (n : ℂ) - ℓ by ring,
    show ((n - k : ℕ) : ℂ) + (ℓ + 1 / 2) = ((n - k : ℕ) : ℂ) + ℓ + 1 / 2 by ring] at href_half
  rw [show (n : ℂ) + (2 * ℓ + 1) = (n : ℂ) + 2 * ℓ + 1 by ring,
    show ((n - k : ℕ) : ℂ) + (2 * ℓ + 1) = ((n - k : ℕ) : ℂ) + 2 * ℓ + 1 by ring] at hstep_2ℓ
  rw [show 1 - (n : ℂ) - (2 * ℓ + 1) = -(n : ℂ) - 2 * ℓ by ring,
    show ((n - k : ℕ) : ℂ) + (2 * ℓ + 1) = ((n - k : ℕ) : ℂ) + 2 * ℓ + 1 by ring] at href_2ℓ
  have hneg_n : (ascPochhammer ℂ k).eval (-(n : ℂ)) =
      (-1 : ℂ) ^ k * ((n ! : ℂ) / ((n - k)! : ℂ)) := by
    have h := (div_eq_iff hk_ne).1 (ascPochhammer_eval_neg_natCast_div_factorial (K := ℂ) n k)
    have hfac : (n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) = (n ! : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    rw [h, ← hfac]; field_simp [hk_ne, hnk_ne]
  have hcpow : (-1 / 2 : ℂ) ^ (n - k) * (2 : ℂ) ^ (2 * ((n - k : ℕ) : ℂ) + 2 * ℓ) =
      (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ ((n : ℂ) + 2 * ℓ) * (1 / 2 : ℂ) ^ k := by
    rw [show (-1 / 2 : ℂ) ^ (n - k) = (-1 : ℂ) ^ (n - k) * ((2 : ℂ) ^ (n - k))⁻¹ by
        rw [div_eq_mul_inv, mul_pow, inv_pow],
      show 2 * ((n - k : ℕ) : ℂ) + 2 * ℓ = ((n - k : ℕ) : ℂ) + ((n : ℂ) + 2 * ℓ) - (k : ℂ) by
        rw [Nat.cast_sub hkn]; ring,
      Complex.cpow_sub _ _ h2_ne, Complex.cpow_add _ _ h2_ne, Complex.cpow_natCast,
      Complex.cpow_natCast, one_div, inv_pow, div_eq_mul_inv]
    field_simp [pow_ne_zero (n - k) h2_ne]
  have hkk : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hsign : (-1 : ℂ) ^ n * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k * (-1 : ℂ) ^ k) =
      (-1 : ℂ) ^ (n - k) := by
    conv_lhs => rw [hkk, one_mul, ← Nat.sub_add_cancel hkn, pow_add, mul_assoc, hkk, mul_one]
  rw [Nat.add_sub_cancel, gammaChoose_def ((n : ℂ) + ℓ),
    gammaChoose_def (2 * _ + 2 * ℓ),
    show (n : ℂ) + ℓ - (((n - k : ℕ) : ℂ) + ℓ) + 1 = (k : ℂ) + 1 by rw [Nat.cast_sub hkn]; ring,
    show 2 * ((n - k : ℕ) : ℂ) + 2 * ℓ - ((n - k : ℕ) : ℂ) + 1 =
      ((n - k : ℕ) : ℂ) + 2 * ℓ + 1 by ring,
    hdup, hstep1, hstep_half, hstep_2ℓ, href_half, href_2ℓ, hneg_n,
    Complex.Gamma_nat_eq_factorial k, Complex.Gamma_nat_eq_factorial (n - k),
    Complex.Gamma_nat_eq_factorial n]
  have hp2 : (ascPochhammer ℂ k).eval (((n - k : ℕ) : ℂ) + ℓ + 1 / 2) ≠ 0 :=
    left_ne_zero_of_mul (hstep_half ▸ Complex.Gamma_ne_zero fun m hm ↦
      hℓ (2 * n + 2 * m) (by push_cast; linear_combination 2 * hm))
  have hp3 : (ascPochhammer ℂ k).eval (((n - k : ℕ) : ℂ) + 2 * ℓ + 1) ≠ 0 :=
    left_ne_zero_of_mul (hstep_2ℓ ▸ Complex.Gamma_ne_zero (nat_add_two_mul_add_one_ne_neg_nat hℓ n))
  have hneg1_ne : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  calc _ = ((-1 / 2 : ℂ) ^ (n - k) * (2 : ℂ) ^ (2 * ((n - k : ℕ) : ℂ) + 2 * ℓ)) *
          ((ascPochhammer ℂ k).eval (((n - k : ℕ) : ℂ) + ℓ + 1) *
            Complex.Gamma (((n - k : ℕ) : ℂ) + ℓ + 1 / 2) *
            Complex.Gamma (((n - k : ℕ) : ℂ) + ℓ + 1)) /
          ((Real.sqrt Real.pi : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) *
            Complex.Gamma (((n - k : ℕ) : ℂ) + 2 * ℓ + 1)) := by
          field_simp [hG_nkℓ_ne, hk_ne, hsqrt_ne, hnk_ne, hG_nk2ℓ_ne]
    _ = (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ ((n : ℂ) + 2 * ℓ) * (1 / 2 : ℂ) ^ k *
          ((ascPochhammer ℂ k).eval (((n - k : ℕ) : ℂ) + ℓ + 1) *
            Complex.Gamma (((n - k : ℕ) : ℂ) + ℓ + 1 / 2) *
            Complex.Gamma (((n - k : ℕ) : ℂ) + ℓ + 1)) /
          ((Real.sqrt Real.pi : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) *
            Complex.Gamma (((n - k : ℕ) : ℂ) + 2 * ℓ + 1)) := by rw [hcpow]
    _ = _ := by
          rw [← hsign]; simp only [div_eq_mul_inv, mul_inv_rev]
          calc _ = (-1 : ℂ) ^ n * (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * ((-1 : ℂ) ^ k)⁻¹) *
                  (2 : ℂ) ^ ((n : ℂ) + 2 * ℓ) * (1 / 2 : ℂ) ^ k *
                  (ascPochhammer ℂ k).eval (((n - k : ℕ) : ℂ) + ℓ + 1) *
                  Complex.Gamma (((n - k : ℕ) : ℂ) + ℓ + 1 / 2) *
                  Complex.Gamma (((n - k : ℕ) : ℂ) + ℓ + 1) * ((n ! : ℂ) * (n ! : ℂ)⁻¹) *
                  ((ascPochhammer ℂ k).eval (((n - k : ℕ) : ℂ) + ℓ + 1 / 2) *
                    ((ascPochhammer ℂ k).eval (((n - k : ℕ) : ℂ) + ℓ + 1 / 2))⁻¹) *
                  ((ascPochhammer ℂ k).eval (((n - k : ℕ) : ℂ) + 2 * ℓ + 1) *
                    ((ascPochhammer ℂ k).eval (((n - k : ℕ) : ℂ) + 2 * ℓ + 1))⁻¹) *
                  (Real.sqrt Real.pi : ℂ)⁻¹ * (k ! : ℂ)⁻¹ * ((n - k)! : ℂ)⁻¹ *
                  (Complex.Gamma (((n - k : ℕ) : ℂ) + 2 * ℓ + 1))⁻¹ := by
                rw [mul_inv_cancel₀ hneg1_ne, mul_inv_cancel₀ hn_ne, mul_inv_cancel₀ hp2,
                  mul_inv_cancel₀ hp3, hkk]; ring_nf
            _ = _ := by
                rw [show ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k by rw [← inv_pow, inv_neg, inv_one]]
                ring_nf

/-- **Proposition 1 of Rathie–Campbell (`arXiv:2205.05905v1`, `\eqref{mainresult}`) — Second
Proof**: reversing the summation order `k ↦ n - k`, converting to
`₂F₁(-n, -n - 2ℓ; 1/2 - n - ℓ; 1/2)`, and applying the terminating Gauss second evaluation at
`z = 1 / 2` (`ordinaryHypergeometric_neg_two_mul_half` and
`ordinaryHypergeometric_neg_two_mul_add_one_half`). -/
theorem prop1_knuthOldSum_gammaChoose_second_proof (n : ℕ) {ℓ : ℂ}
    (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ range (n + 1),
        (-1 / 2 : ℂ) ^ k * gammaChoose ((n : ℂ) + ℓ) ((k : ℂ) + ℓ) *
          gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) =
      if Even n then
        gammaChoose ((n : ℂ) + ℓ) ((n / 2 : ℕ) : ℂ) / (2 : ℂ) ^ n
      else 0 := by
  rw [secondProof_prefactor_mul_hypergeom n hℓ]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hev : Even (2 * m) := even_two_mul m
    let b : ℂ := -((2 * m : ℕ) : ℂ) - 2 * ℓ
    have hb_arg : (b + 1) / 2 - (m : ℂ) = 1 / 2 - ((2 * m : ℕ) : ℂ) - ℓ := by
      dsimp [b]; push_cast; ring
    have hc : (ascPochhammer ℂ (2 * m)).eval ((b + 1) / 2 - (m : ℂ)) ≠ 0 := by
      rw [hb_arg]; exact ascPochhammer_half_sub_nat_ne_zero (2 * m) hℓ
    have hgs := ordinaryHypergeometric_neg_two_mul_half (K := ℂ) m b hc
    rw [hb_arg, show (1 - b) / 2 = (m : ℂ) + ℓ + 1 / 2 by dsimp [b]; push_cast; ring] at hgs
    rw [ite_eq_left_iff.mpr fun h ↦ (h hev).elim, Nat.mul_div_right m two_pos, hgs]
    have h1 : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hfac2m : ((2 * m)! : ℂ) =
        (2 : ℂ) ^ (2 * m) * (ascPochhammer ℂ m).eval (1 / 2) * (m ! : ℂ) := by
      simpa only [mul_zero, zero_add, ascPochhammer_eval_one] using
        ascPochhammer_two_mul_add_one (K := ℂ) m 0
    have hhalf_ne : (ascPochhammer ℂ m).eval (1 / 2) ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul
        (hfac2m ▸ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))))
    have hmhalf_ne : ∀ k : ℕ, (m : ℂ) + ℓ + 1 / 2 ≠ -(k : ℂ) := fun k hk ↦
      hℓ (2 * m + 2 * k) (by push_cast; linear_combination 2 * hk)
    have hG_mhalf_ne : Complex.Gamma ((m : ℂ) + ℓ + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero hmhalf_ne
    have hstep_m : Complex.Gamma (((2 * m : ℕ) : ℂ) + ℓ + 1 / 2) =
        (ascPochhammer ℂ m).eval ((m : ℂ) + ℓ + 1 / 2) * Complex.Gamma ((m : ℂ) + ℓ + 1 / 2) := by
      have h := Complex.Gamma_add_nat_div_Gamma_eq (n := m) ((m : ℂ) + ℓ + 1 / 2) hmhalf_ne
      rw [show (m : ℂ) + ℓ + 1 / 2 + (m : ℂ) = ((2 * m : ℕ) : ℂ) + ℓ + 1 / 2 by
        push_cast; ring] at h
      exact (div_eq_iff hG_mhalf_ne).1 h
    have hp_m_ne : (ascPochhammer ℂ m).eval ((m : ℂ) + ℓ + 1 / 2) ≠ 0 :=
      left_ne_zero_of_mul (hstep_m ▸ Complex.Gamma_ne_zero fun k hk ↦
        hℓ (4 * m + 2 * k) (by push_cast at hk ⊢; linear_combination 2 * hk))
    have hdup_m : Complex.Gamma (((2 * m : ℕ) : ℂ) + 2 * ℓ + 1) =
        (2 : ℂ) ^ (((2 * m : ℕ) : ℂ) + 2 * ℓ) / (Real.sqrt Real.pi : ℂ) *
          Complex.Gamma ((m : ℂ) + ℓ + 1 / 2) * Complex.Gamma ((m : ℂ) + ℓ + 1) := by
      have h := complex_gamma_duplication_odd ((m : ℂ) + ℓ)
      rwa [show 2 * ((m : ℂ) + ℓ) = ((2 * m : ℕ) : ℂ) + 2 * ℓ by push_cast; ring] at h
    have h2p_ne : (2 : ℂ) ^ (((2 * m : ℕ) : ℂ) + 2 * ℓ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; norm_num
    rw [h1, one_mul, hstep_m, hdup_m, Complex.Gamma_nat_eq_factorial (2 * m), hfac2m,
      gammaChoose_def, Complex.Gamma_nat_eq_factorial m,
      show ((2 * m : ℕ) : ℂ) + ℓ - (m : ℂ) + 1 = (m : ℂ) + ℓ + 1 by push_cast; ring,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    simp only [mul_inv_rev, inv_inv]; symm
    calc _ = Complex.Gamma (((2 * m : ℕ) : ℂ) + ℓ + 1) * (m ! : ℂ)⁻¹ *
            (Complex.Gamma ((m : ℂ) + ℓ + 1))⁻¹ * ((2 : ℂ) ^ (2 * m))⁻¹ *
            ((2 : ℂ) ^ (((2 * m : ℕ) : ℂ) + 2 * ℓ) * ((2 : ℂ) ^ (((2 * m : ℕ) : ℂ) + 2 * ℓ))⁻¹) *
            (Complex.Gamma ((m : ℂ) + ℓ + 1 / 2) * (Complex.Gamma ((m : ℂ) + ℓ + 1 / 2))⁻¹) *
            ((ascPochhammer ℂ m).eval ((m : ℂ) + ℓ + 1 / 2) *
              ((ascPochhammer ℂ m).eval ((m : ℂ) + ℓ + 1 / 2))⁻¹) *
            ((ascPochhammer ℂ m).eval (1 / 2) * ((ascPochhammer ℂ m).eval (1 / 2))⁻¹) *
            ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)⁻¹) := by
          rw [mul_inv_cancel₀ h2p_ne, mul_inv_cancel₀ hG_mhalf_ne, mul_inv_cancel₀ hp_m_ne,
            mul_inv_cancel₀ hhalf_ne, mul_inv_cancel₀ hsqrt_ne]; ring
      _ = _ := by ring_nf
  · have hodd : ¬Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    let b : ℂ := -((2 * m + 1 : ℕ) : ℂ) - 2 * ℓ
    have hb_arg : b / 2 - (m : ℂ) = 1 / 2 - ((2 * m + 1 : ℕ) : ℂ) - ℓ := by
      dsimp [b]; push_cast; ring
    have hc : (ascPochhammer ℂ (2 * m + 1)).eval (b / 2 - (m : ℂ)) ≠ 0 := by
      rw [hb_arg]; exact ascPochhammer_half_sub_nat_ne_zero (2 * m + 1) hℓ
    have hgs := ordinaryHypergeometric_neg_two_mul_add_one_half (K := ℂ) m b hc
    rw [hb_arg] at hgs
    rw [ite_eq_right_iff.mpr fun h ↦ (hodd h).elim, hgs, mul_zero]

/-- **Repaired Second-Proof Gamma identity (`main.tex`, lines 216–230)**: whenever
`2 * ℓ + 1 ∉ -ℕ` and `2 * ℓ - 1 ∉ ℕ` (so that both the Pochhammer conversions and the analytic
parameter `1 / 2 - n - ℓ` of Gauss's second summation theorem avoid nonpositive integers), the sum
of Proposition 1 equals the exact Gamma quotient obtained from
`Complex.ordinaryHypergeometric_gaussSecond`. -/
theorem prop1_secondProof_repaired_gamma (n : ℕ) {ℓ : ℂ}
    (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) (hℓ' : ∀ m : ℕ, 2 * ℓ - 1 ≠ (m : ℂ)) :
    ∑ k ∈ range (n + 1),
        (-1 / 2 : ℂ) ^ k * gammaChoose ((n : ℂ) + ℓ) ((k : ℂ) + ℓ) *
          gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) =
      (-1 : ℂ) ^ n * (2 : ℂ) ^ ((n : ℂ) + 2 * ℓ) * Complex.Gamma ((n : ℂ) + ℓ + 1 / 2) *
          Complex.Gamma ((n : ℂ) + ℓ + 1) * Complex.Gamma (1 / 2 - (n : ℂ) - ℓ) /
        (Complex.Gamma ((n : ℂ) + 1) * Complex.Gamma ((n : ℂ) + 2 * ℓ + 1) *
          Complex.Gamma (-((n : ℂ) / 2) + 1 / 2) *
          Complex.Gamma (-((n : ℂ) / 2) - ℓ + 1 / 2)) := by
  rw [secondProof_prefactor_mul_hypergeom n hℓ]
  have hc : ∀ k : ℕ, (-(n : ℂ) + (-(n : ℂ) - 2 * ℓ) + 1) / 2 + (k : ℂ) ≠ 0 := fun k hk ↦ by
    by_cases hkn : k ≤ n
    · by_cases hkn_eq : k = n
      · subst hkn_eq; exact hℓ' 0 (by push_cast; linear_combination -2 * hk)
      · exact hℓ (2 * (n - k) - 2) (by
          have h2 : (2 * (n - k) - 2) + 2 = 2 * (n - k) := by omega
          have hcast : ((2 * (n - k) - 2 : ℕ) : ℂ) + 2 = 2 * ((n : ℂ) - (k : ℂ)) := by
            have hc' : (((2 * (n - k) - 2) + 2 : ℕ) : ℂ) = ((2 * (n - k) : ℕ) : ℂ) :=
              congrArg Nat.cast h2
            rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat,
              Nat.cast_sub hkn] at hc'
            exact hc'
          linear_combination -2 * hk + hcast)
    · have hgt : n < k := Nat.lt_of_not_ge hkn
      exact hℓ' (2 * (k - n)) (by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hgt.le]
        linear_combination -2 * hk)
  have hgs := Complex.ordinaryHypergeometric_gaussSecond (-(n : ℂ)) (-(n : ℂ) - 2 * ℓ) hc
  have hG_half : Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
    have h : Complex.Gamma (1 / 2) = ((Real.Gamma (1 / 2) : ℝ) : ℂ) := by
      simpa using Complex.Gamma_ofReal (1 / 2)
    rw [h, Real.Gamma_one_half_eq]
  rw [show (-(n : ℂ) + (-(n : ℂ) - 2 * ℓ) + 1) / 2 = 1 / 2 - (n : ℂ) - ℓ by ring,
    show (-(n : ℂ) + 1) / 2 = -((n : ℂ) / 2) + 1 / 2 by ring,
    show (-(n : ℂ) - 2 * ℓ + 1) / 2 = -((n : ℂ) / 2) - ℓ + 1 / 2 by ring,
    hG_half] at hgs
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hgs]
  calc _ = ((-1 : ℂ) ^ n * (2 : ℂ) ^ ((n : ℂ) + 2 * ℓ) * Complex.Gamma ((n : ℂ) + ℓ + 1 / 2) *
            Complex.Gamma ((n : ℂ) + ℓ + 1) * Complex.Gamma (1 / 2 - (n : ℂ) - ℓ) *
            (Real.sqrt Real.pi : ℂ)) /
          ((Complex.Gamma ((n : ℂ) + 1) * Complex.Gamma ((n : ℂ) + 2 * ℓ + 1) *
            Complex.Gamma (-((n : ℂ) / 2) + 1 / 2) *
            Complex.Gamma (-((n : ℂ) / 2) - ℓ + 1 / 2)) * (Real.sqrt Real.pi : ℂ)) := by
          rw [div_mul_div_comm]; congr 1 <;> ring
    _ = _ := mul_div_mul_right _ _ hsqrt_ne

/-- Bounded-disk specialization of `prop1_secondProof_repaired_gamma` (`‖ℓ‖ < 1 / 2`, matching
Rathie–Campbell's "suitably bounded complex `ℓ`"). -/
theorem prop1_secondProof_repaired_gamma_of_norm_lt (n : ℕ) {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 2) :
    ∑ k ∈ range (n + 1),
        (-1 / 2 : ℂ) ^ k * gammaChoose ((n : ℂ) + ℓ) ((k : ℂ) + ℓ) *
          gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) =
      (-1 : ℂ) ^ n * (2 : ℂ) ^ ((n : ℂ) + 2 * ℓ) * Complex.Gamma ((n : ℂ) + ℓ + 1 / 2) *
          Complex.Gamma ((n : ℂ) + ℓ + 1) * Complex.Gamma (1 / 2 - (n : ℂ) - ℓ) /
        (Complex.Gamma ((n : ℂ) + 1) * Complex.Gamma ((n : ℂ) + 2 * ℓ + 1) *
          Complex.Gamma (-((n : ℂ) / 2) + 1 / 2) *
          Complex.Gamma (-((n : ℂ) / 2) - ℓ + 1 / 2)) :=
  prop1_secondProof_repaired_gamma n (two_mul_add_one_ne_neg_nat_of_norm_lt hℓ)
    (two_mul_sub_one_ne_nat_of_norm_lt hℓ)

/-! ### 4. Proposition 2 -/

/-- **Proposition 2 of Rathie–Campbell (`arXiv:2205.05905v1`)**: for
every `n : ℕ` and `ℓ : ℂ` with `2 * ℓ + 1 ∉ -ℕ`,
`∑_{k=0}^n (-1/2)^k * (n choose k) * (2k + 2ℓ choose k) / (k + ℓ choose k)` equals
`2⁻¹ ^ n * (n choose n / 2) / (n / 2 + ℓ choose n / 2)` when `n` is even and `0` when `n` is odd.
-/
theorem prop2_knuthOldSum_ratio_gammaChoose (n : ℕ) {ℓ : ℂ}
    (hℓ : ∀ m : ℕ, 2 * ℓ + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ range (n + 1),
        (-1 / 2 : ℂ) ^ k *
          ((n.choose k : ℂ) * gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) /
            gammaChoose ((k : ℂ) + ℓ) (k : ℂ)) =
      if Even n then
        (2 : ℂ)⁻¹ ^ n * (n.choose (n / 2) : ℂ) /
          gammaChoose (((n / 2 : ℕ) : ℂ) + ℓ) ((n / 2 : ℕ) : ℂ)
      else 0 := by
  have hsum :
      ∑ k ∈ range (n + 1),
          (-1 / 2 : ℂ) ^ k *
            ((n.choose k : ℂ) * gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) /
              gammaChoose ((k : ℂ) + ℓ) (k : ℂ)) =
        ordinaryHypergeometric (-(n : ℂ)) (ℓ + 1 / 2) (2 * ℓ + 1) (2 : ℂ) := by
    rw [ordinaryHypergeometric_neg_natCast_eq_sum_choose]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_div_assoc, gammaChoose_two_mul_add_two_mul_div k hℓ,
      show (-1 / 2 : ℂ) ^ k = (-1 : ℂ) ^ k * ((2 : ℂ) ^ k)⁻¹ by
        rw [div_eq_mul_inv, mul_pow, inv_pow],
      show (2 : ℂ) ^ (2 * k) = (2 : ℂ) ^ k * (2 : ℂ) ^ k by rw [← pow_add, two_mul]]
    have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    field_simp [h2k]
  rw [hsum]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hev : Even (2 * m) := even_two_mul m
    have hc : (ascPochhammer ℂ (2 * m)).eval (2 * (ℓ + 1 / 2)) ≠ 0 := by
      simpa only [show 2 * (ℓ + 1 / 2) = 2 * ℓ + 1 by ring] using
        ascPochhammer_two_mul_add_one_ne_zero hℓ (2 * m)
    have hgs := ordinaryHypergeometric_neg_two_mul_two (K := ℂ) m (ℓ + 1 / 2) hc
    rw [show 2 * (ℓ + 1 / 2) = 2 * ℓ + 1 by ring,
      show ℓ + 1 / 2 + 1 / 2 = ℓ + 1 by ring] at hgs
    rw [ite_eq_left_iff.mpr fun h ↦ (h hev).elim, Nat.mul_div_right m two_pos, hgs]
    have hℓ1 : ∀ k : ℕ, ℓ + 1 ≠ -(k : ℂ) := add_one_ne_neg_nat hℓ
    have hGℓ : Complex.Gamma (ℓ + 1) ≠ 0 := Complex.Gamma_ne_zero hℓ1
    have hml : gammaChoose ((m : ℂ) + ℓ) (m : ℂ) =
        (ascPochhammer ℂ m).eval (ℓ + 1) / (m ! : ℂ) := by
      have h := Complex.Gamma_add_nat_div_Gamma_eq (n := m) (ℓ + 1) hℓ1
      rw [show ℓ + 1 + (m : ℂ) = (m : ℂ) + ℓ + 1 by ring] at h
      rw [gammaChoose_def, add_sub_cancel_left, Complex.Gamma_nat_eq_factorial,
        (div_eq_iff hGℓ).1 h, mul_div_mul_right _ _ hGℓ]
    have hchoose : ((2 * m).choose m : ℂ) =
        (2 : ℂ) ^ (2 * m) * (ascPochhammer ℂ m).eval (1 / 2) / (m ! : ℂ) := by
      have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hch_nat : (2 * m).choose m * m ! * m ! = (2 * m)! := by
        have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left m two_pos)
        rwa [show 2 * m - m = m by omega] at h
      have hch : ((2 * m).choose m : ℂ) * (m ! : ℂ) * (m ! : ℂ) = ((2 * m)! : ℂ) := by
        exact_mod_cast hch_nat
      have hfac2m : ((2 * m)! : ℂ) =
          (2 : ℂ) ^ (2 * m) * (ascPochhammer ℂ m).eval (1 / 2) * (m ! : ℂ) := by
        simpa only [mul_zero, zero_add, ascPochhammer_eval_one] using
          ascPochhammer_two_mul_add_one (K := ℂ) m 0
      rw [eq_div_iff hm_ne]
      exact mul_right_cancel₀ hm_ne (hch.trans hfac2m)
    have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2pow : (2 : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero (2 * m) two_ne_zero
    have hp1 : (ascPochhammer ℂ m).eval (ℓ + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_ne_neg_nat hℓ1 m
    rw [hml, hchoose, inv_pow]
    field_simp [hm_ne, h2pow, hp1]
  · have hodd : ¬Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    have hc : (ascPochhammer ℂ (2 * m + 1)).eval (2 * (ℓ + 1 / 2)) ≠ 0 := by
      simpa only [show 2 * (ℓ + 1 / 2) = 2 * ℓ + 1 by ring] using
        ascPochhammer_two_mul_add_one_ne_zero hℓ (2 * m + 1)
    have hgs := ordinaryHypergeometric_neg_two_mul_add_one_two (K := ℂ) m (ℓ + 1 / 2) hc
    rw [show 2 * (ℓ + 1 / 2) = 2 * ℓ + 1 by ring] at hgs
    rw [ite_eq_right_iff.mpr fun h ↦ (hodd h).elim, hgs]

/-- Bounded-disk specialization of Proposition 2 (`‖ℓ‖ < 1 / 2`). -/
theorem prop2_knuthOldSum_ratio_of_norm_lt (n : ℕ) {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 2) :
    ∑ k ∈ range (n + 1),
        (-1 / 2 : ℂ) ^ k *
          ((n.choose k : ℂ) * gammaChoose (2 * (k : ℂ) + 2 * ℓ) (k : ℂ) /
            gammaChoose ((k : ℂ) + ℓ) (k : ℂ)) =
      if Even n then
        (2 : ℂ)⁻¹ ^ n * (n.choose (n / 2) : ℂ) /
          gammaChoose (((n / 2 : ℕ) : ℂ) + ℓ) ((n / 2 : ℕ) : ℂ)
      else 0 :=
  prop2_knuthOldSum_ratio_gammaChoose n (two_mul_add_one_ne_neg_nat_of_norm_lt hℓ)

/-- Concrete joint evaluation witness for Proposition 1 and Proposition 2 on the non-degenerate
parameter pair `n = 2, ℓ = 1 / 4` inside the open disk `‖ℓ‖ < 1 / 2`: the Proposition 1 sum
evaluates to `9 / 16` and the Proposition 2 sum evaluates to `2 / 5`. -/
theorem prop1_prop2_joint_witness :
    ‖(1 / 4 : ℂ)‖ < 1 / 2 ∧
      (∑ k ∈ range (2 + 1),
          (-1 / 2 : ℂ) ^ k * gammaChoose ((2 : ℂ) + 1 / 4) ((k : ℂ) + 1 / 4) *
            gammaChoose (2 * (k : ℂ) + 2 * (1 / 4)) (k : ℂ)) = 9 / 16 ∧
      (∑ k ∈ range (2 + 1),
          (-1 / 2 : ℂ) ^ k *
            ((Nat.choose 2 k : ℂ) * gammaChoose (2 * (k : ℂ) + 2 * (1 / 4)) (k : ℂ) /
              gammaChoose ((k : ℂ) + 1 / 4) (k : ℂ))) = 2 / 5 := by
  have hnorm : ‖(1 / 4 : ℂ)‖ < 1 / 2 := by norm_num
  refine ⟨hnorm, ?_, ?_⟩
  · have h1 := prop1_knuthOldSum_of_norm_lt 2 hnorm
    rw [Nat.cast_ofNat] at h1
    have hreg : ∀ m : ℕ, ((2 : ℂ) + 1 / 4) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm; norm_num at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [h1, ite_eq_left_iff.mpr fun h ↦ (h (by decide)).elim,
      show (2 / 2 : ℕ) = 1 by decide,
      gammaChoose_natCast_right_eq_ringChoose hreg 1, Ring.choose_one_right]
    norm_num
  · have h2 := prop2_knuthOldSum_ratio_of_norm_lt 2 hnorm
    have hreg : ∀ m : ℕ, ((1 : ℂ) + 1 / 4) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm; norm_num at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [h2, ite_eq_left_iff.mpr fun h ↦ (h (by decide)).elim,
      show (2 / 2 : ℕ) = 1 by decide, show Nat.choose 2 1 = 2 by decide,
      show ((1 : ℕ) : ℂ) + 1 / 4 = (1 : ℂ) + 1 / 4 by norm_num,
      gammaChoose_natCast_right_eq_ringChoose hreg 1, Ring.choose_one_right]
    norm_num

/-! ### 5. Proof-Body Statement Discrepancies (`main.tex`, Section 2) -/

/-- Counterexample to the printed display `₂F₁(-2n, a; 2a + 1; 2) = 0` in the First Proof of
Proposition 1 (`main.tex`, lines 176–180): at `a = 1 / 2` (corresponding to `ℓ = 0`, inside every
open disk `‖ℓ‖ < r`), `₂F₁(-2n, 1 / 2; 2; 2)` equals `1 / 2 ≠ 0` at `n = 1`, and at `a = 1`,
`₂F₁(-2n, 1; 3; 2)` equals `1 ≠ 0` at `n = 0` and `1 / 3 ≠ 0` at `n = 1` (the intended odd-degree
identity is `₂F₁(-(2n + 1), a; 2a; 2) = 0`, proved in
`Hypergeometric.ordinaryHypergeometric_neg_two_mul_add_one_two`). -/
theorem erratum_firstProof_2F1_counterexample :
    ordinaryHypergeometric (-((2 * 1 : ℕ) : ℂ)) (1 / 2) (2 * (1 / 2) + 1) (2 : ℂ) ≠ 0 ∧
      ordinaryHypergeometric (-((2 * 0 : ℕ) : ℂ)) 1 (2 * 1 + 1) (2 : ℂ) ≠ 0 ∧
      ordinaryHypergeometric (-((2 * 1 : ℕ) : ℂ)) 1 (2 * 1 + 1) (2 : ℂ) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    { rw [ordinaryHypergeometric_neg_natCast_eq_sum_choose]
      norm_num [sum_range_succ, ascPochhammer_succ_eval] }

/-- Counterexample to the printed Gamma display in the Second Proof of Proposition 1 (`main.tex`,
lines 226–230): at `n = 2, ℓ = 0` (with `‖ℓ‖ = 0 < 1 / 2`), the Proposition 1 sum equals `1 / 2`,
whereas the printed quotient
`2^(n+2ℓ) * Γ(1/2-n) * Γ(n+ℓ+1) / (Γ(n+1) * Γ(n+2ℓ+1) * Γ(-n/2+1/2) * Γ(n/2-ℓ+1/2))`
evaluates to `-8 / (3 * √π) ≠ 1 / 2` (and at `n = 0, ℓ = 0` evaluates to `1 / √π ≠ 1`). -/
theorem erratum_secondProof_gamma_counterexample :
    (∑ k ∈ range (2 + 1),
        (-1 / 2 : ℂ) ^ k * gammaChoose (((2 : ℕ) : ℂ) + 0) ((k : ℂ) + 0) *
          gammaChoose (2 * (k : ℂ) + 2 * 0) (k : ℂ)) = 1 / 2 ∧
      (2 : ℂ) ^ (((2 : ℕ) : ℂ) + 2 * (0 : ℂ)) * Complex.Gamma (1 / 2 - ((2 : ℕ) : ℂ)) *
          Complex.Gamma (((2 : ℕ) : ℂ) + 0 + 1) /
        (Complex.Gamma (((2 : ℕ) : ℂ) + 1) * Complex.Gamma (((2 : ℕ) : ℂ) + 2 * 0 + 1) *
          Complex.Gamma (-(((2 : ℕ) : ℂ) / 2) + 1 / 2) *
          Complex.Gamma ((((2 : ℕ) : ℂ) / 2) - 0 + 1 / 2)) ≠ 1 / 2 ∧
      (∑ k ∈ range (0 + 1),
        (-1 / 2 : ℂ) ^ k * gammaChoose (((0 : ℕ) : ℂ) + 0) ((k : ℂ) + 0) *
          gammaChoose (2 * (k : ℂ) + 2 * 0) (k : ℂ)) = 1 ∧
      (2 : ℂ) ^ (((0 : ℕ) : ℂ) + 2 * (0 : ℂ)) * Complex.Gamma (1 / 2 - ((0 : ℕ) : ℂ)) *
          Complex.Gamma (((0 : ℕ) : ℂ) + 0 + 1) /
        (Complex.Gamma (((0 : ℕ) : ℂ) + 1) * Complex.Gamma (((0 : ℕ) : ℂ) + 2 * 0 + 1) *
          Complex.Gamma (-(((0 : ℕ) : ℂ) / 2) + 1 / 2) *
          Complex.Gamma ((((0 : ℕ) : ℂ) / 2) - 0 + 1 / 2)) ≠ 1 := by
  have hG_half : Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
    have h : Complex.Gamma (1 / 2) = ((Real.Gamma (1 / 2) : ℝ) : ℂ) := by
      simpa using Complex.Gamma_ofReal (1 / 2)
    rw [h, Real.Gamma_one_half_eq]
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  refine ⟨?_, ?_, by simp, ?_⟩
  · rw [prop1_knuthOldSum_of_norm_lt 2 (ℓ := 0) (by norm_num),
      ite_eq_left_iff.mpr fun hev ↦ (hev (by decide)).elim,
      show (2 / 2 : ℕ) = 1 by decide, add_zero, gammaChoose_natCast]
    norm_num [Nat.choose]
  · have hG_32 : Complex.Gamma (3 / 2) = (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
      rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num), hG_half]
    have hG_m12 : Complex.Gamma (-(1 / 2 : ℂ)) = -2 * (Real.sqrt Real.pi : ℂ) := by
      have h := Complex.Gamma_add_one (-(1 / 2 : ℂ)) (by norm_num)
      rw [show -(1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, hG_half] at h
      calc Complex.Gamma (-(1 / 2 : ℂ))
          = (-2 : ℂ) * (-(1 / 2 : ℂ) * Complex.Gamma (-(1 / 2 : ℂ))) := by ring
        _ = -2 * (Real.sqrt Real.pi : ℂ) := by rw [← h]
    have hG_m32 : Complex.Gamma (-(3 / 2 : ℂ)) = (4 / 3 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
      have h := Complex.Gamma_add_one (-(3 / 2 : ℂ)) (by norm_num)
      rw [show -(3 / 2 : ℂ) + 1 = -(1 / 2 : ℂ) by norm_num, hG_m12] at h
      calc Complex.Gamma (-(3 / 2 : ℂ))
          = (-2 / 3 : ℂ) * (-(3 / 2 : ℂ) * Complex.Gamma (-(3 / 2 : ℂ))) := by ring
        _ = (4 / 3 : ℂ) * (Real.sqrt Real.pi : ℂ) := by rw [← h]; ring
    have hG_3 : Complex.Gamma 3 = 2 := by
      rw [show (3 : ℂ) = (2 : ℕ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    rw [show (((2 : ℕ) : ℂ) + 2 * (0 : ℂ)) = (2 : ℕ) by norm_num, Complex.cpow_natCast]
    norm_num [hG_m32, hG_3, hG_m12, hG_32]
    intro h_eq
    have hden : -((4 : ℂ) * (2 * (Real.sqrt Real.pi : ℂ)) *
        (1 / 2 * (Real.sqrt Real.pi : ℂ))) ≠ 0 := by
      have h := mul_ne_zero hsqrt_ne hsqrt_ne
      intro h0; apply h
      calc (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)
          = (-1 / 4 : ℂ) * (-((4 : ℂ) * (2 * (Real.sqrt Real.pi : ℂ)) *
              (1 / 2 * (Real.sqrt Real.pi : ℂ)))) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have hmul := (div_eq_iff hden).1 h_eq
    have hreal : Real.sqrt Real.pi = -16 / 3 := by
      have hc : (Real.sqrt Real.pi : ℂ) * ((Real.sqrt Real.pi : ℂ) + 16 / 3) = 0 := by
        calc (Real.sqrt Real.pi : ℂ) * ((Real.sqrt Real.pi : ℂ) + 16 / 3)
            = (1 / 2 : ℂ) * ((4 : ℂ) * (4 / 3 * (Real.sqrt Real.pi : ℂ)) * 2 -
                (1 / 2 : ℂ) * (-((4 : ℂ) * (2 * (Real.sqrt Real.pi : ℂ)) *
                  (1 / 2 * (Real.sqrt Real.pi : ℂ))))) := by ring
          _ = 0 := by rw [hmul, sub_self, mul_zero]
      have hc' := (mul_eq_zero.mp hc).resolve_left hsqrt_ne
      have hre := congrArg Complex.re hc'
      norm_num at hre
      linarith
    linarith [Real.sqrt_pos.mpr Real.pi_pos]
  · simp only [Nat.cast_zero, mul_zero, zero_add, add_zero, sub_zero, zero_div, neg_zero,
      Complex.cpow_zero, Complex.Gamma_one, mul_one, one_mul, hG_half]
    intro h_eq
    have hmul := (div_eq_one_iff_eq (mul_ne_zero hsqrt_ne hsqrt_ne)).1 h_eq
    have hreal : Real.sqrt Real.pi = 1 := by
      simpa using (congrArg Complex.re (mul_left_cancel₀ hsqrt_ne (by linear_combination hmul :
        (Real.sqrt Real.pi : ℂ) * 1 = (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)))).symm
    have hpi : Real.pi = 1 := by
      have hsq := congrArg (· ^ 2) hreal; rwa [Real.sq_sqrt Real.pi_pos.le, one_pow] at hsq
    linarith [Real.two_le_pi]

end Papers.arxiv_2205_05905

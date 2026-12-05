module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun K. Rathie, John M. Campbell,
   "Generalizations and variants of Knuth's old sum", arXiv:2205.05905 (v1),
   https://arxiv.org/abs/2205.05905. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import PaperLib.Analysis.SpecialFunctions.GammaBinomial
public import Mathlib.RingTheory.Binomial
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Complex Gamma-Binomial Coefficients, Digamma Identities, and Derivatives (`arXiv:2205.05905v1`)

This module defines the complex Gamma-binomial coefficient `gammaChoose` extending
`Real.gammaChoose` to `ℂ`, develops its bridges to `Ring.choose` and `ascPochhammer`, proves
harmonic and half-integer formulas for `Complex.digamma` and `Real.digamma`, and computes the
complex derivatives of `Complex.Gamma` and `gammaChoose` used in Sections 2, 3, 4, and 5 of
Arjun K. Rathie and John M. Campbell, *Generalizations and variants of Knuth's old sum*
(`arXiv:2205.05905v1`).

## Main declarations

* `Papers.arxiv_2205_05905.ascPochhammer_two_mul_add_one`: rising-factorial duplication formula
  `(2 * z + 1)_{2k} = 2^(2k) * (z + 1/2)_k * (z + 1)_k` over any characteristic-zero field.
* `Papers.arxiv_2205_05905.gammaChoose`, `Papers.arxiv_2205_05905.gammaChoose_def`,
  `Papers.arxiv_2205_05905.gammaChoose_sub`,
  `Papers.arxiv_2205_05905.gammaChoose_eq_zero_iff`,
  `Papers.arxiv_2205_05905.gammaChoose_ne_zero_iff`,
  `Papers.arxiv_2205_05905.gammaChoose_ne_zero`,
  `Papers.arxiv_2205_05905.gammaChoose_zero_right`, `Papers.arxiv_2205_05905.gammaChoose_self`,
  `Papers.arxiv_2205_05905.gammaChoose_one_right`,
  `Papers.arxiv_2205_05905.gammaChoose_neg_succ_right`,
  `Papers.arxiv_2205_05905.gammaChoose_natCast`, `Papers.arxiv_2205_05905.gammaChoose_ofReal`,
  `Papers.arxiv_2205_05905.gammaChoose_add_one_left`,
  `Papers.arxiv_2205_05905.gammaChoose_add_one_right`,
  `Papers.arxiv_2205_05905.gammaChoose_add_one_add_one`,
  `Papers.arxiv_2205_05905.gammaChoose_add_one_eq_add`: complex Gamma-binomial coefficient,
  special values, symmetries, shifts, and Pascal's identity.
* `Papers.arxiv_2205_05905.gammaChoose_natCast_right_eq_ringChoose`,
  `Papers.arxiv_2205_05905.gammaChoose_add_natCast_eq_ringChoose`,
  `Papers.arxiv_2205_05905.gammaChoose_two_mul_add_two_mul`,
  `Papers.arxiv_2205_05905.gammaChoose_two_mul_add_two_mul_div`: bridges connecting `gammaChoose`
  with `Ring.choose` and rising factorials.
* `Papers.arxiv_2205_05905.digamma_nat_add_half`,
  `Papers.arxiv_2205_05905.real_digamma_one_half`,
  `Papers.arxiv_2205_05905.real_digamma_nat_add_one`,
  `Papers.arxiv_2205_05905.real_digamma_nat_add_half`,
  `Papers.arxiv_2205_05905.real_digamma_one_half_sub_nat`: complex and real digamma evaluations at
  positive integers and half-integers.
* `Papers.arxiv_2205_05905.hasDerivAt_Gamma_eq_Gamma_mul_digamma`,
  `Papers.arxiv_2205_05905.hasDerivAt_gammaChoose_comp`,
  `Papers.arxiv_2205_05905.hasDerivAt_gammaChoose_add_nat_add`,
  `Papers.arxiv_2205_05905.hasDerivAt_gammaChoose_add_nat_const`,
  `Papers.arxiv_2205_05905.hasDerivAt_gammaChoose_two_mul_add_two_mul`: complex derivatives of
  `Complex.Gamma` and composite `gammaChoose`.
* `Papers.arxiv_2205_05905.gammaChoose_half_half`,
  `Papers.arxiv_2205_05905.gammaChoose_five_halves_two`,
  `Papers.arxiv_2205_05905.gammaChoose_neg_one_one_ne_ringChoose`,
  `Papers.arxiv_2205_05905.hasDerivAt_gammaChoose_two_mul_add_two_mul_witness`,
  `Papers.arxiv_2205_05905.real_digamma_neg_half`: concrete evaluation, derivative, and sharpness
  witnesses.

## Source correspondence

* `main.tex` (Sections 1–5): complex Gamma-binomial coefficients,
  Pochhammer duplication identities, half-integer digamma formulas, and logarithmic derivatives used
  in Propositions 1–2, Remark 1, Example 1, Corollary 1, Theorem 1, and Section 5.
-/

public section

namespace Papers.arxiv_2205_05905

open scoped Nat

/-! ### Rising-factorial duplication -/

/-- Rising-factorial duplication identity over any characteristic-zero field:
`(2 * z + 1)_{2k} = 2 ^ (2 * k) * (z + 1 / 2)_k * (z + 1)_k`. -/
theorem ascPochhammer_two_mul_add_one {K : Type*} [Field K] [CharZero K] (k : ℕ) (z : K) :
    (ascPochhammer K (2 * k)).eval (2 * z + 1) =
      (2 : K) ^ (2 * k) * (ascPochhammer K k).eval (z + 1 / 2) *
        (ascPochhammer K k).eval (z + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      pow_add]
    push_cast
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    field_simp [h2]
    ring

/-! ### Complex Gamma-binomial coefficients -/

/-- The complex Gamma-binomial coefficient defined via Euler's Gamma function:
`gammaChoose z w = Γ(z + 1) / (Γ(w + 1) * Γ(z - w + 1))`. -/
noncomputable def gammaChoose (z w : ℂ) : ℂ :=
  Complex.Gamma (z + 1) / (Complex.Gamma (w + 1) * Complex.Gamma (z - w + 1))

/-- Definitional expansion of `gammaChoose`. -/
theorem gammaChoose_def (z w : ℂ) :
    gammaChoose z w =
      Complex.Gamma (z + 1) / (Complex.Gamma (w + 1) * Complex.Gamma (z - w + 1)) :=
  (rfl)

/-- Symmetry of `gammaChoose`: `gammaChoose z (z - w) = gammaChoose z w` for all
`z, w : ℂ`. -/
theorem gammaChoose_sub (z w : ℂ) : gammaChoose z (z - w) = gammaChoose z w := by
  rw [gammaChoose_def, gammaChoose_def, sub_sub_cancel, mul_comm (Complex.Gamma (z - w + 1))]

/-- Under Mathlib's totalized division in `ℂ`, `gammaChoose z w = 0` iff at least one of the three
Gamma factors vanishes. -/
theorem gammaChoose_eq_zero_iff (z w : ℂ) :
    gammaChoose z w = 0 ↔
      Complex.Gamma (z + 1) = 0 ∨ Complex.Gamma (w + 1) = 0 ∨ Complex.Gamma (z - w + 1) = 0 := by
  rw [gammaChoose_def, div_eq_zero_iff, mul_eq_zero]

/-- Characterization of nonvanishing of `gammaChoose`. -/
theorem gammaChoose_ne_zero_iff (z w : ℂ) :
    gammaChoose z w ≠ 0 ↔
      Complex.Gamma (z + 1) ≠ 0 ∧ Complex.Gamma (w + 1) ≠ 0 ∧ Complex.Gamma (z - w + 1) ≠ 0 := by
  rw [ne_eq, gammaChoose_eq_zero_iff]
  push Not
  rfl

/-- Nonvanishing of `gammaChoose` when `z + 1`, `w + 1`, and `z - w + 1` avoid `-ℕ`. -/
theorem gammaChoose_ne_zero {z w : ℂ} (hz : ∀ m : ℕ, z + 1 ≠ -(m : ℂ))
    (hw : ∀ m : ℕ, w + 1 ≠ -(m : ℂ)) (hzw : ∀ m : ℕ, z - w + 1 ≠ -(m : ℂ)) :
    gammaChoose z w ≠ 0 :=
  (gammaChoose_ne_zero_iff z w).2
    ⟨Complex.Gamma_ne_zero hz, Complex.Gamma_ne_zero hw, Complex.Gamma_ne_zero hzw⟩

/-- Right zero identity: `gammaChoose z 0 = 1` whenever `Γ(z + 1) ≠ 0`. -/
@[simp, grind =]
theorem gammaChoose_zero_right {z : ℂ} (hz : Complex.Gamma (z + 1) ≠ 0) :
    gammaChoose z 0 = 1 := by
  rw [gammaChoose_def, zero_add, sub_zero, Complex.Gamma_one, one_mul, div_self hz]

/-- Diagonal identity: `gammaChoose z z = 1` whenever `Γ(z + 1) ≠ 0`. -/
@[simp, grind =]
theorem gammaChoose_self {z : ℂ} (hz : Complex.Gamma (z + 1) ≠ 0) : gammaChoose z z = 1 := by
  rw [← gammaChoose_sub, sub_self, gammaChoose_zero_right hz]

/-- Evaluation at `w = 1`: `gammaChoose z 1 = z` whenever `Γ(z) ≠ 0`. -/
@[simp, grind =]
theorem gammaChoose_one_right {z : ℂ} (hz : Complex.Gamma z ≠ 0) : gammaChoose z 1 = z := by
  have hz0 : z ≠ 0 := fun h ↦ hz (h ▸ Complex.Gamma_zero)
  rw [gammaChoose_def, show (1 : ℂ) + 1 = (1 : ℕ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial,
    Nat.factorial_one, Nat.cast_one, one_mul, sub_add_cancel, Complex.Gamma_add_one z hz0,
    mul_div_cancel_right₀ z hz]

/-- At any negative integer `w = -n - 1`, `gammaChoose z (-n - 1) = 0`. -/
@[simp, grind =]
theorem gammaChoose_neg_succ_right (z : ℂ) (n : ℕ) : gammaChoose z (-(n : ℂ) - 1) = 0 := by
  rw [gammaChoose_def, show -(n : ℂ) - 1 + 1 = -(n : ℂ) by ring,
    Complex.Gamma_neg_nat_eq_zero, zero_mul, div_zero]

/-- Compatibility with `Nat.choose`: for all `n, k : ℕ` (without requiring `k ≤ n`),
`gammaChoose (n : ℂ) (k : ℂ) = (n.choose k : ℂ)`. -/
@[simp, grind =]
theorem gammaChoose_natCast (n k : ℕ) : gammaChoose (n : ℂ) (k : ℂ) = (n.choose k : ℂ) := by
  rcases le_or_gt k n with hkn | hnk
  · rw [gammaChoose_def, ← Nat.cast_sub hkn, Complex.Gamma_nat_eq_factorial,
      Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial]
    have hfac : (n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) = (n ! : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk_ne : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    rw [eq_comm, eq_div_iff (mul_ne_zero hk_ne hnk_ne), ← mul_assoc, hfac]
  · rw [Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero, gammaChoose_def]
    have harg : (n : ℂ) - (k : ℂ) + 1 = -((k - n - 1 : ℕ) : ℂ) := by
      have h : (n : ℂ) + ((k - n - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by
        exact_mod_cast (show n + (k - n - 1) + 1 = k by omega)
      linear_combination h
    rw [harg, Complex.Gamma_neg_nat_eq_zero, mul_zero, div_zero]

/-- Real-axis compatibility: `gammaChoose (a : ℂ) (b : ℂ) = (Real.gammaChoose a b : ℂ)` for all
`a, b : ℝ`. -/
@[simp, grind =]
theorem gammaChoose_ofReal (a b : ℝ) :
    gammaChoose (a : ℂ) (b : ℂ) = (Real.gammaChoose a b : ℂ) := by
  rw [gammaChoose_def, Real.gammaChoose_def]
  push_cast
  simp only [← Complex.Gamma_ofReal, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]

/-- Upper shift identity: `gammaChoose (z + 1) w = (z + 1) / (z - w + 1) * gammaChoose z w`
whenever `z + 1 ≠ 0` and `z - w + 1 ≠ 0`. -/
theorem gammaChoose_add_one_left {z w : ℂ} (hz : z + 1 ≠ 0) (hzw : z - w + 1 ≠ 0) :
    gammaChoose (z + 1) w = (z + 1) / (z - w + 1) * gammaChoose z w := by
  rw [gammaChoose_def, gammaChoose_def, show z + 1 + 1 = (z + 1) + 1 by ring,
    show z + 1 - w + 1 = (z - w + 1) + 1 by ring, Complex.Gamma_add_one _ hz,
    Complex.Gamma_add_one _ hzw]
  by_cases h1 : Complex.Gamma (w + 1) = 0; · simp [h1]
  by_cases h2 : Complex.Gamma (z - w + 1) = 0; · simp [h2]
  field_simp [hzw, h1, h2]

/-- Lower shift identity: `gammaChoose z (w + 1) = (z - w) / (w + 1) * gammaChoose z w`
whenever `w + 1 ≠ 0` and `z - w ≠ 0`. -/
theorem gammaChoose_add_one_right {z w : ℂ} (hw : w + 1 ≠ 0) (hzw : z - w ≠ 0) :
    gammaChoose z (w + 1) = (z - w) / (w + 1) * gammaChoose z w := by
  rw [gammaChoose_def, gammaChoose_def, show w + 1 + 1 = (w + 1) + 1 by ring,
    show z - (w + 1) + 1 = z - w by ring, Complex.Gamma_add_one _ hw,
    Complex.Gamma_add_one _ hzw]
  by_cases h1 : Complex.Gamma (w + 1) = 0; · simp [h1]
  by_cases h2 : Complex.Gamma (z - w) = 0; · simp [h2]
  field_simp [hw, hzw, h1, h2]

/-- Absorption identity: `gammaChoose (z + 1) (w + 1) = (z + 1) / (w + 1) * gammaChoose z w`
whenever `z + 1 ≠ 0` and `w + 1 ≠ 0`. -/
theorem gammaChoose_add_one_add_one {z w : ℂ} (hz : z + 1 ≠ 0) (hw : w + 1 ≠ 0) :
    gammaChoose (z + 1) (w + 1) = (z + 1) / (w + 1) * gammaChoose z w := by
  rw [gammaChoose_def, gammaChoose_def, show z + 1 + 1 = (z + 1) + 1 by ring,
    show w + 1 + 1 = (w + 1) + 1 by ring, show z + 1 - (w + 1) + 1 = z - w + 1 by ring,
    Complex.Gamma_add_one _ hz, Complex.Gamma_add_one _ hw]
  by_cases h1 : Complex.Gamma (w + 1) = 0; · simp [h1]
  by_cases h2 : Complex.Gamma (z - w + 1) = 0; · simp [h2]
  field_simp [hw, h1, h2]

/-- Pascal's identity: `gammaChoose (z + 1) (w + 1) = gammaChoose z w + gammaChoose z (w + 1)`
whenever `z + 1 ≠ 0`, `w + 1 ≠ 0`, and `z - w ≠ 0`. -/
theorem gammaChoose_add_one_eq_add {z w : ℂ} (hz : z + 1 ≠ 0) (hw : w + 1 ≠ 0)
    (hzw : z - w ≠ 0) :
    gammaChoose (z + 1) (w + 1) = gammaChoose z w + gammaChoose z (w + 1) := by
  rw [gammaChoose_add_one_add_one hz hw, gammaChoose_add_one_right hw hzw]
  field_simp [hw]
  ring

/-! ### Bridges to `Ring.choose` and rising factorials -/

private lemma gammaChoose_natCast_succ (z : ℂ) (k : ℕ) :
    gammaChoose z ((k + 1 : ℕ) : ℂ) =
      (z - (k : ℂ)) / ((k : ℂ) + 1) * gammaChoose z (k : ℂ) := by
  rw [gammaChoose_def, gammaChoose_def, Nat.cast_succ,
    show (k : ℂ) + 1 + 1 = ((k + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial, Nat.factorial_succ]
  have hrec := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z - (k : ℂ))
  have harg : z - ((k : ℂ) + 1) + 1 = z - (k : ℂ) := by ring
  rw [harg, div_eq_mul_inv, Nat.cast_mul, mul_inv, hrec, div_eq_mul_inv, mul_inv,
    Nat.cast_add, Nat.cast_one]
  ring

private lemma ringChoose_complex_succ (z : ℂ) (k : ℕ) :
    Ring.choose z (k + 1) = (z - (k : ℂ)) / ((k : ℂ) + 1) * Ring.choose z k := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    pow_one, pow_zero, nsmul_one, Nat.factorial_succ]
  push_cast
  simp only [smul_eq_mul]
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp [hk_ne, hk1_ne]

/-- Compatibility with `Ring.choose`: for every `z : ℂ` with `∀ m : ℕ, z + 1 ≠ -(m : ℂ)` and
every `k : ℕ`, `gammaChoose z (k : ℂ) = Ring.choose z k`. -/
theorem gammaChoose_natCast_right_eq_ringChoose {z : ℂ} (hz : ∀ m : ℕ, z + 1 ≠ -(m : ℂ))
    (k : ℕ) :
    gammaChoose z (k : ℂ) = Ring.choose z k := by
  induction k with
  | zero => simp [Complex.Gamma_ne_zero hz]
  | succ k ih => rw [gammaChoose_natCast_succ, ringChoose_complex_succ, ih]

/-- Shifted symmetry bridge to `Ring.choose`: for `k ≤ n` and `∀ m : ℕ, z + 1 ≠ -(m : ℂ)`,
`gammaChoose ((n : ℂ) + z) ((k : ℂ) + z) = Ring.choose ((n : ℂ) + z) (n - k)`. -/
theorem gammaChoose_add_natCast_eq_ringChoose {n k : ℕ} (hkn : k ≤ n) {z : ℂ}
    (hz : ∀ m : ℕ, z + 1 ≠ -(m : ℂ)) :
    gammaChoose ((n : ℂ) + z) ((k : ℂ) + z) = Ring.choose ((n : ℂ) + z) (n - k) := by
  rw [← gammaChoose_sub,
    show (n : ℂ) + z - ((k : ℂ) + z) = ((n - k : ℕ) : ℂ) by rw [Nat.cast_sub hkn]; ring]
  exact gammaChoose_natCast_right_eq_ringChoose
    (fun m hm ↦ hz (m + n) (by push_cast; linear_combination hm)) (n - k)

private lemma add_one_ne_neg_nat_of_two_mul {z : ℂ} (hz : ∀ m : ℕ, 2 * z + 1 ≠ -(m : ℂ))
    (m : ℕ) : z + 1 ≠ -(m : ℂ) := fun h ↦
  hz (2 * m + 1) (by push_cast; linear_combination 2 * h)

private lemma ascPochhammer_eval_ne_zero_of_ne_neg_nat {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ))
    (k : ℕ) : (ascPochhammer ℂ k).eval z ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨m, _, hm⟩
  exact hz m (by linear_combination hm)

/-- Rising-factorial formula for `gammaChoose (2 * k + 2 * z) k` when
`∀ m : ℕ, 2 * z + 1 ≠ -(m : ℂ)`. -/
theorem gammaChoose_two_mul_add_two_mul (k : ℕ) {z : ℂ}
    (hz : ∀ m : ℕ, 2 * z + 1 ≠ -(m : ℂ)) :
    gammaChoose (2 * (k : ℂ) + 2 * z) (k : ℂ) =
      (2 : ℂ) ^ (2 * k) * (ascPochhammer ℂ k).eval (z + 1 / 2) *
        (ascPochhammer ℂ k).eval (z + 1) /
        ((k ! : ℂ) * (ascPochhammer ℂ k).eval (2 * z + 1)) := by
  have h2z : Complex.Gamma (2 * z + 1) ≠ 0 := Complex.Gamma_ne_zero hz
  have hG2k : Complex.Gamma (2 * (k : ℂ) + 2 * z + 1) =
      (ascPochhammer ℂ (2 * k)).eval (2 * z + 1) * Complex.Gamma (2 * z + 1) := by
    have h := Complex.Gamma_add_nat_div_Gamma_eq (n := 2 * k) (2 * z + 1) hz
    rw [show 2 * z + 1 + ((2 * k : ℕ) : ℂ) = 2 * (k : ℂ) + 2 * z + 1 by push_cast; ring] at h
    exact (div_eq_iff h2z).1 h
  have hGk : Complex.Gamma (2 * (k : ℂ) + 2 * z - (k : ℂ) + 1) =
      (ascPochhammer ℂ k).eval (2 * z + 1) * Complex.Gamma (2 * z + 1) := by
    have h := Complex.Gamma_add_nat_div_Gamma_eq (n := k) (2 * z + 1) hz
    rw [show 2 * z + 1 + (k : ℂ) = 2 * (k : ℂ) + 2 * z - (k : ℂ) + 1 by ring] at h
    exact (div_eq_iff h2z).1 h
  rw [gammaChoose_def, Complex.Gamma_nat_eq_factorial, hG2k, hGk, mul_comm ((k ! : ℂ)),
    mul_right_comm _ (Complex.Gamma (2 * z + 1)) (k ! : ℂ), mul_div_mul_right _ _ h2z,
    ascPochhammer_two_mul_add_one, mul_comm _ (k ! : ℂ)]

/-- Ratio formula for `gammaChoose (2 * k + 2 * z) k / gammaChoose (k + z) k` when
`∀ m : ℕ, 2 * z + 1 ≠ -(m : ℂ)`. -/
theorem gammaChoose_two_mul_add_two_mul_div (k : ℕ) {z : ℂ}
    (hz : ∀ m : ℕ, 2 * z + 1 ≠ -(m : ℂ)) :
    gammaChoose (2 * (k : ℂ) + 2 * z) (k : ℂ) / gammaChoose ((k : ℂ) + z) (k : ℂ) =
      (2 : ℂ) ^ (2 * k) * (ascPochhammer ℂ k).eval (z + 1 / 2) /
        (ascPochhammer ℂ k).eval (2 * z + 1) := by
  have hz1 : ∀ m : ℕ, z + 1 ≠ -(m : ℂ) := add_one_ne_neg_nat_of_two_mul hz
  have hGz : Complex.Gamma (z + 1) ≠ 0 := Complex.Gamma_ne_zero hz1
  have hpoch1 : (ascPochhammer ℂ k).eval (z + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_ne_neg_nat hz1 k
  have hpoch2 : (ascPochhammer ℂ k).eval (2 * z + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_ne_neg_nat hz k
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hkz : gammaChoose ((k : ℂ) + z) (k : ℂ) =
      (ascPochhammer ℂ k).eval (z + 1) / (k ! : ℂ) := by
    have h := Complex.Gamma_add_nat_div_Gamma_eq (n := k) (z + 1) hz1
    rw [show z + 1 + (k : ℂ) = (k : ℂ) + z + 1 by ring] at h
    rw [gammaChoose_def, add_sub_cancel_left, Complex.Gamma_nat_eq_factorial,
      (div_eq_iff hGz).1 h, mul_div_mul_right _ _ hGz]
  rw [gammaChoose_two_mul_add_two_mul k hz, hkz]
  field_simp [hk_ne, hpoch1, hpoch2]

/-! ### Complex and real digamma half-integer harmonic identities -/

/-- Complex digamma at half-integers:
`digamma (n + 1 / 2) = -2 * log 2 - γ + 2 * ∑ k ∈ Finset.range n, (2 * k + 1)⁻¹`. -/
theorem digamma_nat_add_half (n : ℕ) :
    Complex.digamma ((n : ℂ) + 1 / 2) =
      -2 * Complex.log 2 - Real.eulerMascheroniConstant +
        2 * ∑ k ∈ Finset.range n, (2 * (k : ℂ) + 1)⁻¹ := by
  have hhalf : ∀ m : ℕ, (1 / 2 : ℂ) ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    norm_num at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [add_comm (n : ℂ) (1 / 2), Complex.digamma_apply_add_nat hhalf n,
    Complex.digamma_one_half, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (1 / 2 : ℂ) + k = (2 * (k : ℂ) + 1) / 2 by ring, inv_div, div_eq_mul_inv]

/-- Real digamma at `1 / 2`: `Real.digamma (1 / 2) = -2 * Real.log 2 - γ`. -/
theorem real_digamma_one_half :
    Real.digamma (1 / 2) = -2 * Real.log 2 - Real.eulerMascheroniConstant := by
  apply Complex.ofReal_injective
  have h := Complex.digamma_one_half
  rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)] at h
  simpa [← Complex.digamma_ofReal] using h

/-- Real digamma at positive integers: `Real.digamma (n + 1) = harmonic n - γ`. -/
theorem real_digamma_nat_add_one (n : ℕ) :
    Real.digamma ((n : ℝ) + 1) = (harmonic n : ℝ) - Real.eulerMascheroniConstant := by
  apply Complex.ofReal_injective
  simpa [← Complex.digamma_ofReal] using Complex.digamma_nat_add_one n

/-- Real digamma at positive half-integers:
`Real.digamma (n + 1 / 2) = -2 * log 2 - γ + 2 * ∑ k ∈ Finset.range n, (2 * k + 1)⁻¹`. -/
theorem real_digamma_nat_add_half (n : ℕ) :
    Real.digamma ((n : ℝ) + 1 / 2) =
      -2 * Real.log 2 - Real.eulerMascheroniConstant +
        2 * ∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1)⁻¹ := by
  apply Complex.ofReal_injective
  have h := digamma_nat_add_half n
  rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)] at h
  simpa [← Complex.digamma_ofReal] using h

/-- Reflection symmetry of real digamma at half-integers:
`Real.digamma (1 / 2 - n) = Real.digamma (n + 1 / 2)` for every `n : ℕ`. -/
theorem real_digamma_one_half_sub_nat (n : ℕ) :
    Real.digamma (1 / 2 - (n : ℝ)) = Real.digamma ((n : ℝ) + 1 / 2) := by
  have hne : ∀ k : ℤ, ((n : ℂ) + 1 / 2) ≠ (k : ℂ) := by
    intro k hk
    have hr := congrArg Complex.re hk
    norm_num at hr
    have h2 : (2 * n + 1 : ℤ) = 2 * k := by
      exact_mod_cast (by linarith : 2 * (n : ℝ) + 1 = 2 * k)
    omega
  have hcos : Real.cos (Real.pi * ((n : ℝ) + 1 / 2)) = 0 := by
    rw [mul_add, Real.cos_add, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, mul_comm Real.pi (n : ℝ), Real.sin_nat_mul_pi,
      mul_zero, zero_mul, sub_zero]
  have hcot : Complex.cot ((Real.pi : ℂ) * ((n : ℂ) + 1 / 2)) = 0 := by
    rw [Complex.cot, show (Real.pi : ℂ) * ((n : ℂ) + 1 / 2) =
        ((Real.pi * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, hcos, Complex.ofReal_zero, zero_div]
  have href := Complex.digamma_one_sub hne
  rw [hcot, mul_zero, add_zero, show (1 : ℂ) - ((n : ℂ) + 1 / 2) = 1 / 2 - (n : ℂ) by ring] at href
  apply Complex.ofReal_injective
  simpa [← Complex.digamma_ofReal] using href

/-! ### Complex derivatives of `Complex.Gamma` and `gammaChoose` -/

/-- Complex derivative of `Complex.Gamma`: at every `z : ℂ` avoiding `-ℕ`,
`HasDerivAt Complex.Gamma (Complex.Gamma z * Complex.digamma z) z`. -/
theorem hasDerivAt_Gamma_eq_Gamma_mul_digamma {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    HasDerivAt Complex.Gamma (Complex.Gamma z * Complex.digamma z) z := by
  refine (Complex.differentiableAt_Gamma z hz).hasDerivAt.congr_deriv ?_
  rw [Complex.digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Complex.Gamma_ne_zero hz)]

/-- Chain-rule derivative of a composite `gammaChoose` function: if `f` and `g` are
differentiable at `t` with `f t + 1`, `g t + 1`, and `f t - g t + 1` avoiding `-ℕ`, then
`(d/du) gammaChoose (f u) (g u) |_{u = t}` equals `gammaChoose (f t) (g t)` times
`f' * digamma (f t + 1) - g' * digamma (g t + 1) - (f' - g') * digamma (f t - g t + 1)`. -/
theorem hasDerivAt_gammaChoose_comp {f g : ℂ → ℂ} {f' g' t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (hf_reg : ∀ m : ℕ, f t + 1 ≠ -(m : ℂ))
    (hg_reg : ∀ m : ℕ, g t + 1 ≠ -(m : ℂ))
    (hfg_reg : ∀ m : ℕ, f t - g t + 1 ≠ -(m : ℂ)) :
    HasDerivAt (fun u ↦ gammaChoose (f u) (g u))
      (gammaChoose (f t) (g t) *
        (f' * Complex.digamma (f t + 1) - g' * Complex.digamma (g t + 1) -
          (f' - g') * Complex.digamma (f t - g t + 1))) t := by
  have hA : HasDerivAt (fun u ↦ Complex.Gamma (f u + 1))
      (Complex.Gamma (f t + 1) * Complex.digamma (f t + 1) * f') t :=
    (hasDerivAt_Gamma_eq_Gamma_mul_digamma hf_reg).comp t (hf.add_const 1)
  have hB : HasDerivAt (fun u ↦ Complex.Gamma (g u + 1))
      (Complex.Gamma (g t + 1) * Complex.digamma (g t + 1) * g') t :=
    (hasDerivAt_Gamma_eq_Gamma_mul_digamma hg_reg).comp t (hg.add_const 1)
  have hC : HasDerivAt (fun u ↦ Complex.Gamma (f u - g u + 1))
      (Complex.Gamma (f t - g t + 1) * Complex.digamma (f t - g t + 1) * (f' - g')) t :=
    (hasDerivAt_Gamma_eq_Gamma_mul_digamma hfg_reg).comp t ((hf.sub hg).add_const 1)
  have hB_ne : Complex.Gamma (g t + 1) ≠ 0 := Complex.Gamma_ne_zero hg_reg
  have hC_ne : Complex.Gamma (f t - g t + 1) ≠ 0 := Complex.Gamma_ne_zero hfg_reg
  have hdiv := hA.div (hB.mul hC) (mul_ne_zero hB_ne hC_ne)
  have hfun : (fun u ↦ gammaChoose (f u) (g u)) =
      fun u ↦ Complex.Gamma (f u + 1) /
        (Complex.Gamma (g u + 1) * Complex.Gamma (f u - g u + 1)) :=
    funext fun u ↦ gammaChoose_def (f u) (g u)
  rw [hfun]
  refine hdiv.congr_deriv ?_
  rw [gammaChoose_def]
  simp only [Pi.mul_apply]
  field_simp [hB_ne, hC_ne]
  ring

/-- Derivative with respect to a common shift `u ↦ gammaChoose (n + u) (k + u)` when
`∀ m : ℕ, z + 1 ≠ -(m : ℂ)`. -/
theorem hasDerivAt_gammaChoose_add_nat_add (n k : ℕ) {z : ℂ}
    (hz : ∀ m : ℕ, z + 1 ≠ -(m : ℂ)) :
    HasDerivAt (fun u ↦ gammaChoose ((n : ℂ) + u) ((k : ℂ) + u))
      (gammaChoose ((n : ℂ) + z) ((k : ℂ) + z) *
        (Complex.digamma ((n : ℂ) + z + 1) - Complex.digamma ((k : ℂ) + z + 1))) z := by
  by_cases hkn : k ≤ n
  · have hn_reg : ∀ m : ℕ, (n : ℂ) + z + 1 ≠ -(m : ℂ) := fun m hm ↦
      hz (m + n) (by push_cast; linear_combination hm)
    have hk_reg : ∀ m : ℕ, (k : ℂ) + z + 1 ≠ -(m : ℂ) := fun m hm ↦
      hz (m + k) (by push_cast; linear_combination hm)
    have hnk_reg : ∀ m : ℕ, (n : ℂ) + z - ((k : ℂ) + z) + 1 ≠ -(m : ℂ) := by
      intro m hm
      have hre := congrArg Complex.re hm
      have hsub : ((n - k : ℕ) : ℝ) + 1 = -(m : ℝ) := by
        simpa [Nat.cast_sub hkn] using hre
      linarith [Nat.cast_nonneg (α := ℝ) (n - k), Nat.cast_nonneg (α := ℝ) m]
    have hd := hasDerivAt_gammaChoose_comp
      ((hasDerivAt_id' z).const_add (n : ℂ)) ((hasDerivAt_id' z).const_add (k : ℂ))
      hn_reg hk_reg hnk_reg
    refine hd.congr_deriv ?_
    ring
  · have harg : ∀ u : ℂ, gammaChoose ((n : ℂ) + u) ((k : ℂ) + u) = 0 := fun u ↦ by
      rw [gammaChoose_def]
      have hdiff : (n : ℂ) + u - ((k : ℂ) + u) + 1 = -((k - n - 1 : ℕ) : ℂ) := by
        have h : (n : ℂ) + ((k - n - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by
          exact_mod_cast (show n + (k - n - 1) + 1 = k by omega)
        linear_combination h
      rw [hdiff, Complex.Gamma_neg_nat_eq_zero, mul_zero, div_zero]
    simp_rw [harg, zero_mul]
    exact hasDerivAt_const z (0 : ℂ)

/-- Derivative with respect to an upper shift `u ↦ gammaChoose (n + u) k` for `k ≤ n` and
`∀ m : ℕ, z + 1 ≠ -(m : ℂ)`. -/
theorem hasDerivAt_gammaChoose_add_nat_const {n k : ℕ} (hkn : k ≤ n) {z : ℂ}
    (hz : ∀ m : ℕ, z + 1 ≠ -(m : ℂ)) :
    HasDerivAt (fun u ↦ gammaChoose ((n : ℂ) + u) (k : ℂ))
      (gammaChoose ((n : ℂ) + z) (k : ℂ) *
        (Complex.digamma ((n : ℂ) + z + 1) -
          Complex.digamma (((n - k : ℕ) : ℂ) + z + 1))) z := by
  have hd := hasDerivAt_gammaChoose_add_nat_add n (n - k) hz
  have hpt (u : ℂ) : gammaChoose ((n : ℂ) + u) (((n - k : ℕ) : ℂ) + u) =
      gammaChoose ((n : ℂ) + u) (k : ℂ) := by
    rw [← gammaChoose_sub,
      show (n : ℂ) + u - (((n - k : ℕ) : ℂ) + u) = (k : ℂ) by rw [Nat.cast_sub hkn]; ring]
  simpa only [hpt] using hd

/-- Derivative with respect to the shift `u ↦ gammaChoose (2 * k + 2 * u) k` when
`∀ m : ℕ, 2 * z + 1 ≠ -(m : ℂ)`. -/
theorem hasDerivAt_gammaChoose_two_mul_add_two_mul (k : ℕ) {z : ℂ}
    (hz : ∀ m : ℕ, 2 * z + 1 ≠ -(m : ℂ)) :
    HasDerivAt (fun u ↦ gammaChoose (2 * (k : ℂ) + 2 * u) (k : ℂ))
      (gammaChoose (2 * (k : ℂ) + 2 * z) (k : ℂ) *
        (2 * (Complex.digamma (2 * (k : ℂ) + 2 * z + 1) -
          Complex.digamma ((k : ℂ) + 2 * z + 1)))) z := by
  have hf : HasDerivAt (fun u : ℂ ↦ 2 * (k : ℂ) + 2 * u) 2 z := by
    simpa using ((hasDerivAt_id' z).const_mul 2).const_add (2 * (k : ℂ))
  have hg : HasDerivAt (fun _ : ℂ ↦ (k : ℂ)) 0 z := hasDerivAt_const z (k : ℂ)
  have hf_reg : ∀ m : ℕ, 2 * (k : ℂ) + 2 * z + 1 ≠ -(m : ℂ) := fun m hm ↦
    hz (m + 2 * k) (by push_cast; linear_combination hm)
  have hg_reg : ∀ m : ℕ, (k : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    norm_num at hre
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
  have hfg_reg : ∀ m : ℕ, 2 * (k : ℂ) + 2 * z - (k : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦
    hz (m + k) (by push_cast; linear_combination hm)
  have hd := hasDerivAt_gammaChoose_comp hf hg hf_reg hg_reg hfg_reg
  refine hd.congr_deriv ?_
  rw [show 2 * (k : ℂ) + 2 * z - (k : ℂ) + 1 = (k : ℂ) + 2 * z + 1 by ring]
  ring

/-! ### Concrete evaluation, derivative, and sharpness witnesses -/

/-- Explicit half-integer diagonal witness `gammaChoose (1 / 2) (1 / 2) = 1`. -/
theorem gammaChoose_half_half : gammaChoose (1 / 2 : ℂ) (1 / 2 : ℂ) = 1 := by
  refine gammaChoose_self (Complex.Gamma_ne_zero fun m hm ↦ ?_)
  have hre := congrArg Complex.re hm
  norm_num at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Explicit half-integer witness `gammaChoose (5 / 2) 2 = 15 / 8`. -/
theorem gammaChoose_five_halves_two : gammaChoose (5 / 2 : ℂ) (2 : ℂ) = 15 / 8 := by
  have hz : ∀ m : ℕ, (5 / 2 : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    norm_num at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := gammaChoose_natCast_right_eq_ringChoose hz 2
  rw [Nat.cast_ofNat, Ring.choose_eq_smul, descPochhammer_succ_right, descPochhammer_one,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast] at h
  rw [h]
  norm_num

/-- Sharpness witness for `gammaChoose_natCast_right_eq_ringChoose`: at the pole `z = -1`,
`gammaChoose (-1) 1 = 0 ≠ -1 = Ring.choose (-1) 1`, showing `∀ m, z + 1 ≠ -m` is necessary. -/
theorem gammaChoose_neg_one_one_ne_ringChoose :
    gammaChoose (-1 : ℂ) (1 : ℂ) ≠ Ring.choose (-1 : ℂ) 1 := by
  have h1 : gammaChoose (-1 : ℂ) (1 : ℂ) = 0 := by
    rw [gammaChoose_def]
    norm_num [Complex.Gamma_zero]
  have h2 : Ring.choose (-1 : ℂ) 1 = -1 := Ring.choose_one_right (-1 : ℂ)
  rw [h1, h2]
  norm_num

/-- Concrete derivative witness at `z = 0`:
`(d/du) gammaChoose (2 + 2 * u) 1 |_{u = 0} = 2`. -/
theorem hasDerivAt_gammaChoose_two_mul_add_two_mul_witness :
    HasDerivAt (fun u : ℂ ↦ gammaChoose (2 + 2 * u) 1) 2 0 := by
  have h0 : ∀ m : ℕ, 2 * (0 : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    norm_num at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd := hasDerivAt_gammaChoose_two_mul_add_two_mul 1 h0
  simp only [Nat.cast_one, mul_one, mul_zero, add_zero] at hd
  refine hd.congr_deriv ?_
  have hg21 : gammaChoose (2 : ℂ) (1 : ℂ) = 2 := by simp
  have hdig : Complex.digamma (3 : ℂ) - Complex.digamma (2 : ℂ) = 1 / 2 := by
    rw [show (3 : ℂ) = (2 : ℂ) + 1 by norm_num,
      Complex.digamma_apply_add_one 2 (fun m hm ↦ by
        have hre := congrArg Complex.re hm
        norm_num at hre
        linarith [Nat.cast_nonneg (α := ℝ) m])]
    ring
  rw [hg21, show (2 : ℂ) + 1 = 3 by norm_num, show (1 : ℂ) + 1 = 2 by norm_num, hdig]
  norm_num

/-- Concrete reflection evaluation: `Real.digamma (-1 / 2) = -2 * Real.log 2 - γ + 2`. -/
theorem real_digamma_neg_half :
    Real.digamma (-1 / 2) = -2 * Real.log 2 - Real.eulerMascheroniConstant + 2 := by
  have h := real_digamma_one_half_sub_nat 1
  rw [show (1 / 2 : ℝ) - (1 : ℕ) = -1 / 2 by norm_num,
    show ((1 : ℕ) : ℝ) + 1 / 2 = (1 : ℕ) + 1 / 2 by norm_num,
    real_digamma_nat_add_half 1] at h
  simpa using h

end Papers.arxiv_2205_05905

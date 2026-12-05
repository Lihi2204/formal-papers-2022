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

public import PaperLib.NumberTheory.LSeries.HurwitzLerchZeta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Basic Definitions, Branch-Cut Identities, and Root-of-Unity Filters

This module sets up the auxiliary definitions and complex-analytic lemmas underlying
Reynolds and Stauffer (`arXiv:2204.03821v1`):

1. **Secant and Lerch parameter shifts**: `sec`, `lerchShiftLeft`, and `lerchShiftRight`,
   together with the scaling relation `((n * (r + 1) - 1 : ℕ) : ℂ) + lerchShiftLeft a =
   (n : ℂ) * ((r : ℂ) + lerchShiftRight a n)`.
2. **Branch-cut identities**: positive-real scaling `((n : ℂ) * w) ^ k = (n : ℂ) ^ k * w ^ k`
   and `(Complex.I * (n : ℂ)) ^ k = Complex.I ^ k * (n : ℂ) ^ k` for all `k : ℂ`.
3. **Unit-disk norm bounds**: `‖-Complex.exp (2 * Complex.I * z)‖ < 1` when `0 < z.im` and
   `‖-Complex.exp (2 * Complex.I * z)‖ ≤ 1` when `0 ≤ z.im`.
4. **Prime root-of-unity filter and series re-indexing**: evaluation of
   `∑ p ∈ Finset.range n, Complex.exp (2 * π * Complex.I * (y + 1) * p * q / n)` for an odd prime
   `n` with `¬ n ∣ q`, the odd-prime sign identity `(-1 : ℂ) ^ (n * (r + 1) - 1) = (-1 : ℂ) ^ r`,
   and re-indexing of `HasSum` supported on `{y : ℕ | n ∣ y + 1}`.

## Main declarations

- `Papers.arxiv_2204_03821.sec`
- `Papers.arxiv_2204_03821.lerchShiftLeft`
- `Papers.arxiv_2204_03821.lerchShiftRight`
- `Papers.arxiv_2204_03821.natCast_mul_cpow`
- `Papers.arxiv_2204_03821.I_mul_natCast_cpow`
- `Papers.arxiv_2204_03821.sum_exp_two_pi_I_mul_div_prime`
- `Papers.arxiv_2204_03821.hasSum_reindex_dvd_succ`

## Source correspondence

- `main.tex` (`arXiv:2204.03821v1`, Sections 1–5):
  - Eq. (3.1), Eq. (4.1), and Theorem 5.1 / Eq. (5.1): parameter shift `1 - i log(a) / 2` vs
    `1 - i log(a) / (2 n)`, root-of-unity filter over `p ∈ {0, ..., n - 1}`, and subseries
    extraction `y + 1 = n (r + 1)`.
  - Examples 5.3–5.5 (`main.tex:219-250`): complex secant `sec z = (cos z)⁻¹`.

## Formalization notes

See `MainTheorem.lean`, `Examples.lean`, and `README.md#formalization-notes` for statement
discrepancies in `arXiv:2204.03821v1` (odd prime `n ≠ 2` and `¬ n ∣ q`).
-/

public section

namespace Papers.arxiv_2204_03821

open Complex Real Filter Set
open scoped Topology

/-! ### Secant and Lerch Parameter Shifts -/

/-- The complex secant function $\sec(z) = (\cos z)^{-1}$. -/
@[expose]
noncomputable def sec (z : ℂ) : ℂ :=
  (Complex.cos z)⁻¹

/-- Definitional unfolding of `sec`. -/
theorem sec_def (z : ℂ) : sec z = (Complex.cos z)⁻¹ :=
  rfl

/-- Evaluation lemma for `sec`. -/
@[simp, grind =]
theorem sec_eq_inv_cos (z : ℂ) : sec z = (Complex.cos z)⁻¹ :=
  rfl

/-- The shifted Hurwitz–Lerch third parameter $1 - \frac{i}{2} \log a$. -/
@[expose]
noncomputable def lerchShiftLeft (a : ℂ) : ℂ :=
  1 - Complex.I / 2 * Complex.log a

/-- Definitional unfolding of `lerchShiftLeft`. -/
theorem lerchShiftLeft_def (a : ℂ) : lerchShiftLeft a = 1 - Complex.I / 2 * Complex.log a :=
  rfl

/-- Evaluation lemma for `lerchShiftLeft`. -/
@[simp, grind =]
theorem lerchShiftLeft_apply (a : ℂ) : lerchShiftLeft a = 1 - Complex.I / 2 * Complex.log a :=
  rfl

/-- The scaled shifted Hurwitz–Lerch third parameter $1 - \frac{i \log a}{2 n}$. -/
@[expose]
noncomputable def lerchShiftRight (a : ℂ) (n : ℕ) : ℂ :=
  1 - Complex.I * Complex.log a / (2 * (n : ℂ))

/-- Definitional unfolding of `lerchShiftRight`. -/
theorem lerchShiftRight_def (a : ℂ) (n : ℕ) :
    lerchShiftRight a n = 1 - Complex.I * Complex.log a / (2 * (n : ℂ)) :=
  rfl

/-- Evaluation lemma for `lerchShiftRight`. -/
@[simp, grind =]
theorem lerchShiftRight_apply (a : ℂ) (n : ℕ) :
    lerchShiftRight a n = 1 - Complex.I * Complex.log a / (2 * (n : ℂ)) :=
  rfl

/-- Scaling relation between the shifted denominators `y + lerchShiftLeft a` at `y = n (r + 1) - 1`
and `r + lerchShiftRight a n` for `1 ≤ n`. -/
theorem natCast_sub_one_add_lerchShiftLeft {n : ℕ} (hn : 1 ≤ n) (a : ℂ) (r : ℕ) :
    ((n * (r + 1) - 1 : ℕ) : ℂ) + lerchShiftLeft a =
      (n : ℂ) * ((r : ℂ) + lerchShiftRight a n) := by
  have h1 : 1 ≤ n * (r + 1) := Nat.mul_pos hn (Nat.succ_pos r)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub h1, lerchShiftLeft_apply, lerchShiftRight_apply]
  push_cast
  field_simp [hn0]
  ring

/-- Pole-avoidance transfer: if `(y : ℂ) + lerchShiftLeft a ≠ 0` for all `y : ℕ`, then
`(r : ℂ) + lerchShiftRight a n ≠ 0` for all `r : ℕ` whenever `1 ≤ n`. -/
theorem add_lerchShiftRight_ne_zero {n : ℕ} (hn : 1 ≤ n) {a : ℂ}
    (ha : ∀ y : ℕ, (y : ℂ) + lerchShiftLeft a ≠ 0) (r : ℕ) :
    (r : ℂ) + lerchShiftRight a n ≠ 0 := by
  intro hr
  have h := natCast_sub_one_add_lerchShiftLeft hn a r
  rw [hr, mul_zero] at h
  exact ha (n * (r + 1) - 1) h

/-! ### Positive-Real Complex Power Scaling -/

/-- Multiplying a nonzero complex number `w` by a positive natural number `n` respects complex
powers `((n : ℂ) * w) ^ k = (n : ℂ) ^ k * w ^ k` for every exponent `k : ℂ`. -/
theorem natCast_mul_cpow {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : w ≠ 0) (k : ℂ) :
    ((n : ℂ) * w) ^ k = (n : ℂ) ^ k * w ^ k := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hlog : Complex.log ((n : ℂ) * w) = Complex.log (n : ℂ) + Complex.log w := by
    rw [← Complex.ofReal_natCast, Complex.log_ofReal_mul hnR hw, Complex.ofReal_log hnR.le]
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hnC hw), hlog, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero hnC, ← Complex.cpow_def_of_ne_zero hw]

/-- For every positive natural number `n` and every `k : ℂ`,
`(Complex.I * (n : ℂ)) ^ k = Complex.I ^ k * (n : ℂ) ^ k`. -/
theorem I_mul_natCast_cpow {n : ℕ} (hn : 0 < n) (k : ℂ) :
    (Complex.I * (n : ℂ)) ^ k = Complex.I ^ k * (n : ℂ) ^ k := by
  rw [mul_comm, natCast_mul_cpow hn Complex.I_ne_zero k, mul_comm]

/-! ### Unit-Disk Norm Bounds -/

/-- Norm formula for `-Complex.exp (2 * Complex.I * z)`. -/
theorem norm_neg_exp_two_mul_I_mul (z : ℂ) :
    ‖-Complex.exp (2 * Complex.I * z)‖ = Real.exp (-2 * z.im) := by
  rw [norm_neg, Complex.norm_exp]
  congr 1
  simp [mul_re]

/-- When `0 < z.im`, `-Complex.exp (2 * Complex.I * z)` lies strictly inside the open unit disk. -/
theorem norm_neg_exp_two_mul_I_mul_lt_one {z : ℂ} (hz : 0 < z.im) :
    ‖-Complex.exp (2 * Complex.I * z)‖ < 1 := by
  rw [norm_neg_exp_two_mul_I_mul, Real.exp_lt_one_iff]
  linarith

/-- When `0 ≤ z.im`, `-Complex.exp (2 * Complex.I * z)` lies in the closed unit disk. -/
theorem norm_neg_exp_two_mul_I_mul_le_one {z : ℂ} (hz : 0 ≤ z.im) :
    ‖-Complex.exp (2 * Complex.I * z)‖ ≤ 1 := by
  rw [norm_neg_exp_two_mul_I_mul, Real.exp_le_one_iff]
  linarith

/-! ### Prime Root-of-Unity Filter and Subseries Re-indexing -/

/-- For a prime `n` with `¬ n ∣ q`, the `n`-th root of unity
`Complex.exp (2 * π * Complex.I * (y + 1) * q / n)` equals `1` if and only if `n ∣ y + 1`. -/
theorem exp_two_pi_I_mul_div_eq_one_iff {n q : ℕ} (hn : Nat.Prime n) (hq : ¬ n ∣ q) (y : ℕ) :
    Complex.exp (2 * (π : ℂ) * Complex.I * ((y + 1 : ℕ) : ℂ) * (q : ℂ) / (n : ℂ)) = 1 ↔
      n ∣ y + 1 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
  have hpi : (2 * (π : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨j, hj⟩
    have hmul : ((y + 1 : ℕ) : ℂ) * (q : ℂ) = (j : ℂ) * (n : ℂ) := by
      have h1 : 2 * (π : ℂ) * Complex.I * (((y + 1 : ℕ) : ℂ) * (q : ℂ)) =
          2 * (π : ℂ) * Complex.I * ((j : ℂ) * (n : ℂ)) := by
        calc 2 * (π : ℂ) * Complex.I * (((y + 1 : ℕ) : ℂ) * (q : ℂ))
            = (2 * (π : ℂ) * Complex.I * ((y + 1 : ℕ) : ℂ) * (q : ℂ) / (n : ℂ)) * (n : ℂ) := by
              field_simp [hn0]
          _ = ((j : ℂ) * (2 * (π : ℂ) * Complex.I)) * (n : ℂ) := by rw [hj]
          _ = 2 * (π : ℂ) * Complex.I * ((j : ℂ) * (n : ℂ)) := by ring
      exact mul_left_cancel₀ hpi h1
    have hint : (((y + 1) * q : ℕ) : ℤ) = j * (n : ℤ) := by
      exact_mod_cast hmul
    have hdvdZ : (n : ℤ) ∣ (((y + 1) * q : ℕ) : ℤ) := ⟨j, by linarith⟩
    have hdvdN : n ∣ (y + 1) * q := Int.natCast_dvd_natCast.mp hdvdZ
    exact (hn.dvd_mul.mp hdvdN).resolve_right hq
  · rintro ⟨c, hc⟩
    refine ⟨(c * q : ℕ), ?_⟩
    have hcC : ((y + 1 : ℕ) : ℂ) = (n : ℂ) * (c : ℂ) := by exact_mod_cast hc
    rw [hcC]
    push_cast
    field_simp [hn0]

/-- Finite root-of-unity sum over `p ∈ Finset.range n` for a prime `n` with `¬ n ∣ q`. -/
theorem sum_exp_two_pi_I_mul_div_prime {n q : ℕ} (hn : Nat.Prime n) (hq : ¬ n ∣ q) (y : ℕ) :
    (∑ p ∈ Finset.range n,
      Complex.exp (2 * (π : ℂ) * Complex.I * ((y + 1 : ℕ) : ℂ) * (p : ℂ) * (q : ℂ) / (n : ℂ))) =
      if n ∣ y + 1 then (n : ℂ) else 0 := by
  let ω : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I * ((y + 1 : ℕ) : ℂ) * (q : ℂ) / (n : ℂ))
  have hsum_pow :
      (∑ p ∈ Finset.range n,
        Complex.exp
          (2 * (π : ℂ) * Complex.I * ((y + 1 : ℕ) : ℂ) * (p : ℂ) * (q : ℂ) / (n : ℂ))) =
      ∑ p ∈ Finset.range n, ω ^ p := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum_pow]
  by_cases hdvd : n ∣ y + 1
  · have hω : ω = 1 := (exp_two_pi_I_mul_div_eq_one_iff hn hq y).mpr hdvd
    simp [hdvd, hω]
  · have hω : ω ≠ 1 := fun h ↦ hdvd ((exp_two_pi_I_mul_div_eq_one_iff hn hq y).mp h)
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
    have hωn : ω ^ n = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * (π : ℂ) * Complex.I * ((y + 1 : ℕ) : ℂ) * (q : ℂ) / (n : ℂ)) =
          (((y + 1) * q : ℕ) : ℤ) * (2 * (π : ℂ) * Complex.I) := by
        push_cast
        field_simp [hn0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (((y + 1) * q : ℕ) : ℤ)
    rw [ite_eq_right hdvd, geom_sum_eq hω, hωn, sub_self, zero_div]

/-- Parity sign identity for an odd prime `n`: `(-1 : ℂ) ^ (n * (r + 1) - 1) = (-1 : ℂ) ^ r`. -/
theorem neg_one_pow_prime_mul_succ_sub_one {n : ℕ} (hn : Nat.Prime n) (hn2 : n ≠ 2) (r : ℕ) :
    (-1 : ℂ) ^ (n * (r + 1) - 1) = (-1 : ℂ) ^ r := by
  have hodd : Odd n := hn.odd_of_ne_two hn2
  have h1 : 1 ≤ n * (r + 1) := Nat.mul_pos hn.pos (Nat.succ_pos r)
  have hpow : (-1 : ℂ) ^ (n * (r + 1)) = (-1 : ℂ) ^ (r + 1) := by
    rw [pow_mul, hodd.neg_one_pow]
  have hstep : (-1 : ℂ) * (-1 : ℂ) ^ (n * (r + 1) - 1) = (-1 : ℂ) * (-1 : ℂ) ^ r := by
    calc (-1 : ℂ) * (-1 : ℂ) ^ (n * (r + 1) - 1)
        = (-1 : ℂ) ^ (n * (r + 1) - 1 + 1) := by rw [pow_succ']
      _ = (-1 : ℂ) ^ (n * (r + 1)) := by rw [Nat.sub_add_cancel h1]
      _ = (-1 : ℂ) ^ (r + 1) := hpow
      _ = (-1 : ℂ) * (-1 : ℂ) ^ r := by rw [pow_succ']
  exact mul_left_cancel₀ (by norm_num : (-1 : ℂ) ≠ 0) hstep

/-- Re-indexing a `HasSum` supported on `{y : ℕ | n ∣ y + 1}` (`0 < n`) along the bijection
`r ↦ n * (r + 1) - 1`. -/
theorem hasSum_reindex_dvd_succ {n : ℕ} (hn : 0 < n) {f : ℕ → ℂ} {S : ℂ}
    (hsupp : ∀ y : ℕ, ¬ n ∣ y + 1 → f y = 0)
    (hsum : HasSum (fun r : ℕ ↦ f (n * (r + 1) - 1)) S) :
    HasSum f S := by
  let g : ℕ → ℕ := fun r ↦ n * (r + 1) - 1
  have hginj : Function.Injective g := by
    intro r₁ r₂ h
    dsimp only [g] at h
    have h1 : 1 ≤ n * (r₁ + 1) := Nat.mul_pos hn (Nat.succ_pos r₁)
    have h2 : 1 ≤ n * (r₂ + 1) := Nat.mul_pos hn (Nat.succ_pos r₂)
    have heq : n * (r₁ + 1) = n * (r₂ + 1) := by omega
    exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left hn heq)
  have hrange : ∀ y : ℕ, y ∉ Set.range g → f y = 0 := by
    intro y hy
    refine hsupp y fun hdvd ↦ hy ?_
    obtain ⟨c, hc⟩ := hdvd
    have hc_pos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | hpos
      · simp at hc
      · exact hpos
    refine ⟨c - 1, ?_⟩
    dsimp only [g]
    have hc1 : c - 1 + 1 = c := Nat.sub_add_cancel hc_pos
    rw [hc1, ← hc]
    exact Nat.add_sub_cancel y 1
  exact (Function.Injective.hasSum_iff hginj hrange).mp hsum

end Papers.arxiv_2204_03821

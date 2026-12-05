module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mortaza Bayat, Hossein Teimoori Faal, "A
   Generalization of Tepper's Identity", arXiv:2205.04237 (v1),
   https://arxiv.org/abs/2205.04237. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2205_04237.CombinatorialMethod

/-!
# Tepper's Identity and Wilson's Theorem

This module formalizes Sections 1 and 3 of Mortaza Bayat and Hossein Teimoori Faal,
*A Generalization of Tepper's Identity* (`arXiv:2205.04237v1`).

## Main declarations

- `Papers.arxiv_2205_04237.intro_binomial_cube` and
  `Papers.arxiv_2205_04237.intro_tepper_cube`: third-row Pascal triangle identities from the
  introduction.
- `Papers.arxiv_2205_04237.tepper_binomial_expansion`: repaired binomial-expansion identity for
  the alternating sum in Tepper's identity.
- `Papers.arxiv_2205_04237.printed_equt5_counterexample`: counterexample to the printed
  binomial-expansion equation in Section 3.
- `Papers.arxiv_2205_04237.alternating_choose_mul_neg_pow_eq_zero` and
  `Papers.arxiv_2205_04237.alternating_choose_mul_neg_pow_self`: alternating binomial sums of
  powers `(-k)^(n - j)` for `1 ≤ j ≤ n` and `j = 0`.
- `Papers.arxiv_2205_04237.tepper_identity`: Tepper's identity
  `∑_{k=0}^n (-1)^k * C(n, k) * (x - k)^n = n!`.
- `Papers.arxiv_2205_04237.wilson_theorem_of_odd_prime` and
  `Papers.arxiv_2205_04237.wilson_theorem_zmod_of_odd_prime`: Wilson's theorem for odd primes,
  derived from Tepper's identity and Fermat's little theorem.

## Source correspondence

- Introduction third-row identities (`main.tex`, lines 92, 97):
  `intro_binomial_cube`, `intro_tepper_cube`.
- Tepper's identity (`main.tex`, lines 110–113, Eq. (1), proved at lines 258–277):
  `tepper_binomial_expansion`, `alternating_choose_mul_neg_pow_eq_zero`,
  `alternating_choose_mul_neg_pow_self`, `tepper_identity`.
- Wilson's theorem (Theorem 3.1, `main.tex`, lines 281–317):
  `factorial_pred_eq_sum_choose_mul_pow`, `factorial_pred_modEq_sum_Icc`,
  `wilson_theorem_of_odd_prime`, `wilson_theorem_zmod_of_odd_prime`.
-/

public section

namespace Papers.arxiv_2205_04237

open Finset

/-- Third-row Newton binomial expansion from the introduction (`main.tex`, line 92). -/
theorem intro_binomial_cube {R : Type*} [CommRing R] (x : R) :
    (1 : R) * x ^ 0 + 3 * x ^ 1 + 3 * x ^ 2 + 1 * x ^ 3 = (1 + x) ^ 3 := by
  ring

/-- Third-row instance of Tepper's identity from the introduction (`main.tex`, line 97). -/
theorem intro_tepper_cube {R : Type*} [CommRing R] (x : R) :
    (1 : R) * (x - 0) ^ 3 - 3 * (x - 1) ^ 3 + 3 * (x - 2) ^ 3 - 1 * (x - 3) ^ 3 =
      ((3 : ℕ).factorial : R) := by
  have hfac : ((3 : ℕ).factorial : R) = 6 := by
    norm_cast
  rw [hfac]
  ring

/-- Repaired binomial expansion of the alternating sum in Tepper's identity (`main.tex`,
lines 258–266, Eq. (6)), restoring the omitted `(-1)^k` and `C(n, j)` factors. -/
theorem tepper_binomial_expansion {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * (x - (k : R)) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * x ^ j *
          ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ k * (n.choose k : R) * (-(k : R)) ^ (n - j) := by
  have hexp :
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * (x - (k : R)) ^ n =
        ∑ k ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (n + 1),
            (-1 : R) ^ k * (n.choose k : R) *
              (x ^ j * (-(k : R)) ^ (n - j) * (n.choose j : R)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sub_eq_add_neg, add_pow x (-(k : R)) n, Finset.mul_sum]
  rw [hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Counterexample showing that printed Eq. (6) (`main.tex`, lines 258–266) fails at
`n = 2`, `x = 1` because `(-1)^k` and `C(n, j)` were omitted on the right-hand side. -/
theorem printed_equt5_counterexample :
    (∑ k ∈ Finset.range (2 + 1),
        (-1 : ℝ) ^ k * ((2 : ℕ).choose k : ℝ) * ((1 : ℝ) - (k : ℝ)) ^ 2) ≠
      ∑ j ∈ Finset.range (2 + 1),
        (1 : ℝ) ^ j *
          ∑ k ∈ Finset.range (2 + 1), ((2 : ℕ).choose k : ℝ) * (-(k : ℝ)) ^ (2 - j) := by
  norm_num [Finset.sum_range_succ]

/-- Vanishing of the inner alternating sum `∑_{k=0}^n (-1)^k * C(n, k) * (-k)^(n - j)` for
`1 ≤ j ≤ n` (`main.tex`, lines 271–272). -/
theorem alternating_choose_mul_neg_pow_eq_zero {R : Type*} [CommRing R] {n j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : R) ^ k * (n.choose k : R) * (-(k : R)) ^ (n - j) = 0 := by
  by_cases hjeq : j = n
  · subst hjeq
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hbin :
        ∑ k ∈ Finset.range (j + 1), (-1 : R) ^ k * (j.choose k : R) =
          ((-1 : R) + 1) ^ j := by
      rw [add_pow (-1 : R) 1 j]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    rw [hbin]
    simp [zero_pow (by omega : j ≠ 0)]
  · have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0not : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
    rw [hrange, Finset.sum_insert h0not]
    have hp : 1 ≤ n - j := by omega
    have hpn : n - j < n := by omega
    have h0 :
        (-1 : R) ^ (0 : ℕ) * (n.choose 0 : R) * (-((0 : ℕ) : R)) ^ (n - j) = 0 := by
      simp [zero_pow (by omega : n - j ≠ 0)]
    rw [h0, zero_add]
    have hfact :
        ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ k * (n.choose k : R) * (-(k : R)) ^ (n - j) =
          -((-1 : R) ^ (n - j)) *
            ∑ k ∈ Finset.Icc 1 n,
              (-1 : R) ^ (k - 1) * (n.choose k : R) * (k : R) ^ (n - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hsign : (-1 : R) ^ k = -((-1 : R) ^ (k - 1)) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      rw [neg_eq_neg_one_mul (k : R), mul_pow, hsign]
      ring
    rw [hfact, alternating_choose_mul_pow_eq_zero hp hpn, mul_zero]

/-- Evaluation of the constant-term alternating sum
`∑_{k=0}^n (-1)^k * C(n, k) * (-k)^n = n!` (`main.tex`, lines 273–274). -/
theorem alternating_choose_mul_neg_pow_self {R : Type*} [CommRing R] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : R) ^ k * (n.choose k : R) * (-(k : R)) ^ n = (n.factorial : R) := by
  cases n with
  | zero =>
    simp
  | succ m =>
    have hrange : Finset.range (m + 1 + 1) = insert 0 (Finset.Icc 1 (m + 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0not : (0 : ℕ) ∉ Finset.Icc 1 (m + 1) := by simp
    rw [hrange, Finset.sum_insert h0not]
    have h0 :
        (-1 : R) ^ (0 : ℕ) * ((m + 1).choose 0 : R) * (-((0 : ℕ) : R)) ^ (m + 1) = 0 := by
      simp [zero_pow (Nat.succ_ne_zero m)]
    rw [h0, zero_add]
    have hfact :
        ∑ k ∈ Finset.Icc 1 (m + 1),
            (-1 : R) ^ k * ((m + 1).choose k : R) * (-(k : R)) ^ (m + 1) =
          (-1 : R) ^ (m + 2) *
            ∑ k ∈ Finset.Icc 1 (m + 1),
              (-1 : R) ^ (k - 1) * ((m + 1).choose k : R) * (k : R) ^ (m + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hsign : (-1 : R) ^ k = -((-1 : R) ^ (k - 1)) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      rw [neg_eq_neg_one_mul (k : R), mul_pow, hsign]
      ring
    rw [hfact, alternating_choose_mul_pow_self (Nat.succ_pos m)]
    have hsign : (-1 : R) ^ (m + 2) * (-1 : R) ^ (m + 1 - 1) = 1 := by
      rw [← pow_add, show m + 2 + (m + 1 - 1) = 2 * (m + 1) by omega, pow_mul]
      norm_num
    calc
      (-1 : R) ^ (m + 2) * ((-1 : R) ^ (m + 1 - 1) * ((m + 1).factorial : R))
          = ((-1 : R) ^ (m + 2) * (-1 : R) ^ (m + 1 - 1)) * ((m + 1).factorial : R) := by ring
      _ = ((m + 1).factorial : R) := by rw [hsign, one_mul]

/-- Tepper's identity (`main.tex`, lines 110–113, Eq. (1)): for every `n : ℕ` and every
element `x` of a commutative ring `R`,
`∑_{k=0}^n (-1)^k * C(n, k) * (x - k)^n = n!`. -/
theorem tepper_identity {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * (x - (k : R)) ^ n =
      (n.factorial : R) := by
  rw [tepper_binomial_expansion, Finset.sum_range_succ']
  have htail :
      ∑ j ∈ Finset.range n,
          (n.choose (j + 1) : R) * x ^ (j + 1) *
            ∑ k ∈ Finset.range (n + 1),
              (-1 : R) ^ k * (n.choose k : R) * (-(k : R)) ^ (n - (j + 1)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    rw [alternating_choose_mul_neg_pow_eq_zero (by omega) (by omega), mul_zero]
  rw [htail, zero_add]
  simp [alternating_choose_mul_neg_pow_self n]

/-- First step of the proof of Wilson's theorem (`main.tex`, lines 294–296): specializing
Tepper's identity to `x = 0` and `n = p - 1` for an odd number `p` gives
`(p - 1)! = ∑_{k=0}^{p-1} (-1)^k * C(p - 1, k) * k^(p - 1)`. -/
theorem factorial_pred_eq_sum_choose_mul_pow {p : ℕ} (hp : Odd p) :
    ((p - 1).factorial : ℤ) =
      ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * ((p - 1).choose k : ℤ) * (k : ℤ) ^ (p - 1) := by
  have hp1 : 1 ≤ p := hp.pos
  have heven : Even (p - 1) := by
    rcases hp with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have htep := tepper_identity (R := ℤ) (p - 1) 0
  rw [Nat.sub_add_cancel hp1] at htep
  refine htep.symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp [heven.neg_pow]

/-- Second step of the proof of Wilson's theorem (`main.tex`, lines 301–304): applying Fermat's
little theorem to each nonzero term yields
`(p - 1)! ≡ ∑_{k=1}^{p-1} (-1)^k * C(p - 1, k) (mod p)`. -/
theorem factorial_pred_modEq_sum_Icc {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((p - 1).factorial : ℤ) ≡
      ∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℤ) ^ k * ((p - 1).choose k : ℤ) [ZMOD p] := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  rw [factorial_pred_eq_sum_choose_mul_pow hodd]
  have hrange : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 (p - 1) := by simp
  rw [hrange, Finset.sum_insert h0not]
  have h0 :
      (-1 : ℤ) ^ (0 : ℕ) * ((p - 1).choose 0 : ℤ) * ((0 : ℕ) : ℤ) ^ (p - 1) = 0 := by
    simp [zero_pow (by omega : p - 1 ≠ 0)]
  rw [h0, zero_add, ← ZMod.intCast_eq_intCast_iff, Int.cast_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hndvd : ¬((p : ℤ) ∣ (k : ℤ)) := by
    intro hdvd
    have hnat : p ∣ k := Int.ofNat_dvd.mp hdvd
    have hle : p ≤ k := Nat.le_of_dvd (by omega) hnat
    omega
  have hne : ((k : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (k : ℤ) p).mp hz)
  have : Fact p.Prime := ⟨hp⟩
  have hflt : (k : ZMod p) ^ (p - 1) = 1 := by
    simpa using ZMod.pow_card_sub_one_eq_one hne
  push_cast
  rw [hflt, mul_one]

/-- Wilson's theorem for odd primes (`main.tex`, lines 281–287), proved via Tepper's identity
and Fermat's little theorem: `(p - 1)! ≡ -1 (mod p)`. -/
theorem wilson_theorem_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((p - 1).factorial : ℤ) ≡ -1 [ZMOD p] := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  refine (factorial_pred_modEq_sum_Icc hp hp2).trans ?_
  have hrange : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 (p - 1) := by simp
  have hbin :
      ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * ((p - 1).choose k : ℤ) = 0 := by
    have hpow :
        ∑ k ∈ Finset.range ((p - 1) + 1), (-1 : ℤ) ^ k * ((p - 1).choose k : ℤ) =
          ((-1 : ℤ) + 1) ^ (p - 1) := by
      rw [add_pow (-1 : ℤ) 1 (p - 1)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hpow
    rw [hpow]
    simp [zero_pow (by omega : p - 1 ≠ 0)]
  rw [hrange, Finset.sum_insert h0not] at hbin
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin
  have heq :
      ∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℤ) ^ k * ((p - 1).choose k : ℤ) = -1 := by
    linarith
  rw [heq]

/-- Wilson's theorem for odd primes stated in `ZMod p`. -/
theorem wilson_theorem_zmod_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (((p - 1).factorial : ℕ) : ZMod p) = -1 := by
  have h := wilson_theorem_of_odd_prime hp hp2
  rw [← ZMod.intCast_eq_intCast_iff] at h
  simpa using h

end Papers.arxiv_2205_04237

end

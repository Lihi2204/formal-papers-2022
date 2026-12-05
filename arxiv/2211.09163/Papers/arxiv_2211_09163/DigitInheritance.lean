module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bianca Sosnovski, "Semi-primitive roots and
   the discrete logarithm module $2^k$", arXiv:2211.09163, https://arxiv.org/abs/2211.09163.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bianca Sosnovski,
"Semi-Primitive Roots and the Discrete Logarithm Modulo 2^k", arXiv:2211.09163 (v1),
https://arxiv.org/abs/2211.09163. Original paper copyright (c) 2022 Bianca Sosnovski,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2211_09163.Defs
public import Papers.arxiv_2211_09163.ModularArithmetic

import Mathlib.Data.Nat.Bitwise

/-!
# The Digit Inheritance Property Modulo `2 ^ k`

This module formalizes Section 3 (, lines 164–179) of Bianca Sosnovski,
*Semi-Primitive Roots and the Discrete Logarithm Modulo 2^k* (`arXiv:2211.09163v1`), proved under
standard Lean axioms strictly inside `namespace Papers.arxiv_2211_09163`.

## Main declarations

* `hasBinaryDigitInheritanceNat_iff_mod`, `hasUnaryDigitInheritanceNat_iff_mod`: classical
  remainder reformulations of `HasBinaryDigitInheritanceNat` and `HasUnaryDigitInheritanceNat`.
* `HasBinaryDigitInheritanceNat.modTwoPow_eq`, `HasBinaryDigitInheritanceNat.congr`,
  `HasBinaryDigitInheritanceNat.modTwoPow_le`, `HasBinaryDigitInheritanceNat.modTwoPowBit_eq`,
  `HasUnaryDigitInheritanceNat.modTwoPow_eq`, `HasUnaryDigitInheritanceNat.congr`,
  `HasUnaryDigitInheritanceNat.modTwoPow_le`, `HasUnaryDigitInheritanceNat.modTwoPowBit_eq`,
  `HasUnaryDigitInheritanceNat.comp`: projection, congruence, truncation, bitwise, and
  composition closure APIs on `ℕ`.
* `hasBinaryDigitInheritanceNat_add`, `hasBinaryDigitInheritanceNat_mul`,
  `hasUnaryDigitInheritanceNat_pow`, `hasUnaryDigitInheritanceNat_odd_pow`: positive digit
  inheritance theorems on `ℕ` for addition, multiplication, fixed-exponent powers, and odd-base
  exponential maps.
* `not_hasUnaryDigitInheritanceNat_two_pow`, `not_hasUnaryDigitInheritanceNat_div_two`,
  `not_hasBinaryDigitInheritanceNat_tsub`: negative counterexample benchmarks on `ℕ` for base-`2`
  exponentiation, integer right-shift, and truncated subtraction.
* `HasBinaryDigitInheritanceInt.modTwoPow_eq`, `HasBinaryDigitInheritanceInt.congr`,
  `HasBinaryDigitInheritanceInt.modTwoPow_le`, `HasBinaryDigitInheritanceInt.modTwoPowBit_eq`,
  `HasUnaryDigitInheritanceInt.modTwoPow_eq`, `HasUnaryDigitInheritanceInt.congr`,
  `HasUnaryDigitInheritanceInt.modTwoPow_le`, `HasUnaryDigitInheritanceInt.modTwoPowBit_eq`,
  `HasUnaryDigitInheritanceInt.comp`, `hasBinaryDigitInheritanceInt_add`,
  `hasBinaryDigitInheritanceInt_sub`, `hasBinaryDigitInheritanceInt_mul`,
  `hasUnaryDigitInheritanceInt_neg`, `hasUnaryDigitInheritanceInt_pow`: integer counterparts on `ℤ`.
-/

public section

namespace Papers.arxiv_2211_09163

open ZMod

/-! ### 1. Section 3 — The Digit Inheritance Property on `ℕ` -/

/-- Reformulation of `HasBinaryDigitInheritanceNat` via `Nat` remainder `% 2 ^ k`. -/
theorem hasBinaryDigitInheritanceNat_iff_mod (op : ℕ → ℕ → ℕ) :
    HasBinaryDigitInheritanceNat op ↔
      ∀ x y k : ℕ, 1 ≤ k → op x y % 2 ^ k = op (x % 2 ^ k) (y % 2 ^ k) % 2 ^ k := by
  simp only [hasBinaryDigitInheritanceNat_def, modTwoPow_natCast]

/-- Reformulation of `HasUnaryDigitInheritanceNat` via `Nat` remainder `% 2 ^ k`. -/
theorem hasUnaryDigitInheritanceNat_iff_mod (f : ℕ → ℕ) :
    HasUnaryDigitInheritanceNat f ↔ ∀ x k : ℕ, 1 ≤ k → f x % 2 ^ k = f (x % 2 ^ k) % 2 ^ k := by
  simp only [hasUnaryDigitInheritanceNat_def, modTwoPow_natCast]

/-- Direct application of `HasBinaryDigitInheritanceNat` for `1 ≤ k`. -/
theorem HasBinaryDigitInheritanceNat.modTwoPow_eq {op : ℕ → ℕ → ℕ}
    (hop : HasBinaryDigitInheritanceNat op) {k : ℕ} (hk : 1 ≤ k) (x y : ℕ) :
    modTwoPow k (op x y) = modTwoPow k (op (modTwoPow k x) (modTwoPow k y)) :=
  (hasBinaryDigitInheritanceNat_def op).mp hop x y k hk

/-- Congruence consequence of `HasBinaryDigitInheritanceNat` at any modulus `2 ^ k`. -/
theorem HasBinaryDigitInheritanceNat.congr {op : ℕ → ℕ → ℕ}
    (hop : HasBinaryDigitInheritanceNat op) {k x₁ x₂ y₁ y₂ : ℕ}
    (hx : modTwoPow k x₁ = modTwoPow k x₂)
    (hy : modTwoPow k y₁ = modTwoPow k y₂) :
    modTwoPow k (op x₁ y₁) = modTwoPow k (op x₂ y₂) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [modTwoPow_zero, modTwoPow_zero]
  · rw [hop.modTwoPow_eq hk x₁ y₁, hx, hy, ← hop.modTwoPow_eq hk x₂ y₂]

/-- Low-order `i ≤ k` inheritance: if `op` satisfies `HasBinaryDigitInheritanceNat`, then the
`2 ^ i`-residue of `op x y` is determined by the `2 ^ k`-residues of `x` and `y`. -/
theorem HasBinaryDigitInheritanceNat.modTwoPow_le {op : ℕ → ℕ → ℕ}
    (hop : HasBinaryDigitInheritanceNat op) {i k : ℕ} (hik : i ≤ k) (x y : ℕ) :
    modTwoPow i (op x y) = modTwoPow i (op (modTwoPow k x) (modTwoPow k y)) := by
  refine hop.congr ?_ ?_
  · exact (modTwoPow_modTwoPow_of_le hik x).symm
  · exact (modTwoPow_modTwoPow_of_le hik y).symm

/-- Bitwise consequence of `HasBinaryDigitInheritanceNat`: every bit `j < k` of `op x y` agrees
with that of `op (|x|_{2^k}) (|y|_{2^k})`. -/
theorem HasBinaryDigitInheritanceNat.modTwoPowBit_eq {op : ℕ → ℕ → ℕ}
    (hop : HasBinaryDigitInheritanceNat op) {k j : ℕ} (hj : j < k) (x y : ℕ) :
    modTwoPowBit k (op x y) j = modTwoPowBit k (op (modTwoPow k x) (modTwoPow k y)) j :=
  modTwoPowBit_congr (hop.modTwoPow_eq (Nat.one_le_of_lt hj) x y) j

/-- Direct application of `HasUnaryDigitInheritanceNat` for `1 ≤ k`. -/
theorem HasUnaryDigitInheritanceNat.modTwoPow_eq {f : ℕ → ℕ}
    (hf : HasUnaryDigitInheritanceNat f) {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    modTwoPow k (f x) = modTwoPow k (f (modTwoPow k x)) :=
  (hasUnaryDigitInheritanceNat_def f).mp hf x k hk

/-- Congruence consequence of `HasUnaryDigitInheritanceNat` at any modulus `2 ^ k`. -/
theorem HasUnaryDigitInheritanceNat.congr {f : ℕ → ℕ}
    (hf : HasUnaryDigitInheritanceNat f) {k x₁ x₂ : ℕ}
    (hx : modTwoPow k x₁ = modTwoPow k x₂) :
    modTwoPow k (f x₁) = modTwoPow k (f x₂) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [modTwoPow_zero, modTwoPow_zero]
  · rw [hf.modTwoPow_eq hk x₁, hx, ← hf.modTwoPow_eq hk x₂]

/-- Low-order `i ≤ k` inheritance: if `f` satisfies `HasUnaryDigitInheritanceNat`, then the
`2 ^ i`-residue of `f x` is determined by the `2 ^ k`-residue of `x`. -/
theorem HasUnaryDigitInheritanceNat.modTwoPow_le {f : ℕ → ℕ}
    (hf : HasUnaryDigitInheritanceNat f) {i k : ℕ} (hik : i ≤ k) (x : ℕ) :
    modTwoPow i (f x) = modTwoPow i (f (modTwoPow k x)) :=
  hf.congr (modTwoPow_modTwoPow_of_le hik x).symm

/-- Bitwise consequence of `HasUnaryDigitInheritanceNat`: every bit `j < k` of `f x` agrees with
that of `f (|x|_{2^k})`. -/
theorem HasUnaryDigitInheritanceNat.modTwoPowBit_eq {f : ℕ → ℕ}
    (hf : HasUnaryDigitInheritanceNat f) {k j : ℕ} (hj : j < k) (x : ℕ) :
    modTwoPowBit k (f x) j = modTwoPowBit k (f (modTwoPow k x)) j :=
  modTwoPowBit_congr (hf.modTwoPow_eq (Nat.one_le_of_lt hj) x) j

/-- Composition closure for `HasUnaryDigitInheritanceNat`. -/
theorem HasUnaryDigitInheritanceNat.comp {f g : ℕ → ℕ}
    (hf : HasUnaryDigitInheritanceNat f) (hg : HasUnaryDigitInheritanceNat g) :
    HasUnaryDigitInheritanceNat (fun x ↦ f (g x)) :=
  (hasUnaryDigitInheritanceNat_def _).mpr fun x k hk ↦ by
    rw [hf.modTwoPow_eq hk (g x), hg.modTwoPow_eq hk x, ← hf.modTwoPow_eq hk (g (modTwoPow k x))]

/-- Natural-number addition `(· + ·)` satisfies the Digit Inheritance Property. -/
theorem hasBinaryDigitInheritanceNat_add : HasBinaryDigitInheritanceNat (· + ·) := by
  rw [hasBinaryDigitInheritanceNat_iff_mod]
  intro x y k _
  exact Nat.add_mod x y (2 ^ k)

/-- Natural-number multiplication `(· * ·)` satisfies the Digit Inheritance Property. -/
theorem hasBinaryDigitInheritanceNat_mul : HasBinaryDigitInheritanceNat (· * ·) := by
  rw [hasBinaryDigitInheritanceNat_iff_mod]
  intro x y k _
  exact Nat.mul_mod x y (2 ^ k)

/-- Every fixed-exponent power map `(· ^ n)` on `ℕ` satisfies the Digit Inheritance Property. -/
theorem hasUnaryDigitInheritanceNat_pow (n : ℕ) : HasUnaryDigitInheritanceNat (· ^ n) := by
  rw [hasUnaryDigitInheritanceNat_iff_mod]
  intro x k _
  exact Nat.pow_mod x n (2 ^ k)

private lemma zmod_odd_pow_two_pow {h : ℕ} (hh : Odd h) (k : ℕ) :
    (h : ZMod (2 ^ k)) ^ 2 ^ k = 1 := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact Subsingleton.elim _ _
  | succ k ih =>
    rcases k with _ | k
    · rw [pow_one, Odd.natCast_zmod_two hh, one_pow]
    · have hdvd : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ (h : ℤ) ^ 2 ^ (k + 1) - 1 := by
        rw [← intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ih, sub_self]
      obtain ⟨c, hc⟩ := hdvd
      have hval : (h : ℤ) ^ 2 ^ (k + 1) = 1 + (2 ^ (k + 1) : ℤ) * c := by
        have hval' : (h : ℤ) ^ 2 ^ (k + 1) = 1 + (2 ^ (k + 1) : ℕ) * c := by omega
        simpa using hval'
      have hsq : (h : ℤ) ^ 2 ^ (k + 2) =
          1 + (2 ^ (k + 2) : ℤ) * (c + c ^ 2 * 2 ^ k) := by
        have hstep : (2 : ℤ) ^ (k + 2) = 2 * (2 : ℤ) ^ (k + 1) := pow_succ' 2 (k + 1)
        have hstep' : (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k * 2 := pow_succ 2 k
        calc
          (h : ℤ) ^ 2 ^ (k + 2) = ((h : ℤ) ^ 2 ^ (k + 1)) ^ 2 := by
            rw [← pow_mul, ← pow_succ]
          _ = (1 + (2 ^ (k + 1) : ℤ) * c) * (1 + (2 ^ (k + 1) : ℤ) * c) := by rw [hval, sq]
          _ = 1 + (2 * (2 : ℤ) ^ (k + 1)) * c +
                ((2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k + 1)) * c ^ 2 := by
            rw [one_add_mul, mul_add, mul_one, ← add_assoc, sq]
            have h1 : (2 : ℤ) ^ (k + 1) * c + (2 : ℤ) ^ (k + 1) * c =
                2 * (2 : ℤ) ^ (k + 1) * c := by rw [two_mul, add_mul]
            have h2 : (2 : ℤ) ^ (k + 1) * c * ((2 : ℤ) ^ (k + 1) * c) =
                (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k + 1) * (c * c) := by
              rw [mul_assoc, mul_left_comm c, ← mul_assoc]
            rw [add_assoc 1, h1, h2]
          _ = 1 + ((2 ^ (k + 2) : ℕ) : ℤ) * (c + c ^ 2 * 2 ^ k) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← hstep, mul_add, ← add_assoc]
            congr 1
            calc
              (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k + 1) * c ^ 2
                = (2 : ℤ) ^ (k + 1) * ((2 : ℤ) ^ k * 2) * c ^ 2 := by rw [hstep']
              _ = (2 * (2 : ℤ) ^ (k + 1)) * (c ^ 2 * (2 : ℤ) ^ k) := by
                rw [mul_comm ((2 : ℤ) ^ k) 2, ← mul_assoc, mul_comm ((2 : ℤ) ^ (k + 1)) 2,
                  mul_assoc, mul_comm ((2 : ℤ) ^ k) (c ^ 2)]
              _ = (2 : ℤ) ^ (k + 2) * (c ^ 2 * (2 : ℤ) ^ k) := by rw [← hstep]
      have h0 : ((2 ^ (k + 2) : ℤ) : ZMod (2 ^ (k + 2))) = 0 := by
        exact_mod_cast natCast_self (2 ^ (k + 2))
      have hz := congr_arg (Int.cast : ℤ → ZMod (2 ^ (k + 2))) hsq
      rw [Int.cast_pow, Int.cast_natCast, Int.cast_add, Int.cast_one, Int.cast_mul,
        h0, zero_mul, add_zero] at hz
      exact hz

/-- For any odd base `h : ℕ`, the exponential map `(h ^ ·)` satisfies the Digit Inheritance
Property: `|(h ^ x)|_{2^k} = |(h ^ |x|_{2^k})|_{2^k}` for all `x` and `k ≥ 1`. -/
theorem hasUnaryDigitInheritanceNat_odd_pow {h : ℕ} (hh : Odd h) :
    HasUnaryDigitInheritanceNat (h ^ ·) :=
  (hasUnaryDigitInheritanceNat_def _).mpr fun x k _ ↦ by
    rw [modTwoPow_eq_iff_zmod_eq]
    push_cast
    rw [modTwoPow_natCast]
    conv_lhs => rw [← Nat.mod_add_div x (2 ^ k)]
    rw [pow_add, pow_mul, zmod_odd_pow_two_pow hh k, one_pow, mul_one]

/-- Negative benchmark: base-`2` exponentiation `(2 ^ ·)` fails `HasUnaryDigitInheritanceNat`. -/
theorem not_hasUnaryDigitInheritanceNat_two_pow : ¬ HasUnaryDigitInheritanceNat (2 ^ ·) :=
  fun H ↦ absurd ((hasUnaryDigitInheritanceNat_def _).mp H 2 1 (le_refl 1)) (by decide)

/-- Negative benchmark: integer right-shift `(· / 2)` fails `HasUnaryDigitInheritanceNat`. -/
theorem not_hasUnaryDigitInheritanceNat_div_two : ¬ HasUnaryDigitInheritanceNat (· / 2) :=
  fun H ↦ absurd ((hasUnaryDigitInheritanceNat_def _).mp H 2 1 (le_refl 1)) (by decide)

/-- Negative benchmark: truncated subtraction `(· - ·)` on `ℕ` fails
`HasBinaryDigitInheritanceNat`. -/
theorem not_hasBinaryDigitInheritanceNat_tsub : ¬ HasBinaryDigitInheritanceNat (· - ·) :=
  fun H ↦ absurd ((hasBinaryDigitInheritanceNat_def _).mp H 2 1 1 (le_refl 1)) (by decide)

/-! ### 2. Section 3 — The Digit Inheritance Property on `ℤ` -/

/-- Direct application of `HasBinaryDigitInheritanceInt` for `1 ≤ k`. -/
theorem HasBinaryDigitInheritanceInt.modTwoPow_eq {op : ℤ → ℤ → ℤ}
    (hop : HasBinaryDigitInheritanceInt op) {k : ℕ} (hk : 1 ≤ k) (x y : ℤ) :
    modTwoPow k (op x y) = modTwoPow k (op (modTwoPow k x) (modTwoPow k y)) :=
  (hasBinaryDigitInheritanceInt_def op).mp hop x y k hk

/-- Congruence consequence of `HasBinaryDigitInheritanceInt` at any modulus `2 ^ k`. -/
theorem HasBinaryDigitInheritanceInt.congr {op : ℤ → ℤ → ℤ}
    (hop : HasBinaryDigitInheritanceInt op) {k : ℕ} {x₁ x₂ y₁ y₂ : ℤ}
    (hx : modTwoPow k x₁ = modTwoPow k x₂)
    (hy : modTwoPow k y₁ = modTwoPow k y₂) :
    modTwoPow k (op x₁ y₁) = modTwoPow k (op x₂ y₂) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · rw [hop.modTwoPow_eq hk x₁ y₁, hx, hy, ← hop.modTwoPow_eq hk x₂ y₂]

/-- Low-order `i ≤ k` inheritance for `HasBinaryDigitInheritanceInt`. -/
theorem HasBinaryDigitInheritanceInt.modTwoPow_le {op : ℤ → ℤ → ℤ}
    (hop : HasBinaryDigitInheritanceInt op) {i k : ℕ} (hik : i ≤ k) (x y : ℤ) :
    modTwoPow i (op x y) = modTwoPow i (op (modTwoPow k x) (modTwoPow k y)) :=
  hop.congr (modTwoPow_modTwoPow_of_le hik x).symm (modTwoPow_modTwoPow_of_le hik y).symm

/-- Bitwise consequence of `HasBinaryDigitInheritanceInt`: every bit `j < k` of `op x y` agrees
with that of `op (|x|_{2^k}) (|y|_{2^k})`. -/
theorem HasBinaryDigitInheritanceInt.modTwoPowBit_eq {op : ℤ → ℤ → ℤ}
    (hop : HasBinaryDigitInheritanceInt op) {k j : ℕ} (hj : j < k) (x y : ℤ) :
    modTwoPowBit k (op x y) j = modTwoPowBit k (op (modTwoPow k x) (modTwoPow k y)) j :=
  modTwoPowBit_congr (hop.modTwoPow_eq (Nat.one_le_of_lt hj) x y) j

/-- Direct application of `HasUnaryDigitInheritanceInt` for `1 ≤ k`. -/
theorem HasUnaryDigitInheritanceInt.modTwoPow_eq {f : ℤ → ℤ}
    (hf : HasUnaryDigitInheritanceInt f) {k : ℕ} (hk : 1 ≤ k) (x : ℤ) :
    modTwoPow k (f x) = modTwoPow k (f (modTwoPow k x)) :=
  (hasUnaryDigitInheritanceInt_def f).mp hf x k hk

/-- Congruence consequence of `HasUnaryDigitInheritanceInt` at any modulus `2 ^ k`. -/
theorem HasUnaryDigitInheritanceInt.congr {f : ℤ → ℤ}
    (hf : HasUnaryDigitInheritanceInt f) {k : ℕ} {x₁ x₂ : ℤ}
    (hx : modTwoPow k x₁ = modTwoPow k x₂) :
    modTwoPow k (f x₁) = modTwoPow k (f x₂) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · rw [hf.modTwoPow_eq hk x₁, hx, ← hf.modTwoPow_eq hk x₂]

/-- Low-order `i ≤ k` inheritance for `HasUnaryDigitInheritanceInt`. -/
theorem HasUnaryDigitInheritanceInt.modTwoPow_le {f : ℤ → ℤ}
    (hf : HasUnaryDigitInheritanceInt f) {i k : ℕ} (hik : i ≤ k) (x : ℤ) :
    modTwoPow i (f x) = modTwoPow i (f (modTwoPow k x)) :=
  hf.congr (modTwoPow_modTwoPow_of_le hik x).symm

/-- Bitwise consequence of `HasUnaryDigitInheritanceInt`: every bit `j < k` of `f x` agrees with
that of `f (|x|_{2^k})`. -/
theorem HasUnaryDigitInheritanceInt.modTwoPowBit_eq {f : ℤ → ℤ}
    (hf : HasUnaryDigitInheritanceInt f) {k j : ℕ} (hj : j < k) (x : ℤ) :
    modTwoPowBit k (f x) j = modTwoPowBit k (f (modTwoPow k x)) j :=
  modTwoPowBit_congr (hf.modTwoPow_eq (Nat.one_le_of_lt hj) x) j

/-- Composition closure for `HasUnaryDigitInheritanceInt`. -/
theorem HasUnaryDigitInheritanceInt.comp {f g : ℤ → ℤ}
    (hf : HasUnaryDigitInheritanceInt f) (hg : HasUnaryDigitInheritanceInt g) :
    HasUnaryDigitInheritanceInt (fun x ↦ f (g x)) :=
  (hasUnaryDigitInheritanceInt_def _).mpr fun x k hk ↦ by
    rw [hf.modTwoPow_eq hk (g x), hg.modTwoPow_eq hk x, ← hf.modTwoPow_eq hk (g (modTwoPow k x))]

/-- Integer addition `(· + ·)` satisfies `HasBinaryDigitInheritanceInt`. -/
theorem hasBinaryDigitInheritanceInt_add : HasBinaryDigitInheritanceInt (· + ·) :=
  (hasBinaryDigitInheritanceInt_def _).mpr fun x y k _ ↦ modTwoPow_add k x y

/-- Integer subtraction `(· - ·)` satisfies `HasBinaryDigitInheritanceInt` (in contrast to
truncated natural-number subtraction). -/
theorem hasBinaryDigitInheritanceInt_sub : HasBinaryDigitInheritanceInt (· - ·) :=
  (hasBinaryDigitInheritanceInt_def _).mpr fun x y k _ ↦ modTwoPow_sub k x y

/-- Integer multiplication `(· * ·)` satisfies `HasBinaryDigitInheritanceInt`. -/
theorem hasBinaryDigitInheritanceInt_mul : HasBinaryDigitInheritanceInt (· * ·) :=
  (hasBinaryDigitInheritanceInt_def _).mpr fun x y k _ ↦ modTwoPow_mul k x y

/-- Integer negation `(- ·)` satisfies `HasUnaryDigitInheritanceInt`. -/
theorem hasUnaryDigitInheritanceInt_neg : HasUnaryDigitInheritanceInt (- ·) :=
  (hasUnaryDigitInheritanceInt_def _).mpr fun x k _ ↦ by simpa using modTwoPow_sub k 0 x

/-- Every fixed-exponent integer power map `(· ^ n)` satisfies `HasUnaryDigitInheritanceInt`. -/
theorem hasUnaryDigitInheritanceInt_pow (n : ℕ) : HasUnaryDigitInheritanceInt (· ^ n) :=
  (hasUnaryDigitInheritanceInt_def _).mpr fun x k _ ↦ modTwoPow_pow k x n

end Papers.arxiv_2211_09163

end

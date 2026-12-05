module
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

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Units

/-!
# Modular Residue Arithmetic, Binary Digits, and Mod-4 / Mod-8 Bit Criteria

This module establishes the foundational modular arithmetic, multiplicative inverse residues,
binary digit extraction and reconstruction, single-bit lifting, odd two's-complement bit
complementation, and mod-`4` / mod-`8` binary digit characterizations for Bianca Sosnovski,
*Semi-Primitive Roots and the Discrete Logarithm Modulo 2^k* (`arXiv:2211.09163v1`), proved
under standard Lean axioms inside `namespace Papers.arxiv_2211_09163`.

## Source correspondence

References `main.tex` (`arXiv:2211.09163v1`):
* Section 1 and Section 2: canonical low-order
  `k`-bit modular residue `|x|_{2^k}` (`modTwoPow`), binary digit representation
  `x_{k-1} … x_1 x_0` (`modTwoPowBit`, `sum_range_modTwoPowBit_mul_two_pow`), and odd
  multiplicative inverse residue `|m^{-1}|_{2^k}` (`invModTwoPow`).
* Section 3: truncation of leading binary digits
  (`modTwoPowBit_of_lt_of_le`, `modTwoPowBit_natCast_of_lt`).
* Section 5 (, Lemma 9 ): mod-`4` bit criterion
  (`modTwoPowBit_one_eq_zero_of_modEq_one`, `modTwoPowBit_one_eq_one_of_modEq_three`,
  `modTwoPowBit_one_of_odd`), sharp mod-`4` and mod-`8` characterizations, and odd
  two's-complement bit complementation (`modTwoPowBit_neg_of_odd`).
-/

public section

namespace Papers.arxiv_2211_09163

open ZMod

/-! ### 1. Canonical low-order `k`-bit modular residue `|x|_{2^k}` -/

@[simp, grind =]
theorem modTwoPow_zero (x : ℤ) : modTwoPow 0 x = 0 := by
  rw [modTwoPow_def, pow_zero, Subsingleton.elim (x : ZMod 1) 0, val_zero]

@[simp, grind =]
theorem modTwoPow_zero_right (k : ℕ) : modTwoPow k 0 = 0 := by
  rw [modTwoPow_def, Int.cast_zero, val_zero]

/-- Strict upper bound `modTwoPow k x < 2 ^ k`. -/
theorem modTwoPow_lt (k : ℕ) (x : ℤ) : modTwoPow k x < 2 ^ k :=
  val_lt (x : ZMod (2 ^ k))

/-- Non-strict upper bound `modTwoPow k x ≤ 2 ^ k - 1`. -/
theorem modTwoPow_le_sub_one (k : ℕ) (x : ℤ) : modTwoPow k x ≤ 2 ^ k - 1 :=
  Nat.le_sub_one_of_lt (modTwoPow_lt k x)

@[simp, grind =]
theorem modTwoPow_natCast (k n : ℕ) : modTwoPow k n = n % 2 ^ k := by
  rw [modTwoPow_def, Int.cast_natCast, val_natCast]

/-- Evaluation of `modTwoPow k 1` as `1 % 2 ^ k`. -/
theorem modTwoPow_one (k : ℕ) : modTwoPow k 1 = 1 % 2 ^ k := by
  simpa using modTwoPow_natCast k 1

@[simp, grind =]
theorem modTwoPow_one_of_one_le {k : ℕ} (hk : 1 ≤ k) : modTwoPow k 1 = 1 := by
  rw [modTwoPow_one, Nat.mod_eq_of_lt (Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hk) one_lt_two)]

/-- Integer cast of `modTwoPow k x` equals Euclidean remainder `x % 2 ^ k`. -/
theorem modTwoPow_intCast_eq_emod (k : ℕ) (x : ℤ) : (modTwoPow k x : ℤ) = x % (2 ^ k : ℤ) := by
  simpa [modTwoPow_def] using val_intCast (n := 2 ^ k) x

/-- Canonical representative property when `0 ≤ x < 2 ^ k`. -/
theorem modTwoPow_of_nonneg_of_lt {k : ℕ} {x : ℤ} (hx0 : 0 ≤ x) (hx : x < 2 ^ k) :
    (modTwoPow k x : ℤ) = x := by
  rw [modTwoPow_intCast_eq_emod, Int.emod_eq_of_lt hx0 hx]

/-- Natural number `n < 2 ^ k` is fixed by `modTwoPow k`. -/
@[grind =]
theorem modTwoPow_of_lt {k n : ℕ} (hn : n < 2 ^ k) : modTwoPow k n = n := by
  rw [modTwoPow_natCast, Nat.mod_eq_of_lt hn]

@[simp, grind =]
theorem natCast_modTwoPow_zmod (k : ℕ) (x : ℤ) : ((modTwoPow k x : ℕ) : ZMod (2 ^ k)) = x :=
  natCast_zmod_val (x : ZMod (2 ^ k))

/-- Integer cast of `modTwoPow k x` projects back to `(x : ZMod (2 ^ k))`. -/
@[grind =]
theorem intCast_modTwoPow_zmod (k : ℕ) (x : ℤ) :
    (((modTwoPow k x : ℕ) : ℤ) : ZMod (2 ^ k)) = x := by
  rw [Int.cast_natCast, natCast_modTwoPow_zmod]

/-- Congruence `(modTwoPow k x : ℤ) ≡ x [ZMOD 2 ^ k]`. -/
theorem modTwoPow_intCast_modEq (k : ℕ) (x : ℤ) :
    ((modTwoPow k x : ℕ) : ℤ) ≡ x [ZMOD (2 ^ k : ℤ)] := by
  simpa using (intCast_eq_intCast_iff (modTwoPow k x : ℤ) x (2 ^ k)).mp (intCast_modTwoPow_zmod k x)

/-- Equality of `modTwoPow k` values characterizes equality in `ZMod (2 ^ k)`. -/
theorem modTwoPow_eq_iff_zmod_eq (k : ℕ) (x y : ℤ) :
    modTwoPow k x = modTwoPow k y ↔ (x : ZMod (2 ^ k)) = (y : ZMod (2 ^ k)) :=
  (val_injective (2 ^ k)).eq_iff

/-- Equality of `modTwoPow k` values characterizes integer congruence modulo `2 ^ k`. -/
theorem modTwoPow_eq_iff_modEq (k : ℕ) (x y : ℤ) :
    modTwoPow k x = modTwoPow k y ↔ x ≡ y [ZMOD (2 ^ k : ℤ)] := by
  rw [modTwoPow_eq_iff_zmod_eq, intCast_eq_intCast_iff, Nat.cast_pow, Nat.cast_ofNat]

@[simp, grind =]
theorem modTwoPow_mod_two_pow_self (k : ℕ) (x : ℤ) : modTwoPow k x % 2 ^ k = modTwoPow k x :=
  Nat.mod_eq_of_lt (modTwoPow_lt k x)

@[simp, grind =]
theorem modTwoPow_mod_two_pow_of_le {i k : ℕ} (hik : i ≤ k) (x : ℤ) :
    modTwoPow k x % 2 ^ i = modTwoPow i x := by
  have hdvd : 2 ^ i ∣ 2 ^ k := Nat.pow_dvd_pow 2 hik
  have hcast := congr_arg (castHom hdvd (ZMod (2 ^ i))) (natCast_modTwoPow_zmod k x)
  rw [map_natCast, map_intCast] at hcast
  rw [← val_natCast (2 ^ i) (modTwoPow k x), hcast, modTwoPow_def]

/-- Truncating `modTwoPow k x` to `modTwoPow i` for `i ≤ k`. -/
@[grind =]
theorem modTwoPow_modTwoPow_of_le {i k : ℕ} (hik : i ≤ k) (x : ℤ) :
    modTwoPow i (modTwoPow k x) = modTwoPow i x := by
  rw [modTwoPow_natCast, modTwoPow_mod_two_pow_of_le hik]

/-- Idempotence of `modTwoPow k`. -/
@[grind =]
theorem modTwoPow_self (k : ℕ) (x : ℤ) : modTwoPow k (modTwoPow k x) = modTwoPow k x :=
  modTwoPow_modTwoPow_of_le (le_refl k) x

@[simp, grind =]
theorem modTwoPow_two_pow_self (k : ℕ) : modTwoPow k (2 ^ k : ℤ) = 0 := by
  have hz : ((2 ^ k : ℤ) : ZMod (2 ^ k)) = 0 := by exact_mod_cast natCast_self (2 ^ k)
  rw [modTwoPow_def, hz, val_zero]

@[simp, grind =]
theorem modTwoPow_add_two_pow (k : ℕ) (x : ℤ) : modTwoPow k (x + 2 ^ k) = modTwoPow k x := by
  have hz : ((2 ^ k : ℤ) : ZMod (2 ^ k)) = 0 := by exact_mod_cast natCast_self (2 ^ k)
  rw [modTwoPow_eq_iff_zmod_eq, Int.cast_add, hz, add_zero]

@[simp, grind =]
theorem modTwoPow_add_modTwoPow_left (k : ℕ) (x y : ℤ) :
    modTwoPow k (modTwoPow k x + y) = modTwoPow k (x + y) := by
  rw [modTwoPow_eq_iff_zmod_eq, Int.cast_add, Int.cast_add, intCast_modTwoPow_zmod]

@[simp, grind =]
theorem modTwoPow_add_modTwoPow_right (k : ℕ) (x y : ℤ) :
    modTwoPow k (x + modTwoPow k y) = modTwoPow k (x + y) := by
  rw [modTwoPow_eq_iff_zmod_eq, Int.cast_add, Int.cast_add, intCast_modTwoPow_zmod]

/-- Modular addition compatibility for `modTwoPow`. -/
theorem modTwoPow_add (k : ℕ) (x y : ℤ) :
    modTwoPow k (x + y) = modTwoPow k (modTwoPow k x + modTwoPow k y) := by
  rw [modTwoPow_add_modTwoPow_left, modTwoPow_add_modTwoPow_right]

/-- Sum residue formula `modTwoPow k (x + y) = (modTwoPow k x + modTwoPow k y) % 2 ^ k`. -/
theorem modTwoPow_add_eq_mod (k : ℕ) (x y : ℤ) :
    modTwoPow k (x + y) = (modTwoPow k x + modTwoPow k y) % 2 ^ k := by
  rw [modTwoPow_add, ← Nat.cast_add, modTwoPow_natCast]

@[simp, grind =]
theorem modTwoPow_sub_modTwoPow_left (k : ℕ) (x y : ℤ) :
    modTwoPow k (modTwoPow k x - y) = modTwoPow k (x - y) := by
  rw [modTwoPow_eq_iff_zmod_eq, Int.cast_sub, Int.cast_sub, intCast_modTwoPow_zmod]

@[simp, grind =]
theorem modTwoPow_sub_modTwoPow_right (k : ℕ) (x y : ℤ) :
    modTwoPow k (x - modTwoPow k y) = modTwoPow k (x - y) := by
  rw [modTwoPow_eq_iff_zmod_eq, Int.cast_sub, Int.cast_sub, intCast_modTwoPow_zmod]

/-- Modular subtraction compatibility for `modTwoPow`. -/
theorem modTwoPow_sub (k : ℕ) (x y : ℤ) :
    modTwoPow k (x - y) = modTwoPow k (modTwoPow k x - modTwoPow k y) := by
  rw [modTwoPow_sub_modTwoPow_left, modTwoPow_sub_modTwoPow_right]

@[simp, grind =]
theorem modTwoPow_mul_modTwoPow_left (k : ℕ) (x y : ℤ) :
    modTwoPow k (modTwoPow k x * y) = modTwoPow k (x * y) := by
  rw [modTwoPow_eq_iff_zmod_eq, Int.cast_mul, Int.cast_mul, intCast_modTwoPow_zmod]

@[simp, grind =]
theorem modTwoPow_mul_modTwoPow_right (k : ℕ) (x y : ℤ) :
    modTwoPow k (x * modTwoPow k y) = modTwoPow k (x * y) := by
  rw [modTwoPow_eq_iff_zmod_eq, Int.cast_mul, Int.cast_mul, intCast_modTwoPow_zmod]

/-- Modular multiplication compatibility for `modTwoPow`. -/
theorem modTwoPow_mul (k : ℕ) (x y : ℤ) :
    modTwoPow k (x * y) = modTwoPow k (modTwoPow k x * modTwoPow k y) := by
  rw [modTwoPow_mul_modTwoPow_left, modTwoPow_mul_modTwoPow_right]

/-- Product residue formula `modTwoPow k (x * y) = (modTwoPow k x * modTwoPow k y) % 2 ^ k`. -/
theorem modTwoPow_mul_eq_mod (k : ℕ) (x y : ℤ) :
    modTwoPow k (x * y) = (modTwoPow k x * modTwoPow k y) % 2 ^ k := by
  rw [modTwoPow_mul, ← Nat.cast_mul, modTwoPow_natCast]

@[simp, grind =]
theorem modTwoPow_modTwoPow_pow (k : ℕ) (x : ℤ) (n : ℕ) :
    modTwoPow k ((modTwoPow k x : ℤ) ^ n) = modTwoPow k (x ^ n) := by
  rw [modTwoPow_eq_iff_zmod_eq, Int.cast_pow, Int.cast_pow, intCast_modTwoPow_zmod]

/-- Modular exponentiation compatibility for `modTwoPow`. -/
theorem modTwoPow_pow (k : ℕ) (x : ℤ) (n : ℕ) :
    modTwoPow k (x ^ n) = modTwoPow k ((modTwoPow k x : ℤ) ^ n) :=
  (modTwoPow_modTwoPow_pow k x n).symm

/-- Power residue formula `modTwoPow k (x ^ n) = modTwoPow k x ^ n % 2 ^ k`. -/
theorem modTwoPow_pow_eq_mod (k : ℕ) (x : ℤ) (n : ℕ) :
    modTwoPow k (x ^ n) = modTwoPow k x ^ n % 2 ^ k := by
  rw [modTwoPow_pow, ← Nat.cast_pow, modTwoPow_natCast]

/-- Exact formula for `modTwoPow k (-x)` in terms of `modTwoPow k x`. -/
theorem modTwoPow_neg (k : ℕ) (x : ℤ) :
    modTwoPow k (-x) = if modTwoPow k x = 0 then 0 else 2 ^ k - modTwoPow k x := by
  rw [modTwoPow_def, modTwoPow_def, Int.cast_neg, neg_val]; simp only [val_eq_zero]

/-- Two's-complement formula when `0 < modTwoPow k x`. -/
theorem modTwoPow_neg_of_pos {k : ℕ} {x : ℤ} (hpos : 0 < modTwoPow k x) :
    modTwoPow k (-x) = 2 ^ k - modTwoPow k x := by
  rw [modTwoPow_neg, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hpos)]

@[simp, grind =]
theorem odd_modTwoPow_iff {k : ℕ} (hk : 1 ≤ k) (x : ℤ) : Odd (modTwoPow k x) ↔ Odd x := by
  rw [Nat.odd_iff, ← pow_one 2, modTwoPow_mod_two_pow_of_le hk, modTwoPow_def, pow_one,
    val_eq_one one_lt_two, intCast_eq_one_iff_odd]

@[simp, grind =]
theorem even_modTwoPow_iff {k : ℕ} (hk : 1 ≤ k) (x : ℤ) : Even (modTwoPow k x) ↔ Even x := by
  rw [← Nat.not_odd_iff_even, ← Int.not_odd_iff_even, odd_modTwoPow_iff hk]

/-- Positivity of `modTwoPow k x` for odd `x` when `1 ≤ k`. -/
theorem modTwoPow_pos_of_odd {k : ℕ} (hk : 1 ≤ k) {x : ℤ} (hx : Odd x) : 0 < modTwoPow k x :=
  Odd.pos ((odd_modTwoPow_iff hk x).mpr hx)

/-- Two's-complement identity for odd integers when `1 ≤ k`. -/
theorem modTwoPow_neg_of_odd {k : ℕ} (hk : 1 ≤ k) {x : ℤ} (hx : Odd x) :
    modTwoPow k (-x) = 2 ^ k - modTwoPow k x :=
  modTwoPow_neg_of_pos (modTwoPow_pos_of_odd hk hx)

/-- Multiplying an odd integer `m` by `2 ^ i` modulo `2 ^ (i + 1)` yields `2 ^ i`. -/
theorem modTwoPow_succ_mul_two_pow_of_odd (i : ℕ) {m : ℤ} (hm : Odd m) :
    modTwoPow (i + 1) (m * 2 ^ i) = 2 ^ i := by
  obtain ⟨q, rfl⟩ := hm
  have hcong : ((2 * q + 1) * 2 ^ i : ℤ) ≡ (2 ^ i : ℕ) [ZMOD (2 ^ (i + 1) : ℤ)] := by
    rw [Int.modEq_iff_dvd]; exact ⟨-q, by push_cast; ring⟩
  rw [(modTwoPow_eq_iff_modEq (i + 1) _ _).mpr hcong,
    modTwoPow_of_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self i))]

/-! ### 2. Multiplicative inverse residue `|m^{-1}|_{2^k}` -/

@[simp, grind =]
theorem invModTwoPow_zero_left (m : ℤ) : invModTwoPow 0 m = 0 := by
  rw [invModTwoPow_def, pow_zero, Subsingleton.elim ((m : ZMod 1)⁻¹) 0, val_zero]

/-- Evaluation of `invModTwoPow k 1` as `1 % 2 ^ k`. -/
theorem invModTwoPow_one (k : ℕ) : invModTwoPow k 1 = 1 % 2 ^ k := by
  rw [invModTwoPow_def, Int.cast_one, ZMod.inv_one, val_one_eq_one_mod]

@[simp, grind =]
theorem invModTwoPow_one_of_one_le {k : ℕ} (hk : 1 ≤ k) : invModTwoPow k 1 = 1 := by
  rw [invModTwoPow_one, Nat.mod_eq_of_lt (Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hk) one_lt_two)]

/-- Strict upper bound `invModTwoPow k m < 2 ^ k`. -/
theorem invModTwoPow_lt (k : ℕ) (m : ℤ) : invModTwoPow k m < 2 ^ k :=
  val_lt ((m : ZMod (2 ^ k))⁻¹)

@[simp, grind =]
theorem natCast_invModTwoPow_zmod (k : ℕ) (m : ℤ) :
    ((invModTwoPow k m : ℕ) : ZMod (2 ^ k)) = (m : ZMod (2 ^ k))⁻¹ :=
  natCast_zmod_val ((m : ZMod (2 ^ k))⁻¹)

@[simp, grind =]
theorem invModTwoPow_mod_two_pow_self (k : ℕ) (m : ℤ) :
    invModTwoPow k m % 2 ^ k = invModTwoPow k m :=
  Nat.mod_eq_of_lt (invModTwoPow_lt k m)

/-- Reducing `invModTwoPow k m` modulo `2 ^ k` is the identity. -/
@[grind =]
theorem modTwoPow_invModTwoPow (k : ℕ) (m : ℤ) :
    modTwoPow k (invModTwoPow k m) = invModTwoPow k m := by
  rw [modTwoPow_natCast, invModTwoPow_mod_two_pow_self]

/-- Congruence invariance of `invModTwoPow k`. -/
theorem invModTwoPow_congr {k : ℕ} {m₁ m₂ : ℤ} (h : modTwoPow k m₁ = modTwoPow k m₂) :
    invModTwoPow k m₁ = invModTwoPow k m₂ := by
  rw [invModTwoPow_def, invModTwoPow_def, (modTwoPow_eq_iff_zmod_eq k m₁ m₂).mp h]

@[simp, grind =]
theorem invModTwoPow_modTwoPow (k : ℕ) (m : ℤ) :
    invModTwoPow k (modTwoPow k m) = invModTwoPow k m :=
  invModTwoPow_congr (modTwoPow_self k m)

private lemma isCoprime_two_pow_of_odd (k : ℕ) {m : ℤ} (hm : Odd m) :
    IsCoprime m (2 ^ k : ℕ) := by
  obtain ⟨q, rfl⟩ := hm
  have h2 : IsCoprime (2 * q + 1 : ℤ) (2 : ℤ) := ⟨1, -q, by ring⟩
  simpa using h2.pow_right (n := k)

private lemma zmod_mul_inv_of_odd (k : ℕ) {m : ℤ} (hm : Odd m) :
    (m : ZMod (2 ^ k)) * (m : ZMod (2 ^ k))⁻¹ = 1 :=
  intCast_mul_inv_eq_one (isCoprime_two_pow_of_odd k hm)

private lemma zmod_inv_mul_of_odd (k : ℕ) {m : ℤ} (hm : Odd m) :
    (m : ZMod (2 ^ k))⁻¹ * (m : ZMod (2 ^ k)) = 1 :=
  intCast_inv_mul_eq_one (isCoprime_two_pow_of_odd k hm)

/-- Right inverse identity modulo `2 ^ k` for odd `m`. -/
theorem modTwoPow_mul_invModTwoPow {k : ℕ} {m : ℤ} (hm : Odd m) :
    modTwoPow k (m * invModTwoPow k m) = modTwoPow k 1 := by
  rw [modTwoPow_eq_iff_zmod_eq, Int.cast_mul, Int.cast_natCast, natCast_invModTwoPow_zmod,
    zmod_mul_inv_of_odd k hm, Int.cast_one]

/-- Left inverse identity modulo `2 ^ k` for odd `m`. -/
theorem modTwoPow_invModTwoPow_mul {k : ℕ} {m : ℤ} (hm : Odd m) :
    modTwoPow k (invModTwoPow k m * m) = modTwoPow k 1 := by
  rw [mul_comm, modTwoPow_mul_invModTwoPow hm]

/-- Right inverse residue equals `1` when `1 ≤ k` and `Odd m`. -/
theorem modTwoPow_mul_invModTwoPow_of_one_le {k : ℕ} (hk : 1 ≤ k) {m : ℤ} (hm : Odd m) :
    modTwoPow k (m * invModTwoPow k m) = 1 := by
  rw [modTwoPow_mul_invModTwoPow hm, modTwoPow_one_of_one_le hk]

/-- Parity preservation of `invModTwoPow k` on odd integers when `1 ≤ k`. -/
theorem odd_invModTwoPow_of_odd {k : ℕ} (hk : 1 ≤ k) {m : ℤ} (hm : Odd m) :
    Odd (invModTwoPow k m : ℤ) := by
  have hmul : Odd (modTwoPow k (m * invModTwoPow k m)) := by
    rw [modTwoPow_mul_invModTwoPow_of_one_le hk hm]; exact odd_one
  rw [odd_modTwoPow_iff hk] at hmul
  exact (Int.odd_mul.mp hmul).2

/-- Positivity of `invModTwoPow k m` for odd `m` when `1 ≤ k`. -/
theorem invModTwoPow_pos_of_odd {k : ℕ} (hk : 1 ≤ k) {m : ℤ} (hm : Odd m) :
    0 < invModTwoPow k m := by
  have h := odd_invModTwoPow_of_odd hk hm; rw [Int.odd_natCast] at h; exact h.pos

/-- Involution of `invModTwoPow k` on odd integers. -/
theorem invModTwoPow_invModTwoPow {k : ℕ} {m : ℤ} (hm : Odd m) :
    invModTwoPow k (invModTwoPow k m) = modTwoPow k m := by
  rw [invModTwoPow_def, modTwoPow_def, Int.cast_natCast, natCast_invModTwoPow_zmod,
    ZMod.inv_eq_of_mul_eq_one (2 ^ k) ((m : ZMod (2 ^ k))⁻¹) (m : ZMod (2 ^ k))
      (zmod_inv_mul_of_odd k hm)]

/-- Uniqueness of the modular inverse for odd `m`. -/
theorem invModTwoPow_eq_of_mul_eq_one {k : ℕ} {m b : ℤ} (hm : Odd m)
    (hb : modTwoPow k (m * b) = modTwoPow k 1) :
    invModTwoPow k m = modTwoPow k b := by
  have hmb : (m : ZMod (2 ^ k)) * (b : ZMod (2 ^ k)) = 1 := by
    simpa [Int.cast_mul, Int.cast_one] using (modTwoPow_eq_iff_zmod_eq k (m * b) 1).mp hb
  have heq : (m : ZMod (2 ^ k))⁻¹ = (b : ZMod (2 ^ k)) := by
    calc (m : ZMod (2 ^ k))⁻¹ = (m : ZMod (2 ^ k))⁻¹ * 1 := (mul_one _).symm
      _ = ((m : ZMod (2 ^ k))⁻¹ * (m : ZMod (2 ^ k))) * (b : ZMod (2 ^ k)) := by
        rw [← hmb, mul_assoc]
      _ = (b : ZMod (2 ^ k)) := by rw [zmod_inv_mul_of_odd k hm, one_mul]
  rw [invModTwoPow_def, modTwoPow_def, heq]

/-! ### 3. Binary digit extraction, reconstruction, lifting, and bit flipping -/

/-- At modulus `2 ^ 0 = 1`, every binary digit `modTwoPowBit 0 x j` is `0`. -/
@[grind =]
theorem modTwoPowBit_zero_left (x : ℤ) (j : ℕ) : modTwoPowBit 0 x j = 0 := by
  rw [modTwoPowBit_def, modTwoPow_zero, Nat.zero_div, Nat.zero_mod]

@[simp, grind =]
theorem modTwoPowBit_zero_right (k j : ℕ) : modTwoPowBit k 0 j = 0 := by
  rw [modTwoPowBit_def, modTwoPow_zero_right, Nat.zero_div, Nat.zero_mod]

/-- Strict upper bound `modTwoPowBit k x j < 2`. -/
theorem modTwoPowBit_lt_two (k : ℕ) (x : ℤ) (j : ℕ) : modTwoPowBit k x j < 2 :=
  Nat.mod_lt _ two_pos

/-- Upper bound `modTwoPowBit k x j ≤ 1`. -/
theorem modTwoPowBit_le_one (k : ℕ) (x : ℤ) (j : ℕ) : modTwoPowBit k x j ≤ 1 :=
  Nat.le_of_lt_succ (modTwoPowBit_lt_two k x j)

/-- Dichotomy `modTwoPowBit k x j = 0 ∨ modTwoPowBit k x j = 1`. -/
theorem modTwoPowBit_eq_zero_or_one (k : ℕ) (x : ℤ) (j : ℕ) :
    modTwoPowBit k x j = 0 ∨ modTwoPowBit k x j = 1 :=
  Nat.mod_two_eq_zero_or_one _

/-- Equivalence `modTwoPowBit k x j ≠ 0 ↔ modTwoPowBit k x j = 1`. -/
theorem modTwoPowBit_ne_zero_iff (k : ℕ) (x : ℤ) (j : ℕ) :
    modTwoPowBit k x j ≠ 0 ↔ modTwoPowBit k x j = 1 := by
  rcases modTwoPowBit_eq_zero_or_one k x j with h | h <;> simp [h]

/-- Equivalence `modTwoPowBit k x j ≠ 1 ↔ modTwoPowBit k x j = 0`. -/
theorem modTwoPowBit_ne_one_iff (k : ℕ) (x : ℤ) (j : ℕ) :
    modTwoPowBit k x j ≠ 1 ↔ modTwoPowBit k x j = 0 := by
  rcases modTwoPowBit_eq_zero_or_one k x j with h | h <;> simp [h]

@[simp, grind =]
theorem modTwoPowBit_eq_one_iff_testBit (k : ℕ) (x : ℤ) (j : ℕ) :
    modTwoPowBit k x j = 1 ↔ (modTwoPow k x).testBit j = true := by
  rw [modTwoPowBit_def, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

@[simp, grind =]
theorem modTwoPowBit_eq_zero_iff_testBit (k : ℕ) (x : ℤ) (j : ℕ) :
    modTwoPowBit k x j = 0 ↔ (modTwoPow k x).testBit j = false := by
  rw [← modTwoPowBit_ne_one_iff, ne_eq, modTwoPowBit_eq_one_iff_testBit, Bool.not_eq_true]

/-- Congruence invariance of `modTwoPowBit k`. -/
theorem modTwoPowBit_congr {k : ℕ} {x y : ℤ} (h : modTwoPow k x = modTwoPow k y) (j : ℕ) :
    modTwoPowBit k x j = modTwoPowBit k y j := by
  rw [modTwoPowBit_def, modTwoPowBit_def, h]

@[simp, grind =]
theorem modTwoPowBit_modTwoPow (k : ℕ) (x : ℤ) (j : ℕ) :
    modTwoPowBit k (modTwoPow k x) j = modTwoPowBit k x j :=
  modTwoPowBit_congr (modTwoPow_self k x) j

private lemma mod_two_pow_succ_eq_add_bit (i n : ℕ) :
    n % 2 ^ (i + 1) = n % 2 ^ i + ((n / 2 ^ i) % 2) * 2 ^ i := by
  have h1 := (Nat.mod_add_div n (2 ^ i)).symm
  have h2 := (Nat.mod_add_div (n / 2 ^ i) 2).symm
  have hdecomp : n = (n % 2 ^ i + ((n / 2 ^ i) % 2) * 2 ^ i) +
      2 ^ (i + 1) * ((n / 2 ^ i) / 2) := by
    calc n = n % 2 ^ i + 2 ^ i * (n / 2 ^ i) := h1
      _ = n % 2 ^ i + 2 ^ i * ((n / 2 ^ i) % 2 + 2 * ((n / 2 ^ i) / 2)) := by rw [← h2]
      _ = (n % 2 ^ i + ((n / 2 ^ i) % 2) * 2 ^ i) + 2 ^ (i + 1) * ((n / 2 ^ i) / 2) := by
        rw [pow_succ]; ring
  have hm1 : n % 2 ^ i < 2 ^ i := Nat.mod_lt n (Nat.two_pow_pos i)
  have hm2 : ((n / 2 ^ i) % 2) * 2 ^ i ≤ 1 * 2 ^ i :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Nat.mod_lt _ two_pos))
  have hlt : n % 2 ^ i + ((n / 2 ^ i) % 2) * 2 ^ i < 2 ^ (i + 1) := by rw [pow_succ]; omega
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma sum_range_bit_mul_two_pow (k n : ℕ) :
    ∑ j ∈ Finset.range k, ((n / 2 ^ j) % 2) * 2 ^ j = n % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih => rw [Finset.sum_range_succ, ih, mod_two_pow_succ_eq_add_bit]

/-- Binary reconstruction of `modTwoPow k x` from its low-order `k` bits. -/
theorem sum_range_modTwoPowBit_mul_two_pow (k : ℕ) (x : ℤ) :
    ∑ j ∈ Finset.range k, modTwoPowBit k x j * 2 ^ j = modTwoPow k x := by
  simpa only [modTwoPowBit_def, modTwoPow_mod_two_pow_self] using
    sum_range_bit_mul_two_pow k (modTwoPow k x)

/-- Two integers share the same `2 ^ k`-residue iff their low-order `k` bits agree. -/
theorem modTwoPow_eq_iff_forall_modTwoPowBit_eq (k : ℕ) (x y : ℤ) :
    modTwoPow k x = modTwoPow k y ↔ ∀ j < k, modTwoPowBit k x j = modTwoPowBit k y j := by
  refine ⟨fun h j _ ↦ modTwoPowBit_congr h j, fun h ↦ ?_⟩
  rw [← sum_range_modTwoPowBit_mul_two_pow k x, ← sum_range_modTwoPowBit_mul_two_pow k y]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.mp hj)]

@[simp, grind =]
theorem modTwoPowBit_of_ge {k j : ℕ} (hj : k ≤ j) (x : ℤ) : modTwoPowBit k x j = 0 := by
  have hlt : modTwoPow k x < 2 ^ j :=
    (modTwoPow_lt k x).trans_le (Nat.pow_le_pow_right (by decide) hj)
  rw [modTwoPowBit_def, Nat.div_eq_of_lt hlt, Nat.zero_mod]

private lemma mod_two_pow_div_mod_two {i j : ℕ} (hj : j < i) (n : ℕ) :
    (n % 2 ^ i / 2 ^ j) % 2 = (n / 2 ^ j) % 2 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
  have hpow : 2 ^ i = 2 ^ j * (2 * 2 ^ d) := by rw [hd, Nat.succ_add, pow_succ', pow_add]; ring
  have hdecomp : n = n % 2 ^ i + 2 ^ j * (2 * (2 ^ d * (n / 2 ^ i))) := by
    calc n = n % 2 ^ i + 2 ^ i * (n / 2 ^ i) := (Nat.mod_add_div n (2 ^ i)).symm
      _ = n % 2 ^ i + 2 ^ j * (2 * (2 ^ d * (n / 2 ^ i))) := by rw [hpow]; ring
  conv_rhs => rw [hdecomp]
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.add_mul_mod_self_left]

/-- Bit truncation compatibility for `j < i ≤ k`. -/
theorem modTwoPowBit_of_lt_of_le {i k j : ℕ} (hj : j < i) (hik : i ≤ k) (x : ℤ) :
    modTwoPowBit i x j = modTwoPowBit k x j := by
  rw [modTwoPowBit_def, modTwoPowBit_def, ← modTwoPow_mod_two_pow_of_le hik x,
    mod_two_pow_div_mod_two hj]

/-- Truncated binary reconstruction of `modTwoPow i x` for `i ≤ k`. -/
theorem sum_range_modTwoPowBit_mul_two_pow_of_le {i k : ℕ} (hik : i ≤ k) (x : ℤ) :
    ∑ j ∈ Finset.range i, modTwoPowBit k x j * 2 ^ j = modTwoPow i x := by
  rw [← sum_range_modTwoPowBit_mul_two_pow i x]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [modTwoPowBit_of_lt_of_le (Finset.mem_range.mp hj) hik x]

/-- Bit formula `modTwoPowBit k n j = (n / 2 ^ j) % 2` for `n : ℕ` and `j < k`. -/
theorem modTwoPowBit_natCast_of_lt {k j : ℕ} (hj : j < k) (n : ℕ) :
    modTwoPowBit k n j = (n / 2 ^ j) % 2 := by
  rw [modTwoPowBit_def, modTwoPow_natCast, mod_two_pow_div_mod_two hj]

/-- Least significant bit characterization of parity for `1 ≤ k`. -/
theorem modTwoPowBit_zero_eq_one_iff_odd {k : ℕ} (hk : 1 ≤ k) (x : ℤ) :
    modTwoPowBit k x 0 = 1 ↔ Odd x := by
  rw [modTwoPowBit_def, pow_zero, Nat.div_one, ← Nat.odd_iff, odd_modTwoPow_iff hk]

/-- Least significant bit equals `1` for odd `x` when `1 ≤ k`. -/
theorem modTwoPowBit_zero_of_odd {k : ℕ} (hk : 1 ≤ k) {x : ℤ} (hx : Odd x) :
    modTwoPowBit k x 0 = 1 :=
  (modTwoPowBit_zero_eq_one_iff_odd hk x).mpr hx

/-- Single-bit step identity lifting `modTwoPow i x` to `modTwoPow (i + 1) x` for `i < k`. -/
theorem modTwoPow_succ_eq_add_modTwoPowBit {i k : ℕ} (hik : i < k) (x : ℤ) :
    modTwoPow (i + 1) x = modTwoPow i x + modTwoPowBit k x i * 2 ^ i := by
  rw [← modTwoPow_mod_two_pow_of_le (Nat.succ_le_of_lt hik) x,
    ← modTwoPow_mod_two_pow_of_le (Nat.le_of_lt hik) x,
    modTwoPowBit_def, mod_two_pow_succ_eq_add_bit]

/-- Dichotomy for lifting a residue from `2 ^ i` to `2 ^ (i + 1)`. -/
theorem modTwoPow_succ_eq_or_add_two_pow (i : ℕ) (x : ℤ) :
    modTwoPow (i + 1) x = modTwoPow i x ∨ modTwoPow (i + 1) x = modTwoPow i x + 2 ^ i := by
  rw [modTwoPow_succ_eq_add_modTwoPowBit (Nat.lt_succ_self i) x]
  rcases modTwoPowBit_eq_zero_or_one (i + 1) x i with h0 | h1
  · left; rw [h0, zero_mul, add_zero]
  · right; rw [h1, one_mul]

/-- Lifting an equality `modTwoPow i x = modTwoPow i y` to modulus `2 ^ (i + 1)`. -/
theorem modTwoPow_succ_eq_or_eq_add_two_pow {i : ℕ} {x y : ℤ}
    (h : modTwoPow i x = modTwoPow i y) :
    modTwoPow (i + 1) x = modTwoPow (i + 1) y ∨
      modTwoPow (i + 1) x = modTwoPow (i + 1) (y + 2 ^ i) := by
  rcases modTwoPow_succ_eq_or_add_two_pow i x with hx | hx <;>
    rcases modTwoPow_succ_eq_or_add_two_pow i y with hy | hy
  · left; rw [hx, hy, h]
  · right
    have hy' : modTwoPow (i + 1) (y + 2 ^ i) = modTwoPow i y := by
      rw [← modTwoPow_add_modTwoPow_left, hy]; push_cast
      rw [show (modTwoPow i y : ℤ) + 2 ^ i + 2 ^ i = modTwoPow i y + 2 ^ (i + 1) by
        rw [pow_succ]; ring, modTwoPow_add_two_pow,
        modTwoPow_of_lt ((modTwoPow_lt i y).trans
          (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self i)))]
    rw [hx, hy', h]
  · right
    have hy' : modTwoPow (i + 1) (y + 2 ^ i) = modTwoPow i y + 2 ^ i := by
      rw [← modTwoPow_add_modTwoPow_left, hy, ← Nat.cast_two, ← Nat.cast_pow, ← Nat.cast_add,
        modTwoPow_of_lt]
      have hlt := modTwoPow_lt i y; rw [pow_succ]; omega
    rw [hx, hy', h]
  · left; rw [hx, hy, h]

private lemma sub_one_sub_div_two_pow_mod_two {m r q : ℕ} (hr : r < m) (hq : q < 2 ^ m) :
    ((2 ^ m - 1 - q) / 2 ^ r) % 2 = 1 - (q / 2 ^ r) % 2 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hr)
  have hmd : m = r + (d + 1) := by omega
  have hpow : 2 ^ m = 2 ^ r * 2 ^ (d + 1) := by rw [hmd, pow_add]
  have hq_mod : q % 2 ^ r ≤ 2 ^ r - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt q (Nat.two_pow_pos r))
  have hq_div : q / 2 ^ r < 2 ^ (d + 1) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), mul_comm, ← hpow]; exact hq
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 two_pos
  have hdecomp : 2 ^ m - 1 - q =
      (2 ^ r - 1 - q % 2 ^ r) + 2 ^ r * (2 ^ (d + 1) - 1 - q / 2 ^ r) := by
    have hq_eq : q % 2 ^ r + 2 ^ r * (q / 2 ^ r) = q := Nat.mod_add_div q (2 ^ r)
    have hs1 : (2 ^ r - 1 - q % 2 ^ r) + q % 2 ^ r + 1 = 2 ^ r := by omega
    have hs2 : (2 ^ (d + 1) - 1 - q / 2 ^ r) + q / 2 ^ r + 1 = 2 ^ (d + 1) := by omega
    have hs2_mul :
        2 ^ r * (2 ^ (d + 1) - 1 - q / 2 ^ r) + 2 ^ r * (q / 2 ^ r) + 2 ^ r = 2 ^ m := by
      calc 2 ^ r * (2 ^ (d + 1) - 1 - q / 2 ^ r) + 2 ^ r * (q / 2 ^ r) + 2 ^ r =
            2 ^ r * ((2 ^ (d + 1) - 1 - q / 2 ^ r) + q / 2 ^ r + 1) := by ring
        _ = 2 ^ r * 2 ^ (d + 1) := by rw [hs2]
        _ = 2 ^ m := hpow.symm
    omega
  rw [hdecomp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos r),
    Nat.div_eq_of_lt (by omega : 2 ^ r - 1 - q % 2 ^ r < 2 ^ r), zero_add]
  have heven : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
  omega

/-- Two's-complement bit complementation on odd integers for `1 ≤ j < k`. -/
theorem modTwoPowBit_neg_of_odd {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) {A : ℤ} (hA : Odd A) :
    modTwoPowBit k (-A) j = 1 - modTwoPowBit k A j := by
  have hk1 : 1 ≤ k := hj1.trans (Nat.le_of_lt hjk)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.mpr hj1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hk1
  obtain ⟨q, hq_eq⟩ := (odd_modTwoPow_iff hk1 A).mpr hA
  have hlt : 2 * q + 1 < 2 ^ (m + 1) := hq_eq ▸ modTwoPow_lt (m + 1) A
  have hq_lt : q < 2 ^ m := by rw [pow_succ] at hlt; omega
  have hneg : modTwoPow (m + 1) (-A) = 2 * (2 ^ m - 1 - q) + 1 := by
    rw [modTwoPow_neg_of_odd hk1 hA, hq_eq, pow_succ]; omega
  have hdiv_odd : ∀ x : ℕ, (2 * x + 1) / 2 ^ (r + 1) = x / 2 ^ r := fun x ↦ by
    rw [pow_succ', ← Nat.div_div_eq_div_mul,
      show 2 * x + 1 = 1 + 2 * x by omega, Nat.add_mul_div_left _ _ two_pos]; simp
  rw [modTwoPowBit_def, modTwoPowBit_def, hneg, hq_eq, hdiv_odd, hdiv_odd]
  exact sub_one_sub_div_two_pow_mod_two (Nat.lt_of_succ_lt_succ hjk) hq_lt

/-! ### 4. Section 5 — Mod-4 and Mod-8 Binary Digit Characterizations -/

/-- For `2 ≤ k` and `A ≡ 1 (mod 4)`, `modTwoPowBit k A 1 = 0`. -/
theorem modTwoPowBit_one_eq_zero_of_modEq_one {k : ℕ} (hk : 2 ≤ k) {A : ℤ}
    (hA : A ≡ 1 [ZMOD 4]) : modTwoPowBit k A 1 = 0 := by
  rw [← modTwoPowBit_of_lt_of_le (by decide : 1 < 2) hk A,
    modTwoPowBit_congr ((modTwoPow_eq_iff_modEq 2 A 1).mpr hA) 1]; decide

/-- For `2 ≤ k` and `A ≡ 3 (mod 4)`, `modTwoPowBit k A 1 = 1`. -/
theorem modTwoPowBit_one_eq_one_of_modEq_three {k : ℕ} (hk : 2 ≤ k) {A : ℤ}
    (hA : A ≡ 3 [ZMOD 4]) : modTwoPowBit k A 1 = 1 := by
  rw [← modTwoPowBit_of_lt_of_le (by decide : 1 < 2) hk A,
    modTwoPowBit_congr ((modTwoPow_eq_iff_modEq 2 A 3).mpr hA) 1]; decide

/-- Lemma 9: mod-`4` determination of bit `1` for odd `A` when `2 ≤ k`. -/
theorem modTwoPowBit_one_of_odd {k : ℕ} (hk : 2 ≤ k) {A : ℤ} (hA : Odd A) :
    (A ≡ 1 [ZMOD 4] → modTwoPowBit k A 1 = 0) ∧
      (A ≡ 3 [ZMOD 4] → modTwoPowBit k A 1 = 1) := by
  obtain ⟨q, rfl⟩ := hA
  exact ⟨modTwoPowBit_one_eq_zero_of_modEq_one hk, modTwoPowBit_one_eq_one_of_modEq_three hk⟩

/-- Sharp mod-`4` characterization of `modTwoPowBit k A 1 = 0` for odd `A` when `2 ≤ k`. -/
theorem modTwoPowBit_one_eq_zero_iff_of_odd {k : ℕ} (hk : 2 ≤ k) {A : ℤ} (hA : Odd A) :
    modTwoPowBit k A 1 = 0 ↔ A ≡ 1 [ZMOD 4] := by
  refine ⟨fun hbit ↦ ?_, modTwoPowBit_one_eq_zero_of_modEq_one hk⟩
  have hodd : Odd (modTwoPow 2 A) := (odd_modTwoPow_iff (by decide) A).mpr hA
  have hlt : modTwoPow 2 A < 4 := modTwoPow_lt 2 A
  rw [← modTwoPowBit_of_lt_of_le (by decide : 1 < 2) hk A, modTwoPowBit_def] at hbit
  obtain ⟨q, hq⟩ := hodd; have hm : modTwoPow 2 A = 1 := by omega
  exact (modTwoPow_eq_iff_modEq 2 A 1).mp (by simpa using hm)

/-- Sharp mod-`4` characterization of `modTwoPowBit k A 1 = 1` for odd `A` when `2 ≤ k`. -/
theorem modTwoPowBit_one_eq_one_iff_of_odd {k : ℕ} (hk : 2 ≤ k) {A : ℤ} (hA : Odd A) :
    modTwoPowBit k A 1 = 1 ↔ A ≡ 3 [ZMOD 4] := by
  refine ⟨fun hbit ↦ ?_, modTwoPowBit_one_eq_one_of_modEq_three hk⟩
  have hodd : Odd (modTwoPow 2 A) := (odd_modTwoPow_iff (by decide) A).mpr hA
  have hlt : modTwoPow 2 A < 4 := modTwoPow_lt 2 A
  rw [← modTwoPowBit_of_lt_of_le (by decide : 1 < 2) hk A, modTwoPowBit_def] at hbit
  obtain ⟨q, hq⟩ := hodd; have hm : modTwoPow 2 A = 3 := by omega
  exact (modTwoPow_eq_iff_modEq 2 A 3).mp (by rw [hm]; decide)

/-- Sharp mod-`8` characterization of `modTwoPowBit k A 2 = 0` for odd `A` when `3 ≤ k`. -/
theorem modTwoPowBit_two_eq_zero_iff_of_odd {k : ℕ} (hk : 3 ≤ k) {A : ℤ} (hA : Odd A) :
    modTwoPowBit k A 2 = 0 ↔ modTwoPow 3 A = 1 ∨ modTwoPow 3 A = 3 := by
  have hodd : Odd (modTwoPow 3 A) := (odd_modTwoPow_iff (by decide) A).mpr hA
  have hlt : modTwoPow 3 A < 8 := modTwoPow_lt 3 A
  rw [← modTwoPowBit_of_lt_of_le (by decide : 2 < 3) hk A, modTwoPowBit_def]
  obtain ⟨q, hq⟩ := hodd; omega

/-- Sharp mod-`8` characterization of `modTwoPowBit k A 2 = 1` for odd `A` when `3 ≤ k`. -/
theorem modTwoPowBit_two_eq_one_iff_of_odd {k : ℕ} (hk : 3 ≤ k) {A : ℤ} (hA : Odd A) :
    modTwoPowBit k A 2 = 1 ↔ modTwoPow 3 A = 5 ∨ modTwoPow 3 A = 7 := by
  have hodd : Odd (modTwoPow 3 A) := (odd_modTwoPow_iff (by decide) A).mpr hA
  have hlt : modTwoPow 3 A < 8 := modTwoPow_lt 3 A
  rw [← modTwoPowBit_of_lt_of_le (by decide : 2 < 3) hk A, modTwoPowBit_def]
  obtain ⟨q, hq⟩ := hodd; omega

/-- Concrete boundary check: for `k = 1` and `A = 3 ≡ 3 (mod 4)`, `modTwoPowBit 1 3 1 = 0`,
confirming that `2 ≤ k` is required in Lemma 9. -/
theorem modTwoPowBit_one_three_one_eq_zero : modTwoPowBit 1 3 1 = 0 := by decide

end Papers.arxiv_2211_09163

end

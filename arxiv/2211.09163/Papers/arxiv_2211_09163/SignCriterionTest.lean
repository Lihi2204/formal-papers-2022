module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bianca Sosnovski,
"Semi-Primitive Roots and the Discrete Logarithm Modulo 2^k", arXiv:2211.09163 (v2),
https://arxiv.org/abs/2211.09163. Original paper copyright (c) 2022 Bianca Sosnovski,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2211_09163.SignCriterion

/-!
# Binary-Digit Sign Criterion and Boundary Counterexamples Modulo `2^k`

This module formalizes the modulo-`8` dichotomy on bases and positive powers, the binary-digit
criteria distinguishing positive from negative powers of a semi-primitive root `h` modulo `2^k`,
the algorithmic sign-bit test, and the `k = 3, h = 7` boundary counterexamples from Bianca
Sosnovski, *Semi-Primitive Roots and the Discrete Logarithm Modulo 2^k* (`arXiv:2211.09163v2`),
strictly scoped inside `namespace Papers.arxiv_2211_09163`.

## Main declarations

* `modTwoPow_three_eq_three_or_five`, `modTwoPow_three_of_isPosPowerModTwoPow`: modulo-`8`
  dichotomy showing `|h|_8 ∈ {3, 5}` and `|P|_8 ∈ {1, |h|_8}` for every positive power `P` of `h`.
* `modTwoPowBit_one_eq_zero_of_isPosPowerModTwoPow`,
  `modTwoPowBit_two_eq_zero_of_isPosPowerModTwoPow`, `pos_power_modTwoPowBit_eq_zero`,
  `pos_power_modTwoPowBit_eq_zero_of_three_lt`: binary-digit vanishing criteria (`a_1 = 0` when
  `h ≡ 1 (mod 4)` and `a_2 = 0` when `h ≡ 3 (mod 4)`) for positive powers of `h`.
* `observation_pos_power_bit`, `observation_pos_power_bit_of_three_lt`: reformulation in terms
  of `h_1 + 1 ∈ {1, 2}`.
* `modTwoPowBit_one_eq_one_of_isNegPowerModTwoPow`,
  `modTwoPowBit_two_eq_one_of_isNegPowerModTwoPow`,
  `isNegPowerBitTest_eq_true_iff_isNegPowerModTwoPow`,
  `isNegPowerBitTest_eq_false_iff_isPosPowerModTwoPow`: two's-complement bit criteria and exact
  Boolean sign test distinguishing negative from positive powers on all odd inputs.
* `counterexample_cor2_k3_h7`, `counterexample_cor2_units_k3_h7`, `counterexample_lemma3_k3_h7`,
  `counterexample_thm10_k3_h7`: compiling boundary counterexamples at `k = 3, h = 7`.
* `not_cor2_at_three`, `not_cor2_units_at_three`, `not_lemma3_at_three`, `not_thm10_at_three`:
  explicit negated-universal disproof theorems at `k = 3` under standard Lean axioms only.

## Source correspondence

References `main.tex` (`arXiv:2211.09163v2`):
* Section 5 (, , lines 331–353): positive-power binary
  digit vanishing (`modTwoPowBit_one_eq_zero_of_isPosPowerModTwoPow`,
  `modTwoPowBit_two_eq_zero_of_isPosPowerModTwoPow`, `pos_power_modTwoPowBit_eq_zero`,
  `pos_power_modTwoPowBit_eq_zero_of_three_lt`) and the `h_1 + 1` observation
  (`observation_pos_power_bit`, `observation_pos_power_bit_of_three_lt`).
* Section 5 (lines 360–396 and 415–418): negative-power bit values
  (`modTwoPowBit_one_eq_one_of_isNegPowerModTwoPow`,
  `modTwoPowBit_two_eq_one_of_isNegPowerModTwoPow`), modulo-`8` base and positive-power
  dichotomies (`modTwoPow_three_eq_three_or_five`, `modTwoPow_three_of_isPosPowerModTwoPow`),
  and the algorithmic sign-bit test (`isNegPowerBitTest_eq_true_iff_isNegPowerModTwoPow`,
  `isNegPowerBitTest_eq_false_iff_isPosPowerModTwoPow`).

## Formalization notes

In `arXiv:2211.09163v2`, at the boundary modulus `2^3 = 8`, the residue `h = 7 ≡ -1 (mod 8)` has
multiplicative order `2 = φ(8) / 2` and therefore satisfies the order definition of a
semi-primitive root modulo `8`, yet `-1 ∈ ⟨h⟩`, so `{± 7^i mod 8}` covers only `{1, 7}` (omitting
`3` and `5`) and `|7^1|_8 = 7 = (111)_2` has bit `a_2 = 1 ≠ 0` despite `7 ≡ 3 (mod 4)`. Adding
the condition `(h : ZMod (2 ^ k)) ≠ -1` for `3 ≤ k` (which holds automatically for all `3 < k` by
`IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt`) makes all `3 ≤ k` statements exact; see
`counterexample_cor2_k3_h7`, `counterexample_lemma3_k3_h7`, `counterexample_thm10_k3_h7`,
`not_cor2_at_three`, `not_cor2_units_at_three`, `not_lemma3_at_three`, `not_thm10_at_three`,
and `Papers/arxiv_2211_09163/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2211_09163

open ZMod PaperLib.ZMod

private lemma unit_ne_neg_one_of_coe_ne {k : ℕ} {h : ℤ}
    (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) :
    hspr.unit ≠ -1 := fun heq ↦ by
  apply hne
  have hval := congrArg (Units.val : (ZMod (2 ^ k))ˣ → ZMod (2 ^ k)) heq
  rwa [hspr.coe_unit, Units.val_neg, Units.val_one] at hval

/-! ### 2. Modulo-`8` Dichotomy for Bases and Positive Powers -/

/-- For `3 ≤ k`, every semi-primitive root `h` modulo `2 ^ k` satisfying `(h : ZMod (2 ^ k)) ≠ -1`
reduces modulo `8` to `3` or `5`. -/
theorem modTwoPow_three_eq_three_or_five {k : ℕ} {h : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1) :
    modTwoPow 3 h = 3 ∨ modTwoPow 3 h = 5 := by
  have hmod8 :=
    (hspr.isSemiPrimitiveRoot_unit.ne_neg_one_iff_val_mod_eight hk).mp
      (unit_ne_neg_one_of_coe_ne hspr hne)
  rw [hspr.coe_unit, ← modTwoPow_def k h,
    show (8 : ℕ) = 2 ^ 3 from rfl, modTwoPow_mod_two_pow_of_le hk h] at hmod8
  exact hmod8

/-- Unconditional modulo-`8` base dichotomy for `3 < k`: `modTwoPow 3 h` equals `3` or `5`. -/
theorem modTwoPow_three_eq_three_or_five_of_three_lt {k : ℕ} {h : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) :
    modTwoPow 3 h = 3 ∨ modTwoPow 3 h = 5 :=
  modTwoPow_three_eq_three_or_five (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr)

/-- Modulo-`8` dichotomy for positive powers: for `3 ≤ k`, a semi-primitive root `h` modulo `2 ^ k`
with `(h : ZMod (2 ^ k)) ≠ -1`, and any positive power `P` of `h` modulo `2 ^ k`, the low-order
`3`-bit residue `modTwoPow 3 P` equals either `1` or `modTwoPow 3 h`. -/
theorem modTwoPow_three_of_isPosPowerModTwoPow {k : ℕ} {h P : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hP : IsPosPowerModTwoPow h k P) :
    modTwoPow 3 P = 1 ∨ modTwoPow 3 P = modTwoPow 3 h := by
  obtain ⟨e, _, heq⟩ := (isPosPowerModTwoPow_def h k P).mp hP
  have heq3 : modTwoPow 3 P = modTwoPow 3 (h ^ e) := by
    rw [← modTwoPow_modTwoPow_of_le hk P, heq, modTwoPow_modTwoPow_of_le hk]
  rw [heq3, modTwoPow_pow 3 h e]
  rcases modTwoPow_three_eq_three_or_five hk hspr hne with hh3 | hh5
  · rw [hh3]
    have h18 : modTwoPow 3 (1 + 8 : ℤ) = 1 := by decide
    rcases Nat.even_or_odd e with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · left
      rw [← two_mul, pow_mul, show ((3 : ℕ) : ℤ) ^ 2 = 1 + 8 by norm_num,
        modTwoPow_pow 3 (1 + 8 : ℤ) r, h18]
      simp
    · right
      rw [pow_add, pow_mul, pow_one, show ((3 : ℕ) : ℤ) ^ 2 = 1 + 8 by norm_num,
        ← modTwoPow_mul_modTwoPow_left, modTwoPow_pow 3 (1 + 8 : ℤ) r, h18, Nat.cast_one,
        one_pow]
      decide
  · rw [hh5]
    have h18 : modTwoPow 3 (1 + 3 * 8 : ℤ) = 1 := by decide
    rcases Nat.even_or_odd e with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · left
      rw [← two_mul, pow_mul, show ((5 : ℕ) : ℤ) ^ 2 = 1 + 3 * 8 by norm_num,
        modTwoPow_pow 3 (1 + 3 * 8 : ℤ) r, h18]
      simp
    · right
      rw [pow_add, pow_mul, pow_one, show ((5 : ℕ) : ℤ) ^ 2 = 1 + 3 * 8 by norm_num,
        ← modTwoPow_mul_modTwoPow_left, modTwoPow_pow 3 (1 + 3 * 8 : ℤ) r, h18, Nat.cast_one,
        one_pow]
      decide

/-- Unconditional `3 < k` form of `modTwoPow_three_of_isPosPowerModTwoPow`. -/
theorem modTwoPow_three_of_isPosPowerModTwoPow_of_three_lt {k : ℕ} {h P : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hP : IsPosPowerModTwoPow h k P) :
    modTwoPow 3 P = 1 ∨ modTwoPow 3 P = modTwoPow 3 h :=
  modTwoPow_three_of_isPosPowerModTwoPow (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hP

/-! ### 3. Positive-Power Binary Digit Vanishing Criteria -/

/-- When `h ≡ 1 (mod 4)`, every positive power `A` of a semi-primitive root `h` modulo `2 ^ k`
(`3 ≤ k`) has second binary digit `modTwoPowBit k A 1 = 0`. -/
theorem modTwoPowBit_one_eq_zero_of_isPosPowerModTwoPow {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k))
    (hA : IsPosPowerModTwoPow h k A) (hh : h ≡ 1 [ZMOD 4]) :
    modTwoPowBit k A 1 = 0 := by
  obtain ⟨u, hu, _⟩ := isSemiPrimitiveRootMod_def.mp hspr
  obtain ⟨e, _, hAe⟩ := (isPosPowerModTwoPow_iff_zmod h k A).mp hA
  have hdvd : 2 ^ 2 ∣ 2 ^ k := pow_dvd_pow 2 (by omega : 2 ≤ k)
  let φ := castHom hdvd (ZMod 4)
  have hu4 : φ (u : ZMod (2 ^ k)) = 1 := by
    rw [hu, map_intCast]
    exact (intCast_eq_intCast_iff h 1 4).mpr hh
  have hA4 : (A : ZMod 4) = 1 := by
    have hmap := congrArg φ hAe
    rw [← hu, map_intCast, map_pow, hu4, one_pow] at hmap
    exact hmap
  exact modTwoPowBit_one_eq_zero_of_modEq_one (by omega : 2 ≤ k)
    ((intCast_eq_intCast_iff A 1 4).mp hA4)

/-- When `h ≡ 3 (mod 4)` and `(h : ZMod (2 ^ k)) ≠ -1`, every positive power `A` of a
semi-primitive root `h` modulo `2 ^ k` (`3 ≤ k`) has third binary digit `modTwoPowBit k A 2 = 0`. -/
theorem modTwoPowBit_two_eq_zero_of_isPosPowerModTwoPow {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : IsPosPowerModTwoPow h k A) (hh : h ≡ 3 [ZMOD 4]) :
    modTwoPowBit k A 2 = 0 := by
  have hh_mod2 : modTwoPow 2 h = 3 := by
    have hm := (modTwoPow_eq_iff_modEq 2 h 3).mpr hh
    simpa using hm.trans (by decide : modTwoPow 2 3 = 3)
  have hh3 : modTwoPow 3 h = 3 := by
    rcases modTwoPow_three_eq_three_or_five hk hspr hne with h3 | h5
    · exact h3
    · exfalso
      have hm2 : modTwoPow 2 h = modTwoPow 3 h % 2 ^ 2 :=
        (modTwoPow_mod_two_pow_of_le (by decide : 2 ≤ 3) h).symm
      rw [h5, hh_mod2] at hm2
      omega
  have hA3 : modTwoPow 3 A = 1 ∨ modTwoPow 3 A = 3 := by
    simpa [hh3] using modTwoPow_three_of_isPosPowerModTwoPow hk hspr hne hA
  exact (modTwoPowBit_two_eq_zero_iff_of_odd hk
    (hA.odd hk (IsSemiPrimitiveRootMod.odd_two_pow hspr))).mpr hA3

/-- Unconditional `3 < k` form of `modTwoPowBit_two_eq_zero_of_isPosPowerModTwoPow`. -/
theorem modTwoPowBit_two_eq_zero_of_isPosPowerModTwoPow_of_three_lt {k : ℕ} {h A : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k))
    (hA : IsPosPowerModTwoPow h k A) (hh : h ≡ 3 [ZMOD 4]) :
    modTwoPowBit k A 2 = 0 :=
  modTwoPowBit_two_eq_zero_of_isPosPowerModTwoPow (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hA hh

/-- Combined positive-power binary digit criterion (`3 ≤ k`, `(h : ZMod (2 ^ k)) ≠ -1`): for every
positive power `A` of a semi-primitive root `h` modulo `2 ^ k`, `h ≡ 1 (mod 4)` forces `a_1 = 0`
and `h ≡ 3 (mod 4)` forces `a_2 = 0`. -/
theorem pos_power_modTwoPowBit_eq_zero {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : IsPosPowerModTwoPow h k A) :
    (h ≡ 1 [ZMOD 4] → modTwoPowBit k A 1 = 0) ∧
      (h ≡ 3 [ZMOD 4] → modTwoPowBit k A 2 = 0) :=
  ⟨modTwoPowBit_one_eq_zero_of_isPosPowerModTwoPow hk hspr hA,
    modTwoPowBit_two_eq_zero_of_isPosPowerModTwoPow hk hspr hne hA⟩

/-- Unconditional combined positive-power binary digit criterion for `3 < k` (`k ≥ 4`). -/
theorem pos_power_modTwoPowBit_eq_zero_of_three_lt {k : ℕ} {h A : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k))
    (hA : IsPosPowerModTwoPow h k A) :
    (h ≡ 1 [ZMOD 4] → modTwoPowBit k A 1 = 0) ∧
      (h ≡ 3 [ZMOD 4] → modTwoPowBit k A 2 = 0) :=
  pos_power_modTwoPowBit_eq_zero (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hA

/-- Reformulation of the positive-power binary digit criterion via the second bit `h_1` of `h`:
if `h_1 + 1 = 1` then `a_1 = 0`, and if `h_1 + 1 = 2` then `a_2 = 0`. -/
theorem observation_pos_power_bit {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : IsPosPowerModTwoPow h k A) :
    (modTwoPowBit k h 1 + 1 = 1 → modTwoPowBit k A 1 = 0) ∧
      (modTwoPowBit k h 1 + 1 = 2 → modTwoPowBit k A 2 = 0) := by
  have hh_odd : Odd h := IsSemiPrimitiveRootMod.odd_two_pow hspr
  have hk2 : 2 ≤ k := by omega
  refine ⟨fun hh0 ↦ ?_, fun hh1 ↦ ?_⟩
  · have hb0 : modTwoPowBit k h 1 = 0 := by omega
    exact modTwoPowBit_one_eq_zero_of_isPosPowerModTwoPow hk hspr hA
      ((modTwoPowBit_one_eq_zero_iff_of_odd hk2 hh_odd).mp hb0)
  · have hb1 : modTwoPowBit k h 1 = 1 := by omega
    exact modTwoPowBit_two_eq_zero_of_isPosPowerModTwoPow hk hspr hne hA
      ((modTwoPowBit_one_eq_one_iff_of_odd hk2 hh_odd).mp hb1)

/-- Unconditional `3 < k` form of `observation_pos_power_bit`. -/
theorem observation_pos_power_bit_of_three_lt {k : ℕ} {h A : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k))
    (hA : IsPosPowerModTwoPow h k A) :
    (modTwoPowBit k h 1 + 1 = 1 → modTwoPowBit k A 1 = 0) ∧
      (modTwoPowBit k h 1 + 1 = 2 → modTwoPowBit k A 2 = 0) :=
  observation_pos_power_bit (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hA

/-! ### 4. Negative-Power Bit Criteria and the Algorithmic Sign-Bit Test -/

/-- When `h ≡ 1 (mod 4)`, every negative power `A` of a semi-primitive root `h` modulo `2 ^ k`
(`3 ≤ k`) has second binary digit `modTwoPowBit k A 1 = 1`. -/
theorem modTwoPowBit_one_eq_one_of_isNegPowerModTwoPow {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k))
    (hA : IsNegPowerModTwoPow h k A) (hh : h ≡ 1 [ZMOD 4]) :
    modTwoPowBit k A 1 = 1 := by
  have hpos : IsPosPowerModTwoPow h k (-A) := (isNegPowerModTwoPow_iff_neg h k A).mp hA
  have hneg_bit : modTwoPowBit k (-A) 1 = 0 :=
    modTwoPowBit_one_eq_zero_of_isPosPowerModTwoPow hk hspr hpos hh
  have hflip := modTwoPowBit_neg_of_odd (le_refl 1) (by omega : 1 < k)
    (hA.odd hk (IsSemiPrimitiveRootMod.odd_two_pow hspr))
  have hle : modTwoPowBit k A 1 ≤ 1 := modTwoPowBit_le_one k A 1
  omega

/-- When `h ≡ 3 (mod 4)` and `(h : ZMod (2 ^ k)) ≠ -1`, every negative power `A` of a
semi-primitive root `h` modulo `2 ^ k` (`3 ≤ k`) has third binary digit `modTwoPowBit k A 2 = 1`. -/
theorem modTwoPowBit_two_eq_one_of_isNegPowerModTwoPow {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : IsNegPowerModTwoPow h k A) (hh : h ≡ 3 [ZMOD 4]) :
    modTwoPowBit k A 2 = 1 := by
  have hpos : IsPosPowerModTwoPow h k (-A) := (isNegPowerModTwoPow_iff_neg h k A).mp hA
  have hneg_bit : modTwoPowBit k (-A) 2 = 0 :=
    modTwoPowBit_two_eq_zero_of_isPosPowerModTwoPow hk hspr hne hpos hh
  have hflip := modTwoPowBit_neg_of_odd (by decide : 1 ≤ 2) (by omega : 2 < k)
    (hA.odd hk (IsSemiPrimitiveRootMod.odd_two_pow hspr))
  have hle : modTwoPowBit k A 2 ≤ 1 := modTwoPowBit_le_one k A 2
  omega

/-- Unconditional `3 < k` form of `modTwoPowBit_two_eq_one_of_isNegPowerModTwoPow`. -/
theorem modTwoPowBit_two_eq_one_of_isNegPowerModTwoPow_of_three_lt {k : ℕ} {h A : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k))
    (hA : IsNegPowerModTwoPow h k A) (hh : h ≡ 3 [ZMOD 4]) :
    modTwoPowBit k A 2 = 1 :=
  modTwoPowBit_two_eq_one_of_isNegPowerModTwoPow (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hA hh

@[simp, grind =]
theorem isNegPowerBitTest_eq_true_iff (k : ℕ) (h A : ℤ) :
    isNegPowerBitTest k h A = true ↔
      (modTwoPowBit k h 1 = 0 ∧ modTwoPowBit k A 1 = 1) ∨
        (modTwoPowBit k h 1 = 1 ∧ modTwoPowBit k A 2 = 1) := by
  simp [isNegPowerBitTest_def]

@[simp, grind =]
theorem isNegPowerBitTest_modTwoPow_right (k : ℕ) (h A : ℤ) :
    isNegPowerBitTest k h (modTwoPow k A) = isNegPowerBitTest k h A := by
  simp only [isNegPowerBitTest_def, modTwoPowBit_modTwoPow]

@[simp, grind =]
theorem isNegPowerBitTest_modTwoPow_left (k : ℕ) (h A : ℤ) :
    isNegPowerBitTest k (modTwoPow k h) A = isNegPowerBitTest k h A := by
  simp only [isNegPowerBitTest_def, modTwoPowBit_modTwoPow]

/-- **Exactness of the algorithmic sign test (`= true`)**: for `3 ≤ k`, any semi-primitive root `h`
modulo `2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1`, and any odd integer `A`,
`isNegPowerBitTest k h A = true` holds if and only if `A` is a negative power of `h` modulo
`2 ^ k`. -/
theorem isNegPowerBitTest_eq_true_iff_isNegPowerModTwoPow {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    isNegPowerBitTest k h A = true ↔ IsNegPowerModTwoPow h k A := by
  have hh_odd : Odd h := IsSemiPrimitiveRootMod.odd_two_pow hspr
  have hk2 : 2 ≤ k := by omega
  rw [isNegPowerBitTest_eq_true_iff]
  constructor
  · intro htest
    by_contra hnot_neg
    have hpos : IsPosPowerModTwoPow h k A :=
      (isPosPowerModTwoPow_iff_not_isNegPowerModTwoPow hk hspr hne hA).mpr hnot_neg
    rcases htest with ⟨hh0, ha1⟩ | ⟨hh1, ha2⟩
    · have hh_mod1 : h ≡ 1 [ZMOD 4] := (modTwoPowBit_one_eq_zero_iff_of_odd hk2 hh_odd).mp hh0
      have ha1_zero := modTwoPowBit_one_eq_zero_of_isPosPowerModTwoPow hk hspr hpos hh_mod1
      omega
    · have hh_mod3 : h ≡ 3 [ZMOD 4] := (modTwoPowBit_one_eq_one_iff_of_odd hk2 hh_odd).mp hh1
      have ha2_zero := modTwoPowBit_two_eq_zero_of_isPosPowerModTwoPow hk hspr hne hpos hh_mod3
      omega
  · intro hneg
    rcases modTwoPowBit_eq_zero_or_one k h 1 with hh0 | hh1
    · left
      have hh_mod1 : h ≡ 1 [ZMOD 4] := (modTwoPowBit_one_eq_zero_iff_of_odd hk2 hh_odd).mp hh0
      exact ⟨hh0, modTwoPowBit_one_eq_one_of_isNegPowerModTwoPow hk hspr hneg hh_mod1⟩
    · right
      have hh_mod3 : h ≡ 3 [ZMOD 4] := (modTwoPowBit_one_eq_one_iff_of_odd hk2 hh_odd).mp hh1
      exact ⟨hh1, modTwoPowBit_two_eq_one_of_isNegPowerModTwoPow hk hspr hne hneg hh_mod3⟩

/-- Unconditional `3 < k` form of `isNegPowerBitTest_eq_true_iff_isNegPowerModTwoPow`. -/
theorem isNegPowerBitTest_eq_true_iff_isNegPowerModTwoPow_of_three_lt {k : ℕ} {h A : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hA : Odd A) :
    isNegPowerBitTest k h A = true ↔ IsNegPowerModTwoPow h k A :=
  isNegPowerBitTest_eq_true_iff_isNegPowerModTwoPow (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hA

/-- **Exactness of the algorithmic sign test (`= false`)**: for `3 ≤ k`, any semi-primitive root
`h` modulo `2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1`, and any odd integer `A`,
`isNegPowerBitTest k h A = false` holds if and only if `A` is a positive power of `h` modulo
`2 ^ k`. -/
theorem isNegPowerBitTest_eq_false_iff_isPosPowerModTwoPow {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    isNegPowerBitTest k h A = false ↔ IsPosPowerModTwoPow h k A := by
  rw [← Bool.not_eq_true, isNegPowerBitTest_eq_true_iff_isNegPowerModTwoPow hk hspr hne hA,
    isPosPowerModTwoPow_iff_not_isNegPowerModTwoPow hk hspr hne hA]

/-- Unconditional `3 < k` form of `isNegPowerBitTest_eq_false_iff_isPosPowerModTwoPow`. -/
theorem isNegPowerBitTest_eq_false_iff_isPosPowerModTwoPow_of_three_lt {k : ℕ} {h A : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hA : Odd A) :
    isNegPowerBitTest k h A = false ↔ IsPosPowerModTwoPow h k A :=
  isNegPowerBitTest_eq_false_iff_isPosPowerModTwoPow (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hA

/-! ### 5. Boundary Counterexamples at `k = 3, h = 7` -/

/-- At `k = 3` (`2 ^ 3 = 8`), the integer `7 ≡ -1 (mod 8)` has multiplicative order `2 = φ(8) / 2`
and therefore satisfies `IsSemiPrimitiveRootMod 7 (2 ^ 3)`. -/
theorem isSemiPrimitiveRootMod_seven_eight : IsSemiPrimitiveRootMod 7 (2 ^ 3) :=
  (isSemiPrimitiveRootMod_iff_of_coe_eq (u := (-1 : (ZMod (2 ^ 3))ˣ)) (by decide)).mpr
    isSemiPrimitiveRoot_neg_one_eight

/-- Boundary counterexample at `k = 3, h = 7` (residue form): `7` is a semi-primitive root modulo
`2 ^ 3 = 8`, yet `{|± 7 ^ i|_8 : 0 ≤ i < 2 ^ (3 - 2)} = {1, 7}` fails to cover all odd residues in
`{0, …, 7}`. -/
theorem counterexample_cor2_k3_h7 :
    IsSemiPrimitiveRootMod 7 (2 ^ 3) ∧
      (Finset.range (2 ^ (3 - 2))).image (fun i ↦ modTwoPow 3 ((7 : ℤ) ^ i)) ∪
          (Finset.range (2 ^ (3 - 2))).image (fun i ↦ modTwoPow 3 (-((7 : ℤ) ^ i))) ≠
        {r ∈ Finset.range (2 ^ 3) | Odd r} :=
  ⟨isSemiPrimitiveRootMod_seven_eight, by decide⟩

/-- Explicit negated-universal disproof at `k = 3`: the unguarded residue-coverage claim for
semi-primitive roots modulo `2 ^ k` fails at `k = 3, h = 7`. -/
theorem not_cor2_at_three :
    ¬ (∀ k : ℕ, 3 ≤ k → ∀ h : ℤ, IsSemiPrimitiveRootMod h (2 ^ k) →
      {r ∈ Finset.range (2 ^ k) | Odd r} =
        (Finset.range (2 ^ (k - 2))).image (fun i ↦ modTwoPow k (h ^ i)) ∪
        (Finset.range (2 ^ (k - 2))).image (fun i ↦ modTwoPow k (-(h ^ i)))) := by
  intro H
  exact counterexample_cor2_k3_h7.2 (H 3 (le_refl 3) 7 counterexample_cor2_k3_h7.1).symm

/-- Boundary counterexample at `k = 3, h = 7` (unit-group form): `h = -1 : (ZMod (2 ^ 3))ˣ` casts
to `7`, satisfies `IsSemiPrimitiveRoot h`, and fails to generate `(ZMod (2 ^ 3))ˣ` via
`{± h ^ i}`. -/
theorem counterexample_cor2_units_k3_h7 :
    ∃ h : (ZMod (2 ^ 3))ˣ, (h : ZMod (2 ^ 3)) = 7 ∧ IsSemiPrimitiveRoot h ∧
      (Finset.range (2 ^ (3 - 2))).image (fun i ↦ h ^ i) ∪
          (Finset.range (2 ^ (3 - 2))).image (fun i ↦ -(h ^ i)) ≠
        Finset.univ :=
  ⟨-1, by decide, isSemiPrimitiveRoot_neg_one_eight, by decide⟩

/-- Explicit negated-universal disproof at `k = 3`: the unguarded unit-group coverage claim for
semi-primitive roots in `(ZMod (2 ^ k))ˣ` fails at `k = 3, h = -1`. -/
theorem not_cor2_units_at_three :
    ¬ (∀ k : ℕ, 3 ≤ k → ∀ h : (ZMod (2 ^ k))ˣ, IsSemiPrimitiveRoot h →
      (Finset.univ : Finset (ZMod (2 ^ k))ˣ) =
        (Finset.range (2 ^ (k - 2))).image (fun i ↦ h ^ i) ∪
        (Finset.range (2 ^ (k - 2))).image (fun i ↦ -(h ^ i))) := by
  intro H
  obtain ⟨h, _, hh, hne⟩ := counterexample_cor2_units_k3_h7
  exact hne (H 3 (le_refl 3) h hh).symm

/-- Boundary counterexample at `k = 3, h = 7` for odd-residue coverage: `7` is a semi-primitive
root modulo `2 ^ 3 = 8` and `3` is odd, yet neither `3` nor `-3` is congruent modulo `8` to any
power `7 ^ i`. -/
theorem counterexample_lemma3_k3_h7 :
    IsSemiPrimitiveRootMod 7 (2 ^ 3) ∧ Odd (3 : ℤ) ∧
      ∀ i : ℕ, ¬ ((3 : ℤ) ≡ 7 ^ i [ZMOD (2 ^ 3 : ℤ)]) ∧
        ¬ ((-3 : ℤ) ≡ 7 ^ i [ZMOD (2 ^ 3 : ℤ)]) := by
  refine ⟨isSemiPrimitiveRootMod_seven_eight, by decide, fun i ↦ ?_⟩
  have hpow : ((7 : ZMod 8) ^ i) = 1 ∨ ((7 : ZMod 8) ^ i) = 7 := by
    rcases Nat.even_or_odd i with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · left
      rw [← two_mul, pow_mul, show (7 : ZMod 8) ^ 2 = 1 by decide, one_pow]
    · right
      rw [pow_add, pow_mul, pow_one, show (7 : ZMod 8) ^ 2 = 1 by decide, one_pow, one_mul]
  constructor <;> intro hcong
  · have hz : (3 : ZMod 8) = (7 : ZMod 8) ^ i := by
      simpa using (intCast_eq_intCast_iff 3 (7 ^ i) 8).mpr hcong
    rcases hpow with hp | hp <;> rw [hp] at hz <;> revert hz <;> decide
  · have hz : (-3 : ZMod 8) = (7 : ZMod 8) ^ i := by
      simpa using (intCast_eq_intCast_iff (-3) (7 ^ i) 8).mpr hcong
    rcases hpow with hp | hp <;> rw [hp] at hz <;> revert hz <;> decide

/-- Explicit negated-universal disproof at `k = 3`: the unguarded odd-residue representation claim
modulo `2 ^ k` fails at `k = 3, h = 7, A = 3`. -/
theorem not_lemma3_at_three :
    ¬ (∀ k : ℕ, 3 ≤ k → ∀ h A : ℤ, IsSemiPrimitiveRootMod h (2 ^ k) → Odd A →
      ∃ i : ℕ, A ≡ h ^ i [ZMOD (2 ^ k : ℤ)] ∨ -A ≡ h ^ i [ZMOD (2 ^ k : ℤ)]) := by
  intro H
  obtain ⟨hspr, hodd, hnone⟩ := counterexample_lemma3_k3_h7
  obtain ⟨i, hi⟩ := H 3 (le_refl 3) 7 3 hspr hodd
  exact hi.elim (hnone i).1 (hnone i).2

/-- Boundary counterexample at `k = 3, h = 7` for the `h ≡ 3 (mod 4)` positive-power bit claim:
`7` is a semi-primitive root modulo `8`, `7 = 7 ^ 1` is a positive power of `7` modulo `8` with
`7 ≡ 3 (mod 4)` and `h_1 + 1 = 2`, yet bit `a_2 = modTwoPowBit 3 7 2 = 1 ≠ 0`. -/
theorem counterexample_thm10_k3_h7 :
    IsSemiPrimitiveRootMod 7 (2 ^ 3) ∧
      IsPosPowerModTwoPow 7 3 7 ∧
      (7 : ℤ) ≡ 3 [ZMOD 4] ∧
      modTwoPowBit 3 7 1 + 1 = 2 ∧
      modTwoPowBit 3 7 2 ≠ 0 :=
  ⟨isSemiPrimitiveRootMod_seven_eight, isPosPowerModTwoPow_self (le_refl 3),
    by decide, by decide, by decide⟩

/-- Explicit negated-universal disproof at `k = 3`: the unguarded positive-power binary-digit
criterion for `h ≡ 3 (mod 4)` fails at `k = 3, h = 7, A = 7`. -/
theorem not_thm10_at_three :
    ¬ (∀ k : ℕ, 3 ≤ k → ∀ h A : ℤ, IsSemiPrimitiveRootMod h (2 ^ k) →
      IsPosPowerModTwoPow h k A → h ≡ 3 [ZMOD 4] → modTwoPowBit k A 2 = 0) := by
  intro H
  obtain ⟨hspr, hpos, hh, _, hne0⟩ := counterexample_thm10_k3_h7
  exact hne0 (H 3 (le_refl 3) 7 7 hspr hpos hh)

end Papers.arxiv_2211_09163

end

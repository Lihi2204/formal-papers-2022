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

public import Papers.arxiv_2211_09163.DiscreteLogProps
public import Papers.arxiv_2211_09163.SignCriterionTest

import Mathlib.Data.Nat.Bitwise

/-!
# Generalized Fit-Florea and Matula Digit-Serial Discrete Logarithm Algorithm

This module formalizes the generalized Fit-Florea and Matula digit-serial discrete logarithm
algorithm modulo `2^k`, its step-by-step loop invariant, full correctness and
uniqueness theorems, operational properties (two's-complement reduction, modulo-`8` branch
dichotomy, bit-flip behavior, and `O(k)` dependent modular multiplication bound), the boundary
counterexample at `k = 3, h = 7`, and concrete `k = 5` intended-domain evaluations from Bianca
Sosnovski, *Semi-Primitive Roots and the Discrete Logarithm Modulo 2^k* (`arXiv:2211.09163v1`),
strictly scoped inside `namespace Papers.arxiv_2211_09163`.

## Main declarations

* `Papers.arxiv_2211_09163.DlgSerialState`, `Papers.arxiv_2211_09163.dlgInitSign`,
  `Papers.arxiv_2211_09163.dlgInitPosResidue`, `Papers.arxiv_2211_09163.dlgInitState`,
  `Papers.arxiv_2211_09163.dlgLoopStep`, `Papers.arxiv_2211_09163.dlgRunSteps`,
  `Papers.arxiv_2211_09163.dlgFinalState`, `Papers.arxiv_2211_09163.dlgDigitSerial`,
  `Papers.arxiv_2211_09163.dlgDigitSerialMulCount`: computable formalization of every line and
  loop iteration of the generalized Fit-Florea and Matula digit-serial discrete logarithm
  algorithm, together with its dependent modular multiplication counter (defined in `Defs.lean`).
* `Papers.arxiv_2211_09163.dlgRunSteps_invariant`,
  `Papers.arxiv_2211_09163.dlgFinalState_P_eq_one`,
  `Papers.arxiv_2211_09163.dlgFinalState_B_eq_invModTwoPow`,
  `Papers.arxiv_2211_09163.dlgFinalState_B_eq_invModTwoPow_of_pos`,
  `Papers.arxiv_2211_09163.dlgFinalState_b_eq_dlg`: exact loop invariant after `m ≤ k - 3`
  iterations and terminal characterizations `P = 1`, `B = |P_0^{-1}|_{2^k}`, and
  `b = dlg_{(h, k)}(B)`.
* `Papers.arxiv_2211_09163.dlgDigitSerial_bounds`,
  `Papers.arxiv_2211_09163.dlgDigitSerial_modTwoPow_right`,
  `Papers.arxiv_2211_09163.dlgDigitSerial_modTwoPow_left`,
  `Papers.arxiv_2211_09163.modTwoPow_dlgDigitSerial`,
  `Papers.arxiv_2211_09163.eq_modTwoPow_dlgDigitSerial`,
  `Papers.arxiv_2211_09163.dlgDigitSerial_snd_eq_dlg`,
  `Papers.arxiv_2211_09163.dlgDigitSerial_fst_eq_zero_iff`,
  `Papers.arxiv_2211_09163.dlgDigitSerial_fst_eq_one_iff`,
  `Papers.arxiv_2211_09163.isDlgTriple_dlgDigitSerial`,
  `Papers.arxiv_2211_09163.existsUnique_sign_exp_eq_dlgDigitSerial`,
  `Papers.arxiv_2211_09163.dlgDigitSerial_even_odd_factorization` (and unconditional `3 < k`
  counterparts `*_of_three_lt`): complete correctness, residue invariance in both `A` and `h`,
  exact agreement with `dlg`, uniqueness of the computed `(s, e)` factorization, and full
  nonzero `k`-bit even-odd factorization.
* `Papers.arxiv_2211_09163.dlgInitPosResidue_eq_two_pow_sub_of_neg`,
  `Papers.arxiv_2211_09163.modTwoPow_three_dlgInitPosResidue`,
  `Papers.arxiv_2211_09163.testBit_add_two_pow_of_lt`,
  `Papers.arxiv_2211_09163.dlgDigitSerialMulCount_le`,
  `Papers.arxiv_2211_09163.dlgDigitSerialMulCount_le_two_mul`: formal proofs of the algorithm's
  operational notes and `O(k)` dependent modular multiplication bound.
* `Papers.arxiv_2211_09163.counterexample_alg1_k3_h7`,
  `Papers.arxiv_2211_09163.not_alg1_at_three`,
  `Papers.arxiv_2211_09163.witness_even_odd_factorization_k5`,
  `Papers.arxiv_2211_09163.witness_change_of_base_k5`, and concrete `k = 5` intended-domain
  evaluations across bases `h = 5`, `h = 3`, and `h = 13`.

## Source correspondence

References `main.tex` (`arXiv:2211.09163v1`):
* Section 1 (, lines 99) and Section 2 (, line 140):
  `Papers.arxiv_2211_09163.dlgDigitSerial_even_odd_factorization`,
  `Papers.arxiv_2211_09163.dlgDigitSerial_even_odd_factorization_of_three_lt`.
* Section 5 (, Algorithm 1 , lines 376–410):
  `Papers.arxiv_2211_09163.DlgSerialState`, `Papers.arxiv_2211_09163.dlgInitSign`,
  `Papers.arxiv_2211_09163.dlgInitPosResidue`, `Papers.arxiv_2211_09163.dlgInitState`,
  `Papers.arxiv_2211_09163.dlgLoopStep`, `Papers.arxiv_2211_09163.dlgFinalState`,
  `Papers.arxiv_2211_09163.dlgDigitSerial`,
  `Papers.arxiv_2211_09163.dlgDigitSerial_modTwoPow_right`,
  `Papers.arxiv_2211_09163.dlgDigitSerial_modTwoPow_left`,
  `Papers.arxiv_2211_09163.dlgFinalState_B_eq_invModTwoPow_of_pos`,
  `Papers.arxiv_2211_09163.dlgFinalState_b_eq_dlg`,
  `Papers.arxiv_2211_09163.modTwoPow_dlgDigitSerial`,
  `Papers.arxiv_2211_09163.modTwoPow_dlgDigitSerial_of_three_lt`,
  `Papers.arxiv_2211_09163.dlgDigitSerial_snd_eq_dlg`,
  `Papers.arxiv_2211_09163.dlgDigitSerial_snd_eq_dlg_of_three_lt`,
  `Papers.arxiv_2211_09163.isDlgTriple_dlgDigitSerial`,
  `Papers.arxiv_2211_09163.isDlgTriple_dlgDigitSerial_of_three_lt`.
* Section 5 operational notes (lines 411–421) and Section 1 / Section 6 complexity bound
  (lines 101, 420, 425): `Papers.arxiv_2211_09163.dlgInitPosResidue_eq_two_pow_sub_of_neg`,
  `Papers.arxiv_2211_09163.modTwoPow_three_dlgInitPosResidue`,
  `Papers.arxiv_2211_09163.testBit_add_two_pow_of_lt`,
  `Papers.arxiv_2211_09163.dlgDigitSerialMulCount`,
  `Papers.arxiv_2211_09163.dlgDigitSerialMulCount_le`,
  `Papers.arxiv_2211_09163.dlgDigitSerialMulCount_le_two_mul`.

## Formalization notes

At `k = 3`, `h = 7` satisfies `IsSemiPrimitiveRootMod 7 (2 ^ 3)` (`orderOf (7 : ZMod 8) = 2 =
φ(8) / 2`), yet on the odd input `A = 3` the digit-serial algorithm returns `(s, e) = (0, 0)` with
`|(-1)^0 · 7^0|_8 = 1 ≠ 3` (`Papers.arxiv_2211_09163.counterexample_alg1_k3_h7`,
`Papers.arxiv_2211_09163.not_alg1_at_three`). Requiring `(h : ZMod (2 ^ k)) ≠ -1` for `3 ≤ k`
(which holds automatically for every `3 < k`) makes the algorithm exact on all odd inputs; see
`Papers/arxiv_2211_09163/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2211_09163

open ZMod PaperLib.ZMod

/-! ### 1. Basic Properties of Digit-Serial Algorithm State and Operations -/

/-- `dlgInitSign k h A` is always strictly less than `2`. -/
theorem dlgInitSign_lt_two (k : ℕ) (h A : ℤ) : dlgInitSign k h A < 2 := by
  rw [dlgInitSign_def]
  split_ifs <;> decide

@[simp, grind =]
theorem dlgInitSign_eq_zero_iff (k : ℕ) (h A : ℤ) :
    dlgInitSign k h A = 0 ↔ isNegPowerBitTest k h A = false := by
  rw [dlgInitSign_def]
  cases isNegPowerBitTest k h A <;> simp

@[simp, grind =]
theorem dlgInitSign_eq_one_iff (k : ℕ) (h A : ℤ) :
    dlgInitSign k h A = 1 ↔ isNegPowerBitTest k h A = true := by
  rw [dlgInitSign_def]
  cases isNegPowerBitTest k h A <;> simp

/-- `dlgInitPosResidue k h A` is strictly bounded by `2 ^ k`. -/
theorem dlgInitPosResidue_lt (k : ℕ) (h A : ℤ) : dlgInitPosResidue k h A < 2 ^ k := by
  rw [dlgInitPosResidue_def]
  split_ifs <;> exact modTwoPow_lt k _

@[simp, grind =]
theorem dlgInitPosResidue_mod_two_pow_self (k : ℕ) (h A : ℤ) :
    dlgInitPosResidue k h A % 2 ^ k = dlgInitPosResidue k h A :=
  Nat.mod_eq_of_lt (dlgInitPosResidue_lt k h A)

/-- Reducing `dlgInitPosResidue k h A` modulo `2 ^ k` is the identity. -/
@[grind =]
theorem modTwoPow_dlgInitPosResidue (k : ℕ) (h A : ℤ) :
    modTwoPow k (dlgInitPosResidue k h A) = dlgInitPosResidue k h A :=
  modTwoPow_of_lt (dlgInitPosResidue_lt k h A)

@[simp, grind =]
theorem dlgInitSign_modTwoPow_right (k : ℕ) (h A : ℤ) :
    dlgInitSign k h (modTwoPow k A) = dlgInitSign k h A := by
  simp only [dlgInitSign_def, isNegPowerBitTest_modTwoPow_right]

@[simp, grind =]
theorem dlgInitPosResidue_modTwoPow_right (k : ℕ) (h A : ℤ) :
    dlgInitPosResidue k h (modTwoPow k A) = dlgInitPosResidue k h A := by
  rw [dlgInitPosResidue_def, dlgInitPosResidue_def, isNegPowerBitTest_modTwoPow_right]
  split_ifs
  · rw [modTwoPow_neg, modTwoPow_neg, modTwoPow_self]
  · exact modTwoPow_self k A

/-- Unconditional sign-reconstruction identity:
`(-1) ^ (dlgInitSign k h A) * dlgInitPosResidue k h A` always has the same `2 ^ k`-residue as `A`.
-/
theorem modTwoPow_sign_mul_dlgInitPosResidue (k : ℕ) (h A : ℤ) :
    modTwoPow k ((-1 : ℤ) ^ dlgInitSign k h A * dlgInitPosResidue k h A) = modTwoPow k A := by
  rw [dlgInitSign_def, dlgInitPosResidue_def]
  cases isNegPowerBitTest k h A
  · simp
  · simp only [↓reduceIte, pow_one, neg_one_mul]
    rw [modTwoPow_eq_iff_zmod_eq, Int.cast_neg, intCast_modTwoPow_zmod, Int.cast_neg, neg_neg]

@[simp, grind =]
theorem dlgRunSteps_zero (k : ℕ) (h A : ℤ) :
    dlgRunSteps k h A 0 = dlgInitState k h A :=
  rfl

/-- One-step recurrence for `dlgRunSteps`: `m + 1` steps apply `dlgLoopStep` at index `3 + m` to
the `m`-step state. -/
@[simp, grind =]
theorem dlgRunSteps_succ (k : ℕ) (h A : ℤ) (m : ℕ) :
    dlgRunSteps k h A (m + 1) = dlgLoopStep k h (dlgRunSteps k h A m) (3 + m) := by
  have hr : List.range' 3 (m + 1) = List.range' 3 m ++ [3 + m] := by
    simpa using (List.range'_concat (s := 3) (n := m) (step := 1))
  rw [dlgRunSteps_def, hr, List.foldl_append, List.foldl_cons, List.foldl_nil, ← dlgRunSteps_def]

/-- `dlgFinalState k h A` coincides with `dlgRunSteps k h A (k - 3)`. -/
theorem dlgFinalState_eq_dlgRunSteps (k : ℕ) (h A : ℤ) :
    dlgFinalState k h A = dlgRunSteps k h A (k - 3) :=
  rfl

@[simp, grind =]
theorem dlgDigitSerial_fst (k : ℕ) (h A : ℤ) :
    (dlgDigitSerial k h A).1 = dlgInitSign k h A :=
  rfl

@[simp, grind =]
theorem dlgDigitSerial_snd (k : ℕ) (h A : ℤ) :
    (dlgDigitSerial k h A).2 =
      modTwoPow (k - 2) ((2 ^ (k - 2) : ℤ) - (dlgFinalState k h A).b) :=
  rfl

/-- `dlgInitState` depends only on the low-order `k`-bit residue `modTwoPow k A`. -/
theorem dlgInitState_modTwoPow_right (k : ℕ) (h A : ℤ) :
    dlgInitState k h (modTwoPow k A) = dlgInitState k h A := by
  rw [dlgInitState_def, dlgInitState_def, dlgInitPosResidue_modTwoPow_right]

/-- `dlgFinalState` depends only on the low-order `k`-bit residue `modTwoPow k A`. -/
theorem dlgFinalState_modTwoPow_right (k : ℕ) (h A : ℤ) :
    dlgFinalState k h (modTwoPow k A) = dlgFinalState k h A := by
  rw [dlgFinalState_def, dlgFinalState_def, dlgInitState_modTwoPow_right]

/-- Residue invariance of `dlgDigitSerial` in the input `A`: reducing `A` modulo `2 ^ k`
leaves `dlgDigitSerial k h A` unchanged. -/
@[simp, grind =]
theorem dlgDigitSerial_modTwoPow_right (k : ℕ) (h A : ℤ) :
    dlgDigitSerial k h (modTwoPow k A) = dlgDigitSerial k h A := by
  rw [dlgDigitSerial_def, dlgDigitSerial_def, dlgInitSign_modTwoPow_right,
    dlgFinalState_modTwoPow_right]

private lemma dlgLoopStep_modTwoPow_left (k : ℕ) (h : ℤ) (st : DlgSerialState) (i : ℕ) :
    dlgLoopStep k (modTwoPow k h) st i = dlgLoopStep k h st i := by
  rw [dlgLoopStep_def, dlgLoopStep_def]
  split_ifs
  · congr 1 <;> rw [modTwoPow_mul, modTwoPow_pow, modTwoPow_self, ← modTwoPow_pow, ← modTwoPow_mul]
  · rfl

/-- Residue invariance of `dlgDigitSerial` in the base `h` for `3 ≤ k`: reducing `h` modulo
`2 ^ k` leaves `dlgDigitSerial k h A` unchanged. -/
@[simp, grind =]
theorem dlgDigitSerial_modTwoPow_left {k : ℕ} (hk : 3 ≤ k) (h A : ℤ) :
    dlgDigitSerial k (modTwoPow k h) A = dlgDigitSerial k h A := by
  have hsign : dlgInitSign k (modTwoPow k h) A = dlgInitSign k h A := by
    simp only [dlgInitSign_def, isNegPowerBitTest_modTwoPow_left]
  have hpos : dlgInitPosResidue k (modTwoPow k h) A = dlgInitPosResidue k h A := by
    simp only [dlgInitPosResidue_def, isNegPowerBitTest_modTwoPow_left]
  have hinit : dlgInitState k (modTwoPow k h) A = dlgInitState k h A := by
    rw [dlgInitState_def, dlgInitState_def, hpos, modTwoPow_modTwoPow_of_le hk h,
      modTwoPow_self k h]
  have hfinal : dlgFinalState k (modTwoPow k h) A = dlgFinalState k h A := by
    rw [dlgFinalState_def, dlgFinalState_def, hinit]
    have hfold : ∀ (l : List ℕ) (st : DlgSerialState),
        l.foldl (dlgLoopStep k (modTwoPow k h)) st = l.foldl (dlgLoopStep k h) st := by
      intro l
      induction l with
      | nil => intro st; rfl
      | cons i l ih =>
        intro st
        simp only [List.foldl_cons, dlgLoopStep_modTwoPow_left]
        exact ih _
    exact hfold (List.range' 3 (k - 3)) (dlgInitState k h A)
  rw [dlgDigitSerial_def, dlgDigitSerial_def, hsign, hfinal]

/-! ### 2. Loop Invariant and Terminal `B = |P_0⁻¹|_{2^k}`, `b = dlg B` Identities -/

/-- For `3 ≤ k`, `h` a semi-primitive root modulo `2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1`, and odd
`A`, the initial positive-power reduction `dlgInitPosResidue k h A` is a positive power of `h`
modulo `2 ^ k` and is odd. -/
theorem isPosPowerModTwoPow_dlgInitPosResidue {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    IsPosPowerModTwoPow h k (dlgInitPosResidue k h A) ∧ Odd (dlgInitPosResidue k h A : ℤ) := by
  have hpos : IsPosPowerModTwoPow h k (dlgInitPosResidue k h A) := by
    rw [dlgInitPosResidue_def]
    cases htest : isNegPowerBitTest k h A
    · simp only [Bool.false_eq_true, ↓reduceIte, isPosPowerModTwoPow_modTwoPow]
      exact (isNegPowerBitTest_eq_false_iff_isPosPowerModTwoPow hk hspr hne hA).mp htest
    · simp only [↓reduceIte, isPosPowerModTwoPow_modTwoPow, isPosPowerModTwoPow_neg_iff]
      exact (isNegPowerBitTest_eq_true_iff_isNegPowerModTwoPow hk hspr hne hA).mp htest
  exact ⟨hpos, hpos.odd hk (IsSemiPrimitiveRootMod.odd_two_pow hspr)⟩

/-- Two's-complement reduction on the negative-power branch: when `IsNegPowerModTwoPow h k A`,
`dlgInitPosResidue k h A = 2 ^ k - modTwoPow k A`. -/
theorem dlgInitPosResidue_eq_two_pow_sub_of_neg {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hneg : IsNegPowerModTwoPow h k A) :
    dlgInitPosResidue k h A = 2 ^ k - modTwoPow k A := by
  have hA : Odd A := hneg.odd hk (IsSemiPrimitiveRootMod.odd_two_pow hspr)
  have htest : isNegPowerBitTest k h A = true :=
    (isNegPowerBitTest_eq_true_iff_isNegPowerModTwoPow hk hspr hne hA).mpr hneg
  rw [dlgInitPosResidue_def, htest]
  simp only [↓reduceIte]
  exact modTwoPow_neg_of_odd (le_trans (by decide : 1 ≤ 3) hk) hA

/-- When `IsPosPowerModTwoPow h k A`, `dlgInitPosResidue k h A = modTwoPow k A`. -/
theorem dlgInitPosResidue_eq_modTwoPow_of_pos {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hpos : IsPosPowerModTwoPow h k A) :
    dlgInitPosResidue k h A = modTwoPow k A := by
  have hA : Odd A := hpos.odd hk (IsSemiPrimitiveRootMod.odd_two_pow hspr)
  have htest : isNegPowerBitTest k h A = false :=
    (isNegPowerBitTest_eq_false_iff_isPosPowerModTwoPow hk hspr hne hA).mpr hpos
  rw [dlgInitPosResidue_def, htest]
  simp

/-- Modulo-`8` dichotomy on `dlgInitPosResidue k h A`: for `3 ≤ k`, `h` a semi-primitive root
modulo `2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1`, and odd `A`, `|P_0|_8` equals either `1` or
`|h|_8`. -/
theorem modTwoPow_three_dlgInitPosResidue {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    modTwoPow 3 (dlgInitPosResidue k h A) = 1 ∨
      modTwoPow 3 (dlgInitPosResidue k h A) = modTwoPow 3 h :=
  modTwoPow_three_of_isPosPowerModTwoPow hk hspr hne
    (isPosPowerModTwoPow_dlgInitPosResidue hk hspr hne hA).1

/-- Base case (`m = 0`) of the digit-serial loop invariant: after `dlgInitState k h A`,
`b < 2`, `B = |h^b|_{2^k}`, `P = |P_0 · B|_{2^k}`, and `|P|_8 = 1`. -/
theorem dlgInitState_invariant {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    let st := dlgInitState k h A
    st.b < 2 ^ 1 ∧
      st.B = modTwoPow k (h ^ st.b) ∧
      st.P = modTwoPow k ((dlgInitPosResidue k h A : ℤ) * st.B) ∧
      modTwoPow 3 st.P = 1 := by
  dsimp only
  set P₀ := dlgInitPosResidue k h A
  have hP0_mod8 : modTwoPow 3 P₀ = 1 ∨ modTwoPow 3 P₀ = modTwoPow 3 h :=
    modTwoPow_three_dlgInitPosResidue hk hspr hne hA
  have hh_mod8 : modTwoPow 3 h = 3 ∨ modTwoPow 3 h = 5 :=
    modTwoPow_three_eq_three_or_five hk hspr hne
  by_cases hcond : modTwoPow 3 P₀ = modTwoPow 3 h
  · have hbeq : (modTwoPow 3 P₀ == modTwoPow 3 h) = true := beq_iff_eq.mpr hcond
    have hst : dlgInitState k h A =
        { b := 1, B := modTwoPow k h, P := modTwoPow k ((P₀ : ℤ) * modTwoPow k h) } := by
      rw [dlgInitState_def]
      dsimp only
      rw [show dlgInitPosResidue k h A = P₀ from rfl, hbeq]
      rfl
    rw [hst]
    dsimp only
    refine ⟨by decide, by rw [pow_one], rfl, ?_⟩
    rw [modTwoPow_modTwoPow_of_le hk, modTwoPow_mul 3 P₀ (modTwoPow k h),
      modTwoPow_modTwoPow_of_le hk h, hcond]
    rcases hh_mod8 with hh3 | hh5
    · rw [hh3]; decide
    · rw [hh5]; decide
  · have hbeq : (modTwoPow 3 P₀ == modTwoPow 3 h) = false := beq_eq_false_iff_ne.mpr hcond
    have hP0_1 : modTwoPow 3 P₀ = 1 := hP0_mod8.resolve_right hcond
    have hst : dlgInitState k h A =
        { b := 0, B := 1, P := modTwoPow k ((P₀ : ℤ) * (1 : ℕ)) } := by
      rw [dlgInitState_def]
      dsimp only
      rw [show dlgInitPosResidue k h A = P₀ from rfl, hbeq]
      rfl
    rw [hst]
    dsimp only
    refine ⟨by decide, ?_, rfl, ?_⟩
    · rw [pow_zero, modTwoPow_one_of_one_le (by omega)]
    · rw [Nat.cast_one, mul_one, modTwoPow_modTwoPow_of_le hk, hP0_1]

/-- **Inductive loop invariant for `dlgRunSteps`**: after `m ≤ k - 3` loop steps (`j = 3 + m`),
`st.b < 2 ^ (m + 1)`, `st.B = modTwoPow k (h ^ st.b)`,
`st.P = modTwoPow k (dlgInitPosResidue k h A * st.B)`, and `modTwoPow (3 + m) st.P = 1`. -/
theorem dlgRunSteps_invariant {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) {m : ℕ} (hm : m ≤ k - 3) :
    let st := dlgRunSteps k h A m
    st.b < 2 ^ (m + 1) ∧
      st.B = modTwoPow k (h ^ st.b) ∧
      st.P = modTwoPow k ((dlgInitPosResidue k h A : ℤ) * st.B) ∧
      modTwoPow (3 + m) st.P = 1 := by
  induction m with
  | zero =>
    simpa using dlgInitState_invariant hk hspr hne hA
  | succ m ih =>
    obtain ⟨hb_lt, hB_eq, hP_eq, hP_mod⟩ := ih (Nat.le_of_succ_le hm)
    set st := dlgRunSteps k h A m
    set i := 3 + m
    have hi_lt_k : i < k := by omega
    have hik_succ : i + 1 ≤ k := by omega
    have h3_lt_succ : 3 < i + 1 := by omega
    rw [dlgRunSteps_succ, show 3 + m = i from rfl, dlgLoopStep_def]
    rcases modTwoPowBit_eq_zero_or_one k st.P i with hbit0 | hbit1
    · have hbeq : (modTwoPowBit k st.P i == 1) = false := by rw [hbit0]; decide
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpow_le : 2 ^ (m + 1) ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      refine ⟨lt_of_lt_of_le hb_lt hpow_le, hB_eq, hP_eq, ?_⟩
      have hsucc := modTwoPow_succ_eq_add_modTwoPowBit hi_lt_k (st.P : ℤ)
      rw [show 3 + (m + 1) = i + 1 by omega, hsucc, hP_mod, hbit0, zero_mul, add_zero]
    · have hbeq : (modTwoPowBit k st.P i == 1) = true := by rw [hbit1]; decide
      rw [hbeq]
      simp only [↓reduceIte]
      have hb_lt' : st.b + 2 ^ (i - 2) < 2 ^ (m + 2) := by
        have hi2 : i - 2 = m + 1 := by omega
        have hp2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ]; omega
        rw [hi2, hp2]
        omega
      have hB_eq' : modTwoPow k ((st.B : ℤ) * h ^ (2 ^ (i - 2))) =
          modTwoPow k (h ^ (st.b + 2 ^ (i - 2))) := by
        rw [hB_eq, modTwoPow_mul_modTwoPow_left, ← pow_add]
      have hP_eq' : modTwoPow k ((st.P : ℤ) * h ^ (2 ^ (i - 2))) =
          modTwoPow k ((dlgInitPosResidue k h A : ℤ) *
            modTwoPow k ((st.B : ℤ) * h ^ (2 ^ (i - 2)))) := by
        rw [hP_eq, modTwoPow_mul_modTwoPow_left, modTwoPow_mul_modTwoPow_right, mul_assoc]
      refine ⟨hb_lt', hB_eq', hP_eq', ?_⟩
      obtain ⟨hspr_succ, -⟩ := hspr.of_le (by omega : 3 ≤ i + 1) hik_succ hne
      have hhalf := modTwoPow_pow_two_pow_sub_three h3_lt_succ hspr_succ
      have hi_exp : i + 1 - 3 = i - 2 := by omega
      have hi_pred : i + 1 - 1 = i := by omega
      rw [hi_exp, hi_pred] at hhalf
      have hsucc := modTwoPow_succ_eq_add_modTwoPowBit hi_lt_k (st.P : ℤ)
      rw [hP_mod, hbit1, one_mul] at hsucc
      rw [show 3 + (m + 1) = i + 1 by omega, modTwoPow_modTwoPow_of_le hik_succ,
        modTwoPow_mul (i + 1), hsucc, hhalf, modTwoPow_mul_modTwoPow_right]
      push_cast
      have hprod : ((1 + (2 : ℤ) ^ i) * ((2 : ℤ) ^ i + 1)) =
          1 + (2 : ℤ) ^ (i + 1) * (1 + (2 : ℤ) ^ (i - 1)) := by
        have hi_pos : 1 ≤ i := by omega
        have h2i : (2 : ℤ) ^ i = 2 * (2 : ℤ) ^ (i - 1) := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
        calc
          (1 + (2 : ℤ) ^ i) * ((2 : ℤ) ^ i + 1) =
              1 + 2 * (2 : ℤ) ^ i + ((2 : ℤ) ^ i) * (2 : ℤ) ^ i := by ring
          _ = 1 + (2 * (2 : ℤ) ^ i) * (1 + (2 : ℤ) ^ (i - 1)) := by
            conv_lhs => rw [show ((2 : ℤ) ^ i) * (2 : ℤ) ^ i =
              (2 * (2 : ℤ) ^ (i - 1)) * (2 : ℤ) ^ i by rw [← h2i]]
            ring
          _ = 1 + (2 : ℤ) ^ (i + 1) * (1 + (2 : ℤ) ^ (i - 1)) := by rw [pow_succ']
      have hcong : (1 + (2 : ℤ) ^ (i + 1) * (1 + (2 : ℤ) ^ (i - 1))) ≡ 1
          [ZMOD (2 ^ (i + 1) : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-(1 + (2 : ℤ) ^ (i - 1)), ?_⟩
        ring
      rw [hprod, (modTwoPow_eq_iff_modEq (i + 1) _ 1).mpr hcong,
        modTwoPow_one_of_one_le (by omega)]

/-- Terminal loop invariant at `dlgFinalState k h A`: `b < 2 ^ (k - 2)`, `B = modTwoPow k (h ^ b)`,
`P = modTwoPow k (dlgInitPosResidue k h A * B)`, and `P = 1`. -/
theorem dlgFinalState_invariant {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    let st := dlgFinalState k h A
    st.b < 2 ^ (k - 2) ∧
      st.B = modTwoPow k (h ^ st.b) ∧
      st.P = modTwoPow k ((dlgInitPosResidue k h A : ℤ) * st.B) ∧
      st.P = 1 := by
  have hinv := dlgRunSteps_invariant hk hspr hne hA (le_refl (k - 3))
  rw [← dlgFinalState_eq_dlgRunSteps, show k - 3 + 1 = k - 2 by omega,
    show 3 + (k - 3) = k by omega] at hinv
  obtain ⟨hb, hB, hP, hPk⟩ := hinv
  have hP_lt : (dlgFinalState k h A).P < 2 ^ k := by
    rw [hP]
    exact modTwoPow_lt k _
  rw [modTwoPow_of_lt hP_lt] at hPk
  exact ⟨hb, hB, hP, hPk⟩

/-- At termination of the digit-serial loop (`3 ≤ k`, `hne`, `Odd A`),
`(dlgFinalState k h A).P = 1`. -/
theorem dlgFinalState_P_eq_one {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    (dlgFinalState k h A).P = 1 :=
  (dlgFinalState_invariant hk hspr hne hA).2.2.2

/-- At termination of the digit-serial loop (`3 ≤ k`, `hne`, `Odd A`), `(dlgFinalState k h A).B`
equals the multiplicative inverse residue `invModTwoPow k (dlgInitPosResidue k h A)`. -/
theorem dlgFinalState_B_eq_invModTwoPow {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    (dlgFinalState k h A).B = invModTwoPow k (dlgInitPosResidue k h A) := by
  obtain ⟨_, hB_eq, hP_eq, hP1⟩ := dlgFinalState_invariant hk hspr hne hA
  have hP0_odd : Odd (dlgInitPosResidue k h A : ℤ) :=
    (isPosPowerModTwoPow_dlgInitPosResidue hk hspr hne hA).2
  have hB_lt : (dlgFinalState k h A).B < 2 ^ k := hB_eq ▸ modTwoPow_lt k _
  have hmul : modTwoPow k ((dlgInitPosResidue k h A : ℤ) * (dlgFinalState k h A).B) =
      modTwoPow k 1 := by
    rw [← hP_eq, hP1, modTwoPow_one_of_one_le (by omega)]
  exact ((invModTwoPow_eq_of_mul_eq_one hP0_odd hmul).trans (modTwoPow_of_lt hB_lt)).symm

/-- When `A` is a positive power of `h` modulo `2 ^ k`, `(dlgFinalState k h A).B` equals
`invModTwoPow k A` directly (`B = |A⁻¹|_{2^k}`). -/
theorem dlgFinalState_B_eq_invModTwoPow_of_pos {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hpos : IsPosPowerModTwoPow h k A) :
    (dlgFinalState k h A).B = invModTwoPow k A := by
  have hA : Odd A := hpos.odd hk (IsSemiPrimitiveRootMod.odd_two_pow hspr)
  rw [dlgFinalState_B_eq_invModTwoPow hk hspr hne hA,
    dlgInitPosResidue_eq_modTwoPow_of_pos hk hspr hne hpos, invModTwoPow_modTwoPow]

/-- At termination of the digit-serial loop (`3 ≤ k`, `hne`, `Odd A`), `(dlgFinalState k h A).b`
equals `dlg h k (dlgFinalState k h A).B` (and hence `dlg h k (invModTwoPow k A)`). -/
theorem dlgFinalState_b_eq_dlg {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    (dlgFinalState k h A).b = dlg h k (dlgFinalState k h A).B ∧
      (dlgFinalState k h A).b = dlg h k (invModTwoPow k A) := by
  obtain ⟨hb_lt, hB_eq, _, _⟩ := dlgFinalState_invariant hk hspr hne hA
  have h1 : (dlgFinalState k h A).b = dlg h k (dlgFinalState k h A).B := by
    rw [hB_eq, dlg_modTwoPow, dlg_pow_of_lt hk hspr hne hb_lt]
  refine ⟨h1, h1.trans ?_⟩
  rw [dlgFinalState_B_eq_invModTwoPow hk hspr hne hA]
  rw [dlgInitPosResidue_def]
  split_ifs
  · have hneg_inv : modTwoPow k (invModTwoPow k (modTwoPow k (-A))) =
        modTwoPow k (-(invModTwoPow k A : ℤ)) := by
      rw [invModTwoPow_modTwoPow, modTwoPow_invModTwoPow]
      have hmul : modTwoPow k ((-A) * -(invModTwoPow k A : ℤ)) = modTwoPow k 1 := by
        rw [neg_mul_neg, modTwoPow_mul_invModTwoPow hA]
      exact invModTwoPow_eq_of_mul_eq_one hA.neg hmul
    rw [dlg_congr hneg_inv, dlg_neg_of_odd hk hspr hne (odd_invModTwoPow_of_odd (by omega) hA)]
  · rw [invModTwoPow_modTwoPow]

/-! ### 3. Full Correctness and Uniqueness of `dlgDigitSerial` -/

/-- Output range bounds (`s < 2` and `e < 2 ^ (k - 2)`) for `dlgDigitSerial k h A` (holds for all
`k, h, A`). -/
theorem dlgDigitSerial_bounds (k : ℕ) (h A : ℤ) :
    (dlgDigitSerial k h A).1 < 2 ∧ (dlgDigitSerial k h A).2 < 2 ^ (k - 2) :=
  ⟨dlgInitSign_lt_two k h A, modTwoPow_lt (k - 2) _⟩

/-- Output range bounds specialized to `3 < k` (where `2 ≤ 2 ^ (k - 2)`). -/
theorem dlgDigitSerial_bounds_of_three_lt {k : ℕ} (hk : 3 < k) (h A : ℤ) :
    (dlgDigitSerial k h A).1 < 2 ∧
      (dlgDigitSerial k h A).2 < 2 ^ (k - 2) ∧
      1 < 2 ^ (k - 2) :=
  ⟨dlgInitSign_lt_two k h A, modTwoPow_lt (k - 2) _,
    Nat.one_lt_pow (by omega : k - 2 ≠ 0) one_lt_two⟩

/-- **Exact agreement of `(dlgDigitSerial k h A).2` with `dlg h k A` (`3 ≤ k` with `hne`)**: for
`3 ≤ k`, any semi-primitive root `h` modulo `2 ^ k` with `(h : ZMod (2 ^ k)) ≠ -1`, and any odd
integer `A`, the second output of `dlgDigitSerial k h A` equals `dlg h k A`. -/
theorem dlgDigitSerial_snd_eq_dlg {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    (dlgDigitSerial k h A).2 = dlg h k A := by
  rw [dlgDigitSerial_snd, (dlgFinalState_b_eq_dlg hk hspr hne hA).2,
    ← dlg_eq_modTwoPow_sub_dlg_invModTwoPow hk hspr hne hA]

/-- **Unconditional agreement of `(dlgDigitSerial k h A).2` with `dlg h k A` for `3 < k`**. -/
theorem dlgDigitSerial_snd_eq_dlg_of_three_lt {k : ℕ} {h A : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hA : Odd A) :
    (dlgDigitSerial k h A).2 = dlg h k A :=
  dlgDigitSerial_snd_eq_dlg (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hA

/-- Signed power recovery for `dlgDigitSerial` (`3 ≤ k` with `(h : ZMod (2 ^ k)) ≠ -1`): for any
semi-primitive root `h` modulo `2 ^ k` distinct from `-1` and any odd integer `A`, the pair
`(s, e) := dlgDigitSerial k h A` satisfies `|(-1)^s · h^e|_{2^k} = |A|_{2^k}`. -/
theorem modTwoPow_dlgDigitSerial {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    modTwoPow k ((-1 : ℤ) ^ (dlgDigitSerial k h A).1 * h ^ (dlgDigitSerial k h A).2) =
      modTwoPow k A := by
  set P₀ := dlgInitPosResidue k h A
  obtain ⟨hpos_P0, hodd_P0⟩ := isPosPowerModTwoPow_dlgInitPosResidue hk hspr hne hA
  obtain ⟨e₀, he₀_lt, hP0_eq⟩ := (isPosPowerModTwoPow_def h k P₀).mp hpos_P0
  have hdlg_P0 : dlg h k P₀ = e₀ := by
    rw [dlg_congr hP0_eq, dlg_pow_of_lt hk hspr hne he₀_lt]
  have hdlg_eq : dlg h k A = dlg h k P₀ := by
    dsimp [P₀]
    rw [dlgInitPosResidue_def]
    split_ifs
    · rw [dlg_modTwoPow, dlg_neg_of_odd hk hspr hne hA]
    · rw [dlg_modTwoPow]
  rw [dlgDigitSerial_fst, dlgDigitSerial_snd_eq_dlg hk hspr hne hA, hdlg_eq, hdlg_P0]
  calc
    modTwoPow k ((-1 : ℤ) ^ dlgInitSign k h A * h ^ e₀) =
        modTwoPow k ((-1 : ℤ) ^ dlgInitSign k h A * modTwoPow k (h ^ e₀)) := by
      rw [modTwoPow_mul_modTwoPow_right]
    _ = modTwoPow k ((-1 : ℤ) ^ dlgInitSign k h A * P₀) := by
      rw [← hP0_eq, modTwoPow_dlgInitPosResidue]
    _ = modTwoPow k A := modTwoPow_sign_mul_dlgInitPosResidue k h A

/-- Unconditional signed power recovery for `dlgDigitSerial` when `3 < k`: for any semi-primitive
root `h` modulo `2 ^ k` and any odd integer `A`, the pair `(s, e) := dlgDigitSerial k h A`
satisfies `|(-1)^s · h^e|_{2^k} = |A|_{2^k}`. -/
theorem modTwoPow_dlgDigitSerial_of_three_lt {k : ℕ} {h A : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hA : Odd A) :
    modTwoPow k ((-1 : ℤ) ^ (dlgDigitSerial k h A).1 * h ^ (dlgDigitSerial k h A).2) =
      modTwoPow k A :=
  modTwoPow_dlgDigitSerial (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hA

/-- Exact `k`-bit integer recovery: for `3 ≤ k`, `h` a semi-primitive root modulo `2 ^ k` with
`(h : ZMod (2 ^ k)) ≠ -1`, and any odd `A` with `0 ≤ A < 2 ^ k`,
`A = modTwoPow k ((-1) ^ (dlgDigitSerial k h A).1 * h ^ (dlgDigitSerial k h A).2)`. -/
theorem eq_modTwoPow_dlgDigitSerial {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) (hA0 : 0 ≤ A) (hAlt : A < 2 ^ k) :
    A = modTwoPow k ((-1 : ℤ) ^ (dlgDigitSerial k h A).1 * h ^ (dlgDigitSerial k h A).2) := by
  rw [modTwoPow_dlgDigitSerial hk hspr hne hA, modTwoPow_of_nonneg_of_lt hA0 hAlt]

/-- Unconditional `3 < k` form of `eq_modTwoPow_dlgDigitSerial`. -/
theorem eq_modTwoPow_dlgDigitSerial_of_three_lt {k : ℕ} {h A : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k))
    (hA : Odd A) (hA0 : 0 ≤ A) (hAlt : A < 2 ^ k) :
    A = modTwoPow k ((-1 : ℤ) ^ (dlgDigitSerial k h A).1 * h ^ (dlgDigitSerial k h A).2) :=
  eq_modTwoPow_dlgDigitSerial (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hA hA0 hAlt

/-- Sign characterization `s = 0`: `(dlgDigitSerial k h A).1 = 0` holds iff `A` is a positive power
of `h` modulo `2 ^ k`. -/
theorem dlgDigitSerial_fst_eq_zero_iff {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    (dlgDigitSerial k h A).1 = 0 ↔ IsPosPowerModTwoPow h k A := by
  rw [dlgDigitSerial_fst, dlgInitSign_eq_zero_iff,
    isNegPowerBitTest_eq_false_iff_isPosPowerModTwoPow hk hspr hne hA]

/-- Unconditional `3 < k` form of `dlgDigitSerial_fst_eq_zero_iff`. -/
theorem dlgDigitSerial_fst_eq_zero_iff_of_three_lt {k : ℕ} {h A : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hA : Odd A) :
    (dlgDigitSerial k h A).1 = 0 ↔ IsPosPowerModTwoPow h k A :=
  dlgDigitSerial_fst_eq_zero_iff (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hA

/-- Sign characterization `s = 1`: `(dlgDigitSerial k h A).1 = 1` holds iff `A` is a negative power
of `h` modulo `2 ^ k`. -/
theorem dlgDigitSerial_fst_eq_one_iff {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    (dlgDigitSerial k h A).1 = 1 ↔ IsNegPowerModTwoPow h k A := by
  rw [dlgDigitSerial_fst, dlgInitSign_eq_one_iff,
    isNegPowerBitTest_eq_true_iff_isNegPowerModTwoPow hk hspr hne hA]

/-- Unconditional `3 < k` form of `dlgDigitSerial_fst_eq_one_iff`. -/
theorem dlgDigitSerial_fst_eq_one_iff_of_three_lt {k : ℕ} {h A : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hA : Odd A) :
    (dlgDigitSerial k h A).1 = 1 ↔ IsNegPowerModTwoPow h k A :=
  dlgDigitSerial_fst_eq_one_iff (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hA

/-- The output of `dlgDigitSerial k h A` forms a valid exponential triple
`IsDlgTriple h k A s 0 e` for every odd `A` (`3 ≤ k` with `hne`). -/
theorem isDlgTriple_dlgDigitSerial {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    IsDlgTriple h k A (dlgDigitSerial k h A).1 0 (dlgDigitSerial k h A).2 := by
  rw [isDlgTriple_iff_of_odd (by omega) hA]
  exact ⟨rfl, (dlgDigitSerial_bounds k h A).1, (dlgDigitSerial_bounds k h A).2,
    (modTwoPow_dlgDigitSerial hk hspr hne hA).symm⟩

/-- Unconditional `3 < k` form of `isDlgTriple_dlgDigitSerial`. -/
theorem isDlgTriple_dlgDigitSerial_of_three_lt {k : ℕ} {h A : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hA : Odd A) :
    IsDlgTriple h k A (dlgDigitSerial k h A).1 0 (dlgDigitSerial k h A).2 :=
  isDlgTriple_dlgDigitSerial (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hA

/-- **Uniqueness of the `dlgDigitSerial` output (`3 ≤ k` with `hne`)**: `dlgDigitSerial k h A` is
the unique pair `(s, e) : ℕ × ℕ` with `s < 2`, `e < 2 ^ (k - 2)`, and
`modTwoPow k ((-1 : ℤ) ^ s * h ^ e) = modTwoPow k A`. -/
theorem existsUnique_sign_exp_eq_dlgDigitSerial {k : ℕ} {h A : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hne : (h : ZMod (2 ^ k)) ≠ -1)
    (hA : Odd A) :
    (dlgDigitSerial k h A).1 < 2 ∧
      (dlgDigitSerial k h A).2 < 2 ^ (k - 2) ∧
      modTwoPow k ((-1 : ℤ) ^ (dlgDigitSerial k h A).1 * h ^ (dlgDigitSerial k h A).2) =
        modTwoPow k A ∧
      ∀ s e : ℕ, s < 2 → e < 2 ^ (k - 2) →
        modTwoPow k ((-1 : ℤ) ^ s * h ^ e) = modTwoPow k A →
          (s, e) = dlgDigitSerial k h A := by
  obtain ⟨se₀, hse₀, huniq⟩ := existsUnique_sign_exp_of_odd hk hspr hne hA
  have hdlg_valid : (dlgDigitSerial k h A).1 < 2 ∧ (dlgDigitSerial k h A).2 < 2 ^ (k - 2) ∧
      modTwoPow k A =
        modTwoPow k ((-1 : ℤ) ^ (dlgDigitSerial k h A).1 * h ^ (dlgDigitSerial k h A).2) :=
    ⟨(dlgDigitSerial_bounds k h A).1, (dlgDigitSerial_bounds k h A).2,
      (modTwoPow_dlgDigitSerial hk hspr hne hA).symm⟩
  have heq₀ : dlgDigitSerial k h A = se₀ := huniq _ hdlg_valid
  refine ⟨hdlg_valid.1, hdlg_valid.2.1, hdlg_valid.2.2.symm, fun s e hs he hmod ↦ ?_⟩
  exact (huniq (s, e) ⟨hs, he, hmod.symm⟩).trans heq₀.symm

/-- Unconditional `3 < k` uniqueness of `dlgDigitSerial k h A`. -/
theorem existsUnique_sign_exp_eq_dlgDigitSerial_of_three_lt {k : ℕ} {h A : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) (hA : Odd A) :
    (dlgDigitSerial k h A).1 < 2 ∧
      (dlgDigitSerial k h A).2 < 2 ^ (k - 2) ∧
      modTwoPow k ((-1 : ℤ) ^ (dlgDigitSerial k h A).1 * h ^ (dlgDigitSerial k h A).2) =
        modTwoPow k A ∧
      ∀ s e : ℕ, s < 2 → e < 2 ^ (k - 2) →
        modTwoPow k ((-1 : ℤ) ^ s * h ^ e) = modTwoPow k A →
          (s, e) = dlgDigitSerial k h A :=
  existsUnique_sign_exp_eq_dlgDigitSerial (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hA

/-- Full nonzero `k`-bit even-odd factorization via `dlgDigitSerial` (`3 ≤ k` with
`(h : ZMod (2 ^ k)) ≠ -1`, matching `main.tex:99, 140`): for any `0 < x < 2 ^ k`, factoring out
`p := padicValNat 2 x` leaves the odd part `u := x / 2 ^ p`, and applying `dlgDigitSerial k h` to
`u` produces `(s, e)` reconstructing both `x = 2 ^ p * |(-1)^s · h^e|_{2^k}` and
`x = |(-1)^s · 2^p · h^e|_{2^k}`, with `e = dlg h k u` and `dlg h k x = e % 2 ^ (k - 2 - p)`. -/
theorem dlgDigitSerial_even_odd_factorization {k : ℕ} {h : ℤ}
    (hk : 3 ≤ k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k))
    (hne : (h : ZMod (2 ^ k)) ≠ -1) {x : ℕ} (hx0 : 0 < x) (hx : x < 2 ^ k) :
    let p := padicValNat 2 x
    let u := x / 2 ^ p
    let se := dlgDigitSerial k h u
    p < k ∧ Odd u ∧ se.1 < 2 ∧ se.2 < 2 ^ (k - 2) ∧
      x = 2 ^ p * modTwoPow k ((-1 : ℤ) ^ se.1 * h ^ se.2) ∧
      (x : ℤ) = modTwoPow k ((-1 : ℤ) ^ se.1 * (2 : ℤ) ^ p * h ^ se.2) ∧
      se.2 = dlg h k u ∧
      dlg h k x = se.2 % 2 ^ (k - 2 - p) := by
  intro p u se
  obtain ⟨hp_lt, hu_odd, hx_eq, -, -⟩ :=
    exists_even_odd_isDlgTriple_of_pos_of_lt hk hspr hne hx0 hx
  have hu_int_odd : Odd (u : ℤ) := (Int.odd_natCast u).mpr hu_odd
  have hbounds := dlgDigitSerial_bounds k h u
  have hmod_u : modTwoPow k ((-1 : ℤ) ^ se.1 * h ^ se.2) = modTwoPow k (u : ℤ) :=
    modTwoPow_dlgDigitSerial hk hspr hne hu_int_odd
  have hu_lt : u < 2 ^ k := lt_of_le_of_lt (Nat.div_le_self x (2 ^ p)) hx
  have hmod_u_nat : modTwoPow k ((-1 : ℤ) ^ se.1 * h ^ se.2) = u :=
    hmod_u.trans (modTwoPow_of_lt hu_lt)
  have hx_mul : x = 2 ^ p * modTwoPow k ((-1 : ℤ) ^ se.1 * h ^ se.2) := by
    rw [hmod_u_nat, hx_eq]
  have hx_mod : (x : ℤ) = modTwoPow k ((-1 : ℤ) ^ se.1 * (2 : ℤ) ^ p * h ^ se.2) := by
    have hmod_x : modTwoPow k (x : ℤ) = x := modTwoPow_of_lt hx
    have hcast : modTwoPow k (x : ℤ) =
        modTwoPow k ((2 : ℤ) ^ p * ((-1 : ℤ) ^ se.1 * h ^ se.2)) := by
      rw [hx_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_two,
        ← modTwoPow_mul_modTwoPow_right k ((2 : ℤ) ^ p) (u : ℤ),
        ← hmod_u_nat, modTwoPow_of_lt (modTwoPow_lt k _), modTwoPow_mul_modTwoPow_right]
    have hcomm : (2 : ℤ) ^ p * ((-1 : ℤ) ^ se.1 * h ^ se.2) =
        (-1 : ℤ) ^ se.1 * (2 : ℤ) ^ p * h ^ se.2 := by ring
    exact_mod_cast hmod_x.symm.trans (hcast.trans (congrArg (modTwoPow k) hcomm))
  have hsnd : se.2 = dlg h k (u : ℤ) := dlgDigitSerial_snd_eq_dlg hk hspr hne hu_int_odd
  have hdlg_x : dlg h k (x : ℤ) = se.2 % 2 ^ (k - 2 - p) := by
    rw [hsnd]
    exact dlg_eq_dlg_div_two_pow_mod_of_pos_of_lt hk hspr hne hx0 hx
  exact ⟨hp_lt, hu_odd, hbounds.1, hbounds.2, hx_mul, hx_mod, hsnd, hdlg_x⟩

/-- Unconditional `3 < k` form of `dlgDigitSerial_even_odd_factorization` (`main.tex:99, 140`). -/
theorem dlgDigitSerial_even_odd_factorization_of_three_lt {k : ℕ} {h : ℤ}
    (hk : 3 < k) (hspr : IsSemiPrimitiveRootMod h (2 ^ k)) {x : ℕ} (hx0 : 0 < x)
    (hx : x < 2 ^ k) :
    let p := padicValNat 2 x
    let u := x / 2 ^ p
    let se := dlgDigitSerial k h u
    p < k ∧ Odd u ∧ se.1 < 2 ∧ se.2 < 2 ^ (k - 2) ∧
      x = 2 ^ p * modTwoPow k ((-1 : ℤ) ^ se.1 * h ^ se.2) ∧
      (x : ℤ) = modTwoPow k ((-1 : ℤ) ^ se.1 * (2 : ℤ) ^ p * h ^ se.2) ∧
      se.2 = dlg h k u ∧
      dlg h k x = se.2 % 2 ^ (k - 2 - p) :=
  dlgDigitSerial_even_odd_factorization (by omega) hspr
    (IsSemiPrimitiveRootMod.ne_neg_one_of_three_lt hk hspr) hx0 hx

/-! ### 4. Bit-Flip Property and `O(k)` Dependent Multiplication Bound -/

/-- Bit-flip property of `b := b + 2 ^ (i - 2)` when `b < 2 ^ (i - 2)`: bit `i - 2` flips from
`false` to `true`, while all lower-order bits `j < i - 2` remain unchanged. -/
theorem testBit_add_two_pow_of_lt {b i : ℕ} (hb : b < 2 ^ (i - 2)) :
    b.testBit (i - 2) = false ∧
      (b + 2 ^ (i - 2)).testBit (i - 2) = true ∧
      ∀ j < i - 2, (b + 2 ^ (i - 2)).testBit j = b.testBit j := by
  set r := i - 2
  refine ⟨Nat.testBit_eq_false_of_lt hb, ?_, fun j hj ↦ ?_⟩
  · rw [Nat.testBit_eq_decide_div_mod_eq,
      show (b + 2 ^ r) / 2 ^ r = b / 2 ^ r + 1 from Nat.add_div_right b (Nat.two_pow_pos r),
      Nat.div_eq_of_lt hb]
    decide
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
    have hpow : 2 ^ r = 2 ^ j * (2 * 2 ^ d) := by
      have hrd : r = j + (d + 1) := by omega
      rw [hrd, pow_add, pow_succ']
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.add_mul_mod_self_left]

private lemma foldl_mulCount_le (k : ℕ) (h : ℤ) :
    ∀ (l : List ℕ) (st : DlgSerialState) (c : ℕ),
      (l.foldl
        (fun (acc : DlgSerialState × ℕ) (i : ℕ) ↦
          (dlgLoopStep k h acc.1 i, acc.2 + if modTwoPowBit k acc.1.P i == 1 then 2 else 0))
        (st, c)).2 ≤ c + 2 * l.length
  | [], _, c => by simp
  | i :: l, st, c => by
    simp only [List.foldl_cons, List.length_cons]
    have ih := foldl_mulCount_le k h l (dlgLoopStep k h st i)
      (c + if modTwoPowBit k st.P i == 1 then 2 else 0)
    have hstep : (if modTwoPowBit k st.P i == 1 then 2 else 0) ≤ 2 := by
      split_ifs <;> omega
    omega

/-- Exact upper bound on the number of dependent `k`-bit modular multiplications executed by
`dlgDigitSerial k h A`: at most `1 + 2 * (k - 3)` multiplications (`1` pre-loop plus at most `2`
per loop step). -/
theorem dlgDigitSerialMulCount_le (k : ℕ) (h A : ℤ) :
    dlgDigitSerialMulCount k h A ≤ 1 + 2 * (k - 3) := by
  rw [dlgDigitSerialMulCount_def]
  simpa [List.length_range'] using foldl_mulCount_le k h (List.range' 3 (k - 3))
    (dlgInitState k h A) 1

/-- Linear `O(k)` bound on dependent modular multiplications: for every `1 ≤ k`,
`dlgDigitSerialMulCount k h A ≤ 2 * k`. -/
theorem dlgDigitSerialMulCount_le_two_mul {k : ℕ} (hk : 1 ≤ k) (h A : ℤ) :
    dlgDigitSerialMulCount k h A ≤ 2 * k := by
  have hle := dlgDigitSerialMulCount_le k h A
  omega

/-- Lower bound: `dlgDigitSerial k h A` always performs at least `1` modular multiplication (the
pre-loop product `P := |P_0 × B|_{2^k}`). -/
theorem one_le_dlgDigitSerialMulCount (k : ℕ) (h A : ℤ) :
    1 ≤ dlgDigitSerialMulCount k h A := by
  have hmono : ∀ (l : List ℕ) (st : DlgSerialState) (c : ℕ),
      c ≤ (l.foldl
        (fun (acc : DlgSerialState × ℕ) (i : ℕ) ↦
          (dlgLoopStep k h acc.1 i, acc.2 + if modTwoPowBit k acc.1.P i == 1 then 2 else 0))
        (st, c)).2 := by
    intro l
    induction l with
    | nil => intro _ c; simp
    | cons i l ih =>
      intro st c
      simp only [List.foldl_cons]
      exact le_trans (Nat.le_add_right c _) (ih _ _)
  exact hmono (List.range' 3 (k - 3)) (dlgInitState k h A) 1

/-! ### 5. Boundary Counterexample at `k = 3, h = 7` and Concrete `k = 5` Witnesses -/

/-- Boundary counterexample for `dlgDigitSerial` at `k = 3, h = 7, A = 3`: `7` satisfies
`IsSemiPrimitiveRootMod 7 (2 ^ 3)` and `3` is odd, yet `dlgDigitSerial 3 7 3 = (0, 0)` and
`|(-1)^0 · 7^0|_8 = 1 ≠ 3 = |3|_8`. -/
theorem counterexample_alg1_k3_h7 :
    IsSemiPrimitiveRootMod 7 (2 ^ 3) ∧
      Odd (3 : ℤ) ∧
      dlgDigitSerial 3 7 3 = (0, 0) ∧
      modTwoPow 3 ((-1 : ℤ) ^ (dlgDigitSerial 3 7 3).1 * (7 : ℤ) ^ (dlgDigitSerial 3 7 3).2) ≠
        modTwoPow 3 3 :=
  ⟨isSemiPrimitiveRootMod_seven_eight, by decide, by decide, by decide⟩

/-- Explicit negated-universal disproof at `k = 3`: the unguarded correctness claim for
`dlgDigitSerial` fails at `k = 3, h = 7, A = 3`. -/
theorem not_alg1_at_three :
    ¬ (∀ k : ℕ, 3 ≤ k → ∀ h A : ℤ, IsSemiPrimitiveRootMod h (2 ^ k) → Odd A →
      modTwoPow k ((-1 : ℤ) ^ (dlgDigitSerial k h A).1 * h ^ (dlgDigitSerial k h A).2) =
        modTwoPow k A) := by
  intro H
  obtain ⟨hspr, hodd, _, hne⟩ := counterexample_alg1_k3_h7
  exact hne (H 3 (le_refl 3) 7 3 hspr hodd)

/-- Non-canonical semi-primitive root witness at `k = 5` (`2 ^ 5 = 32`): `13 ≡ -3 ^ 5 (mod 32)`
(`13 ∉ {3, 5}`) is a semi-primitive root modulo `32` distinct from `-1`. -/
theorem isSemiPrimitiveRootMod_thirteen_thirty_two :
    IsSemiPrimitiveRootMod 13 (2 ^ 5) ∧ ((13 : ℤ) : ZMod (2 ^ 5)) ≠ -1 := by
  have h13 : modTwoPow 5 (13 : ℤ) = modTwoPow 5 ((3 : ℤ) ^ (2 * 2 + 1)) ∨
      modTwoPow 5 (13 : ℤ) = modTwoPow 5 (-((3 : ℤ) ^ (2 * 2 + 1))) :=
    Or.inr (by decide)
  obtain ⟨hspr, hne, -⟩ := isSemiPrimitiveRootMod_of_pm_three_odd_pow (by decide : 3 ≤ 5) h13
  exact ⟨hspr, hne⟩

/-- Joint-hypothesis non-vacuity witness for `exists_even_odd_isDlgTriple_of_pos_of_lt` and
`dlgDigitSerial_even_odd_factorization` at `k = 5, h = 5, x = 24 = 2 ^ 3 * 3`. -/
theorem witness_even_odd_factorization_k5 :
    3 < 5 ∧
      IsSemiPrimitiveRootMod 5 (2 ^ 5) ∧
      ((5 : ℤ) : ZMod (2 ^ 5)) ≠ -1 ∧
      0 < 24 ∧ 24 < 2 ^ 5 ∧
      padicValNat 2 24 = 3 ∧
      24 / 2 ^ padicValNat 2 24 = 3 ∧
      dlgDigitSerial 5 5 3 = (1, 3) ∧
      IsDlgTriple 5 5 24 1 3 3 ∧
      dlg 5 5 3 = 3 ∧
      dlg 5 5 24 = 0 := by
  have hspr : IsSemiPrimitiveRootMod 5 (2 ^ 5) := isSemiPrimitiveRootMod_five (by decide)
  have hne : ((5 : ℤ) : ZMod (2 ^ 5)) ≠ -1 := by decide
  obtain ⟨-, hu_odd, hx_eq, -, -⟩ :=
    exists_even_odd_isDlgTriple_of_pos_of_lt (by decide) hspr hne (x := 24) (by decide) (by decide)
  have hp_ge : 3 ≤ padicValNat 2 24 := by
    have hp_not0 : padicValNat 2 24 ≠ 0 := fun h0 ↦ by
      have hodd' : Odd (24 / 2 ^ 0) := by
        have h := hu_odd
        conv at h => arg 1; arg 2; arg 2; rw [h0]
        exact h
      exact (by decide : ¬ Odd (24 / 2 ^ 0)) hodd'
    have hp_not1 : padicValNat 2 24 ≠ 1 := fun h1 ↦ by
      have hodd' : Odd (24 / 2 ^ 1) := by
        have h := hu_odd
        conv at h => arg 1; arg 2; arg 2; rw [h1]
        exact h
      exact (by decide : ¬ Odd (24 / 2 ^ 1)) hodd'
    have hp_not2 : padicValNat 2 24 ≠ 2 := fun h2 ↦ by
      have hodd' : Odd (24 / 2 ^ 2) := by
        have h := hu_odd
        conv at h => arg 1; arg 2; arg 2; rw [h2]
        exact h
      exact (by decide : ¬ Odd (24 / 2 ^ 2)) hodd'
    omega
  have hp_le : padicValNat 2 24 ≤ 3 := by
    by_contra hgt
    have h16 : 16 ∣ 24 := dvd_trans (pow_dvd_pow 2 (by omega : 4 ≤ padicValNat 2 24)) ⟨_, hx_eq⟩
    exact absurd h16 (by decide)
  have hp3 : padicValNat 2 24 = 3 := by omega
  have hu3 : 24 / 2 ^ padicValNat 2 24 = 3 := by rw [hp3]; decide
  have hdlg3 : dlg 5 5 3 = 3 := by
    rw [← dlgDigitSerial_snd_eq_dlg_of_three_lt (by decide) hspr (by decide)]
    decide
  have ht24 : IsDlgTriple 5 5 24 1 3 3 :=
    isDlgTriple_def.mpr ⟨by decide, by decide, by decide, by decide⟩
  have hdlg24 : dlg 5 5 24 = 0 := by
    have hle : dlg 5 5 24 ≤ 0 := by
      have h0 : IsDlgTriple 5 5 24 1 3 0 :=
        isDlgTriple_def.mpr ⟨by decide, by decide, by decide, by decide⟩
      exact dlg_le_of_isDlgTriple h0
    exact Nat.eq_zero_of_le_zero hle
  exact ⟨by decide, hspr, hne, by decide, by decide, hp3, hu3, by decide, ht24, hdlg3, hdlg24⟩

/-- Joint-hypothesis non-vacuity witness for `dlg_cast_eq_div_dlg_three` at
`k = 5, i = 2, β = 13, x = 21`: `dlg 13 5 21 = 3`, `dlg 3 5 21 = 7`, `dlg 3 5 13 = 5`, and
`3 ≡ 7 · 5⁻¹ (mod 8)`. -/
theorem witness_change_of_base_k5 :
    3 ≤ 5 ∧
      (modTwoPow 5 13 = modTwoPow 5 ((3 : ℤ) ^ (2 * 2 + 1)) ∨
        modTwoPow 5 13 = modTwoPow 5 (-((3 : ℤ) ^ (2 * 2 + 1)))) ∧
      Odd (21 : ℤ) ∧
      dlg 13 5 21 = 3 ∧
      dlg 3 5 21 = 7 ∧
      dlg 3 5 13 = 5 ∧
      ((3 : ℕ) : ZMod 8) = ((7 : ℕ) : ZMod 8) * (((5 : ℕ) : ZMod 8)⁻¹) := by
  have hβ : modTwoPow 5 13 = modTwoPow 5 ((3 : ℤ) ^ (2 * 2 + 1)) ∨
      modTwoPow 5 13 = modTwoPow 5 (-((3 : ℤ) ^ (2 * 2 + 1))) := Or.inr (by decide)
  have hspr13 : IsSemiPrimitiveRootMod 13 (2 ^ 5) := isSemiPrimitiveRootMod_thirteen_thirty_two.1
  have hspr3 : IsSemiPrimitiveRootMod 3 (2 ^ 5) := isSemiPrimitiveRootMod_three (by decide)
  have hdlg13_21 : dlg 13 5 21 = 3 := by
    rw [← dlgDigitSerial_snd_eq_dlg_of_three_lt (by decide) hspr13 (by decide)]
    decide
  have hdlg3_21 : dlg 3 5 21 = 7 := by
    rw [← dlgDigitSerial_snd_eq_dlg_of_three_lt (by decide) hspr3 (by decide)]
    decide
  have hdlg3_13 : dlg 3 5 13 = 5 := by
    rw [← dlgDigitSerial_snd_eq_dlg_of_three_lt (by decide) hspr3 (by decide)]
    decide
  have hcast := dlg_cast_eq_div_dlg_three (k := 5) (i := 2) (β := 13) (x := 21)
    (by decide) hβ (by decide)
  rw [hdlg13_21, hdlg3_21, hdlg3_13, show 2 ^ (5 - 2) = 8 by decide] at hcast
  exact ⟨by decide, hβ, by decide, hdlg13_21, hdlg3_21, hdlg3_13, hcast⟩

/-- Concrete `k = 5` intended-domain evaluation for base `h = 5` (`5 ≡ 1 (mod 4)`) on the negative
power `A = 19 ≡ -5 ^ 7 (mod 32)`: `dlgDigitSerial 5 5 19 = (1, 7)`, `dlg 5 5 19 = 7`, and
`|(-1)^1 · 5^7|_{32} = 19`. -/
theorem dlgDigitSerial_five_five_nineteen :
    3 < 5 ∧
      IsSemiPrimitiveRootMod 5 (2 ^ 5) ∧
      Odd (19 : ℤ) ∧
      dlgDigitSerial 5 5 19 = (1, 7) ∧
      dlg 5 5 19 = 7 ∧
      dlgFinalState 5 5 19 = { b := 1, B := 5, P := 1 } ∧
      modTwoPow 5 ((-1 : ℤ) ^ 1 * (5 : ℤ) ^ 7) = 19 := by
  have hspr : IsSemiPrimitiveRootMod 5 (2 ^ 5) := isSemiPrimitiveRootMod_five (by decide)
  have hdlg : dlg 5 5 19 = 7 := by
    rw [← dlgDigitSerial_snd_eq_dlg_of_three_lt (by decide) hspr (by decide)]
    decide
  exact ⟨by decide, hspr, by decide, by decide, hdlg, by ext <;> decide, by decide⟩

/-- Concrete `k = 5` intended-domain evaluation for base `h = 3` (`3 ≡ 3 (mod 4)`) on `A = 27`
(`27 = 3 ^ 3`, a positive power) and `A = 21 ≡ -3 ^ 7 (mod 32)` (a negative power). -/
theorem dlgDigitSerial_five_three_twenty_seven_and_twenty_one :
    IsSemiPrimitiveRootMod 3 (2 ^ 5) ∧
      dlgDigitSerial 5 3 27 = (0, 3) ∧
      dlg 3 5 27 = 3 ∧
      modTwoPow 5 ((-1 : ℤ) ^ 0 * (3 : ℤ) ^ 3) = 27 ∧
      dlgDigitSerial 5 3 21 = (1, 7) ∧
      dlg 3 5 21 = 7 ∧
      modTwoPow 5 ((-1 : ℤ) ^ 1 * (3 : ℤ) ^ 7) = 21 := by
  have hspr : IsSemiPrimitiveRootMod 3 (2 ^ 5) := isSemiPrimitiveRootMod_three (by decide)
  have hdlg27 : dlg 3 5 27 = 3 := by
    rw [← dlgDigitSerial_snd_eq_dlg_of_three_lt (by decide) hspr (by decide)]
    decide
  have hdlg21 : dlg 3 5 21 = 7 := by
    rw [← dlgDigitSerial_snd_eq_dlg_of_three_lt (by decide) hspr (by decide)]
    decide
  exact ⟨hspr, by decide, hdlg27, by decide, by decide, hdlg21, by decide⟩

/-- Concrete `k = 5` intended-domain evaluation for the non-canonical base `h = 13` (`13 ∉ {3, 5}`)
on `A = 21` (`21 ≡ 13 ^ 3 (mod 32)`) and `A = 19` (`19 ≡ -13 ^ 1 (mod 32)`). -/
theorem dlgDigitSerial_five_thirteen_twenty_one_and_nineteen :
    IsSemiPrimitiveRootMod 13 (2 ^ 5) ∧
      dlgDigitSerial 5 13 21 = (0, 3) ∧
      dlg 13 5 21 = 3 ∧
      modTwoPow 5 ((-1 : ℤ) ^ 0 * (13 : ℤ) ^ 3) = 21 ∧
      dlgDigitSerial 5 13 19 = (1, 1) ∧
      dlg 13 5 19 = 1 ∧
      modTwoPow 5 ((-1 : ℤ) ^ 1 * (13 : ℤ) ^ 1) = 19 := by
  have hspr : IsSemiPrimitiveRootMod 13 (2 ^ 5) := isSemiPrimitiveRootMod_thirteen_thirty_two.1
  have hdlg21 : dlg 13 5 21 = 3 := by
    rw [← dlgDigitSerial_snd_eq_dlg_of_three_lt (by decide) hspr (by decide)]
    decide
  have hdlg19 : dlg 13 5 19 = 1 := by
    rw [← dlgDigitSerial_snd_eq_dlg_of_three_lt (by decide) hspr (by decide)]
    decide
  exact ⟨hspr, by decide, hdlg21, by decide, by decide, hdlg19, by decide⟩

end Papers.arxiv_2211_09163

end

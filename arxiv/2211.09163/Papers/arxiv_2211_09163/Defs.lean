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

public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.ZMod.Units

/-!
# Core Definitions for Discrete Logarithms Modulo `2 ^ k`

Paper-specific definitions and definitional equations for Bianca Sosnovski,
*Semi-Primitive Roots and the Discrete Logarithm Modulo 2^k* (`arXiv:2211.09163v1`),
strictly scoped inside `namespace Papers.arxiv_2211_09163`.
-/

public section

namespace Papers.arxiv_2211_09163

/-- Canonical low-order `k`-bit residue `|x|_{2^k} ∈ {0, …, 2^k - 1}` (Section 1, line 96). -/
@[expose] def modTwoPow (k : ℕ) (x : ℤ) : ℕ :=
  (x : ZMod (2 ^ k)).val

theorem modTwoPow_def (k : ℕ) (x : ℤ) : modTwoPow k x = (x : ZMod (2 ^ k)).val :=
  rfl

/-- Multiplicative inverse residue `|m^{-1}|_{2^k} ∈ {0, …, 2^k - 1}` (Section 2, line 134). -/
@[expose] def invModTwoPow (k : ℕ) (m : ℤ) : ℕ :=
  ((m : ZMod (2 ^ k))⁻¹).val

theorem invModTwoPow_def (k : ℕ) (m : ℤ) : invModTwoPow k m = ((m : ZMod (2 ^ k))⁻¹).val :=
  rfl

/-- The `j`-th binary digit `x_j ∈ {0, 1}` of `|x|_{2^k}` (Section 3, line 167). -/
@[expose] def modTwoPowBit (k : ℕ) (x : ℤ) (j : ℕ) : ℕ :=
  (modTwoPow k x / 2 ^ j) % 2

theorem modTwoPowBit_def (k : ℕ) (x : ℤ) (j : ℕ) :
    modTwoPowBit k x j = (modTwoPow k x / 2 ^ j) % 2 :=
  rfl

/-- Digit Inheritance Property for binary operations `op : ℕ → ℕ → ℕ` (Section 3, line 171). -/
def HasBinaryDigitInheritanceNat (op : ℕ → ℕ → ℕ) : Prop :=
  ∀ x y k : ℕ, 1 ≤ k →
    modTwoPow k (op x y) = modTwoPow k (op (modTwoPow k x) (modTwoPow k y))

theorem hasBinaryDigitInheritanceNat_def (op : ℕ → ℕ → ℕ) :
    HasBinaryDigitInheritanceNat op ↔
      ∀ x y k : ℕ, 1 ≤ k →
        modTwoPow k (op x y) = modTwoPow k (op (modTwoPow k x) (modTwoPow k y)) :=
  Iff.rfl

/-- Digit Inheritance Property for unary functions `f : ℕ → ℕ` (Section 3, line 174). -/
def HasUnaryDigitInheritanceNat (f : ℕ → ℕ) : Prop :=
  ∀ x k : ℕ, 1 ≤ k → modTwoPow k (f x) = modTwoPow k (f (modTwoPow k x))

theorem hasUnaryDigitInheritanceNat_def (f : ℕ → ℕ) :
    HasUnaryDigitInheritanceNat f ↔
      ∀ x k : ℕ, 1 ≤ k → modTwoPow k (f x) = modTwoPow k (f (modTwoPow k x)) :=
  Iff.rfl

/-- Digit Inheritance Property for binary integer operations `op : ℤ → ℤ → ℤ`. -/
def HasBinaryDigitInheritanceInt (op : ℤ → ℤ → ℤ) : Prop :=
  ∀ x y : ℤ, ∀ k : ℕ, 1 ≤ k →
    modTwoPow k (op x y) = modTwoPow k (op (modTwoPow k x) (modTwoPow k y))

theorem hasBinaryDigitInheritanceInt_def (op : ℤ → ℤ → ℤ) :
    HasBinaryDigitInheritanceInt op ↔
      ∀ x y : ℤ, ∀ k : ℕ, 1 ≤ k →
        modTwoPow k (op x y) = modTwoPow k (op (modTwoPow k x) (modTwoPow k y)) :=
  Iff.rfl

/-- Digit Inheritance Property for unary integer functions `f : ℤ → ℤ`. -/
def HasUnaryDigitInheritanceInt (f : ℤ → ℤ) : Prop :=
  ∀ x : ℤ, ∀ k : ℕ, 1 ≤ k → modTwoPow k (f x) = modTwoPow k (f (modTwoPow k x))

theorem hasUnaryDigitInheritanceInt_def (f : ℤ → ℤ) :
    HasUnaryDigitInheritanceInt f ↔
      ∀ x : ℤ, ∀ k : ℕ, 1 ≤ k → modTwoPow k (f x) = modTwoPow k (f (modTwoPow k x)) :=
  Iff.rfl

/-- Exponential triple `(s, p, e)` with `s < 2`, `p < 2^k`, `e < 2^(k-2)`, and
`|x|_{2^k} = |(-1)^s · 2^p · h^e|_{2^k}` (Section 1, line 97; Section 2, line 138). -/
def IsDlgTriple (h : ℤ) (k : ℕ) (x : ℤ) (s p e : ℕ) : Prop :=
  s < 2 ∧ p < 2 ^ k ∧ e < 2 ^ (k - 2) ∧
    modTwoPow k x = modTwoPow k ((-1 : ℤ) ^ s * (2 : ℤ) ^ p * h ^ e)

theorem isDlgTriple_def {h : ℤ} {k : ℕ} {x : ℤ} {s p e : ℕ} :
    IsDlgTriple h k x s p e ↔
      s < 2 ∧ p < 2 ^ k ∧ e < 2 ^ (k - 2) ∧
        modTwoPow k x = modTwoPow k ((-1 : ℤ) ^ s * (2 : ℤ) ^ p * h ^ e) :=
  Iff.rfl

/-- Discrete logarithm `dlg_{(h, k)}(x)` as the minimal exponent `e < 2^(k-2)` in an
exponential triple for `x` (Section 1, line 97). -/
noncomputable def dlg (h : ℤ) (k : ℕ) (x : ℤ) : ℕ := by
  classical
  exact if hex : ∃ e, ∃ s p, IsDlgTriple h k x s p e then Nat.find hex else 0

theorem dlg_def (h : ℤ) (k : ℕ) (x : ℤ) :
    dlg h k x =
      @dite _ (∃ e, ∃ s p, IsDlgTriple h k x s p e) (Classical.dec _)
        (fun hex ↦ @Nat.find _ (Classical.decPred _) hex) (fun _ ↦ 0) := by
  classical
  unfold dlg
  convert rfl

/-- Positive power predicate: `|A|_{2^k} = |h^e|_{2^k}` for some `e < 2^(k-2)` (Section 4). -/
def IsPosPowerModTwoPow (h : ℤ) (k : ℕ) (A : ℤ) : Prop :=
  ∃ e < 2 ^ (k - 2), modTwoPow k A = modTwoPow k (h ^ e)

theorem isPosPowerModTwoPow_def (h : ℤ) (k : ℕ) (A : ℤ) :
    IsPosPowerModTwoPow h k A ↔ ∃ e < 2 ^ (k - 2), modTwoPow k A = modTwoPow k (h ^ e) :=
  Iff.rfl

/-- Negative power predicate: `|A|_{2^k} = |-h^e|_{2^k}` for some `e < 2^(k-2)` (Section 5). -/
def IsNegPowerModTwoPow (h : ℤ) (k : ℕ) (A : ℤ) : Prop :=
  ∃ e < 2 ^ (k - 2), modTwoPow k A = modTwoPow k (-(h ^ e))

theorem isNegPowerModTwoPow_def (h : ℤ) (k : ℕ) (A : ℤ) :
    IsNegPowerModTwoPow h k A ↔ ∃ e < 2 ^ (k - 2), modTwoPow k A = modTwoPow k (-(h ^ e)) :=
  Iff.rfl

/-- Algorithmic Boolean sign test `(h_1 = 0 ∧ a_1 = 1) ∨ (h_1 = 1 ∧ a_2 = 1)`
(Algorithm 1 , line 386). -/
@[expose] def isNegPowerBitTest (k : ℕ) (h A : ℤ) : Bool :=
  (modTwoPowBit k h 1 == 0 && modTwoPowBit k A 1 == 1) ||
    (modTwoPowBit k h 1 == 1 && modTwoPowBit k A 2 == 1)

theorem isNegPowerBitTest_def (k : ℕ) (h A : ℤ) :
    isNegPowerBitTest k h A =
      ((modTwoPowBit k h 1 == 0 && modTwoPowBit k A 1 == 1) ||
        (modTwoPowBit k h 1 == 1 && modTwoPowBit k A 2 == 1)) :=
  rfl

/-- State `(b, B, P)` of Algorithm 1 (, Section 5). -/
@[ext]
structure DlgSerialState where
  /-- Accumulated `(k - 2)`-bit exponent `b`. -/
  b : ℕ
  /-- Accumulated `k`-bit residue `B = |h^b|_{2^k}`. -/
  B : ℕ
  /-- Running `k`-bit product residue `P = |P_0 · B|_{2^k}`. -/
  P : ℕ
  deriving DecidableEq, Repr

@[simp]
theorem DlgSerialState.mk_b (b B P : ℕ) : (DlgSerialState.mk b B P).b = b := rfl

@[simp]
theorem DlgSerialState.mk_B (b B P : ℕ) : (DlgSerialState.mk b B P).B = B := rfl

@[simp]
theorem DlgSerialState.mk_P (b B P : ℕ) : (DlgSerialState.mk b B P).P = P := rfl

/-- Initial sign bit `s ∈ {0, 1}` in Algorithm 1 (lines 3–9). -/
@[expose] def dlgInitSign (k : ℕ) (h A : ℤ) : ℕ :=
  if isNegPowerBitTest k h A then 1 else 0

theorem dlgInitSign_def (k : ℕ) (h A : ℤ) :
    dlgInitSign k h A = if isNegPowerBitTest k h A then 1 else 0 :=
  rfl

/-- Initial positive-power residue `P_0` in Algorithm 1 (lines 3–9). -/
@[expose] def dlgInitPosResidue (k : ℕ) (h A : ℤ) : ℕ :=
  if isNegPowerBitTest k h A then modTwoPow k (-A) else modTwoPow k A

theorem dlgInitPosResidue_def (k : ℕ) (h A : ℤ) :
    dlgInitPosResidue k h A =
      if isNegPowerBitTest k h A then modTwoPow k (-A) else modTwoPow k A :=
  rfl

/-- Pre-loop initialization of `(b, B, P)` in Algorithm 1 (lines 1–2, 10–14). -/
@[expose] def dlgInitState (k : ℕ) (h A : ℤ) : DlgSerialState :=
  let P₀ := dlgInitPosResidue k h A
  let bB : ℕ × ℕ := if modTwoPow 3 P₀ == modTwoPow 3 h then (1, modTwoPow k h) else (0, 1)
  { b := bB.1, B := bB.2, P := modTwoPow k ((P₀ : ℤ) * bB.2) }

theorem dlgInitState_def (k : ℕ) (h A : ℤ) :
    dlgInitState k h A =
      let P₀ := dlgInitPosResidue k h A
      let bB : ℕ × ℕ := if modTwoPow 3 P₀ == modTwoPow 3 h then (1, modTwoPow k h) else (0, 1)
      { b := bB.1, B := bB.2, P := modTwoPow k ((P₀ : ℤ) * bB.2) } :=
  rfl

/-- Single loop iteration `i` of Algorithm 1 (lines 15–21). -/
@[expose] def dlgLoopStep (k : ℕ) (h : ℤ) (st : DlgSerialState) (i : ℕ) : DlgSerialState :=
  if modTwoPowBit k st.P i == 1 then
    { b := st.b + 2 ^ (i - 2)
      B := modTwoPow k ((st.B : ℤ) * h ^ (2 ^ (i - 2)))
      P := modTwoPow k ((st.P : ℤ) * h ^ (2 ^ (i - 2))) }
  else
    st

theorem dlgLoopStep_def (k : ℕ) (h : ℤ) (st : DlgSerialState) (i : ℕ) :
    dlgLoopStep k h st i =
      if modTwoPowBit k st.P i == 1 then
        { b := st.b + 2 ^ (i - 2)
          B := modTwoPow k ((st.B : ℤ) * h ^ (2 ^ (i - 2)))
          P := modTwoPow k ((st.P : ℤ) * h ^ (2 ^ (i - 2))) }
      else st :=
  rfl

/-- State after `m` iterations `i = 3, …, 3 + m - 1` of Algorithm 1. -/
@[expose] def dlgRunSteps (k : ℕ) (h A : ℤ) (m : ℕ) : DlgSerialState :=
  (List.range' 3 m).foldl (dlgLoopStep k h) (dlgInitState k h A)

theorem dlgRunSteps_def (k : ℕ) (h A : ℤ) (m : ℕ) :
    dlgRunSteps k h A m = (List.range' 3 m).foldl (dlgLoopStep k h) (dlgInitState k h A) :=
  rfl

/-- Terminal loop state after `for i from 3 to k - 1` in Algorithm 1. -/
@[expose] def dlgFinalState (k : ℕ) (h A : ℤ) : DlgSerialState :=
  (List.range' 3 (k - 3)).foldl (dlgLoopStep k h) (dlgInitState k h A)

theorem dlgFinalState_def (k : ℕ) (h A : ℤ) :
    dlgFinalState k h A = (List.range' 3 (k - 3)).foldl (dlgLoopStep k h) (dlgInitState k h A) :=
  rfl

/-- Generalized Fit-Florea and Matula digit-serial discrete logarithm algorithm. -/
@[expose] def dlgDigitSerial (k : ℕ) (h A : ℤ) : ℕ × ℕ :=
  (dlgInitSign k h A, modTwoPow (k - 2) ((2 ^ (k - 2) : ℤ) - (dlgFinalState k h A).b))

theorem dlgDigitSerial_def (k : ℕ) (h A : ℤ) :
    dlgDigitSerial k h A =
      (dlgInitSign k h A, modTwoPow (k - 2) ((2 ^ (k - 2) : ℤ) - (dlgFinalState k h A).b)) :=
  rfl

/-- Dependent `k`-bit modular multiplication count executed by `dlgDigitSerial k h A`. -/
@[expose] def dlgDigitSerialMulCount (k : ℕ) (h A : ℤ) : ℕ :=
  ((List.range' 3 (k - 3)).foldl
    (fun (acc : DlgSerialState × ℕ) (i : ℕ) ↦
      (dlgLoopStep k h acc.1 i, acc.2 + if modTwoPowBit k acc.1.P i == 1 then 2 else 0))
    (dlgInitState k h A, 1)).2

theorem dlgDigitSerialMulCount_def (k : ℕ) (h A : ℤ) :
    dlgDigitSerialMulCount k h A =
      ((List.range' 3 (k - 3)).foldl
        (fun (acc : DlgSerialState × ℕ) (i : ℕ) ↦
          (dlgLoopStep k h acc.1 i, acc.2 + if modTwoPowBit k acc.1.P i == 1 then 2 else 0))
        (dlgInitState k h A, 1)).2 :=
  rfl

end Papers.arxiv_2211_09163

end

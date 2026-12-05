module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Skala, "Summation Problem Revisited
   -- More Robust Computation", arXiv:2211.04402, https://arxiv.org/abs/2211.04402. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic

import Mathlib.Tactic

/-!
# IEEE 754 Binary Formats and Bit-Level Exponent Operations

Formalizes Section 1 (Table 2: IEEE 754-2008 binary formats) and Sections 3.2–3.4 (Table 3:
union-based exponent extraction, exponent rewriting, and exact power-of-two scaling by `2`
and `1 / 2`) of Vaclav Skala, *Summation Problem Revisited -- More Robust Computation*
(`arXiv:2211.04402`).

## Main definitions

- `Papers.«arxiv-2211.04402».IEEE754Format`: Parameterized IEEE 754 binary interchange format
  whose sign and exponent bits fit inside the most significant `UInt16` word.
- `Papers.«arxiv-2211.04402».ieeeHalf`, `ieeeSingle`, `ieeeDouble`, `ieeeExtended`, `ieeeQuad`:
  Standard Table 2 formats (`paper.md:41-55`).
- `Papers.«arxiv-2211.04402».IEEE754Bits`: Sign, biased exponent, and mantissa fields together
  with the most-significant `UInt16` union word `topWord` and exact real value `toReal`.
- `Papers.«arxiv-2211.04402».extractExp`, `rewriteExpWord`: Section 3.2–3.3 bit-masking
  operations on `UInt16`.

## Main results

- `single_table3_constants` and `double_table3_constants`: Verification of all Table 3 bit
  masks (`0x7F80`/`0x00FF`/`0x807F`/`7`/`255` and `0x7FF0`/`0x07FF`/`0x800F`/`4`/`2047`).
- `extractExp_topWord`: Exact recovery of `x.biasedExp` from `x.topWord` (Section 3.2).
- `extractExp_unsigned_mask1_redundant`: Verification of the paper's unsigned-integer remark
  (`paper.md:234`) that the trailing `land MASK_1` is redundant on `UInt16`.
- `rewriteExpWord_topWord`: Exact exponent replacement in `x.topWord` preserving sign and
  mantissa bits (Section 3.3).
- `mulTwo_toReal` and `divTwo_toReal`: Exact multiplication and division by `2` via
  incrementing or decrementing the biased exponent of a normal floating-point number
  (Section 3.4).
-/

public section

namespace Papers.arxiv_2211_04402

/-- Parameters of a binary IEEE 754 floating-point format whose sign bit and exponent field
fit inside the most significant 16-bit unsigned word (`q.aa` in Sections 3.2–3.4). -/
@[ext]
structure IEEE754Format where
  /-- Number of exponent bits (e.g., `8` for single, `11` for double). -/
  expBits : ℕ
  /-- Number of stored trailing significand (mantissa) bits (e.g., `23` for single, `52` for
  double). -/
  mantBits : ℕ
  /-- At least one exponent bit. -/
  expBits_pos : 0 < expBits
  /-- Sign bit plus exponent bits fit in a 16-bit word (`1 + expBits ≤ 16`). -/
  expBits_le : expBits ≤ 15
  /-- Stored mantissa is wide enough to fill the low `15 - expBits` bits of the top `UInt16`. -/
  topShift_le_mantBits : 15 - expBits ≤ mantBits

namespace IEEE754Format

/-- Total storage width in bits (`1 + expBits + mantBits`). -/
def totalBits (fmt : IEEE754Format) : ℕ := 1 + fmt.expBits + fmt.mantBits

/-- Exponent bias `2^(expBits - 1) - 1`. -/
def bias (fmt : IEEE754Format) : ℕ := 2 ^ (fmt.expBits - 1) - 1

/-- Minimum normal unbiased exponent `E_min = 1 - bias`. -/
def eMin (fmt : IEEE754Format) : ℤ := 1 - (fmt.bias : ℤ)

/-- Maximum normal unbiased exponent `E_max = bias`. -/
def eMax (fmt : IEEE754Format) : ℤ := (fmt.bias : ℤ)

/-- Maximum raw biased exponent value `Exp_Val = 2^expBits - 1` (reserved for `±∞`/`NaN`). -/
def expMaxVal (fmt : IEEE754Format) : ℕ := 2 ^ fmt.expBits - 1

/-- Bit-shift `m = 15 - expBits` locating the exponent field inside the top `UInt16` word. -/
def topShift (fmt : IEEE754Format) : ℕ := 15 - fmt.expBits

/-- Low-aligned exponent mask `MASK_1 = 2^expBits - 1` (Table 3). -/
def mask1 (fmt : IEEE754Format) : UInt16 := UInt16.ofNat fmt.expMaxVal

/-- In-place exponent mask `MASK = MASK_1 <<< m` inside the top `UInt16` word (Table 3). -/
def mask (fmt : IEEE754Format) : UInt16 := fmt.mask1 <<< UInt16.ofNat fmt.topShift

/-- Complementary mask `MASK_2 = ~MASK` clearing only the exponent bits (Table 3,
`paper.md:237`). -/
def mask2 (fmt : IEEE754Format) : UInt16 := ~~~fmt.mask

/-- Number of normal-precision significand bits (`mantBits + 1`, counting the implicit leading
bit). -/
def precision (fmt : IEEE754Format) : ℕ := fmt.mantBits + 1

/-- Semantic equation for `precision`. -/
@[simp] theorem precision_eq (fmt : IEEE754Format) : fmt.precision = fmt.mantBits + 1 := by rfl

private lemma expBits_add_topShift (fmt : IEEE754Format) :
    fmt.expBits + fmt.topShift = 15 := by
  unfold topShift
  have := fmt.expBits_le
  omega

private lemma expMaxVal_lt_two_pow_16 (fmt : IEEE754Format) :
    fmt.expMaxVal < 2 ^ 16 := by
  unfold expMaxVal
  have hle : fmt.expBits ≤ 15 := fmt.expBits_le
  have hpow : 2 ^ fmt.expBits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) hle
  omega

private lemma topShift_lt_16 (fmt : IEEE754Format) : fmt.topShift < 16 := by
  unfold topShift
  omega

private lemma mask1_toNat (fmt : IEEE754Format) :
    fmt.mask1.toNat = 2 ^ fmt.expBits - 1 := by
  unfold mask1 expMaxVal
  rw [UInt16.toNat_ofNat']
  exact Nat.mod_eq_of_lt fmt.expMaxVal_lt_two_pow_16

private lemma testBit_mask1 (fmt : IEEE754Format) (i : ℕ) :
    fmt.mask1.toNat.testBit i = decide (i < fmt.expBits) := by
  rw [fmt.mask1_toNat, Nat.testBit_two_pow_sub_one]

private lemma mask_toNat (fmt : IEEE754Format) :
    fmt.mask.toNat = (2 ^ fmt.expBits - 1) * 2 ^ fmt.topShift := by
  unfold mask
  have h16 : fmt.topShift < 16 := fmt.topShift_lt_16
  have hshift : (UInt16.ofNat fmt.topShift).toNat % 16 = fmt.topShift := by
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega : fmt.topShift < 2 ^ 16),
      Nat.mod_eq_of_lt h16]
  have hlt : (2 ^ fmt.expBits - 1) * 2 ^ fmt.topShift < 2 ^ 16 := by
    have hsum := fmt.expBits_add_topShift
    have hmul : (2 ^ fmt.expBits - 1) * 2 ^ fmt.topShift < 2 ^ fmt.expBits * 2 ^ fmt.topShift := by
      have hpos : 0 < 2 ^ fmt.topShift := by positivity
      have hsub : 2 ^ fmt.expBits - 1 < 2 ^ fmt.expBits :=
        Nat.sub_lt (by positivity) (by norm_num)
      exact Nat.mul_lt_mul_of_pos_right hsub hpos
    rw [← pow_add, hsum] at hmul
    omega
  change ((fmt.mask1.toNat <<< ((UInt16.ofNat fmt.topShift).toNat % 16)) % 2 ^ 16) = _
  rw [fmt.mask1_toNat, hshift, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]

private lemma testBit_mask (fmt : IEEE754Format) {i : ℕ} (hi : i < 16) :
    fmt.mask.toNat.testBit i = decide (fmt.topShift ≤ i ∧ i < 15) := by
  rw [fmt.mask_toNat, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases hge : fmt.topShift ≤ i
  · simp only [hge, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one, true_and]
    have hsum := fmt.expBits_add_topShift
    by_cases h15 : i < 15 <;> simp [h15] <;> omega
  · simp [hge]

private lemma testBit_mask2 (fmt : IEEE754Format) {i : ℕ} (hi : i < 16) :
    fmt.mask2.toNat.testBit i = !(decide (fmt.topShift ≤ i ∧ i < 15)) := by
  unfold mask2
  have h1 : (~~~fmt.mask).toNat.testBit i = (~~~fmt.mask).toBitVec[i]'hi := by
    rw [BitVec.getElem_eq_testBit_toNat]
    rfl
  have h2 : fmt.mask.toNat.testBit i = fmt.mask.toBitVec[i]'hi := by
    rw [BitVec.getElem_eq_testBit_toNat]
    rfl
  have hnot : (~~~fmt.mask).toBitVec = ~~~fmt.mask.toBitVec := rfl
  rw [h1, hnot, BitVec.getElem_not, ← h2, fmt.testBit_mask hi]

end IEEE754Format

/-- IEEE 754-2008 binary16 (Half precision, Table 2, `paper.md:45`). -/
def ieeeHalf : IEEE754Format where
  expBits := 5
  mantBits := 10
  expBits_pos := by norm_num
  expBits_le := by norm_num
  topShift_le_mantBits := by norm_num

/-- IEEE 754-2008 binary32 (Single precision, Tables 2–3, `paper.md:46,256`). -/
def ieeeSingle : IEEE754Format where
  expBits := 8
  mantBits := 23
  expBits_pos := by norm_num
  expBits_le := by norm_num
  topShift_le_mantBits := by norm_num

/-- IEEE 754-2008 binary64 (Double precision, Tables 2–3, `paper.md:47,257`). -/
def ieeeDouble : IEEE754Format where
  expBits := 11
  mantBits := 52
  expBits_pos := by norm_num
  expBits_le := by norm_num
  topShift_le_mantBits := by norm_num

/-- 80-bit extended precision format parameters (Table 2, `paper.md:48`). -/
def ieeeExtended : IEEE754Format where
  expBits := 15
  mantBits := 64
  expBits_pos := by norm_num
  expBits_le := by norm_num
  topShift_le_mantBits := by norm_num

/-- IEEE 754-2008 binary128 (Quadruple precision, Table 2, `paper.md:49`). -/
def ieeeQuad : IEEE754Format where
  expBits := 15
  mantBits := 112
  expBits_pos := by norm_num
  expBits_le := by norm_num
  topShift_le_mantBits := by norm_num

/-- Verification of Table 2 parameters (`paper.md:45-49`) for Half, Single, Double, Extended,
and Quadruple formats. -/
theorem table2_formats_spec :
    (ieeeHalf.totalBits = 16 ∧ ieeeHalf.eMin = -14 ∧ ieeeHalf.eMax = 15) ∧
    (ieeeSingle.totalBits = 32 ∧ ieeeSingle.eMin = -126 ∧ ieeeSingle.eMax = 127) ∧
    (ieeeDouble.totalBits = 64 ∧ ieeeDouble.eMin = -1022 ∧ ieeeDouble.eMax = 1023) ∧
    (ieeeExtended.totalBits = 80 ∧ ieeeExtended.eMin = -16382 ∧ ieeeExtended.eMax = 16383) ∧
    (ieeeQuad.totalBits = 128 ∧ ieeeQuad.eMin = -16382 ∧ ieeeQuad.eMax = 16383) := by
  unfold IEEE754Format.totalBits IEEE754Format.eMin IEEE754Format.eMax IEEE754Format.bias
    ieeeHalf ieeeSingle ieeeDouble ieeeExtended ieeeQuad
  norm_num

/-- Verification of Table 3 bit-mask constants for IEEE 754 single precision (`paper.md:256`). -/
theorem single_table3_constants :
    ieeeSingle.mask = 0x7F80 ∧
    ieeeSingle.mask1 = 0x00FF ∧
    ieeeSingle.mask2 = 0x807F ∧
    ieeeSingle.topShift = 7 ∧
    ieeeSingle.expMaxVal = 255 := by
  decide

/-- Verification of Table 3 bit-mask constants for IEEE 754 double precision (`paper.md:257`). -/
theorem double_table3_constants :
    ieeeDouble.mask = 0x7FF0 ∧
    ieeeDouble.mask1 = 0x07FF ∧
    ieeeDouble.mask2 = 0x800F ∧
    ieeeDouble.topShift = 4 ∧
    ieeeDouble.expMaxVal = 2047 := by
  decide

/-- Exponent bias of IEEE 754 binary64 (double precision) is `1023`. -/
theorem ieeeDouble_bias : ieeeDouble.bias = 1023 := by decide

/-- Maximum raw biased exponent of IEEE 754 binary64 (double precision) is `2047`. -/
theorem ieeeDouble_expMaxVal : ieeeDouble.expMaxVal = 2047 := by decide

/-- Decoded bit-field representation of an IEEE 754 binary floating-point value in format `fmt`. -/
@[ext]
structure IEEE754Bits (fmt : IEEE754Format) where
  /-- Sign bit (`false` for `+`, `true` for `-`). -/
  sign : Bool
  /-- Raw biased exponent field (`0 ≤ biasedExp < 2^expBits`). -/
  biasedExp : ℕ
  /-- Upper bound on the biased exponent field. -/
  biasedExp_lt : biasedExp < 2 ^ fmt.expBits
  /-- Stored trailing significand (mantissa) field (`0 ≤ mantissa < 2^mantBits`). -/
  mantissa : ℕ
  /-- Upper bound on the stored mantissa field. -/
  mantissa_lt : mantissa < 2 ^ fmt.mantBits

namespace IEEE754Bits

variable {fmt : IEEE754Format}

/-- The top `topShift = 15 - expBits` bits of `x.mantissa`, stored in the low bits of the most
significant `UInt16` union word `q.aa`. -/
def mantHi (x : IEEE754Bits fmt) : ℕ :=
  x.mantissa / 2 ^ (fmt.mantBits - fmt.topShift)

/-- Upper bound `x.mantHi < 2^topShift`. -/
theorem mantHi_lt (x : IEEE754Bits fmt) : x.mantHi < 2 ^ fmt.topShift := by
  unfold mantHi
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  rw [← pow_add]
  have hle : fmt.topShift ≤ fmt.mantBits := fmt.topShift_le_mantBits
  have hadd : fmt.topShift + (fmt.mantBits - fmt.topShift) = fmt.mantBits := by omega
  rw [hadd]
  exact x.mantissa_lt

/-- Most significant 16-bit unsigned word (`q.aa` in the Fortran/C union construction of
Sections 3.2–3.4, `paper.md:221-225`): bit 15 is `sign`, bits `topShift .. 14` hold
`biasedExp`, and bits `0 .. topShift - 1` hold `mantHi`. -/
def topWord (x : IEEE754Bits fmt) : UInt16 :=
  UInt16.ofNat ((if x.sign then 2 ^ 15 else 0) + x.biasedExp * 2 ^ fmt.topShift + x.mantHi)

private lemma topWord_nat_lt (x : IEEE754Bits fmt) :
    (if x.sign then 2 ^ 15 else 0) + x.biasedExp * 2 ^ fmt.topShift + x.mantHi < 2 ^ 16 := by
  have hm : x.mantHi < 2 ^ fmt.topShift := x.mantHi_lt
  have he : x.biasedExp + 1 ≤ 2 ^ fmt.expBits := x.biasedExp_lt
  have hsum := fmt.expBits_add_topShift
  have h1 : x.biasedExp * 2 ^ fmt.topShift + x.mantHi < 2 ^ 15 := by
    calc x.biasedExp * 2 ^ fmt.topShift + x.mantHi
        < x.biasedExp * 2 ^ fmt.topShift + 2 ^ fmt.topShift := by omega
      _ = (x.biasedExp + 1) * 2 ^ fmt.topShift := by ring
      _ ≤ 2 ^ fmt.expBits * 2 ^ fmt.topShift :=
          Nat.mul_le_mul_right _ he
      _ = 2 ^ 15 := by rw [← pow_add, hsum]
  split_ifs <;> omega

private lemma topWord_toNat (x : IEEE754Bits fmt) :
    x.topWord.toNat =
      (if x.sign then 2 ^ 15 else 0) + x.biasedExp * 2 ^ fmt.topShift + x.mantHi := by
  unfold topWord
  rw [UInt16.toNat_ofNat']
  exact Nat.mod_eq_of_lt x.topWord_nat_lt

private lemma testBit_topWord (x : IEEE754Bits fmt) {i : ℕ} (hi : i < 16) :
    x.topWord.toNat.testBit i =
      if i = 15 then x.sign
      else if fmt.topShift ≤ i then x.biasedExp.testBit (i - fmt.topShift)
      else x.mantHi.testBit i := by
  rw [x.topWord_toNat, add_assoc]
  have hm : x.mantHi < 2 ^ fmt.topShift := x.mantHi_lt
  have hlow : x.biasedExp * 2 ^ fmt.topShift + x.mantHi < 2 ^ 15 := by
    have he : x.biasedExp + 1 ≤ 2 ^ fmt.expBits := x.biasedExp_lt
    have hsum := fmt.expBits_add_topShift
    calc x.biasedExp * 2 ^ fmt.topShift + x.mantHi
        < (x.biasedExp + 1) * 2 ^ fmt.topShift := by nlinarith
      _ ≤ 2 ^ fmt.expBits * 2 ^ fmt.topShift := Nat.mul_le_mul_right _ he
      _ = 2 ^ 15 := by rw [← pow_add, hsum]
  have hmul : (if x.sign then 2 ^ 15 else 0) = 2 ^ 15 * (if x.sign then 1 else 0) := by
    cases x.sign <;> simp
  rw [hmul, Nat.testBit_two_pow_mul_add _ hlow]
  by_cases hi15 : i = 15
  · subst hi15
    have hnot : ¬ (15 < 15) := by omega
    simp only [hnot, ↓reduceIte, Nat.sub_self]
    cases x.sign <;> decide
  · have hlt15 : i < 15 := by omega
    simp only [hlt15, hi15, ↓reduceIte]
    rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hm]
    by_cases hlt : i < fmt.topShift
    · have hnot : ¬ fmt.topShift ≤ i := by omega
      simp [hlt, hnot]
    · have hge : fmt.topShift ≤ i := by omega
      simp [hlt, hge]

/-- Predicate characterizing normal finite IEEE 754 numbers (`0 < biasedExp < 2^expBits - 1`). -/
def isNormal (x : IEEE754Bits fmt) : Prop :=
  0 < x.biasedExp ∧ x.biasedExp < fmt.expMaxVal

/-- Characterization of normal IEEE 754 encodings. -/
theorem isNormal_iff {x : IEEE754Bits fmt} :
    x.isNormal ↔ 0 < x.biasedExp ∧ x.biasedExp < fmt.expMaxVal := by rfl

/-- Exact real value of a finite IEEE 754 floating-point encoding (normal or subnormal;
for `biasedExp = expMaxVal` representing `±∞`/`NaN`, this function is guarded by `isNormal`
in all theorems). -/
noncomputable def toReal (x : IEEE754Bits fmt) : ℝ :=
  let sgn : ℝ := if x.sign then -1 else 1
  if x.biasedExp = 0 then
    sgn * ((x.mantissa : ℝ) / (2 : ℝ) ^ fmt.mantBits) * (2 : ℝ) ^ fmt.eMin
  else
    sgn * (1 + (x.mantissa : ℝ) / (2 : ℝ) ^ fmt.mantBits) *
      (2 : ℝ) ^ ((x.biasedExp : ℤ) - (fmt.bias : ℤ))

/-- Semantic formula for `toReal` when `x.biasedExp = 0` (zero or subnormal). -/
theorem toReal_of_biasedExp_eq_zero {x : IEEE754Bits fmt} (h0 : x.biasedExp = 0) :
    x.toReal =
      (if x.sign then (-1 : ℝ) else 1) * ((x.mantissa : ℝ) / (2 : ℝ) ^ fmt.mantBits) *
        (2 : ℝ) ^ fmt.eMin := by
  unfold toReal
  simp only [h0, ↓reduceIte]

/-- Semantic formula for `toReal` when `x.biasedExp ≠ 0` (normal finite encoding). -/
theorem toReal_of_biasedExp_ne_zero {x : IEEE754Bits fmt} (h0 : x.biasedExp ≠ 0) :
    x.toReal =
      (if x.sign then (-1 : ℝ) else 1) * (1 + (x.mantissa : ℝ) / (2 : ℝ) ^ fmt.mantBits) *
        (2 : ℝ) ^ ((x.biasedExp : ℤ) - (fmt.bias : ℤ)) := by
  unfold toReal
  simp only [h0, ↓reduceIte]

/-- Replace the biased exponent field of `x` with `e < 2^expBits`, keeping sign and mantissa
unchanged. -/
def withBiasedExp (x : IEEE754Bits fmt) (e : ℕ) (he : e < 2 ^ fmt.expBits) :
    IEEE754Bits fmt where
  sign := x.sign
  biasedExp := e
  biasedExp_lt := he
  mantissa := x.mantissa
  mantissa_lt := x.mantissa_lt

/-- Sign projection of `withBiasedExp`. -/
@[simp] theorem withBiasedExp_sign (x : IEEE754Bits fmt) (e : ℕ) (he : e < 2 ^ fmt.expBits) :
    (x.withBiasedExp e he).sign = x.sign := by rfl

/-- Biased-exponent projection of `withBiasedExp`. -/
@[simp] theorem withBiasedExp_biasedExp (x : IEEE754Bits fmt) (e : ℕ)
    (he : e < 2 ^ fmt.expBits) :
    (x.withBiasedExp e he).biasedExp = e := by rfl

/-- Mantissa projection of `withBiasedExp`. -/
@[simp] theorem withBiasedExp_mantissa (x : IEEE754Bits fmt) (e : ℕ)
    (he : e < 2 ^ fmt.expBits) :
    (x.withBiasedExp e he).mantissa = x.mantissa := by rfl

/-- Exact magnitude bracket for a normal IEEE 754 number:
`2^(biasedExp - bias) ≤ |x.toReal| < 2^(biasedExp - bias + 1)`. -/
theorem isNormal_abs_bounds {x : IEEE754Bits fmt} (hx : x.isNormal) :
    (2 : ℝ) ^ ((x.biasedExp : ℤ) - (fmt.bias : ℤ)) ≤ |x.toReal| ∧
      |x.toReal| < (2 : ℝ) ^ ((x.biasedExp : ℤ) - (fmt.bias : ℤ) + 1) := by
  have hne : x.biasedExp ≠ 0 := Nat.ne_of_gt hx.1
  unfold toReal
  simp only [hne, ↓reduceIte]
  have hsgn : |(if x.sign then (-1 : ℝ) else 1)| = 1 := by cases x.sign <;> norm_num
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((x.biasedExp : ℤ) - (fmt.bias : ℤ)) := by positivity
  have hm_nonneg : (0 : ℝ) ≤ (x.mantissa : ℝ) / (2 : ℝ) ^ fmt.mantBits := by positivity
  have hm_lt : (x.mantissa : ℝ) / (2 : ℝ) ^ fmt.mantBits < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast x.mantissa_lt
  have hmant_pos : (0 : ℝ) ≤ 1 + (x.mantissa : ℝ) / (2 : ℝ) ^ fmt.mantBits := by linarith
  have habs :
      |(if x.sign then (-1 : ℝ) else 1) * (1 + (x.mantissa : ℝ) / (2 : ℝ) ^ fmt.mantBits) *
          (2 : ℝ) ^ ((x.biasedExp : ℤ) - (fmt.bias : ℤ))| =
        (1 + (x.mantissa : ℝ) / (2 : ℝ) ^ fmt.mantBits) *
          (2 : ℝ) ^ ((x.biasedExp : ℤ) - (fmt.bias : ℤ)) := by
    rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg hmant_pos, abs_of_pos hpow_pos]
  rw [habs]
  constructor
  · calc (2 : ℝ) ^ ((x.biasedExp : ℤ) - (fmt.bias : ℤ))
        = 1 * (2 : ℝ) ^ ((x.biasedExp : ℤ) - (fmt.bias : ℤ)) := (one_mul _).symm
      _ ≤ (1 + (x.mantissa : ℝ) / (2 : ℝ) ^ fmt.mantBits) *
            (2 : ℝ) ^ ((x.biasedExp : ℤ) - (fmt.bias : ℤ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hpow_pos.le
  · rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm _ (2 : ℝ)]
    exact mul_lt_mul_of_pos_right (by linarith) hpow_pos

end IEEE754Bits

/-! ### Sections 3.2–3.4: Bit-Level Exponent Extraction, Rewriting, and Scaling by 2 -/

/-- Section 3.2 exponent extraction from the top `UInt16` word (`paper.md:233`):
`EXP := ((q.aa land MASK) shr m) land MASK_1`. -/
def extractExp (fmt : IEEE754Format) (w : UInt16) : ℕ :=
  (((w &&& fmt.mask) >>> UInt16.ofNat fmt.topShift) &&& fmt.mask1).toNat

/-- Section 3.3 exponent rewriting on the top `UInt16` word (`paper.md:243`):
`q.aa := (q.aa land MASK_2) lor (EXP shl m)`. -/
def rewriteExpWord (fmt : IEEE754Format) (w : UInt16) (newExp : ℕ) : UInt16 :=
  (w &&& fmt.mask2) ||| (UInt16.ofNat newExp <<< UInt16.ofNat fmt.topShift)

private lemma uint16_eq_of_toNat_eq {a b : UInt16} (h : a.toNat = b.toNat) : a = b :=
  UInt16.toNat_inj.mp h

private lemma uint16_shiftRight_toNat (a : UInt16) (s : ℕ) (hs : s < 16) :
    (a >>> UInt16.ofNat s).toNat = a.toNat >>> s := by
  have hmod : (UInt16.ofNat s).toNat % 16 = s := by
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega : s < 2 ^ 16), Nat.mod_eq_of_lt hs]
  change a.toNat >>> ((UInt16.ofNat s).toNat % 16) = _
  rw [hmod]

private lemma uint16_shiftLeft_toNat (a : UInt16) (s : ℕ) (hs : s < 16) :
    (a <<< UInt16.ofNat s).toNat = (a.toNat <<< s) % 2 ^ 16 := by
  have hmod : (UInt16.ofNat s).toNat % 16 = s := by
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega : s < 2 ^ 16), Nat.mod_eq_of_lt hs]
  change (a.toNat <<< ((UInt16.ofNat s).toNat % 16)) % 2 ^ 16 = _
  rw [hmod]

/-- Verification of the unsigned-integer remark in Section 3.2 (`paper.md:234`):
for unsigned 16-bit integers, masking with `MASK_1` after `(w &&& MASK) >>> m` is redundant. -/
theorem extractExp_unsigned_mask1_redundant (fmt : IEEE754Format) (w : UInt16) :
    (((w &&& fmt.mask) >>> UInt16.ofNat fmt.topShift) &&& fmt.mask1) =
      ((w &&& fmt.mask) >>> UInt16.ofNat fmt.topShift) := by
  apply uint16_eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 16
  · rw [UInt16.toNat_and, Nat.testBit_and, fmt.testBit_mask1 i,
      uint16_shiftRight_toNat _ _ fmt.topShift_lt_16, Nat.testBit_shiftRight,
      UInt16.toNat_and, Nat.testBit_and]
    by_cases hlt : fmt.topShift + i < 16
    · rw [fmt.testBit_mask hlt]
      have hsum := fmt.expBits_add_topShift
      by_cases hexp : i < fmt.expBits
      · simp [hexp]
      · have hge15 : ¬ fmt.topShift + i < 15 := by omega
        simp [hexp, hge15]
    · have hzero : fmt.mask.toNat.testBit (fmt.topShift + i) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le fmt.mask.toNat_lt
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [hzero]
  · have h1 : (((w &&& fmt.mask) >>> UInt16.ofNat fmt.topShift) &&& fmt.mask1).toNat.testBit i =
        false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (UInt16.toNat_lt _)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : ((w &&& fmt.mask) >>> UInt16.ofNat fmt.topShift).toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (UInt16.toNat_lt _)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h1, h2]

/-- Correctness of Section 3.2 exponent extraction (`paper.md:233`):
`extractExp fmt x.topWord = x.biasedExp` for every IEEE 754 format and bit encoding `x`. -/
theorem extractExp_topWord {fmt : IEEE754Format} (x : IEEE754Bits fmt) :
    extractExp fmt x.topWord = x.biasedExp := by
  unfold extractExp
  rw [extractExp_unsigned_mask1_redundant]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [uint16_shiftRight_toNat _ _ fmt.topShift_lt_16, Nat.testBit_shiftRight,
    UInt16.toNat_and, Nat.testBit_and]
  have hsum := fmt.expBits_add_topShift
  by_cases hi : i < fmt.expBits
  · have hlt16 : fmt.topShift + i < 16 := by omega
    have hlt15 : fmt.topShift + i < 15 := by omega
    have hne15 : fmt.topShift + i ≠ 15 := by omega
    have hge : fmt.topShift ≤ fmt.topShift + i := by omega
    rw [x.testBit_topWord hlt16, fmt.testBit_mask hlt16]
    simp [hne15, hge, hlt15]
  · have hx0 : x.biasedExp.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le x.biasedExp_lt
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hx0]
    by_cases hlt16 : fmt.topShift + i < 16
    · rw [fmt.testBit_mask hlt16]
      have hnot15 : ¬ fmt.topShift + i < 15 := by omega
      simp [hnot15]
    · have hm0 : fmt.mask.toNat.testBit (fmt.topShift + i) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le fmt.mask.toNat_lt
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [hm0]

/-- Correctness of Section 3.3 exponent rewriting (`paper.md:243`):
replacing the exponent bits in `x.topWord` with `newExp` produces the exact top `UInt16` word of
`x.withBiasedExp newExp hNew`, preserving the sign bit and all mantissa bits. -/
theorem rewriteExpWord_topWord {fmt : IEEE754Format} (x : IEEE754Bits fmt)
    {newExp : ℕ} (hNew : newExp < 2 ^ fmt.expBits) :
    rewriteExpWord fmt x.topWord newExp = (x.withBiasedExp newExp hNew).topWord := by
  unfold rewriteExpWord
  apply uint16_eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 16
  · rw [UInt16.toNat_or, Nat.testBit_or, UInt16.toNat_and, Nat.testBit_and,
      x.testBit_topWord hi, fmt.testBit_mask2 hi,
      uint16_shiftLeft_toNat _ _ fmt.topShift_lt_16,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
      (x.withBiasedExp newExp hNew).testBit_topWord hi]
    have hnew16 : newExp < 2 ^ 16 :=
      lt_of_lt_of_le hNew (Nat.pow_le_pow_right (by norm_num) (by have := fmt.expBits_le; omega))
    have hnew_toNat : (UInt16.ofNat newExp).toNat = newExp := by
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hnew16]
    rw [hnew_toNat]
    have hmant : (x.withBiasedExp newExp hNew).mantHi = x.mantHi := rfl
    have hsum := fmt.expBits_add_topShift
    by_cases hi15 : i = 15
    · subst hi15
      have hge : fmt.topShift ≤ 15 := by omega
      have hnew0 : newExp.testBit (15 - fmt.topShift) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hNew
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [hge, hnew0]
    · by_cases hge : fmt.topShift ≤ i
      · have hlt15 : i < 15 := by omega
        simp [hi15, hi, hge, hlt15]
      · simp [hi15, hi, hge, hmant]
  · have h1 : ((x.topWord &&& fmt.mask2) |||
        (UInt16.ofNat newExp <<< UInt16.ofNat fmt.topShift)).toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (UInt16.toNat_lt _)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : (x.withBiasedExp newExp hNew).topWord.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (UInt16.toNat_lt _)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h1, h2]

/-- Section 3.4 exact multiplication by `2` via exponent increment (`paper.md:251`):
for any normal IEEE 754 number `x` without overflow (`x.biasedExp + 1 < expMaxVal`),
incrementing the biased exponent by `1` yields a normal float with real value `2 * x.toReal`
and top word `rewriteExpWord fmt x.topWord (extractExp fmt x.topWord + 1)`. -/
theorem mulTwo_toReal {fmt : IEEE754Format} {x : IEEE754Bits fmt}
    (hx : x.isNormal) (hnoOver : x.biasedExp + 1 < fmt.expMaxVal) :
    let hlt : x.biasedExp + 1 < 2 ^ fmt.expBits := by
      unfold IEEE754Format.expMaxVal at hnoOver; omega
    let y := x.withBiasedExp (x.biasedExp + 1) hlt
    y.isNormal ∧ y.toReal = 2 * x.toReal ∧
      y.topWord = rewriteExpWord fmt x.topWord (extractExp fmt x.topWord + 1) := by
  have hlt : x.biasedExp + 1 < 2 ^ fmt.expBits := by
    unfold IEEE754Format.expMaxVal at hnoOver; omega
  refine ⟨⟨by simp, by simpa using hnoOver⟩, ?_, ?_⟩
  · unfold IEEE754Bits.toReal
    have hx0 : x.biasedExp ≠ 0 := Nat.ne_of_gt hx.1
    have hy0 : x.biasedExp + 1 ≠ 0 := Nat.succ_ne_zero _
    simp only [IEEE754Bits.withBiasedExp_sign, IEEE754Bits.withBiasedExp_biasedExp,
      IEEE754Bits.withBiasedExp_mantissa, hx0, hy0, ↓reduceIte]
    have hexp : (((x.biasedExp + 1 : ℕ) : ℤ) - (fmt.bias : ℤ)) =
        ((x.biasedExp : ℤ) - (fmt.bias : ℤ)) + 1 := by omega
    rw [hexp, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  · rw [extractExp_topWord, rewriteExpWord_topWord x hlt]

/-- Section 3.4 exact division by `2` via exponent decrement (`paper.md:251`):
for any normal IEEE 754 number `x` without underflow (`1 < x.biasedExp`),
decrementing the biased exponent by `1` yields a normal float with real value `x.toReal / 2`
and top word `rewriteExpWord fmt x.topWord (extractExp fmt x.topWord - 1)`. -/
theorem divTwo_toReal {fmt : IEEE754Format} {x : IEEE754Bits fmt}
    (hx : x.isNormal) (hnoUnder : 1 < x.biasedExp) :
    let hlt : x.biasedExp - 1 < 2 ^ fmt.expBits := by
      have := x.biasedExp_lt; omega
    let y := x.withBiasedExp (x.biasedExp - 1) hlt
    y.isNormal ∧ y.toReal = x.toReal / 2 ∧
      y.topWord = rewriteExpWord fmt x.topWord (extractExp fmt x.topWord - 1) := by
  have hlt : x.biasedExp - 1 < 2 ^ fmt.expBits := by
    have := x.biasedExp_lt; omega
  refine ⟨⟨by simp only [IEEE754Bits.withBiasedExp_biasedExp]; omega,
      by simp only [IEEE754Bits.withBiasedExp_biasedExp]; have := hx.2; omega⟩, ?_, ?_⟩
  · unfold IEEE754Bits.toReal
    have hx0 : x.biasedExp ≠ 0 := Nat.ne_of_gt hx.1
    have hy0 : x.biasedExp - 1 ≠ 0 := by omega
    simp only [IEEE754Bits.withBiasedExp_sign, IEEE754Bits.withBiasedExp_biasedExp,
      IEEE754Bits.withBiasedExp_mantissa, hx0, hy0, ↓reduceIte]
    have hexp : ((x.biasedExp : ℤ) - (fmt.bias : ℤ)) =
        (((x.biasedExp - 1 : ℕ) : ℤ) - (fmt.bias : ℤ)) + 1 := by omega
    rw [hexp, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  · rw [extractExp_topWord, rewriteExpWord_topWord x hlt]

/-- Non-degenerate joint-hypothesis witness for IEEE 754 double-precision exponent extraction,
rewriting, multiplication by `2`, and division by `2` on the value `3.0` (`biasedExp = 1024`,
`mantissa = 2^51`). -/
theorem ieeeDouble_bitOps_nonvacuity :
    ∃ x : IEEE754Bits ieeeDouble,
      x.isNormal ∧ x.biasedExp + 1 < ieeeDouble.expMaxVal ∧ 1 < x.biasedExp ∧
      x.toReal = 3 ∧ extractExp ieeeDouble x.topWord = 1024 := by
  let x : IEEE754Bits ieeeDouble :=
    { sign := false
      biasedExp := 1024
      biasedExp_lt := by unfold ieeeDouble; norm_num
      mantissa := 2 ^ 51
      mantissa_lt := by unfold ieeeDouble; norm_num }
  refine ⟨x, ⟨by norm_num, by unfold IEEE754Format.expMaxVal ieeeDouble; norm_num⟩,
    by unfold IEEE754Format.expMaxVal ieeeDouble; norm_num, by norm_num, ?_, ?_⟩
  · unfold IEEE754Bits.toReal IEEE754Format.bias ieeeDouble
    norm_num [x]
  · exact extractExp_topWord x

end Papers.arxiv_2211_04402

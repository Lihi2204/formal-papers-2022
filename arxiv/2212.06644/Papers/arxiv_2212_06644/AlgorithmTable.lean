module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noble Mushtak, Daniel Lemire, "Fast Number
   Parsing Without Fallback", arXiv:2212.06644 (v2), https://arxiv.org/abs/2212.06644, DOI:
   https://doi.org/10.1002/spe.3198. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06644.Defs

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lemire's Fast Floating-Point Significand Algorithm and 128-Bit Table (`AlgorithmTable`)

Paper-local recalls and introductory IEEE-754 range bounds for Section 1, Algorithm 1, Section 4
bitwise fallback reductions, and Lemire's 128-bit power-of-five / reciprocal lookup tables from
Noble Mushtak and Daniel Lemire, *Fast Number Parsing Without Fallback* (`arXiv:2212.06644v2`,
`shortfastfloat.tex`).

All declarations live in `namespace Papers.arxiv_2212_06644`, recalling reusable theorems from
`PaperLib.NumericalAnalysis.FloatingPoint.BinaryDecimalConversion` on the canonical
`FloatingPoint` carriers re-exported in `Papers.arxiv_2212_06644.Defs`.

## Source correspondence

Corresponds to `shortfastfloat.tex`:
- Abstract & Section 1 (lines 145–155): 19-digit bound `ten_pow_19_lt_two_pow_64`, IEEE-754
  binary64/binary32 precision (`53` and `24` bits), smallest positive binary64 subnormal
  `2 ^ (-1074 : ℤ)`, underflow bounds (`mul_ten_zpow_neg_343_lt`,
  `mul_ten_zpow_neg_343_lt_half_smallestSubnormal_binary64`,
  `eq_zero_of_isFiniteBinaryFloat_binary64_le_mul_ten_zpow`,
  `dist_zero_lt_dist_of_isFiniteBinaryFloat_binary64_ne_zero`) for `q < -342`, overflow bounds
  (`not_isFiniteBinaryFloat_mul_ten_zpow_of_gt`) for `308 < q`, and factoring identity
  `mul_ten_zpow_eq_mul_five_zpow_mul_two_zpow` (`m * 10 ^ q = (m * 5 ^ q) * 2 ^ q`).
- Algorithm 1 (lines 1–7): 64-bit normalization, 128-bit truncated multiplication, fallback
  predicates, and binary significand extraction.
- Section 4 (lines 275–282): bitwise reduction of 32-bit and 64-bit fallback checks via
  `emod_two_pow_73_eq_of_emod_two_pow_102_eq` to `(T q * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64`.
- Lemire's 128-bit power-of-five and reciprocal tables (lines 198 & 276):
  `powerFiveTop128`, `lemireTableNat`, `lemireTable`, `truncatedPowerFiveTableNat`, and
  `truncatedPowerFiveTable`.
-/

public section

namespace Papers.arxiv_2212_06644

/-! ### Section 1: IEEE-754 Specification, Range Bounds, and Factoring -/

/-- IEEE-754 binary64 floating-point numbers have a 53-bit significand precision. -/
theorem binary64_precision_eq : binary64Format.precision = 53 :=
  FloatingPoint.binary64Format_params.1

/-- IEEE-754 binary32 floating-point numbers have a 24-bit significand precision. -/
theorem binary32_precision_eq : binary32Format.precision = 24 :=
  FloatingPoint.binary32Format_params.1

/-- The smallest positive value representable in IEEE-754 binary64 is `2 ^ (-1074 : ℤ)`. -/
theorem smallestSubnormal_binary64_eq :
    FloatingPoint.smallestSubnormal binary64Format = (2 : ℝ) ^ (-1074 : ℤ) := by
  rw [FloatingPoint.smallestSubnormal_def, FloatingPoint.binary64Format_params.2.2.1]
  have hfrac : binary64Format.fracBits = 52 := rfl
  rw [hfrac]
  norm_num

/-- For every integer `w < 2 ^ 64`, we have `w * 10 ^ (-343 : ℤ) < 2 ^ (-1074 : ℤ)` in `ℝ`. -/
theorem mul_ten_zpow_neg_343_lt {w : ℤ} (hw : w < 2 ^ 64) :
    (w : ℝ) * (10 : ℝ) ^ (-343 : ℤ) < (2 : ℝ) ^ (-1074 : ℤ) :=
  PaperLib.FloatingPoint.mul_ten_zpow_neg_343_lt hw

/-- For every integer `w < 2 ^ 64`, `w * 10 ^ (-343 : ℤ)` is strictly below the smallest positive
IEEE-754 binary64 subnormal. -/
theorem mul_ten_zpow_neg_343_lt_smallestSubnormal_binary64 {w : ℤ} (hw : w < 2 ^ 64) :
    (w : ℝ) * (10 : ℝ) ^ (-343 : ℤ) < FloatingPoint.smallestSubnormal binary64Format :=
  PaperLib.FloatingPoint.mul_ten_zpow_neg_343_lt_smallestSubnormal_binary64 hw

/-- For `0 ≤ w < 2 ^ 64` and decimal exponent `q < -342`, `w * 10 ^ q` is strictly below the
smallest positive IEEE-754 binary64 subnormal. -/
theorem mul_ten_zpow_lt_smallestSubnormal_binary64_of_lt {w q : ℤ}
    (hw0 : 0 ≤ w) (hw : w < 2 ^ 64) (hq : q < -342) :
    (w : ℝ) * (10 : ℝ) ^ q < FloatingPoint.smallestSubnormal binary64Format := by
  have hwR : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw0
  have hpow : (10 : ℝ) ^ q ≤ (10 : ℝ) ^ (-343 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow hwR)
    (mul_ten_zpow_neg_343_lt_smallestSubnormal_binary64 hw)

/-- For `1 ≤ w` and decimal exponent `308 < q`, `w * 10 ^ q` strictly exceeds the largest finite
IEEE-754 binary64 value. -/
theorem largestFinite_binary64_lt_mul_ten_zpow_of_gt {w q : ℤ} (hw : 1 ≤ w) (hq : 308 < q) :
    FloatingPoint.largestFinite binary64Format < (w : ℝ) * (10 : ℝ) ^ q := by
  have hwR : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ (308 : ℤ) := by positivity
  have hpow : (10 : ℝ) ^ (309 : ℤ) ≤ (10 : ℝ) ^ q :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hstep : (1.798 : ℝ) * (10 : ℝ) ^ (308 : ℤ) < (10 : ℝ) ^ (309 : ℤ) := by
    have h309 : (10 : ℝ) ^ (309 : ℤ) = (10 : ℝ) * (10 : ℝ) ^ (308 : ℤ) := by
      rw [show (309 : ℤ) = 1 + 308 by decide, zpow_add₀ (by norm_num), zpow_one]
    rw [h309]
    exact mul_lt_mul_of_pos_right (by norm_num) h10pos
  calc
    FloatingPoint.largestFinite binary64Format
      < (1.798 : ℝ) * (10 : ℝ) ^ (308 : ℤ) := FloatingPoint.binary64_largestFinite_bounds.2
    _ < (10 : ℝ) ^ (309 : ℤ) := hstep
    _ ≤ (10 : ℝ) ^ q := hpow
    _ = 1 * (10 : ℝ) ^ q := (one_mul _).symm
    _ ≤ (w : ℝ) * (10 : ℝ) ^ q := mul_le_mul_of_nonneg_right hwR (by positivity)

/-- Any decimal integer with at most 19 digits satisfies `10 ^ 19 < 2 ^ 64`. -/
theorem ten_pow_19_lt_two_pow_64 : (10 : ℤ) ^ 19 < 2 ^ 64 := by
  norm_num

/-- An integer with at most 19 decimal digits (`w < 10 ^ 19`) fits in an unsigned 64-bit word
(`w < 2 ^ 64`). -/
theorem lt_two_pow_64_of_lt_ten_pow_19 {w : ℤ} (hw : w < 10 ^ 19) : w < 2 ^ 64 :=
  lt_trans hw ten_pow_19_lt_two_pow_64

/-- For every integer `w < 2 ^ 64`, `w * 10 ^ (-343 : ℤ)` is strictly less than half the smallest
positive IEEE-754 binary64 subnormal. -/
theorem mul_ten_zpow_neg_343_lt_half_smallestSubnormal_binary64 {w : ℤ} (hw : w < 2 ^ 64) :
    (w : ℝ) * (10 : ℝ) ^ (-343 : ℤ) < FloatingPoint.smallestSubnormal binary64Format / 2 := by
  have hwR : (w : ℝ) < (2 : ℝ) ^ 64 := by exact_mod_cast hw
  have hpow10 : (0 : ℝ) < (10 : ℝ) ^ (-343 : ℤ) := by positivity
  have h1 : (w : ℝ) * (10 : ℝ) ^ (-343 : ℤ) < (2 : ℝ) ^ 64 * (10 : ℝ) ^ (-343 : ℤ) :=
    mul_lt_mul_of_pos_right hwR hpow10
  have h2_65 : (2 : ℝ) ^ 65 < (5 : ℝ) ^ 28 := by norm_num
  have h2_16 : (2 : ℝ) ^ 16 < (5 : ℝ) ^ 7 := by norm_num
  have h2796 : (2 : ℝ) ^ 796 < (5 : ℝ) ^ 343 := by
    have hpow12 : ((2 : ℝ) ^ 65) ^ 12 < ((5 : ℝ) ^ 28) ^ 12 :=
      pow_lt_pow_left₀ h2_65 (by positivity) (by decide)
    have hmul : ((2 : ℝ) ^ 65) ^ 12 * (2 : ℝ) ^ 16 < ((5 : ℝ) ^ 28) ^ 12 * (5 : ℝ) ^ 7 :=
      mul_lt_mul' hpow12.le h2_16 (by positivity) (by positivity)
    rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add] at hmul
    exact hmul
  have hprod : (2 : ℝ) ^ 64 * (2 : ℝ) ^ 1075 < (10 : ℝ) ^ 343 := by
    calc
      (2 : ℝ) ^ 64 * (2 : ℝ) ^ 1075
        = (2 : ℝ) ^ 343 * (2 : ℝ) ^ 796 := by
          rw [← pow_add, ← pow_add]
      _ < (2 : ℝ) ^ 343 * (5 : ℝ) ^ 343 :=
        mul_lt_mul_of_pos_left h2796 (by positivity)
      _ = (10 : ℝ) ^ 343 := by
        rw [← mul_pow]
        norm_num
  have h2 : (2 : ℝ) ^ 64 * (10 : ℝ) ^ (-343 : ℤ) < (2 : ℝ) ^ (-1074 : ℤ) / 2 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ 1075 * (10 : ℝ) ^ 343 := by positivity
    refine lt_of_mul_lt_mul_right ?_ hpos.le
    have h10 : (10 : ℝ) ^ (-343 : ℤ) * (10 : ℝ) ^ 343 = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      norm_num
    have h2' : ((2 : ℝ) ^ (-1074 : ℤ) / 2) * (2 : ℝ) ^ 1075 = 1 := by
      rw [div_mul_eq_mul_div, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      norm_num
    have hL :
        ((2 : ℝ) ^ 64 * (10 : ℝ) ^ (-343 : ℤ)) * ((2 : ℝ) ^ 1075 * (10 : ℝ) ^ 343) =
          (2 : ℝ) ^ 64 * (2 : ℝ) ^ 1075 := by
      rw [mul_assoc ((2 : ℝ) ^ 64), mul_left_comm ((10 : ℝ) ^ (-343 : ℤ)) ((2 : ℝ) ^ 1075),
        ← mul_assoc ((2 : ℝ) ^ 64), h10, mul_one]
    have hR :
        ((2 : ℝ) ^ (-1074 : ℤ) / 2) * ((2 : ℝ) ^ 1075 * (10 : ℝ) ^ 343) = (10 : ℝ) ^ 343 := by
      rw [← mul_assoc, h2', one_mul]
    rw [hL, hR]
    exact hprod
  rw [smallestSubnormal_binary64_eq]
  exact lt_trans h1 h2

/-- Any nonnegative finite IEEE-754 binary64 value bounded above by `w * 10 ^ q` with
`0 ≤ w < 2 ^ 64` and `q < -342` must equal `0`. -/
theorem eq_zero_of_isFiniteBinaryFloat_binary64_le_mul_ten_zpow {w q : ℤ}
    (hw0 : 0 ≤ w) (hw : w < 2 ^ 64) (hq : q < -342) {x : ℝ}
    (hx : FloatingPoint.IsFiniteBinaryFloat binary64Format x) (hx0 : 0 ≤ x)
    (hxw : x ≤ (w : ℝ) * (10 : ℝ) ^ q) : x = 0 := by
  by_contra hne
  have hsub : FloatingPoint.smallestSubnormal binary64Format ≤ |x| :=
    FloatingPoint.smallestSubnormal_le_abs_of_isFiniteBinaryFloat hx hne
  rw [abs_of_nonneg hx0] at hsub
  have hlt := mul_ten_zpow_lt_smallestSubnormal_binary64_of_lt hw0 hw hq
  exact not_lt_of_ge (le_trans hsub hxw) hlt

/-- For `0 ≤ w < 2 ^ 64` and `q < -342`, the real number `w * 10 ^ q` is strictly closer to `0`
than to any nonzero finite IEEE-754 binary64 number `y`. -/
theorem dist_zero_lt_dist_of_isFiniteBinaryFloat_binary64_ne_zero {w q : ℤ}
    (hw0 : 0 ≤ w) (hw : w < 2 ^ 64) (hq : q < -342) {y : ℝ}
    (hy : FloatingPoint.IsFiniteBinaryFloat binary64Format y) (hy0 : y ≠ 0) :
    |(w : ℝ) * (10 : ℝ) ^ q - 0| < |(w : ℝ) * (10 : ℝ) ^ q - y| := by
  have hwR : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw0
  have hx0 : 0 ≤ (w : ℝ) * (10 : ℝ) ^ q := mul_nonneg hwR (by positivity)
  have hpow : (10 : ℝ) ^ q ≤ (10 : ℝ) ^ (-343 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hle : (w : ℝ) * (10 : ℝ) ^ q ≤ (w : ℝ) * (10 : ℝ) ^ (-343 : ℤ) :=
    mul_le_mul_of_nonneg_left hpow hwR
  have hhalf :
      (w : ℝ) * (10 : ℝ) ^ q < FloatingPoint.smallestSubnormal binary64Format / 2 :=
    lt_of_le_of_lt hle (mul_ten_zpow_neg_343_lt_half_smallestSubnormal_binary64 hw)
  have hy_sub : FloatingPoint.smallestSubnormal binary64Format ≤ |y| :=
    FloatingPoint.smallestSubnormal_le_abs_of_isFiniteBinaryFloat hy hy0
  have hs_pos : 0 < FloatingPoint.smallestSubnormal binary64Format :=
    FloatingPoint.smallestSubnormal_pos binary64Format
  rw [sub_zero, abs_of_nonneg hx0]
  rcases le_or_gt 0 y with hy_nonneg | hy_neg
  · rw [abs_of_nonneg hy_nonneg] at hy_sub
    have hxx :
        (w : ℝ) * (10 : ℝ) ^ q + (w : ℝ) * (10 : ℝ) ^ q <
          FloatingPoint.smallestSubnormal binary64Format := by
      simpa [add_halves] using add_lt_add hhalf hhalf
    have hxy : (w : ℝ) * (10 : ℝ) ^ q < y :=
      lt_of_lt_of_le hhalf (le_trans (half_lt_self hs_pos).le hy_sub)
    rw [abs_of_neg (sub_neg.mpr hxy), neg_sub]
    exact lt_sub_iff_add_lt.mpr (lt_of_lt_of_le hxx hy_sub)
  · rw [abs_of_neg hy_neg] at hy_sub
    have hxy : 0 ≤ (w : ℝ) * (10 : ℝ) ^ q - y := sub_nonneg.mpr (le_trans hy_neg.le hx0)
    rw [abs_of_nonneg hxy, sub_eq_add_neg]
    exact lt_of_lt_of_le (lt_add_of_pos_right _ hs_pos)
      (add_le_add_right hy_sub ((w : ℝ) * (10 : ℝ) ^ q))

/-- For `1 ≤ w` and `308 < q`, the decimal value `w * 10 ^ q` exceeds the finite IEEE-754 binary64
range and cannot be a finite binary64 floating-point number. -/
theorem not_isFiniteBinaryFloat_mul_ten_zpow_of_gt {w q : ℤ} (hw : 1 ≤ w) (hq : 308 < q) :
    ¬ FloatingPoint.IsFiniteBinaryFloat binary64Format ((w : ℝ) * (10 : ℝ) ^ q) := by
  intro hfin
  have hle := FloatingPoint.abs_le_largestFinite_of_isFiniteBinaryFloat hfin
  have hval : (w : ℝ) * (10 : ℝ) ^ q ≤ FloatingPoint.largestFinite binary64Format :=
    le_trans (le_abs_self _) hle
  exact not_lt_of_ge hval (largestFinite_binary64_lt_mul_ten_zpow_of_gt hw hq)

/-- Real decimal-to-binary scaling identity `m * 10 ^ q = (m * 5 ^ q) * 2 ^ q`. -/
theorem mul_ten_zpow_eq_mul_five_zpow_mul_two_zpow (m : ℝ) (q : ℤ) :
    m * (10 : ℝ) ^ q = (m * (5 : ℝ) ^ q) * (2 : ℝ) ^ q :=
  PaperLib.FloatingPoint.mul_ten_zpow_eq_mul_five_zpow_mul_two_zpow m q

/-! ### Normalization and 128-Bit Truncated Multiplication -/

/-- Definitional expansion of `leadingZeros64`. -/
theorem leadingZeros64_def (w : ℤ) :
    leadingZeros64 w = if w ≤ 0 then 64 else 63 - Nat.log2 w.natAbs :=
  PaperLib.FloatingPoint.leadingZeros64_def w

/-- On nonpositive integers `w ≤ 0`, `leadingZeros64 w` equals `64`. -/
theorem leadingZeros64_of_nonpos {w : ℤ} (hw : w ≤ 0) : leadingZeros64 w = 64 :=
  PaperLib.FloatingPoint.leadingZeros64_of_nonpos hw

/-- On positive integers `0 < w`, `leadingZeros64 w` equals `63 - Nat.log2 w.natAbs`. -/
theorem leadingZeros64_of_pos {w : ℤ} (hw : 0 < w) :
    leadingZeros64 w = 63 - Nat.log2 w.natAbs :=
  PaperLib.FloatingPoint.leadingZeros64_of_pos hw

/-- For `1 ≤ w < 2 ^ 64`, `leadingZeros64 w + Nat.log2 w.natAbs = 63`. -/
theorem leadingZeros64_add_log2 {w : ℤ} (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64) :
    leadingZeros64 w + Nat.log2 w.natAbs = 63 :=
  PaperLib.FloatingPoint.leadingZeros64_add_log2 hw1 hw2

/-- For `1 ≤ w < 2 ^ 64`, the leading-zero count satisfies `leadingZeros64 w ≤ 63`. -/
theorem leadingZeros64_le_63 {w : ℤ} (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64) :
    leadingZeros64 w ≤ 63 :=
  PaperLib.FloatingPoint.leadingZeros64_le_63 hw1 hw2

/-- Definitional expansion of `normalizeSignificand64`. -/
theorem normalizeSignificand64_def (w : ℤ) :
    normalizeSignificand64 w = 2 ^ leadingZeros64 w * w :=
  PaperLib.FloatingPoint.normalizeSignificand64_def w

/-- For `1 ≤ w < 2 ^ 64`, the normalized significand satisfies
`2 ^ 63 ≤ normalizeSignificand64 w`. -/
theorem two_pow_63_le_normalizeSignificand64 {w : ℤ} (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64) :
    2 ^ 63 ≤ normalizeSignificand64 w :=
  PaperLib.FloatingPoint.two_pow_63_le_normalizeSignificand64 hw1 hw2

/-- For `1 ≤ w < 2 ^ 64`, the normalized significand satisfies
`normalizeSignificand64 w < 2 ^ 64`. -/
theorem normalizeSignificand64_lt_two_pow_64 {w : ℤ} (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64) :
    normalizeSignificand64 w < 2 ^ 64 :=
  PaperLib.FloatingPoint.normalizeSignificand64_lt_two_pow_64 hw1 hw2

/-- For `1 ≤ w`, the normalized significand `normalizeSignificand64 w` is strictly positive. -/
theorem normalizeSignificand64_pos {w : ℤ} (hw : 1 ≤ w) : 0 < normalizeSignificand64 w :=
  PaperLib.FloatingPoint.normalizeSignificand64_pos hw

/-- Definitional expansion of `truncatedProduct128`. -/
theorem truncatedProduct128_def (t v : ℤ) : truncatedProduct128 t v = (t * v) / 2 ^ 64 :=
  PaperLib.FloatingPoint.truncatedProduct128_def t v

/-- If `2 ^ 127 ≤ t` and `2 ^ 63 ≤ v`, then `2 ^ 126 ≤ truncatedProduct128 t v`. -/
theorem two_pow_126_le_truncatedProduct128 {t v : ℤ} (ht : 2 ^ 127 ≤ t) (hv : 2 ^ 63 ≤ v) :
    2 ^ 126 ≤ truncatedProduct128 t v :=
  PaperLib.FloatingPoint.two_pow_126_le_truncatedProduct128 ht hv

/-- If `t < 2 ^ 128` and `0 ≤ v < 2 ^ 64`, then `truncatedProduct128 t v < 2 ^ 128`. -/
theorem truncatedProduct128_lt_two_pow_128 {t v : ℤ}
    (ht : t < 2 ^ 128) (hv0 : 0 ≤ v) (hv : v < 2 ^ 64) :
    truncatedProduct128 t v < 2 ^ 128 :=
  PaperLib.FloatingPoint.truncatedProduct128_lt_two_pow_128 ht hv0 hv

/-! ### Binary Significand Extraction and Fallback Predicates -/

/-- Definitional expansion of `binarySignificand64`. -/
theorem binarySignificand64_def (z : ℤ) : binarySignificand64 z = z / 2 ^ 73 :=
  PaperLib.FloatingPoint.binarySignificand64_def z

/-- Exact 73-bit division-remainder decomposition
`2 ^ 73 * binarySignificand64 z + z % 2 ^ 73 = z`. -/
theorem two_pow_73_mul_binarySignificand64_add_emod (z : ℤ) :
    2 ^ 73 * binarySignificand64 z + z % 2 ^ 73 = z :=
  PaperLib.FloatingPoint.two_pow_73_mul_binarySignificand64_add_emod z

/-- Lower bound `2 ^ binary64Format.precision ≤ binarySignificand64 z` when `2 ^ 126 ≤ z`. -/
theorem two_pow_le_binarySignificand64 {z : ℤ} (hz : 2 ^ 126 ≤ z) :
    2 ^ binary64Format.precision ≤ binarySignificand64 z :=
  PaperLib.FloatingPoint.two_pow_le_binarySignificand64 hz

/-- Strict upper bound `binarySignificand64 z < 2 ^ (binary64Format.precision + 2)` when
`z < 2 ^ 128`. -/
theorem binarySignificand64_lt_two_pow {z : ℤ} (hz : z < 2 ^ 128) :
    binarySignificand64 z < 2 ^ (binary64Format.precision + 2) :=
  PaperLib.FloatingPoint.binarySignificand64_lt_two_pow hz

/-- Any scaling `(binarySignificand64 z : ℝ) * 2 ^ k` for `z ∈ [2 ^ 126, 2 ^ 128)` is an exact
`(binary64Format.precision + 2)`-bit binary float. -/
theorem isBinaryFloat_binarySignificand64_mul_zpow {z : ℤ}
    (hlo : 2 ^ 126 ≤ z) (hhi : z < 2 ^ 128) (k : ℤ) :
    FloatingPoint.IsBinaryFloat (binary64Format.precision + 2)
      ((binarySignificand64 z : ℝ) * (2 : ℝ) ^ k) :=
  PaperLib.FloatingPoint.isBinaryFloat_binarySignificand64_mul_zpow hlo hhi k

/-- Definitional expansion of `binarySignificand32`. -/
theorem binarySignificand32_def (z : ℤ) : binarySignificand32 z = z / 2 ^ 102 :=
  PaperLib.FloatingPoint.binarySignificand32_def z

/-- Exact 102-bit division-remainder decomposition
`2 ^ 102 * binarySignificand32 z + z % 2 ^ 102 = z`. -/
theorem two_pow_102_mul_binarySignificand32_add_emod (z : ℤ) :
    2 ^ 102 * binarySignificand32 z + z % 2 ^ 102 = z :=
  PaperLib.FloatingPoint.two_pow_102_mul_binarySignificand32_add_emod z

/-- Lower bound `2 ^ binary32Format.precision ≤ binarySignificand32 z` when `2 ^ 126 ≤ z`. -/
theorem two_pow_le_binarySignificand32 {z : ℤ} (hz : 2 ^ 126 ≤ z) :
    2 ^ binary32Format.precision ≤ binarySignificand32 z :=
  PaperLib.FloatingPoint.two_pow_le_binarySignificand32 hz

/-- Strict upper bound `binarySignificand32 z < 2 ^ (binary32Format.precision + 2)` when
`z < 2 ^ 128`. -/
theorem binarySignificand32_lt_two_pow {z : ℤ} (hz : z < 2 ^ 128) :
    binarySignificand32 z < 2 ^ (binary32Format.precision + 2) :=
  PaperLib.FloatingPoint.binarySignificand32_lt_two_pow hz

/-- Any scaling `(binarySignificand32 z : ℝ) * 2 ^ k` for `z ∈ [2 ^ 126, 2 ^ 128)` is an exact
`(binary32Format.precision + 2)`-bit binary float. -/
theorem isBinaryFloat_binarySignificand32_mul_zpow {z : ℤ}
    (hlo : 2 ^ 126 ≤ z) (hhi : z < 2 ^ 128) (k : ℤ) :
    FloatingPoint.IsBinaryFloat (binary32Format.precision + 2)
      ((binarySignificand32 z : ℝ) * (2 : ℝ) ^ k) :=
  PaperLib.FloatingPoint.isBinaryFloat_binarySignificand32_mul_zpow hlo hhi k

/-- Definitional expansion of `needsFallback64`. -/
theorem needsFallback64_def (T : ℤ → ℤ) (w q : ℤ) :
    needsFallback64 T w q =
      (truncatedProduct128 (T q) (normalizeSignificand64 w) % 2 ^ 73 = 2 ^ 73 - 1 ∧
        ¬ (-27 ≤ q ∧ q ≤ 55)) :=
  PaperLib.FloatingPoint.needsFallback64_def T w q

/-- Logical equivalence characterizing `needsFallback64`. -/
theorem needsFallback64_iff {T : ℤ → ℤ} {w q : ℤ} :
    needsFallback64 T w q ↔
      truncatedProduct128 (T q) (normalizeSignificand64 w) % 2 ^ 73 = 2 ^ 73 - 1 ∧
        ¬ (-27 ≤ q ∧ q ≤ 55) :=
  PaperLib.FloatingPoint.needsFallback64_iff

/-- Definitional expansion of `needsFallback32`. -/
theorem needsFallback32_def (T : ℤ → ℤ) (w q : ℤ) :
    needsFallback32 T w q =
      (truncatedProduct128 (T q) (normalizeSignificand64 w) % 2 ^ 102 = 2 ^ 102 - 1 ∧
        ¬ (-27 ≤ q ∧ q ≤ 55)) :=
  PaperLib.FloatingPoint.needsFallback32_def T w q

/-- Logical equivalence characterizing `needsFallback32`. -/
theorem needsFallback32_iff {T : ℤ → ℤ} {w q : ℤ} :
    needsFallback32 T w q ↔
      truncatedProduct128 (T q) (normalizeSignificand64 w) % 2 ^ 102 = 2 ^ 102 - 1 ∧
        ¬ (-27 ≤ q ∧ q ≤ 55) :=
  PaperLib.FloatingPoint.needsFallback32_iff

/-- Definitional expansion of `computeSignificandWithFallback64`. -/
theorem computeSignificandWithFallback64_def (T : ℤ → ℤ) (w q : ℤ) :
    computeSignificandWithFallback64 T w q =
      if needsFallback64 T w q then none
      else some (binarySignificand64 (truncatedProduct128 (T q) (normalizeSignificand64 w))) :=
  PaperLib.FloatingPoint.computeSignificandWithFallback64_def T w q

/-- Definitional expansion of `computeSignificandNoFallback64`. -/
theorem computeSignificandNoFallback64_def (T : ℤ → ℤ) (w q : ℤ) :
    computeSignificandNoFallback64 T w q =
      binarySignificand64 (truncatedProduct128 (T q) (normalizeSignificand64 w)) :=
  PaperLib.FloatingPoint.computeSignificandNoFallback64_def T w q

/-- `computeSignificandWithFallback64 T w q` returns `none` if and only if `needsFallback64 T w q`
holds. -/
theorem computeSignificandWithFallback64_eq_none_iff {T : ℤ → ℤ} {w q : ℤ} :
    computeSignificandWithFallback64 T w q = none ↔ needsFallback64 T w q :=
  PaperLib.FloatingPoint.computeSignificandWithFallback64_eq_none_iff

/-- When `¬ needsFallback64 T w q`, `computeSignificandWithFallback64 T w q` equals
`some (computeSignificandNoFallback64 T w q)`. -/
theorem computeSignificandWithFallback64_eq_some_of_not_needsFallback64
    {T : ℤ → ℤ} {w q : ℤ} (h : ¬ needsFallback64 T w q) :
    computeSignificandWithFallback64 T w q = some (computeSignificandNoFallback64 T w q) :=
  PaperLib.FloatingPoint.computeSignificandWithFallback64_eq_some_of_not_needsFallback64 h

/-- Definitional expansion of `computeSignificandWithFallback32`. -/
theorem computeSignificandWithFallback32_def (T : ℤ → ℤ) (w q : ℤ) :
    computeSignificandWithFallback32 T w q =
      if needsFallback32 T w q then none
      else some (binarySignificand32 (truncatedProduct128 (T q) (normalizeSignificand64 w))) :=
  PaperLib.FloatingPoint.computeSignificandWithFallback32_def T w q

/-- Definitional expansion of `computeSignificandNoFallback32`. -/
theorem computeSignificandNoFallback32_def (T : ℤ → ℤ) (w q : ℤ) :
    computeSignificandNoFallback32 T w q =
      binarySignificand32 (truncatedProduct128 (T q) (normalizeSignificand64 w)) :=
  PaperLib.FloatingPoint.computeSignificandNoFallback32_def T w q

/-- `computeSignificandWithFallback32 T w q` returns `none` if and only if `needsFallback32 T w q`
holds. -/
theorem computeSignificandWithFallback32_eq_none_iff {T : ℤ → ℤ} {w q : ℤ} :
    computeSignificandWithFallback32 T w q = none ↔ needsFallback32 T w q :=
  PaperLib.FloatingPoint.computeSignificandWithFallback32_eq_none_iff

/-- When `¬ needsFallback32 T w q`, `computeSignificandWithFallback32 T w q` equals
`some (computeSignificandNoFallback32 T w q)`. -/
theorem computeSignificandWithFallback32_eq_some_of_not_needsFallback32
    {T : ℤ → ℤ} {w q : ℤ} (h : ¬ needsFallback32 T w q) :
    computeSignificandWithFallback32 T w q = some (computeSignificandNoFallback32 T w q) :=
  PaperLib.FloatingPoint.computeSignificandWithFallback32_eq_some_of_not_needsFallback32 h

/-! ### Section 4: Bitwise Fallback Reductions -/

/-- Having all bottom 102 bits equal to `1` implies having all bottom 73 bits equal to `1`. -/
theorem emod_two_pow_73_eq_of_emod_two_pow_102_eq {z : ℤ}
    (hz : z % 2 ^ 102 = 2 ^ 102 - 1) : z % 2 ^ 73 = 2 ^ 73 - 1 :=
  PaperLib.FloatingPoint.emod_two_pow_73_eq_of_emod_two_pow_102_eq hz

/-- The 32-bit fallback condition implies the 64-bit fallback condition. -/
theorem needsFallback32_imp_needsFallback64 {T : ℤ → ℤ} {w q : ℤ}
    (h : needsFallback32 T w q) : needsFallback64 T w q :=
  PaperLib.FloatingPoint.needsFallback32_imp_needsFallback64 h

/-- The least significant 73 bits of `truncatedProduct128 t v` are all `1` bits if and only if
`(t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64`. -/
theorem truncatedProduct128_emod_two_pow_73_eq_iff (t v : ℤ) :
    truncatedProduct128 t v % 2 ^ 73 = 2 ^ 73 - 1 ↔ (t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64 :=
  PaperLib.FloatingPoint.truncatedProduct128_emod_two_pow_73_eq_iff t v

/-- If `(t * v) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64`, then the bottom 73 bits of `truncatedProduct128 t v`
cannot all be `1`. -/
theorem truncatedProduct128_emod_two_pow_73_ne_of_emod_lt {t v : ℤ}
    (h : (t * v) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64) :
    truncatedProduct128 t v % 2 ^ 73 ≠ 2 ^ 73 - 1 :=
  PaperLib.FloatingPoint.truncatedProduct128_emod_two_pow_73_ne_of_emod_lt h

/-- If `(t * v) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64`, then the bottom 102 bits of `truncatedProduct128 t v`
cannot all be `1`. -/
theorem truncatedProduct128_emod_two_pow_102_ne_of_emod_lt {t v : ℤ}
    (h : (t * v) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64) :
    truncatedProduct128 t v % 2 ^ 102 ≠ 2 ^ 102 - 1 :=
  PaperLib.FloatingPoint.truncatedProduct128_emod_two_pow_102_ne_of_emod_lt h

/-- Elimination criterion for 64-bit fallback: if `(T q * normalizeSignificand64 w) % 2 ^ 137`
is strictly below `2 ^ 137 - 2 ^ 64` whenever `q ∉ [-27, 55]`, then `¬ needsFallback64 T w q`. -/
theorem not_needsFallback64_of_emod_lt {T : ℤ → ℤ} {w q : ℤ}
    (h : ¬ (-27 ≤ q ∧ q ≤ 55) →
      (T q * normalizeSignificand64 w) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64) :
    ¬ needsFallback64 T w q :=
  PaperLib.FloatingPoint.not_needsFallback64_of_emod_lt h

/-- Elimination criterion for 32-bit fallback: if `(T q * normalizeSignificand64 w) % 2 ^ 137`
is strictly below `2 ^ 137 - 2 ^ 64` whenever `q ∉ [-27, 55]`, then `¬ needsFallback32 T w q`. -/
theorem not_needsFallback32_of_emod_lt {T : ℤ → ℤ} {w q : ℤ}
    (h : ¬ (-27 ≤ q ∧ q ≤ 55) →
      (T q * normalizeSignificand64 w) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64) :
    ¬ needsFallback32 T w q :=
  PaperLib.FloatingPoint.not_needsFallback32_of_emod_lt h

/-! ### Lemire's 128-Bit Power-of-Five Tables -/

/-- Definitional expansion of `powerFiveTop128`. -/
theorem powerFiveTop128_def (n : ℕ) :
    powerFiveTop128 n =
      if Nat.log2 (5 ^ n) ≤ 127 then
        5 ^ n * 2 ^ (127 - Nat.log2 (5 ^ n))
      else
        5 ^ n / 2 ^ (Nat.log2 (5 ^ n) - 127) :=
  PaperLib.FloatingPoint.powerFiveTop128_def n

/-- Lower bound `2 ^ 127 ≤ powerFiveTop128 n` for every `n : ℕ`. -/
theorem two_pow_127_le_powerFiveTop128 (n : ℕ) : 2 ^ 127 ≤ powerFiveTop128 n :=
  PaperLib.FloatingPoint.two_pow_127_le_powerFiveTop128 n

/-- Strict upper bound `powerFiveTop128 n < 2 ^ 128` for every `n : ℕ`. -/
theorem powerFiveTop128_lt_two_pow_128 (n : ℕ) : powerFiveTop128 n < 2 ^ 128 :=
  PaperLib.FloatingPoint.powerFiveTop128_lt_two_pow_128 n

/-- Definitional expansion of `lemireTableNat`. -/
theorem lemireTableNat_def (q : ℤ) :
    lemireTableNat q =
      if 0 ≤ q then powerFiveTop128 q.natAbs
      else 2 ^ (128 + Nat.log2 (5 ^ q.natAbs)) / 5 ^ q.natAbs + 1 :=
  PaperLib.FloatingPoint.lemireTableNat_def q

/-- Evaluation of `lemireTableNat q` for nonnegative exponents `0 ≤ q`. -/
theorem lemireTableNat_of_nonneg {q : ℤ} (hq : 0 ≤ q) :
    lemireTableNat q = powerFiveTop128 q.natAbs :=
  PaperLib.FloatingPoint.lemireTableNat_of_nonneg hq

/-- Evaluation of `lemireTableNat q` for negative exponents `q < 0`. -/
theorem lemireTableNat_of_neg {q : ℤ} (hq : q < 0) :
    lemireTableNat q = 2 ^ (128 + Nat.log2 (5 ^ q.natAbs)) / 5 ^ q.natAbs + 1 :=
  PaperLib.FloatingPoint.lemireTableNat_of_neg hq

/-- Definitional expansion of `lemireTable`. -/
theorem lemireTable_def (q : ℤ) : lemireTable q = (lemireTableNat q : ℤ) :=
  PaperLib.FloatingPoint.lemireTable_def q

/-- Cast identification `lemireTable q = (lemireTableNat q : ℤ)`. -/
theorem lemireTable_eq_natCast (q : ℤ) : lemireTable q = (lemireTableNat q : ℤ) :=
  PaperLib.FloatingPoint.lemireTable_eq_natCast q

/-- Lower bound `2 ^ 127 ≤ lemireTableNat q` for every `q : ℤ`. -/
theorem two_pow_127_le_lemireTableNat (q : ℤ) : 2 ^ 127 ≤ lemireTableNat q :=
  PaperLib.FloatingPoint.two_pow_127_le_lemireTableNat q

/-- Lower bound `2 ^ 127 ≤ lemireTable q` over `ℤ` for every `q : ℤ`. -/
theorem two_pow_127_le_lemireTable (q : ℤ) : 2 ^ 127 ≤ lemireTable q :=
  PaperLib.FloatingPoint.two_pow_127_le_lemireTable q

/-- Strict positivity `0 < lemireTableNat q` for every `q : ℤ`. -/
theorem lemireTableNat_pos (q : ℤ) : 0 < lemireTableNat q :=
  PaperLib.FloatingPoint.lemireTableNat_pos q

/-- Strict positivity `0 < lemireTable q` over `ℤ` for every `q : ℤ`. -/
theorem lemireTable_pos (q : ℤ) : 0 < lemireTable q :=
  PaperLib.FloatingPoint.lemireTable_pos q

/-- Equivalence `lemireTable q < 2 ^ 128 ↔ lemireTableNat q < 2 ^ 128`. -/
theorem lemireTable_lt_two_pow_128_iff (q : ℤ) :
    lemireTable q < 2 ^ 128 ↔ lemireTableNat q < 2 ^ 128 :=
  PaperLib.FloatingPoint.lemireTable_lt_two_pow_128_iff q

/-- Definitional expansion of `truncatedPowerFiveTableNat`. -/
theorem truncatedPowerFiveTableNat_def (q : ℤ) :
    truncatedPowerFiveTableNat q =
      if 0 ≤ q then powerFiveTop128 q.natAbs
      else 2 ^ (128 + Nat.log2 (5 ^ q.natAbs)) / 5 ^ q.natAbs :=
  PaperLib.FloatingPoint.truncatedPowerFiveTableNat_def q

/-- Evaluation of `truncatedPowerFiveTableNat q` for nonnegative exponents `0 ≤ q`. -/
theorem truncatedPowerFiveTableNat_of_nonneg {q : ℤ} (hq : 0 ≤ q) :
    truncatedPowerFiveTableNat q = powerFiveTop128 q.natAbs :=
  PaperLib.FloatingPoint.truncatedPowerFiveTableNat_of_nonneg hq

/-- Evaluation of `truncatedPowerFiveTableNat q` for negative exponents `q < 0`. -/
theorem truncatedPowerFiveTableNat_of_neg {q : ℤ} (hq : q < 0) :
    truncatedPowerFiveTableNat q = 2 ^ (128 + Nat.log2 (5 ^ q.natAbs)) / 5 ^ q.natAbs :=
  PaperLib.FloatingPoint.truncatedPowerFiveTableNat_of_neg hq

/-- Definitional expansion of `truncatedPowerFiveTable`. -/
theorem truncatedPowerFiveTable_def (q : ℤ) :
    truncatedPowerFiveTable q = (truncatedPowerFiveTableNat q : ℤ) :=
  PaperLib.FloatingPoint.truncatedPowerFiveTable_def q

/-- Cast identification `truncatedPowerFiveTable q = (truncatedPowerFiveTableNat q : ℤ)`. -/
theorem truncatedPowerFiveTable_eq_natCast (q : ℤ) :
    truncatedPowerFiveTable q = (truncatedPowerFiveTableNat q : ℤ) :=
  PaperLib.FloatingPoint.truncatedPowerFiveTable_eq_natCast q

/-- Lower bound `2 ^ 127 ≤ truncatedPowerFiveTableNat q` for every `q : ℤ`. -/
theorem two_pow_127_le_truncatedPowerFiveTableNat (q : ℤ) :
    2 ^ 127 ≤ truncatedPowerFiveTableNat q :=
  PaperLib.FloatingPoint.two_pow_127_le_truncatedPowerFiveTableNat q

/-- Strict upper bound `truncatedPowerFiveTableNat q < 2 ^ 128` for every `q : ℤ`. -/
theorem truncatedPowerFiveTableNat_lt_two_pow_128 (q : ℤ) :
    truncatedPowerFiveTableNat q < 2 ^ 128 :=
  PaperLib.FloatingPoint.truncatedPowerFiveTableNat_lt_two_pow_128 q

/-- Lower bound `2 ^ 127 ≤ truncatedPowerFiveTable q` over `ℤ` for every `q : ℤ`. -/
theorem two_pow_127_le_truncatedPowerFiveTable (q : ℤ) :
    2 ^ 127 ≤ truncatedPowerFiveTable q :=
  PaperLib.FloatingPoint.two_pow_127_le_truncatedPowerFiveTable q

/-- Strict upper bound `truncatedPowerFiveTable q < 2 ^ 128` over `ℤ` for every `q : ℤ`. -/
theorem truncatedPowerFiveTable_lt_two_pow_128 (q : ℤ) :
    truncatedPowerFiveTable q < 2 ^ 128 :=
  PaperLib.FloatingPoint.truncatedPowerFiveTable_lt_two_pow_128 q

/-- Strict positivity `0 < truncatedPowerFiveTableNat q` for every `q : ℤ`. -/
theorem truncatedPowerFiveTableNat_pos (q : ℤ) : 0 < truncatedPowerFiveTableNat q :=
  PaperLib.FloatingPoint.truncatedPowerFiveTableNat_pos q

/-- Strict positivity `0 < truncatedPowerFiveTable q` over `ℤ` for every `q : ℤ`. -/
theorem truncatedPowerFiveTable_pos (q : ℤ) : 0 < truncatedPowerFiveTable q :=
  PaperLib.FloatingPoint.truncatedPowerFiveTable_pos q

end Papers.arxiv_2212_06644

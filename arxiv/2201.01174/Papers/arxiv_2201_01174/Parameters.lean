module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mueller Graf, Daniel Lemire, "Binary
   Fuse Filters: Fast and Smaller Than Xor Filters", arXiv:2201.01174,
   https://arxiv.org/abs/2201.01174, DOI: https://doi.org/10.1145/3510449. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Instances.Nat
public import Papers.arxiv_2201_01174.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Fuse Filters: Table 1 Sizing Formulas, Rounding, Asymptotics, and Space Comparisons

This module formalizes Table 1 (, `main.tex`, lines 339–361), rounding up
to an integer number of power-of-two segments, asymptotic array-size ratios, and theoretical
space-overhead comparisons (`main.tex`, lines 128, 131, 136, 143, 254–256, 298–301, 462–464):

* `initialCapacity3`, `initialCapacity4`, `segmentLog3`, `segmentLog4`, `segmentLength3`,
  `segmentLength4`, `roundUpSegments`, `fuseConfig3`, and `fuseConfig4`: exact Table 1 formulas
  and rounded segmented configurations.
* `initialCapacity3_ge_floor`, `initialCapacity3_eq_of_ge`, `initialCapacity4_ge_floor`, and
  `initialCapacity4_eq_of_ge`: exact lower bounds and large-`n` simplifications from Table 1.
* `segmentLength3_bounds` and `segmentLength4_bounds`: power-law envelopes for the power-of-two
  segment lengths (`≈ 4.8 · n^{0.58}` and `≈ 0.7 · n^{0.65}`).
* `tendsto_arrayLength3_div`, `tendsto_arrayLength4_div`, `tendsto_segmentCount3_atTop`, and
  `tendsto_segmentCount4_atTop`: asymptotic convergence of rounded array sizes per key to `1.125`
  (3-wise) and `1.075` (4-wise) and divergence of the segment count (`arrayLength / segmentLength`).
* `fuse4_lt_xorPlus`, `space_overhead_ordering`, and `eightBit_asymptotic_bits_per_key`:
  theoretical space-usage comparisons against xor+, xor, and Bloom filters.
-/

public section

namespace Papers.arxiv_2201_01174

/-! ### Table 1 Sizing Formulas (`main.tex`, lines 339–361) -/

/-- Initial fingerprint array capacity formula for 3-wise binary fuse filters
(`main.tex`, Table 1, line 357):
`⌊(0.875 + 0.25 * max 1 (log (10^6) / log n)) * n⌋₊`. -/
noncomputable def initialCapacity3 (n : ℕ) : ℕ :=
  ⌊((0.875 : ℝ) + 0.25 * max 1 (Real.log (10 ^ 6 : ℝ) / Real.log n)) * n⌋₊

/-- Initial fingerprint array capacity formula for 4-wise binary fuse filters
(`main.tex`, Table 1, line 359):
`⌊(0.77 + 0.305 * max 1 (log (6 * 10^5) / log n)) * n⌋₊`. -/
noncomputable def initialCapacity4 (n : ℕ) : ℕ :=
  ⌊((0.77 : ℝ) + 0.305 * max 1 (Real.log (6 * 10 ^ 5 : ℝ) / Real.log n)) * n⌋₊

/-- Exponent of the power-of-two segment length for 3-wise binary fuse filters
(`main.tex`, Table 1, line 358): `⌊log_{3.33} n + 2.25⌋₊`. -/
noncomputable def segmentLog3 (n : ℕ) : ℕ :=
  ⌊Real.logb 3.33 n + 2.25⌋₊

/-- Exponent of the power-of-two segment length for 4-wise binary fuse filters
(`main.tex`, Table 1, line 359): `⌊log_{2.91} n - 0.5⌋₊` (using `Nat.floor`, which equals
`Int.floor` for all `n ≥ 2` and clamps the `n = 1` value `-0.5` to `0`). -/
noncomputable def segmentLog4 (n : ℕ) : ℕ :=
  ⌊Real.logb 2.91 n - 0.5⌋₊

/-- Power-of-two segment length for 3-wise binary fuse filters (`2 ^ segmentLog3 n`). -/
noncomputable def segmentLength3 (n : ℕ) : ℕ :=
  2 ^ segmentLog3 n

/-- Power-of-two segment length for 4-wise binary fuse filters (`2 ^ segmentLog4 n`). -/
noncomputable def segmentLength4 (n : ℕ) : ℕ :=
  2 ^ segmentLog4 n

/-- Number of segments obtained by rounding `cap` up to a multiple of `segLen` while ensuring at
least `arity` segments (`main.tex`, lines 340, 343). -/
@[expose] def roundUpSegments (arity cap segLen : ℕ) : ℕ :=
  max arity ((cap + segLen - 1) / segLen)

/-- Full Table 1 segmented configuration for a 3-wise binary fuse filter on `n` keys. -/
noncomputable def fuseConfig3 (n : ℕ) : FuseConfig where
  arity := 3
  segmentLog := segmentLog3 n
  segmentCount := roundUpSegments 3 (initialCapacity3 n) (segmentLength3 n)
  arity_pos := by omega
  arity_le_segmentCount := le_max_left 3 _

/-- Full Table 1 segmented configuration for a 4-wise binary fuse filter on `n` keys. -/
noncomputable def fuseConfig4 (n : ℕ) : FuseConfig where
  arity := 4
  segmentLog := segmentLog4 n
  segmentCount := roundUpSegments 4 (initialCapacity4 n) (segmentLength4 n)
  arity_pos := by omega
  arity_le_segmentCount := le_max_left 4 _

/-! ### Exact Bounds and Large-`n` Simplifications for Table 1 Capacities -/

/-- Table 1 inequality for 3-wise initial capacity: `initialCapacity3 n ≥ ⌊1.125 * n⌋₊` for all `n`
(`main.tex`, line 357). -/
theorem initialCapacity3_ge_floor (n : ℕ) :
    ⌊(1.125 : ℝ) * n⌋₊ ≤ initialCapacity3 n := by
  dsimp only [initialCapacity3]
  apply Nat.floor_mono
  have hmax : (1 : ℝ) ≤ max 1 (Real.log (10 ^ 6 : ℝ) / Real.log n) := le_max_left _ _
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- For `n ≥ 10 ^ 6`, the 3-wise initial capacity simplifies to exactly `⌊1.125 * n⌋₊`
(`main.tex`, lines 339, 357). -/
theorem initialCapacity3_eq_of_ge {n : ℕ} (hn : 10 ^ 6 ≤ n) :
    initialCapacity3 n = ⌊(1.125 : ℝ) * n⌋₊ := by
  dsimp only [initialCapacity3]
  have h10 : (1 : ℝ) < (10 ^ 6 : ℝ) := by norm_num
  have hle : (10 ^ 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogPos : 0 < Real.log (n : ℝ) := Real.log_pos (lt_of_lt_of_le h10 hle)
  have hlogLe : Real.log (10 ^ 6 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hle
  have hdiv : Real.log (10 ^ 6 : ℝ) / Real.log (n : ℝ) ≤ 1 := (div_le_one hlogPos).mpr hlogLe
  rw [max_eq_left hdiv]
  norm_num

/-- Table 1 inequality for 4-wise initial capacity: `initialCapacity4 n ≥ ⌊1.075 * n⌋₊` for all `n`
(`main.tex`, line 359). -/
theorem initialCapacity4_ge_floor (n : ℕ) :
    ⌊(1.075 : ℝ) * n⌋₊ ≤ initialCapacity4 n := by
  dsimp only [initialCapacity4]
  apply Nat.floor_mono
  have hmax : (1 : ℝ) ≤ max 1 (Real.log (6 * 10 ^ 5 : ℝ) / Real.log n) := le_max_left _ _
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- For `n ≥ 6 * 10 ^ 5`, the 4-wise initial capacity simplifies to exactly `⌊1.075 * n⌋₊`
(`main.tex`, lines 339, 359). -/
theorem initialCapacity4_eq_of_ge {n : ℕ} (hn : 6 * 10 ^ 5 ≤ n) :
    initialCapacity4 n = ⌊(1.075 : ℝ) * n⌋₊ := by
  dsimp only [initialCapacity4]
  have h6 : (1 : ℝ) < (6 * 10 ^ 5 : ℝ) := by norm_num
  have hle : (6 * 10 ^ 5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogPos : 0 < Real.log (n : ℝ) := Real.log_pos (lt_of_lt_of_le h6 hle)
  have hlogLe : Real.log (6 * 10 ^ 5 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hle
  have hdiv : Real.log (6 * 10 ^ 5 : ℝ) / Real.log (n : ℝ) ≤ 1 := (div_le_one hlogPos).mpr hlogLe
  rw [max_eq_left hdiv]
  norm_num

/-- For `n ≥ 10 ^ 6`, the 4-wise initial capacity is at most the 3-wise initial capacity. -/
theorem initialCapacity4_le_initialCapacity3_of_ge {n : ℕ} (hn : 10 ^ 6 ≤ n) :
    initialCapacity4 n ≤ initialCapacity3 n := by
  rw [initialCapacity3_eq_of_ge hn, initialCapacity4_eq_of_ge (by omega)]
  apply Nat.floor_mono
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-! ### Rounding-Up Overhead Properties (`main.tex`, lines 340, 343) -/

/-- Rounding up to a multiple of `segLen` yields an array of length at least `cap`. -/
theorem roundUpSegments_mul_ge (arity cap segLen : ℕ) (hseg : 0 < segLen) :
    cap ≤ roundUpSegments arity cap segLen * segLen := by
  dsimp only [roundUpSegments]
  have h1 : (cap + segLen - 1) / segLen ≤ max arity ((cap + segLen - 1) / segLen) :=
    le_max_right _ _
  have hdiv : cap ≤ ((cap + segLen - 1) / segLen) * segLen := by
    have hmod := Nat.div_add_mod (cap + segLen - 1) segLen
    have hlt := Nat.mod_lt (cap + segLen - 1) hseg
    rw [mul_comm] at hmod
    omega
  exact le_trans hdiv (Nat.mul_le_mul_right segLen h1)

/-- When `arity * segLen ≤ cap`, rounding up adds strictly fewer than `segLen` slots. -/
theorem roundUpSegments_mul_lt {arity cap segLen : ℕ} (hseg : 0 < segLen)
    (hmin : arity * segLen ≤ cap) :
    roundUpSegments arity cap segLen * segLen < cap + segLen := by
  dsimp only [roundUpSegments]
  have h1 : arity ≤ (cap + segLen - 1) / segLen := by
    rw [Nat.le_div_iff_mul_le hseg]
    omega
  rw [max_eq_right h1]
  have hle : ((cap + segLen - 1) / segLen) * segLen ≤ cap + segLen - 1 := by
    rw [mul_comm]
    exact Nat.mul_div_le (cap + segLen - 1) segLen
  omega

/-- The rounded 3-wise array length is at least `initialCapacity3 n` and divisible by
`segmentLength3 n`. -/
theorem fuseConfig3_arrayLength_ge (n : ℕ) :
    initialCapacity3 n ≤ (fuseConfig3 n).arrayLength :=
  roundUpSegments_mul_ge 3 (initialCapacity3 n) (segmentLength3 n) (Nat.two_pow_pos _)

/-- The rounded 4-wise array length is at least `initialCapacity4 n` and divisible by
`segmentLength4 n`. -/
theorem fuseConfig4_arrayLength_ge (n : ℕ) :
    initialCapacity4 n ≤ (fuseConfig4 n).arrayLength :=
  roundUpSegments_mul_ge 4 (initialCapacity4 n) (segmentLength4 n) (Nat.two_pow_pos _)

/-- Upper bound on rounded array length: `(fuseConfig3 n).arrayLength < initialCapacity3 n +
3 * segmentLength3 n + 1` (in fact `max (3 * L) (cap + L)`). -/
theorem roundUpSegments_mul_le_max (arity cap segLen : ℕ) :
    roundUpSegments arity cap segLen * segLen ≤ max (arity * segLen) (cap + segLen - 1) := by
  dsimp only [roundUpSegments]
  by_cases h : arity ≤ (cap + segLen - 1) / segLen
  · rw [max_eq_right h]
    have hle : ((cap + segLen - 1) / segLen) * segLen ≤ cap + segLen - 1 := by
      rw [mul_comm]
      exact Nat.mul_div_le (cap + segLen - 1) segLen
    exact le_trans hle (le_max_right _ _)
  · rw [max_eq_left (le_of_not_ge h)]
    exact le_max_left _ _

/-! ### Segment-Length Power-Law Bounds & Edge-Case Verification (`main.tex`, lines 358–359) -/

/-- Exact change-of-base identity: `2 ^ (log_b n + c) = 2 ^ c * n ^ (log 2 / log b)`. -/
private theorem two_rpow_logb_add {b c : ℝ} {n : ℕ} (hn : 0 < n) :
    (2 : ℝ) ^ (Real.logb b n + c) = (2 : ℝ) ^ c * (n : ℝ) ^ (Real.log 2 / Real.log b) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogb : Real.logb b (n : ℝ) = Real.log (n : ℝ) / Real.log b := rfl
  rw [Real.rpow_add h2, mul_comm ((2 : ℝ) ^ Real.logb b (n : ℝ))]
  congr 1
  rw [Real.rpow_def_of_pos h2, Real.rpow_def_of_pos hnR, hlogb]
  congr 1
  ring

/-- Power-law envelope for the 3-wise segment length (`main.tex`, Table 1, line 358):
for every `n ≥ 1`, `2^{1.25} · n^{log 2 / log 3.33} < segmentLength3 n ≤ 2^{2.25} · n^{log 2 /
log 3.33}`. -/
theorem segmentLength3_bounds {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (1.25 : ℝ) * (n : ℝ) ^ (Real.log 2 / Real.log 3.33) < (segmentLength3 n : ℝ) ∧
      (segmentLength3 n : ℝ) ≤ (2 : ℝ) ^ (2.25 : ℝ) * (n : ℝ) ^ (Real.log 2 / Real.log 3.33) := by
  have hb : (1 : ℝ) < 3.33 := by norm_num
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.logb 3.33 (n : ℝ) := Real.logb_nonneg hb hnR
  have hx_nn : 0 ≤ Real.logb 3.33 (n : ℝ) + 2.25 := by linarith
  have hfl_le : (segmentLog3 n : ℝ) ≤ Real.logb 3.33 (n : ℝ) + 2.25 :=
    Nat.floor_le hx_nn
  have hlt_fl : Real.logb 3.33 (n : ℝ) + 1.25 < (segmentLog3 n : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.logb 3.33 (n : ℝ) + 2.25)
    dsimp only [segmentLog3]
    linarith
  have hpowEq : ((segmentLength3 n : ℕ) : ℝ) = (2 : ℝ) ^ (segmentLog3 n : ℝ) := by
    dsimp only [segmentLength3]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  rw [hpowEq]
  constructor
  · rw [← two_rpow_logb_add (by omega : 0 < n)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt_fl
  · rw [← two_rpow_logb_add (by omega : 0 < n)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl_le

/-- Positivity of `log_{2.91} n - 0.5` for all `n ≥ 2` (`2 ^ 2 = 4 > 2.91`). -/
theorem logb_291_sub_half_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.logb 2.91 (n : ℝ) - 0.5 := by
  have hb : (1 : ℝ) < 2.91 := by norm_num
  have hlogb_pos : 0 < Real.log 2.91 := Real.log_pos hb
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : (2.91 : ℝ) < (n : ℝ) ^ (2 : ℕ) := by nlinarith
  have hlog : Real.log 2.91 < Real.log ((n : ℝ) ^ (2 : ℕ)) :=
    Real.log_lt_log (by positivity) hsq
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have hdiv : (0.5 : ℝ) < Real.log (n : ℝ) / Real.log 2.91 := by
    rw [lt_div_iff₀ hlogb_pos]
    linarith
  change 0 < Real.log (n : ℝ) / Real.log 2.91 - 0.5
  linarith

/-- Edge-case note (`main.tex`, Table 1, line 359): at `n = 1`, `log_{2.91} 1 - 0.5 = -0.5 < 0`
(so `Int.floor` gives `-1`, whereas `Nat.floor` clamps to `0` and yields `segmentLength4 1 = 1`).
For all `n ≥ 2`, `log_{2.91} n - 0.5 > 0`, so `Nat.floor` coincides with `Int.floor`. -/
theorem segmentLog4_one_edge :
    Real.logb 2.91 (1 : ℕ) - 0.5 = -0.5 ∧ segmentLength4 1 = 1 := by
  have hlog1 : Real.logb 2.91 ((1 : ℕ) : ℝ) = 0 := by simp
  refine ⟨by rw [hlog1]; norm_num, ?_⟩
  dsimp only [segmentLength4, segmentLog4]
  rw [hlog1]
  have hneg : (0 : ℝ) - 0.5 ≤ 0 := by norm_num
  rw [Nat.floor_eq_zero.mpr (by norm_num)]
  norm_num

/-- Power-law envelope for the 4-wise segment length (`main.tex`, Table 1, line 359):
for every `n ≥ 2`, `2^{-1.5} · n^{log 2 / log 2.91} < segmentLength4 n ≤ 2^{-0.5} · n^{log 2 /
log 2.91}`. -/
theorem segmentLength4_bounds {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ (-1.5 : ℝ) * (n : ℝ) ^ (Real.log 2 / Real.log 2.91) < (segmentLength4 n : ℝ) ∧
      (segmentLength4 n : ℝ) ≤ (2 : ℝ) ^ (-0.5 : ℝ) * (n : ℝ) ^ (Real.log 2 / Real.log 2.91) := by
  have hx_pos : 0 < Real.logb 2.91 (n : ℝ) - 0.5 := logb_291_sub_half_pos hn
  have hfl_le : (segmentLog4 n : ℝ) ≤ Real.logb 2.91 (n : ℝ) + (-0.5) := by
    have h := Nat.floor_le hx_pos.le
    dsimp only [segmentLog4]
    linarith
  have hlt_fl : Real.logb 2.91 (n : ℝ) + (-1.5) < (segmentLog4 n : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.logb 2.91 (n : ℝ) - 0.5)
    dsimp only [segmentLog4]
    linarith
  have hpowEq : ((segmentLength4 n : ℕ) : ℝ) = (2 : ℝ) ^ (segmentLog4 n : ℝ) := by
    dsimp only [segmentLength4]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  rw [hpowEq]
  constructor
  · rw [← two_rpow_logb_add (by omega : 0 < n)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt_fl
  · rw [← two_rpow_logb_add (by omega : 0 < n)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl_le

/-! ### Asymptotic Space Overhead & Segment-Count Divergence (`main.tex`, lines 298–301, 339) -/

/-- The 3-wise segment-length exponent `log 2 / log 3.33` is strictly less than `2 / 3 < 1`. -/
theorem exponent3_lt_two_thirds : Real.log 2 / Real.log 3.33 < 2 / 3 := by
  have hlogPos : 0 < Real.log 3.33 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlogPos]
  have hpow : (2 : ℝ) ^ (3 : ℕ) < (3.33 : ℝ) ^ (2 : ℕ) := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ (3 : ℕ)) < Real.log ((3.33 : ℝ) ^ (2 : ℕ)) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- The 4-wise segment-length exponent `log 2 / log 2.91` is strictly less than `2 / 3 < 1`. -/
theorem exponent4_lt_two_thirds : Real.log 2 / Real.log 2.91 < 2 / 3 := by
  have hlogPos : 0 < Real.log 2.91 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlogPos]
  have hpow : (2 : ℝ) ^ (3 : ℕ) < (2.91 : ℝ) ^ (2 : ℕ) := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ (3 : ℕ)) < Real.log ((2.91 : ℝ) ^ (2 : ℕ)) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Helper: `c * n ^ α / n → 0` for any `α < 1`. -/
private theorem tendsto_const_mul_rpow_div_nat_zero {c α : ℝ} (hα : α < 1) :
    Filter.Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ α / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hpowR : Filter.Tendsto (fun x : ℝ ↦ x ^ (α - 1)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).congr (fun x ↦ by rw [neg_sub])
  have hpowN : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α - 1)) Filter.atTop (nhds 0) :=
    hpowR.comp tendsto_natCast_atTop_atTop
  have hmul : Filter.Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (α - 1)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hpowN.const_mul c
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [mul_div_assoc, Real.rpow_sub hnPos, Real.rpow_one]

/-- The 3-wise segment-to-key ratio `segmentLength3 n / n → 0` as `n → ∞`. -/
theorem tendsto_segmentLength3_div_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (segmentLength3 n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto
      (fun n : ℕ ↦ (2 : ℝ) ^ (2.25 : ℝ) * (n : ℝ) ^ (Real.log 2 / Real.log 3.33) / (n : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_mul_rpow_div_nat_zero (lt_trans exponent3_lt_two_thirds (by norm_num))
  refine squeeze_zero' ?_ ?_ hupper
  · exact Filter.Eventually.of_forall fun n ↦ by positivity
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    exact div_le_div_of_nonneg_right (segmentLength3_bounds hn).2 (Nat.cast_nonneg n)

/-- The 4-wise segment-to-key ratio `segmentLength4 n / n → 0` as `n → ∞`. -/
theorem tendsto_segmentLength4_div_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (segmentLength4 n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto
      (fun n : ℕ ↦ (2 : ℝ) ^ (-0.5 : ℝ) * (n : ℝ) ^ (Real.log 2 / Real.log 2.91) / (n : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_mul_rpow_div_nat_zero (lt_trans exponent4_lt_two_thirds (by norm_num))
  refine squeeze_zero' ?_ ?_ hupper
  · exact Filter.Eventually.of_forall fun n ↦ by positivity
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    exact div_le_div_of_nonneg_right (segmentLength4_bounds hn).2 (Nat.cast_nonneg n)

/-- Helper: if `cap n = ⌊c * n⌋₊` eventually and `segLen n / n → 0`, then the rounded array length
per key tends to `c`. -/
private theorem tendsto_rounded_arrayLength_div {arity : ℕ} {c : ℝ} (hc : 0 < c)
    {cap segLen : ℕ → ℕ}
    (hsegPos : ∀ n, 0 < segLen n)
    (hcap : ∀ᶠ n in Filter.atTop, cap n = ⌊c * n⌋₊)
    (hseg : Filter.Tendsto (fun n : ℕ ↦ (segLen n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((roundUpSegments arity (cap n) (segLen n) * segLen n : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds c) := by
  have hlow : Filter.Tendsto (fun n : ℕ ↦ (⌊c * n⌋₊ : ℝ) / (n : ℝ)) Filter.atTop (nhds c) :=
    (tendsto_nat_floor_mul_div_atTop hc.le).comp tendsto_natCast_atTop_atTop
  have hhigh : Filter.Tendsto
      (fun n : ℕ ↦ (⌊c * n⌋₊ : ℝ) / (n : ℝ) + (segLen n : ℝ) / (n : ℝ))
      Filter.atTop (nhds c) := by
    simpa only [add_zero] using hlow.add hseg
  -- Eventually `arity * segLen n ≤ cap n` because `arity * segLen n / n → 0 < c`.
  have hmulSeg : Filter.Tendsto
      (fun n : ℕ ↦ (arity : ℝ) * ((segLen n : ℝ) / (n : ℝ))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hseg.const_mul (arity : ℝ)
  have hevLt : ∀ᶠ n in Filter.atTop,
      (arity : ℝ) * ((segLen n : ℝ) / (n : ℝ)) < (⌊c * n⌋₊ : ℝ) / (n : ℝ) := by
    have hdiff : Filter.Tendsto
        (fun n : ℕ ↦ (⌊c * n⌋₊ : ℝ) / (n : ℝ) - (arity : ℝ) * ((segLen n : ℝ) / (n : ℝ)))
        Filter.atTop (nhds c) := by
      simpa only [sub_zero] using hlow.sub hmulSeg
    filter_upwards [hdiff.eventually (Ioi_mem_nhds hc)] with n hn
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [hcap] with n hn
    rw [← hn]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast roundUpSegments_mul_ge arity (cap n) (segLen n) (hsegPos n))
      (Nat.cast_nonneg n)
  · filter_upwards [hcap, hevLt, Filter.eventually_ge_atTop (1 : ℕ)] with n hcapn hlt hn1
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hminR : (arity : ℝ) * (segLen n : ℝ) ≤ (⌊c * n⌋₊ : ℝ) := by
      have h1 : (arity : ℝ) * (segLen n : ℝ) / (n : ℝ) ≤ (⌊c * n⌋₊ : ℝ) / (n : ℝ) := by
        simpa only [mul_div_assoc] using hlt.le
      exact (div_le_div_iff_of_pos_right hnPos).mp h1
    have hmin : arity * segLen n ≤ cap n := by
      rw [hcapn]
      exact_mod_cast hminR
    have hup := roundUpSegments_mul_lt (hsegPos n) hmin
    have hupR : ((roundUpSegments arity (cap n) (segLen n) * segLen n : ℕ) : ℝ) ≤
        (⌊c * n⌋₊ : ℝ) + (segLen n : ℝ) := by
      rw [← hcapn]
      exact_mod_cast hup.le
    rw [← add_div]
    exact div_le_div_of_nonneg_right hupR (Nat.cast_nonneg n)

/-- **Asymptotic Space Ratio for 3-Wise Binary Fuse Filters** (`main.tex`, lines 339, 357):
the rounded fingerprint array size per key `(fuseConfig3 n).arrayLength / n` converges to `1.125`
as `n → ∞`. -/
theorem tendsto_arrayLength3_div :
    Filter.Tendsto (fun n : ℕ ↦ ((fuseConfig3 n).arrayLength : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1.125) := by
  refine tendsto_rounded_arrayLength_div (arity := 3) (c := 1.125) (by norm_num)
    (fun n ↦ Nat.two_pow_pos (segmentLog3 n)) ?_ tendsto_segmentLength3_div_atTop
  filter_upwards [Filter.eventually_ge_atTop (10 ^ 6)] with n hn
  exact initialCapacity3_eq_of_ge hn

/-- **Asymptotic Space Ratio for 4-Wise Binary Fuse Filters** (`main.tex`, lines 339, 359):
the rounded fingerprint array size per key `(fuseConfig4 n).arrayLength / n` converges to `1.075`
as `n → ∞`. -/
theorem tendsto_arrayLength4_div :
    Filter.Tendsto (fun n : ℕ ↦ ((fuseConfig4 n).arrayLength : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1.075) := by
  refine tendsto_rounded_arrayLength_div (arity := 4) (c := 1.075) (by norm_num)
    (fun n ↦ Nat.two_pow_pos (segmentLog4 n)) ?_ tendsto_segmentLength4_div_atTop
  filter_upwards [Filter.eventually_ge_atTop (6 * 10 ^ 5)] with n hn
  exact initialCapacity4_eq_of_ge hn

/-- Helper: divergence of segment count `arrayLength / segmentLength → ∞` whenever
`arrayLength / n → c > 0` and `segmentLength / n → 0`. -/
private theorem tendsto_segmentCount_atTop_of_limits {cfg : ℕ → FuseConfig} {c : ℝ} (hc : 0 < c)
    (harr : Filter.Tendsto (fun n : ℕ ↦ ((cfg n).arrayLength : ℝ) / (n : ℝ))
      Filter.atTop (nhds c))
    (hseg : Filter.Tendsto (fun n : ℕ ↦ ((cfg n).segmentLength : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ (cfg n).segmentCount) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hpos : 0 < c / (2 * ((M : ℝ) + 1)) := by positivity
  have hevArr := harr.eventually (Ioi_mem_nhds (by linarith : c / 2 < c))
  have hevSeg := hseg.eventually (Iio_mem_nhds hpos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hevArr.and (hevSeg.and (Filter.eventually_ge_atTop (1 : ℕ))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨ha, hs, hn1⟩ := hN n hn
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsegPos : (0 : ℝ) < ((cfg n).segmentLength : ℝ) :=
    Nat.cast_pos.mpr (cfg n).segmentLength_pos
  have ha' : (c / 2) * (n : ℝ) < ((cfg n).arrayLength : ℝ) := (lt_div_iff₀ hnPos).mp ha
  have hs' : ((cfg n).segmentLength : ℝ) < (c / (2 * ((M : ℝ) + 1))) * (n : ℝ) :=
    (div_lt_iff₀ hnPos).mp hs
  have hprod : ((cfg n).arrayLength : ℝ) =
      ((cfg n).segmentCount : ℝ) * ((cfg n).segmentLength : ℝ) := by
    rw [FuseConfig.arrayLength_eq_mul]
    push_cast
    rfl
  have hM1Pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hstep : ((M : ℝ) + 1) * ((cfg n).segmentLength : ℝ) < ((cfg n).arrayLength : ℝ) := by
    have hmul : ((M : ℝ) + 1) * ((cfg n).segmentLength : ℝ) <
        ((M : ℝ) + 1) * ((c / (2 * ((M : ℝ) + 1))) * (n : ℝ)) :=
      mul_lt_mul_of_pos_left hs' hM1Pos
    have hsimp : ((M : ℝ) + 1) * ((c / (2 * ((M : ℝ) + 1))) * (n : ℝ)) = (c / 2) * (n : ℝ) := by
      field_simp [hM1Pos.ne']
    linarith
  rw [hprod] at hstep
  have hcnt : (M : ℝ) + 1 < ((cfg n).segmentCount : ℝ) := lt_of_mul_lt_mul_right hstep hsegPos.le
  have hcnt' : (M : ℝ) ≤ ((cfg n).segmentCount : ℝ) := by linarith
  exact_mod_cast hcnt'

/-- The ratio of array size to segment size (`(fuseConfig3 n).segmentCount`) grows without bound
as `n → ∞` (`main.tex`, Figure 2, lines 290, 298–301). -/
theorem tendsto_segmentCount3_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (fuseConfig3 n).segmentCount) Filter.atTop Filter.atTop :=
  tendsto_segmentCount_atTop_of_limits (by norm_num) tendsto_arrayLength3_div
    tendsto_segmentLength3_div_atTop

/-- The ratio of array size to segment size (`(fuseConfig4 n).segmentCount`) grows without bound
as `n → ∞` (`main.tex`, Figure 2, lines 290, 298–301). -/
theorem tendsto_segmentCount4_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (fuseConfig4 n).segmentCount) Filter.atTop Filter.atTop :=
  tendsto_segmentCount_atTop_of_limits (by norm_num) tendsto_arrayLength4_div
    tendsto_segmentLength4_div_atTop

/-! ### Theoretical Space Comparisons (`main.tex`, lines 128, 131, 136, 143, 254–256, 462–464) -/

/-- **4-Wise Binary Fuse vs. Xor+ Space Comparison** (`main.tex`, lines 254–256):
for every false-positive rate `ε ∈ (0, 1]`, the asymptotic 4-wise binary fuse storage
`1.075 * log₂(1 / ε)` bits/key is strictly smaller than xor+ storage
`1.0824 * log₂(1 / ε) + 0.5125` bits/key. -/
theorem fuse4_lt_xorPlus {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1.075 * Real.logb 2 (1 / ε) < 1.0824 * Real.logb 2 (1 / ε) + 0.5125 := by
  have hge1 : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1
  have hlog : 0 ≤ Real.logb 2 (1 / ε) := Real.logb_nonneg (by norm_num) hge1
  linarith

/-- **Theoretical Space-Overhead Ordering** (`main.tex`, lines 128, 131, 136, 143, 255):
for every `ε ∈ (0, 1)`, theoretical bits per key strictly increase from the information-theoretic
lower bound `log₂(1 / ε)` through 4-wise binary fuse (`1.075`), 3-wise binary fuse (`1.125`),
xor (`1.23`), and Bloom (`1.44`). -/
theorem space_overhead_ordering {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.logb 2 (1 / ε) < 1.075 * Real.logb 2 (1 / ε) ∧
      1.075 * Real.logb 2 (1 / ε) < 1.125 * Real.logb 2 (1 / ε) ∧
      1.125 * Real.logb 2 (1 / ε) < 1.23 * Real.logb 2 (1 / ε) ∧
      1.23 * Real.logb 2 (1 / ε) < 1.44 * Real.logb 2 (1 / ε) := by
  have hgt1 : 1 < 1 / ε := (one_lt_div hε0).mpr hε1
  have hlog : 0 < Real.logb 2 (1 / ε) := Real.logb_pos (by norm_num) hgt1
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Exact asymptotic 8-bit (`ε = 1 / 2 ^ 8`) storage figures (`main.tex`, line 464):
`9` bits/key (3-wise binary fuse), `8.6` bits/key (4-wise binary fuse), and `9.84` bits/key
(xor filter). -/
theorem eightBit_asymptotic_bits_per_key :
    1.125 * Real.logb 2 (1 / (1 / (2 ^ 8 : ℝ))) = 9 ∧
      1.075 * Real.logb 2 (1 / (1 / (2 ^ 8 : ℝ))) = 8.6 ∧
      1.23 * Real.logb 2 (1 / (1 / (2 ^ 8 : ℝ))) = 9.84 := by
  have hlog : Real.logb 2 (1 / (1 / (2 ^ 8 : ℝ))) = 8 := by
    rw [one_div_one_div, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [hlog]
  norm_num

/-- Formalization-note witness for the display expression at `main.tex`, line 462:
wrapping `⌊·⌋` around the per-key factor `0.875 + 0.25 * max 1 (log_n 10^6)` evaluates to `1`
at `n = 10 ^ 6` (rather than `1.125`), whereas dividing the Table 1 array size by `n` yields
`(initialCapacity3 (10 ^ 6) : ℝ) / 10 ^ 6 = 1.125`. -/
theorem line462_per_key_floor_note :
    ⌊(0.875 : ℝ) + 0.25 * max 1 (Real.logb (10 ^ 6 : ℝ) (10 ^ 6 : ℝ))⌋₊ = 1 ∧
      (initialCapacity3 (10 ^ 6) : ℝ) / (10 ^ 6 : ℝ) = 1.125 := by
  have hlogself : Real.logb (10 ^ 6 : ℝ) (10 ^ 6 : ℝ) = 1 :=
    Real.logb_self_eq_one (by norm_num)
  constructor
  · rw [hlogself, max_self]
    have h1 : (0.875 : ℝ) + 0.25 * 1 = 1.125 := by norm_num
    rw [h1]
    exact Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  · rw [initialCapacity3_eq_of_ge le_rfl]
    have hmul : (1.125 : ℝ) * ((10 ^ 6 : ℕ) : ℝ) = (1125000 : ℕ) := by norm_num
    rw [hmul, Nat.floor_natCast]
    norm_num

end Papers.arxiv_2201_01174

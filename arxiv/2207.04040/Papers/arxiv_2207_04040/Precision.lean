module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Can Gültekin, Frans M. J. Willems,
   Alex Alvarado, "Log-CCDM: Distribution Matching via Multiplication-free Arithmetic Coding",
   arXiv:2207.04040 (v1), https://arxiv.org/abs/2207.04040, DOI:
   https://doi.org/10.1109/ISIT50566.2022.9834834. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04040.Algorithm

import Mathlib.Tactic

/-!
# Section IV-B: Storage Complexity and `(log M + log N)`-bit Arithmetic Precision

This module formalizes Section IV-B of Gültekin, Willems, and Alvarado, *Log-CCDM: Distribution
Matching via Multiplication-free Arithmetic Coding* (`arXiv:2207.04040v1`), under standard Lean
axioms:

1. **LUT storage complexity (lines 744–750)**: defines `logExpLUTStorageBits`,
   `lgTableEntryBitsApprox`, `logCCDMStorageBits`, and `logCCDMStorageKB`, proves that for
   `2 * S ≤ M` with `M = 2 ^ bM` every fundamental entry `F(1), ..., F(S)` is an integer in
   `[1, 2 ^ bM - 1]` fitting in `log₂ M` bits, proves that for `S = 2 ^ a` and `N = 2 ^ bN`
   every entry of `Lg⁺(1..N)` and `Lg⁻(1..N)` is bounded by `S * bN < 2 ^ (a + ⌊log₂ bN⌋ + 1)`
   bits, and establishes storage monotonicity and the `M → 2 * M` storage shift law.
2. **Dynamic-range ratio bound (eq. (20))**: proves
   `1 / N ≤ n₀ / (n₀ + n₁) ≤ F(s_{n,0}) / F(s_n)` whenever `1 ≤ n₀` and `n₀ + n₁ ≤ N`.
3. **Theorem 1 and Remark 1 (`logCCDMStep_minuend_lt_N_mul_subtrahend`,
   `logCCDM_subtraction_bitPrecision`)**: proves that at every subtraction step `I_n - F(s_{n,0})`
   of Algorithm 2 with `0 ≤ I₀ < F(s₀)`, the subtrahend is at most `N` times smaller than the
   minuend (`I_n < N * F(s_{n,0})`), and that under the exact `bM`-bit LUT condition `F(1) < M`
   (with `M = 2 ^ bM` and `N = 2 ^ bN`; in particular whenever `2 * S ≤ M` or when `S = 2 ^ a`,
   `M = 2 ^ bM`, and `S < M`), both the shifted minuend register `⌊I_n * 2 ^ d⌋₊` and the `bM`-bit
   LUT mantissa `mant` fit strictly within `bM + bN = log₂ M + log₂ N` bits, leaving an unshifted
   fractional tail in `[0, 1) * 2 ^ (-d)`.

## Main declarations

* `Papers.«arxiv-2207.04040».logExpLUTStorageBits`,
  `Papers.«arxiv-2207.04040».lgTableEntryBitsApprox`,
  `Papers.«arxiv-2207.04040».logCCDMStorageBits`,
  `Papers.«arxiv-2207.04040».logCCDMStorageKB`,
  `Papers.«arxiv-2207.04040».logCCDMArithPrecisionBits`.
* `Papers.«arxiv-2207.04040».logExpLUT_mem_Ico_one_of_lt`,
  `Papers.«arxiv-2207.04040».logExpLUT_mem_Ico_one_of_two_mul_le`,
  `Papers.«arxiv-2207.04040».lgPlus_le_mul_of_pow_two`,
  `Papers.«arxiv-2207.04040».lgPlus_lt_two_pow_bitWidth`,
  `Papers.«arxiv-2207.04040».logCCDMStorageBits_mono_S`,
  `Papers.«arxiv-2207.04040».logCCDMStorageBits_mono_M`,
  `Papers.«arxiv-2207.04040».logCCDMStorageBits_two_mul_M`.
* `Papers.«arxiv-2207.04040».logExpLUT_candZero_ge_div`,
  `Papers.«arxiv-2207.04040».eq20_logExpLUT_candZero_ratio`,
  `Papers.«arxiv-2207.04040».logCCDMStep_minuend_lt_N_mul_subtrahend`,
  `Papers.«arxiv-2207.04040».logCCDM_subtraction_bitPrecision`,
  `Papers.«arxiv-2207.04040».logCCDM_subtraction_bitPrecision_of_pow_two`,
  `Papers.«arxiv-2207.04040».logCCDM_subtraction_bitPrecision_witness`.

## Source correspondence

* `Main_logCCDM_CamRead.tex` (`arXiv:2207.04040v1`):
  * Section IV-B, lines 744–753: `logExpLUTStorageBits`,
    `lgTableEntryBitsApprox`, `logCCDMStorageBits`, `logExpLUT_mem_Ico_one_of_two_mul_le`,
    `lgPlus_le_mul_of_pow_two`, `lgPlus_lt_two_pow_bitWidth`.
  * Section IV-B, eq. (20) (lines 791–794) and Theorem 1 (lines 786–798), Remark 1
    (lines 803–808): `logExpLUT_candZero_ge_div`, `eq20_logExpLUT_candZero_ratio`,
    `logCCDMStep_minuend_lt_N_mul_subtrahend`, `logCCDM_subtraction_bitPrecision`.
  * Section IV-C (lines 850–854): `logCCDMStorageBits_mono_S`, `logCCDMStorageBits_mono_M`,
    `logCCDMStorageBits_two_mul_M`.
-/

public section

namespace Papers.arxiv_2207_04040

section StorageComplexity

/-- Bit storage `S * log₂ M` of the `S`-entry exponential lookup table `F(1), ..., F(S)`. -/
noncomputable def logExpLUTStorageBits (S M : ℕ) : ℝ :=
  (S : ℝ) * Real.logb 2 M

/-- Definitional unfolding of `logExpLUTStorageBits`. -/
lemma logExpLUTStorageBits_def (S M : ℕ) :
    logExpLUTStorageBits S M = (S : ℝ) * Real.logb 2 M := by
  rfl

/-- Approximate bit width `log₂ S + log₂ (log₂ N)` per entry of `Lg⁺` and `Lg⁻`. -/
noncomputable def lgTableEntryBitsApprox (S N : ℕ) : ℝ :=
  Real.logb 2 S + Real.logb 2 (Real.logb 2 N)

/-- Definitional unfolding of `lgTableEntryBitsApprox`. -/
lemma lgTableEntryBitsApprox_def (S N : ℕ) :
    lgTableEntryBitsApprox S N = Real.logb 2 S + Real.logb 2 (Real.logb 2 N) := by
  rfl

/-- Total LUT storage complexity `S * log₂ M + 2 * N * (log₂ S + log₂ (log₂ N))` bits
(Section IV-B, line 744). -/
noncomputable def logCCDMStorageBits (S M N : ℕ) : ℝ :=
  logExpLUTStorageBits S M + 2 * (N : ℝ) * lgTableEntryBitsApprox S N

/-- Definitional unfolding of `logCCDMStorageBits`. -/
lemma logCCDMStorageBits_def (S M N : ℕ) :
    logCCDMStorageBits S M N =
      (S : ℝ) * Real.logb 2 M + 2 * (N : ℝ) * (Real.logb 2 S + Real.logb 2 (Real.logb 2 N)) := by
  rfl

/-- LUT storage complexity in decimal kilobytes (`1 kB = 1000 bytes = 8000 bits`, as in Section
IV-C lines 839 and 852). -/
noncomputable def logCCDMStorageKB (S M N : ℕ) : ℝ :=
  logCCDMStorageBits S M N / 8000

/-- Definitional unfolding of `logCCDMStorageKB`. -/
lemma logCCDMStorageKB_def (S M N : ℕ) :
    logCCDMStorageKB S M N = logCCDMStorageBits S M N / 8000 := by
  rfl

/-- Arithmetic precision `log₂ M + log₂ N` bits for `I_n - F(s_{n,0})` (Theorem 1). -/
noncomputable def logCCDMArithPrecisionBits (M N : ℕ) : ℝ :=
  Real.logb 2 M + Real.logb 2 N

/-- Definitional unfolding of `logCCDMArithPrecisionBits`. -/
lemma logCCDMArithPrecisionBits_def (M N : ℕ) :
    logCCDMArithPrecisionBits M N = Real.logb 2 M + Real.logb 2 N := by
  rfl

/-- When `M = 2 ^ bM`, `logExpLUTStorageBits S M = S * bM`. -/
lemma logExpLUTStorageBits_pow_two (S bM : ℕ) :
    logExpLUTStorageBits S (2 ^ bM) = ((S * bM : ℕ) : ℝ) := by
  rw [logExpLUTStorageBits_def, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, Nat.cast_mul]

/-- When `M = 2 ^ bM` and `N = 2 ^ bN`, `logCCDMArithPrecisionBits M N = bM + bN`. -/
lemma logCCDMArithPrecisionBits_pow_two (bM bN : ℕ) :
    logCCDMArithPrecisionBits (2 ^ bM) (2 ^ bN) = ((bM + bN : ℕ) : ℝ) := by
  rw [logCCDMArithPrecisionBits_def, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    mul_one, mul_one, Nat.cast_add]

/-- Every fundamental LUT entry `F(s)` for `1 ≤ s ≤ S` is an integer `c` satisfying `1 ≤ c < M`
whenever `0 < S`, `0 < M`, and `logExpLUT S M 1 < M` (the exact sharp condition for every entry
`F(1), ..., F(S)` to fit strictly in `log₂ M` bits). -/
theorem logExpLUT_mem_Ico_one_of_lt {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    (hF1 : logExpLUT S M 1 < M) {s : ℕ} (hs1 : 1 ≤ s) (hsS : s ≤ S) :
    ∃ c : ℕ, 1 ≤ c ∧ c < M ∧ logExpLUT S M (s : ℤ) = (c : ℝ) := by
  let c : ℕ := Nat.ceil ((M : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / (S : ℝ)))
  refine ⟨c, Nat.ceil_pos.mpr (by positivity), ?_, ?_⟩
  · have hlt : logExpLUT S M (s : ℤ) < (M : ℝ) :=
      (logExpLUT_lt_iff hS).mpr hF1 (s : ℤ) (by exact_mod_cast hs1) (by exact_mod_cast hsS)
    rw [logExpLUT_eq_of_mem_Icc hS hM (by exact_mod_cast hs1) (by exact_mod_cast hsS),
      Int.cast_natCast] at hlt
    dsimp only [c]
    exact_mod_cast hlt
  · rw [logExpLUT_eq_of_mem_Icc hS hM (by exact_mod_cast hs1) (by exact_mod_cast hsS),
      Int.cast_natCast]

/-- Every fundamental LUT entry `F(s)` for `1 ≤ s ≤ S` is an integer `c` satisfying `1 ≤ c < M`
whenever `0 < S` and `2 * S ≤ M` (in particular fitting strictly in `bM` bits when `M = 2 ^ bM`). -/
theorem logExpLUT_mem_Ico_one_of_two_mul_le {S M : ℕ} (hS : 0 < S) (hSM : 2 * S ≤ M)
    {s : ℕ} (hs1 : 1 ≤ s) (hsS : s ≤ S) :
    ∃ c : ℕ, 1 ≤ c ∧ c < M ∧ logExpLUT S M (s : ℤ) = (c : ℝ) :=
  logExpLUT_mem_Ico_one_of_lt hS (by omega) (logExpLUT_one_lt_of_two_mul_le hS hSM) hs1 hsS

/-- When `N = 2 ^ bN`, every logarithmic LUT entry `Lg⁻(n) ≤ Lg⁺(n)` for `1 ≤ n ≤ N` is at most
`S * bN`. -/
theorem lgPlus_le_mul_of_pow_two (S M : ℕ) {N bN : ℕ} (hN : N = 2 ^ bN) {n : ℕ} (hn : n ≤ N) :
    lgMinus S M n ≤ lgPlus S M n ∧ lgPlus S M n ≤ S * bN := by
  refine ⟨lgMinus_le_lgPlus S M n, ?_⟩
  have hclog : Nat.clog 2 n ≤ bN := by
    calc Nat.clog 2 n ≤ Nat.clog 2 (2 ^ bN) := Nat.clog_mono_right 2 (hN ▸ hn)
      _ = bN := Nat.clog_pow 2 bN (by decide)
  exact (lgPlus_le_mul_clog S M n).trans (Nat.mul_le_mul_left S hclog)

/-- Rigorous bit-width bound for the `Lg⁺` and `Lg⁻` tables: when `S = 2 ^ a` and `N = 2 ^ bN`,
every entry for `n ≤ N` is strictly less than `2 ^ (a + Nat.log 2 bN + 1)`, so each entry fits
in `log₂ S + ⌊log₂ (log₂ N)⌋ + 1` bits. -/
theorem lgPlus_lt_two_pow_bitWidth {S N a bN M : ℕ} (hS : S = 2 ^ a) (hN : N = 2 ^ bN)
    {n : ℕ} (hn : n ≤ N) :
    lgMinus S M n ≤ lgPlus S M n ∧ lgPlus S M n < 2 ^ (a + (Nat.log 2 bN + 1)) := by
  have hle := lgPlus_le_mul_of_pow_two S M hN hn
  refine ⟨hle.1, hle.2.trans_lt ?_⟩
  have hbN_lt : bN < 2 ^ (Nat.log 2 bN + 1) := Nat.lt_pow_succ_log_self (by decide) bN
  rw [hS, pow_add]
  exact Nat.mul_lt_mul_of_pos_left hbN_lt (by positivity)

/-- Monotonicity of `logCCDMStorageBits` in `S` for `0 < S₁ ≤ S₂` and `1 ≤ M`. -/
theorem logCCDMStorageBits_mono_S {S₁ S₂ M N : ℕ} (hS1 : 0 < S₁) (hS : S₁ ≤ S₂) (hM : 1 ≤ M) :
    logCCDMStorageBits S₁ M N ≤ logCCDMStorageBits S₂ M N := by
  rw [logCCDMStorageBits_def, logCCDMStorageBits_def]
  have hS1_pos : (0 : ℝ) < S₁ := Nat.cast_pos.mpr hS1
  have hS_le : (S₁ : ℝ) ≤ S₂ := by exact_mod_cast hS
  have hlogM_nonneg : 0 ≤ Real.logb 2 M :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hM)
  have hlogS_le : Real.logb 2 S₁ ≤ Real.logb 2 S₂ :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hS1_pos hS_le
  nlinarith [show (0 : ℝ) ≤ 2 * (N : ℝ) by positivity]

/-- Monotonicity of `logCCDMStorageBits` in `M` for `0 < M₁ ≤ M₂`. -/
theorem logCCDMStorageBits_mono_M (S : ℕ) {M₁ M₂ : ℕ} (hM1 : 0 < M₁) (hM : M₁ ≤ M₂) (N : ℕ) :
    logCCDMStorageBits S M₁ N ≤ logCCDMStorageBits S M₂ N := by
  rw [logCCDMStorageBits_def, logCCDMStorageBits_def]
  have hlogM_le : Real.logb 2 M₁ ≤ Real.logb 2 M₂ :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr hM1)
      (by exact_mod_cast hM)
  nlinarith [show (0 : ℝ) ≤ (S : ℝ) by positivity]

/-- Doubling `M` increases `logCCDMStorageBits S M N` by exactly `S` bits (independently of `N`),
explaining why increasing `M` at fixed `S` improves rate at negligible storage cost (Section IV-C,
lines 850–854). -/
theorem logCCDMStorageBits_two_mul_M (S : ℕ) {M : ℕ} (hM : 0 < M) (N : ℕ) :
    logCCDMStorageBits S (2 * M) N = logCCDMStorageBits S M N + (S : ℝ) := by
  rw [logCCDMStorageBits_def, logCCDMStorageBits_def, Nat.cast_mul, Nat.cast_ofNat,
    Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (Nat.cast_pos.mpr hM).ne',
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

end StorageComplexity

section Equation20AndTheorem1

/-- Generalized eq. (16)/(20) branch lower bound for any state `st` with `1 ≤ st.remZero`
(including the boundary case `st.remOne = 0`):
`(st.remZero / (st.remZero + st.remOne)) * F(st.expIdx) ≤ F(logCCDMCandZero S M st)`. -/
theorem logExpLUT_candZero_ge_div (S M : ℕ) (st : LogCCDMState) (hz : 1 ≤ st.remZero) :
    ((st.remZero : ℝ) / ((st.remZero + st.remOne : ℕ) : ℝ)) * logExpLUT S M st.expIdx ≤
      logExpLUT S M (logCCDMCandZero S M st) := by
  rcases Nat.eq_zero_or_pos st.remOne with ho0 | ho_pos
  · rw [ho0, add_zero, div_self (Nat.cast_ne_zero.mpr (by omega)), one_mul]
    refine logExpLUT_antitone S M ?_
    rw [logCCDMCandZero_def, ho0, add_zero]
    have hle := lgMinus_le_lgPlus S M st.remZero
    omega
  · have hrep := logRepresentability_lemma S M hz ho_pos st.expIdx
    simpa only [logCCDMCandZero_def, Nat.cast_add] using hrep.2.1

/-- Equation (20): whenever `0 < S`, `0 < M`, `1 ≤ st.remZero`, and `st.remZero + st.remOne ≤ N`,
`1 / N ≤ st.remZero / (st.remZero + st.remOne) ≤ F(s_{n,0}) / F(s_n)`. -/
theorem eq20_logExpLUT_candZero_ratio {S M N : ℕ} (hS : 0 < S) (hM : 0 < M)
    (st : LogCCDMState) (hz : 1 ≤ st.remZero) (hN : st.remZero + st.remOne ≤ N) :
    (1 / (N : ℝ)) ≤ (st.remZero : ℝ) / ((st.remZero + st.remOne : ℕ) : ℝ) ∧
    ((st.remZero : ℝ) / ((st.remZero + st.remOne : ℕ) : ℝ)) ≤
      logExpLUT S M (logCCDMCandZero S M st) / logExpLUT S M st.expIdx := by
  have hrem_pos : (0 : ℝ) < ((st.remZero + st.remOne : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hF_pos : 0 < logExpLUT S M st.expIdx := logExpLUT_pos hS hM st.expIdx
  refine ⟨?_, ?_⟩
  · calc (1 / (N : ℝ)) ≤ 1 / ((st.remZero + st.remOne : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hrem_pos (by exact_mod_cast hN)
      _ ≤ (st.remZero : ℝ) / ((st.remZero + st.remOne : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hz) hrem_pos.le
  · exact (le_div_iff₀ hF_pos).mpr (logExpLUT_candZero_ge_div S M st hz)

/-- Theorem 1 dynamic-range bound: along any trajectory of Algorithm 2 with `0 ≤ I₀ < F(s₀)`,
whenever step `t < n₀ + n₁` executes the subtraction `I_t - F(s_{t,0})` (`st.remZero ≠ 0` and
`F(s_{t,0}) ≤ st.residual`), the subtrahend `F(s_{t,0})` is positive, at most `st.residual`, and
strictly greater than `st.residual / (n₀ + n₁)` (`st.residual < (n₀ + n₁) * F(s_{t,0})`). -/
theorem logCCDMStep_minuend_lt_N_mul_subtrahend {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    (n₀ n₁ : ℕ) (s₀ : ℤ) {I₀ : ℝ} (hI0_nonneg : 0 ≤ I₀) (hI0_lt : I₀ < logExpLUT S M s₀)
    {t : ℕ} (ht : t < n₀ + n₁)
    (hz : (logCCDMState S M n₀ n₁ s₀ I₀ t).remZero ≠ 0)
    (hbranch : logExpLUT S M (logCCDMCandZero S M (logCCDMState S M n₀ n₁ s₀ I₀ t)) ≤
      (logCCDMState S M n₀ n₁ s₀ I₀ t).residual) :
    let st := logCCDMState S M n₀ n₁ s₀ I₀ t
    let thr := logExpLUT S M (logCCDMCandZero S M st)
    0 < thr ∧ thr ≤ st.residual ∧ st.residual < ((n₀ + n₁ : ℕ) : ℝ) * thr ∧
    1 ≤ st.residual / thr ∧ st.residual / thr < ((n₀ + n₁ : ℕ) : ℝ) := by
  intro st thr
  obtain ⟨hsum, _, _, hI0_t, hIF_t, _, _, _, _, _⟩ :=
    logCCDMState_invariant S M n₀ n₁ s₀ hI0_nonneg hI0_lt t (by omega)
  have hz1 : 1 ≤ st.remZero := Nat.pos_of_ne_zero hz
  have hrem_le : st.remZero + st.remOne ≤ n₀ + n₁ := by
    rw [hsum]; exact Nat.sub_le (n₀ + n₁) t
  have h20 := eq20_logExpLUT_candZero_ratio hS hM st hz1 hrem_le
  have hF_pos : 0 < logExpLUT S M st.expIdx := logExpLUT_pos hS hM st.expIdx
  have hthr_pos : 0 < thr := logExpLUT_pos hS hM (logCCDMCandZero S M st)
  have hN_pos : (0 : ℝ) < ((n₀ + n₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n₀ + n₁)
  have hdiv_le : logExpLUT S M st.expIdx / ((n₀ + n₁ : ℕ) : ℝ) ≤ thr := by
    have hmul := mul_le_mul_of_nonneg_right (h20.1.trans h20.2) hF_pos.le
    have hid1 : (1 / ((n₀ + n₁ : ℕ) : ℝ)) * logExpLUT S M st.expIdx =
        logExpLUT S M st.expIdx / ((n₀ + n₁ : ℕ) : ℝ) := by ring
    have hid2 : (thr / logExpLUT S M st.expIdx) * logExpLUT S M st.expIdx = thr :=
      div_mul_cancel₀ thr hF_pos.ne'
    rw [hid1, hid2] at hmul
    exact hmul
  have hN_thr : st.residual < ((n₀ + n₁ : ℕ) : ℝ) * thr := by
    have h1 : st.residual / ((n₀ + n₁ : ℕ) : ℝ) < logExpLUT S M st.expIdx / ((n₀ + n₁ : ℕ) : ℝ) :=
      div_lt_div_of_pos_right hIF_t hN_pos
    exact (div_lt_iff₀' hN_pos).mp (h1.trans_le hdiv_le)
  refine ⟨hthr_pos, hbranch, hN_thr, (one_le_div hthr_pos).mpr hbranch,
    (div_lt_iff₀ hthr_pos).mpr hN_thr⟩

/-- Binary fixed-point `(log₂ M + log₂ N)`-bit register precision theorem (Theorem 1 & Remark 1):
assume `0 < S`, `F(1) < M` (the exact sharp condition for all LUT entries `F(1..S)` to fit in
`log₂ M` bits), `M = 2 ^ bM`, `n₀ + n₁ = 2 ^ bN`, and `0 ≤ I₀ < F(s₀)`.
At any step `t < n₀ + n₁` with `st.remZero ≠ 0`, decomposing `s0 = logCCDMCandZero S M st` as
`r + d * S` (`1 ≤ r ≤ S`) writes `F(s0) = mant * 2 ^ (-d)` with a `bM`-bit LUT integer
`1 ≤ mant < 2 ^ bM`. When the subtraction branch `F(s0) ≤ st.residual` triggers:
1. The shifted minuend register `regI := ⌊st.residual * 2 ^ d⌋₊` satisfies
   `1 ≤ mant ≤ regI < 2 ^ (bM + bN)`, so both minuend register and subtrahend fit strictly within
   `bM + bN = log₂ M + log₂ N` bits.
2. The updated residual `st.residual - F(s0)` equals `((regI - mant : ℕ) : ℝ) * 2 ^ (-d)` plus
   the unshifted lower tail `(st.residual * 2 ^ d - regI) * 2 ^ (-d)` with tail in `[0, 1)`. -/
theorem logCCDM_subtraction_bitPrecision {S M bM bN n₀ n₁ : ℕ}
    (hS : 0 < S) (hF1 : logExpLUT S M 1 < M) (hM_pow : M = 2 ^ bM) (hN_pow : n₀ + n₁ = 2 ^ bN)
    (s₀ : ℤ) {I₀ : ℝ} (hI0_nonneg : 0 ≤ I₀) (hI0_lt : I₀ < logExpLUT S M s₀)
    {t : ℕ} (ht : t < n₀ + n₁)
    (hz : (logCCDMState S M n₀ n₁ s₀ I₀ t).remZero ≠ 0)
    (hbranch : logExpLUT S M (logCCDMCandZero S M (logCCDMState S M n₀ n₁ s₀ I₀ t)) ≤
      (logCCDMState S M n₀ n₁ s₀ I₀ t).residual) :
    let st := logCCDMState S M n₀ n₁ s₀ I₀ t
    let s0 := logCCDMCandZero S M st
    let d : ℤ := (s0 - 1) / (S : ℤ)
    let r : ℤ := (s0 - 1) % (S : ℤ) + 1
    let mant : ℕ := Nat.ceil ((M : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / (S : ℝ)))
    let regI : ℕ := Nat.floor (st.residual * (2 : ℝ) ^ d)
    let tail : ℝ := st.residual * (2 : ℝ) ^ d - (regI : ℝ)
    1 ≤ mant ∧ mant < 2 ^ bM ∧
    logExpLUT S M s0 = (mant : ℝ) * (2 : ℝ) ^ (-d) ∧
    mant ≤ regI ∧ regI < 2 ^ (bM + bN) ∧
    0 ≤ tail ∧ tail < 1 ∧
    st.residual - logExpLUT S M s0 =
      ((regI - mant : ℕ) : ℝ) * (2 : ℝ) ^ (-d) + tail * (2 : ℝ) ^ (-d) := by
  intro st s0 d r mant regI tail
  have hM : 0 < M := hM_pow ▸ Nat.two_pow_pos bM
  obtain ⟨hr1, hrS, hrs⟩ := int_decomp_Icc hS s0
  have hF_eq : logExpLUT S M s0 = (mant : ℝ) * (2 : ℝ) ^ (-d) := by
    simpa only [d, r, mant] using logExpLUT_eq_of_decomp hS hM hr1 hrS hrs
  have hr_nat : ∃ rN : ℕ, (rN : ℤ) = r ∧ 1 ≤ rN ∧ rN ≤ S := by
    refine ⟨r.toNat, Int.toNat_of_nonneg (by omega), by omega, by omega⟩
  obtain ⟨rN, hrN_eq, hrN1, hrNS⟩ := hr_nat
  obtain ⟨c, hc1, hcM, hFr⟩ := logExpLUT_mem_Ico_one_of_lt hS hM hF1 hrN1 hrNS
  have hmant_eq_c : mant = c := by
    have hFr_eq : logExpLUT S M (rN : ℤ) = (mant : ℝ) := by
      rw [logExpLUT_eq_of_mem_Icc hS hM (by exact_mod_cast hrN1) (by exact_mod_cast hrNS),
        hrN_eq]
    exact_mod_cast hFr_eq.symm.trans hFr
  have hmant1 : 1 ≤ mant := hmant_eq_c ▸ hc1
  have hmant_lt : mant < 2 ^ bM := hM_pow ▸ (hmant_eq_c ▸ hcM)
  have hpowd_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hpowd_cancel : (2 : ℝ) ^ (-d) * (2 : ℝ) ^ d = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
  have hinv_cancel : (2 : ℝ) ^ d * (2 : ℝ) ^ (-d) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  have hI_nonneg : 0 ≤ st.residual * (2 : ℝ) ^ d :=
    mul_nonneg (logCCDMState_invariant S M n₀ n₁ s₀ hI0_nonneg hI0_lt t (by omega)).2.2.2.1
      hpowd_pos.le
  have hmant_le_mul : (mant : ℝ) ≤ st.residual * (2 : ℝ) ^ d := by
    have hmul := mul_le_mul_of_nonneg_right (hF_eq ▸ hbranch) hpowd_pos.le
    rwa [mul_assoc, hpowd_cancel, mul_one] at hmul
  have hmant_le_reg : mant ≤ regI := Nat.le_floor hmant_le_mul
  have hdyn := logCCDMStep_minuend_lt_N_mul_subtrahend hS hM n₀ n₁ s₀ hI0_nonneg hI0_lt
    ht hz hbranch
  dsimp only at hdyn
  have hreg_lt : regI < 2 ^ (bM + bN) := by
    have hmul_lt : st.residual * (2 : ℝ) ^ d <
        (((n₀ + n₁ : ℕ) : ℝ) * logExpLUT S M s0) * (2 : ℝ) ^ d :=
      mul_lt_mul_of_pos_right hdyn.2.2.1 hpowd_pos
    have hbound : (((n₀ + n₁ : ℕ) : ℝ) * logExpLUT S M s0) * (2 : ℝ) ^ d <
        ((2 ^ (bM + bN) : ℕ) : ℝ) := by
      rw [hF_eq, hN_pow, show (((2 ^ bN : ℕ) : ℝ) * ((mant : ℝ) * (2 : ℝ) ^ (-d))) * (2 : ℝ) ^ d =
        ((2 ^ bN * mant : ℕ) : ℝ) by
          push_cast; rw [mul_assoc, mul_assoc _ ((2 : ℝ) ^ (-d)), hpowd_cancel, mul_one]]
      have hprod_lt : 2 ^ bN * mant < 2 ^ (bM + bN) := by
        rw [pow_add, mul_comm (2 ^ bM)]
        exact Nat.mul_lt_mul_of_pos_left hmant_lt (by positivity)
      exact_mod_cast hprod_lt
    have hfloor_lt : (regI : ℝ) < ((2 ^ (bM + bN) : ℕ) : ℝ) :=
      (Nat.floor_le hI_nonneg).trans_lt (hmul_lt.trans hbound)
    exact_mod_cast hfloor_lt
  have htail0 : 0 ≤ tail := sub_nonneg.mpr (Nat.floor_le hI_nonneg)
  have htail1 : tail < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  have hdecomp : st.residual - logExpLUT S M s0 =
      ((regI - mant : ℕ) : ℝ) * (2 : ℝ) ^ (-d) + tail * (2 : ℝ) ^ (-d) := by
    rw [Nat.cast_sub hmant_le_reg, hF_eq]
    dsimp only [tail]
    calc st.residual - (mant : ℝ) * (2 : ℝ) ^ (-d)
        = (st.residual * ((2 : ℝ) ^ d * (2 : ℝ) ^ (-d))) - (mant : ℝ) * (2 : ℝ) ^ (-d) := by
          rw [hinv_cancel, mul_one]
      _ = ((regI : ℝ) - (mant : ℝ)) * (2 : ℝ) ^ (-d) +
            (st.residual * (2 : ℝ) ^ d - (regI : ℝ)) * (2 : ℝ) ^ (-d) := by ring
  exact ⟨hmant1, hmant_lt, hF_eq, hmant_le_reg, hreg_lt, htail0, htail1, hdecomp⟩

/-- Corollary of `logCCDM_subtraction_bitPrecision` under the paper's stated `S < M` condition
when both `S = 2 ^ a` and `M = 2 ^ bM` are powers of two (Theorem 1 & Section III-A). -/
theorem logCCDM_subtraction_bitPrecision_of_pow_two {S M a bM bN n₀ n₁ : ℕ}
    (hS_pow : S = 2 ^ a) (hM_pow : M = 2 ^ bM) (hSM : S < M) (hN_pow : n₀ + n₁ = 2 ^ bN)
    (s₀ : ℤ) {I₀ : ℝ} (hI0_nonneg : 0 ≤ I₀) (hI0_lt : I₀ < logExpLUT S M s₀)
    {t : ℕ} (ht : t < n₀ + n₁)
    (hz : (logCCDMState S M n₀ n₁ s₀ I₀ t).remZero ≠ 0)
    (hbranch : logExpLUT S M (logCCDMCandZero S M (logCCDMState S M n₀ n₁ s₀ I₀ t)) ≤
      (logCCDMState S M n₀ n₁ s₀ I₀ t).residual) :
    let st := logCCDMState S M n₀ n₁ s₀ I₀ t
    let s0 := logCCDMCandZero S M st
    let d : ℤ := (s0 - 1) / (S : ℤ)
    let r : ℤ := (s0 - 1) % (S : ℤ) + 1
    let mant : ℕ := Nat.ceil ((M : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / (S : ℝ)))
    let regI : ℕ := Nat.floor (st.residual * (2 : ℝ) ^ d)
    let tail : ℝ := st.residual * (2 : ℝ) ^ d - (regI : ℝ)
    1 ≤ mant ∧ mant < 2 ^ bM ∧
    logExpLUT S M s0 = (mant : ℝ) * (2 : ℝ) ^ (-d) ∧
    mant ≤ regI ∧ regI < 2 ^ (bM + bN) ∧
    0 ≤ tail ∧ tail < 1 ∧
    st.residual - logExpLUT S M s0 =
      ((regI - mant : ℕ) : ℝ) * (2 : ℝ) ^ (-d) + tail * (2 : ℝ) ^ (-d) :=
  logCCDM_subtraction_bitPrecision (hS_pow ▸ Nat.two_pow_pos a)
    (logExpLUT_one_lt_of_pow_two_lt hS_pow hM_pow hSM)
    hM_pow hN_pow s₀ hI0_nonneg hI0_lt ht hz hbranch

/-- Concrete non-vacuity witness for `logCCDM_subtraction_bitPrecision`: on `(S, M) = (16, 32)`
(`bM = 5`), composition `[2, 2]` (`N = 4 = 2 ^ 2`, `bN = 2`), `s₀ = 1`, `I₀ = 25`, and step
`t = 0`, all hypotheses hold simultaneously (`s0 = 17`, `F(s0) = 31 * 2 ^ (-1) ≤ 25`), yielding
the `(5 + 2)`-bit register subtraction `50 - 31 = 19` with zero fractional tail. -/
theorem logCCDM_subtraction_bitPrecision_witness :
    let st := logCCDMState 16 32 2 2 1 (25 : ℝ) 0
    let s0 := logCCDMCandZero 16 32 st
    0 < 16 ∧ 2 * 16 ≤ 32 ∧ 32 = 2 ^ 5 ∧ 2 + 2 = 2 ^ 2 ∧
    (0 : ℝ) ≤ 25 ∧ (25 : ℝ) < logExpLUT 16 32 1 ∧
    st.remZero ≠ 0 ∧ logExpLUT 16 32 s0 ≤ st.residual ∧
    s0 = 17 ∧
    logExpLUT 16 32 s0 = 31 * (2 : ℝ) ^ (-(1 : ℤ)) ∧
    Nat.floor (st.residual * (2 : ℝ) ^ ((s0 - 1) / (16 : ℤ))) = 50 ∧
    31 ≤ 50 ∧ 50 < 2 ^ (5 + 2) ∧
    st.residual - logExpLUT 16 32 s0 = ((50 - 31 : ℕ) : ℝ) * (2 : ℝ) ^ (-(1 : ℤ)) := by
  intro st s0
  have htab := figure3_lut16_32_table
  have hF1 : logExpLUT 16 32 1 = 31 := htab.2.1
  have hF1_lt : logExpLUT 16 32 1 < (32 : ℕ) := by rw [hF1]; norm_num
  have hlgp2 : lgPlus 16 32 2 = 16 := htab.2.2.2.2.1
  have hlgm4 : lgMinus 16 32 4 = 32 := htab.2.2.2.2.2.2.2.2.2.1
  have hst : st = { remZero := 2, remOne := 2, expIdx := 1, residual := 25, base := 0 } :=
    logCCDMState_zero 16 32 2 2 1 25
  have hs0 : s0 = 17 := by
    rw [show s0 = logCCDMCandZero 16 32 st from rfl, logCCDMCandZero_def, hst]
    dsimp only
    rw [hlgp2, show (2 + 2 : ℕ) = 4 from rfl, hlgm4]
    norm_num
  have hFs0 : logExpLUT 16 32 s0 = 31 * (2 : ℝ) ^ (-(1 : ℤ)) := by
    rw [hs0, show (17 : ℤ) = 1 + (1 : ℤ) * (16 : ℕ) from rfl, logExpLUT_add_mul, hF1, mul_comm]
  have hI0_nonneg : (0 : ℝ) ≤ 25 := by norm_num
  have hI0_lt : (25 : ℝ) < logExpLUT 16 32 1 := by rw [hF1]; norm_num
  have hrem0 : st.remZero ≠ 0 := by rw [hst]; decide
  have hbranch : logExpLUT 16 32 s0 ≤ st.residual := by rw [hFs0, hst]; norm_num
  set d : ℤ := (s0 - 1) / (16 : ℤ)
  set r : ℤ := (s0 - 1) % (16 : ℤ) + 1
  set mant : ℕ := Nat.ceil ((32 : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / (16 : ℝ)))
  set regI : ℕ := Nat.floor (st.residual * (2 : ℝ) ^ d)
  set tail : ℝ := st.residual * (2 : ℝ) ^ d - (regI : ℝ)
  have hd : d = 1 := by simp only [d, hs0]; norm_num
  have hmul50 : st.residual * (2 : ℝ) ^ d = ((50 : ℕ) : ℝ) := by rw [hst, hd]; norm_num
  have hreg50 : regI = 50 := by simp only [regI, hmul50, Nat.floor_natCast]
  have htail0 : tail = 0 := by simp only [tail, hmul50, hreg50, sub_self]
  have hprec :
      1 ≤ mant ∧ mant < 2 ^ 5 ∧
      logExpLUT 16 32 s0 = (mant : ℝ) * (2 : ℝ) ^ (-d) ∧
      mant ≤ regI ∧ regI < 2 ^ (5 + 2) ∧
      0 ≤ tail ∧ tail < 1 ∧
      st.residual - logExpLUT 16 32 s0 =
        ((regI - mant : ℕ) : ℝ) * (2 : ℝ) ^ (-d) + tail * (2 : ℝ) ^ (-d) := by
    simpa only [Nat.cast_ofNat] using logCCDM_subtraction_bitPrecision
      (S := 16) (M := 32) (bM := 5) (bN := 2) (n₀ := 2) (n₁ := 2)
      (by decide) hF1_lt (by decide) (by decide)
      1 hI0_nonneg hI0_lt (t := 0) (by decide) hrem0 hbranch
  obtain ⟨_, _, hF_mant, hmant_le_reg, hreg_lt, _, _, hdecomp⟩ := hprec
  have hmant31 : mant = 31 := by
    rw [hd, hFs0] at hF_mant
    exact_mod_cast mul_right_cancel₀ (by positivity : (2 : ℝ) ^ (-(1 : ℤ)) ≠ 0) hF_mant.symm
  rw [hmant31, hreg50] at hmant_le_reg
  rw [hreg50] at hreg_lt
  rw [hmant31, hreg50, htail0, hd, zero_mul, add_zero] at hdecomp
  exact ⟨by decide, by decide, by decide, by decide, hI0_nonneg, hI0_lt, hrem0, hbranch,
    hs0, hFs0, hreg50, hmant_le_reg, hreg_lt, hdecomp⟩

end Equation20AndTheorem1

end Papers.arxiv_2207_04040

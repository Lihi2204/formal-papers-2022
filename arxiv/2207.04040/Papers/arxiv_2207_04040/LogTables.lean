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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic

/-!
# Section III-A & III-B: Log-CCDM Lookup Tables and Representability (Lemma 1)

This module formalizes the exponential and logarithmic lookup tables (`F`, `Lg⁺`, `Lg⁻`) of
Section III-A and the representability theorem (Lemma 1) of Section III-B in Gültekin, Willems,
and Alvarado, *Log-CCDM: Distribution Matching via Multiplication-free Arithmetic Coding*
(`arXiv:2207.04040v1`), under standard Lean axioms:

1. **Exponential lookup table (`logExpLUT`, eq. (4))**: decomposes `s - 1 = d * S + (r - 1)` with
   `1 ≤ r ≤ S` and defines `F(s) = ⌈M * 2 ^ (-r / S)⌉ * 2 ^ (-d)`. Proves strict positivity,
   exact shift periodicity `F(s + k * S) = 2 ^ (-k) * F(s)` (line 419), global antitonicity,
   storage-bound characterization `(∀ s ∈ [1, S], F(s) < M) ↔ F(1) < M`, and the sufficient
   condition `2 * S ≤ M → F(1) < M` (along with the boundary counterexample `(S, M) = (6, 8)`
   refuting the paper's weaker claim `S < M → F(s) < M`).
2. **Bounding logarithmic lookup tables (`lgPlus`, `lgMinus`, eqs. (7)–(8))**: defines the
   worst-case multiplicative shift tables over `s ∈ {1, ..., S}` and proves well-definedness,
   `lgPlus S M 1 = lgMinus S M 1 = 0`, `lgPlus S M 2 = lgMinus S M 2 = S`, doubling laws
   `lgPlus S M (2 * n) = lgPlus S M n + S` and `lgMinus S M (2 * n) = lgMinus S M n + S`,
   ordering `lgMinus S M n ≤ lgPlus S M n ≤ S * Nat.clog 2 n`, and the exact multiplicative
   bounds `n * F(s) ≤ F(s - Lg⁺(n))` (eq. (13)) and `F(s) / n ≤ F(s + Lg⁻(n))` (eq. (14)).
3. **Representability Lemma (Section III-B, Lemma 1, eqs. (12), (15)–(16))**: proves the
   individual branch lower bounds `n₁ / (n₀ + n₁) * F(s) ≤ F(s - Lg⁺(n₁) + Lg⁻(n₀ + n₁))` and
   `n₀ / (n₀ + n₁) * F(s) ≤ F(s - Lg⁺(n₀) + Lg⁻(n₀ + n₁))`, and their sum
   `F(s) ≤ F(s - Lg⁺(n₁) + Lg⁻(n₀ + n₁)) + F(s - Lg⁺(n₀) + Lg⁻(n₀ + n₁))`.
4. **Figure 3 verification (`(S, M) = (16, 32)`)**: verifies the exact LUT values `F(1..16)`,
   `Lg⁺(1..3)`, `Lg⁻(1..5)`, and all remaining TikZ discrepancy points `Lg⁻(n)` for
   `n ∈ {8, 9, 10, 16, 18, 19, 20, 32}` matching Figure 3.

## Main declarations

* `Papers.«arxiv-2207.04040».logExpLUT`, `Papers.«arxiv-2207.04040».logExpLUT_def`,
  `Papers.«arxiv-2207.04040».logExpLUT_eq_of_mem_Icc`, `Papers.«arxiv-2207.04040».logExpLUT_pos`,
  `Papers.«arxiv-2207.04040».logExpLUT_nonneg`, `Papers.«arxiv-2207.04040».logExpLUT_add_mul`,
  `Papers.«arxiv-2207.04040».logExpLUT_antitone`, `Papers.«arxiv-2207.04040».logExpLUT_lt_iff`,
  `Papers.«arxiv-2207.04040».logExpLUT_one_lt_of_two_mul_le`,
  `Papers.«arxiv-2207.04040».logExpLUT_one_lt_of_pow_two_lt`.
* `Papers.«arxiv-2207.04040».lgPlus`, `Papers.«arxiv-2207.04040».lgPlus_def`,
  `Papers.«arxiv-2207.04040».lgMinus`, `Papers.«arxiv-2207.04040».lgMinus_def`,
  `Papers.«arxiv-2207.04040».lgPlus_le_mul_clog`, `Papers.«arxiv-2207.04040».lgPlus_one`,
  `Papers.«arxiv-2207.04040».lgMinus_one`, `Papers.«arxiv-2207.04040».lgPlus_two`,
  `Papers.«arxiv-2207.04040».lgMinus_two`, `Papers.«arxiv-2207.04040».lgPlus_two_mul`,
  `Papers.«arxiv-2207.04040».lgMinus_two_mul`, `Papers.«arxiv-2207.04040».lgMinus_le_lgPlus`,
  `Papers.«arxiv-2207.04040».mul_logExpLUT_le_of_lgPlus`,
  `Papers.«arxiv-2207.04040».div_logExpLUT_le_of_lgMinus`.
* `Papers.«arxiv-2207.04040».logRepresentability_branch`,
  `Papers.«arxiv-2207.04040».logRepresentability_lemma`.
* `Papers.«arxiv-2207.04040».figure3_lut16_32_table`,
  `Papers.«arxiv-2207.04040».figure3_lut16_32_lgMinus_tikz_discrepancies`,
  `Papers.«arxiv-2207.04040».erratum_S_lt_M_counterexample`.

## Source correspondence

* `Main_logCCDM_CamRead.tex` (`arXiv:2207.04040v1`):
  * Section III-A, eqs. (4), (7), (8), and Figure 3: `logExpLUT`, `lgPlus`, `lgMinus`,
    `logExpLUT_add_mul`, `logExpLUT_antitone`, `logExpLUT_lt_iff`,
    `logExpLUT_one_lt_of_two_mul_le`, `figure3_lut16_32_table`,
    `figure3_lut16_32_lgMinus_tikz_discrepancies`.
  * Section III-B, Lemma 1 (lines 696–717), eqs. (12)–(16):
    `mul_logExpLUT_le_of_lgPlus`, `div_logExpLUT_le_of_lgMinus`, `logRepresentability_branch`,
    `logRepresentability_lemma`.
-/

public section

namespace Papers.arxiv_2207_04040

section LogExpLUT

/-- Exponential lookup table `F_{S, M}(s)` of equation (4): for `S, M ≥ 1`, decomposes
`s - 1 = d * S + (r - 1)` with `1 ≤ r ≤ S` and returns `⌈M * 2 ^ (-r / S)⌉ * 2 ^ (-d)`, and
returns `0` when `S = 0` or `M = 0`. -/
noncomputable def logExpLUT (S M : ℕ) (s : ℤ) : ℝ :=
  if 0 < S ∧ 0 < M then
    let d : ℤ := (s - 1) / (S : ℤ)
    let r : ℤ := (s - 1) % (S : ℤ) + 1
    (Nat.ceil ((M : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / (S : ℝ))) : ℝ) * (2 : ℝ) ^ (-d)
  else 0

/-- Definitional unfolding of `logExpLUT`. -/
lemma logExpLUT_def (S M : ℕ) (s : ℤ) :
    logExpLUT S M s =
      if 0 < S ∧ 0 < M then
        (Nat.ceil ((M : ℝ) * (2 : ℝ) ^ (-(((s - 1) % (S : ℤ) + 1 : ℤ) : ℝ) / (S : ℝ))) : ℝ) *
          (2 : ℝ) ^ (-((s - 1) / (S : ℤ)))
      else 0 := by
  rfl

/-- Canonical division-with-remainder decomposition of `s : ℤ` into `r + d * S` with `1 ≤ r ≤ S`. -/
lemma int_decomp_Icc {S : ℕ} (hS : 0 < S) (s : ℤ) :
    1 ≤ (s - 1) % (S : ℤ) + 1 ∧ (s - 1) % (S : ℤ) + 1 ≤ S ∧
    ((s - 1) % (S : ℤ) + 1) + ((s - 1) / (S : ℤ)) * S = s := by
  have hS_pos : (0 : ℤ) < S := Int.natCast_pos.mpr hS
  have hmod0 : 0 ≤ (s - 1) % (S : ℤ) := Int.emod_nonneg (s - 1) hS_pos.ne'
  have hmodS : (s - 1) % (S : ℤ) < S := Int.emod_lt_of_pos (s - 1) hS_pos
  have hdiv := Int.mul_ediv_add_emod (s - 1) S
  exact ⟨by omega, by omega, by linear_combination hdiv⟩

/-- Evaluation of `logExpLUT` from any decomposition `s = r + d * S` with `1 ≤ r ≤ S`. -/
lemma logExpLUT_eq_of_decomp {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    {s r d : ℤ} (hr1 : 1 ≤ r) (hrS : r ≤ S) (hrs : r + d * S = s) :
    logExpLUT S M s =
      (Nat.ceil ((M : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / (S : ℝ))) : ℝ) * (2 : ℝ) ^ (-d) := by
  have hS_pos : (0 : ℤ) < S := Int.natCast_pos.mpr hS
  have hs1 : s - 1 = (r - 1) + (S : ℤ) * d := by linear_combination -hrs
  have hdiv : (s - 1) / (S : ℤ) = d := by
    rw [hs1, Int.add_mul_ediv_left (r - 1) d hS_pos.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  have hmod : (s - 1) % (S : ℤ) + 1 = r := by
    rw [hs1, Int.add_mul_emod_self_left (r - 1) S d, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  rw [logExpLUT_def, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hS, hM⟩ hn), hdiv, hmod]

/-- On the fundamental period `1 ≤ s ≤ S`, `logExpLUT S M s` simplifies to `⌈M * 2 ^ (-s / S)⌉`. -/
lemma logExpLUT_eq_of_mem_Icc {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    {s : ℤ} (hs1 : 1 ≤ s) (hsS : s ≤ S) :
    logExpLUT S M s = (Nat.ceil ((M : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / (S : ℝ))) : ℝ) := by
  rw [logExpLUT_eq_of_decomp hS hM hs1 hsS (d := 0) (by ring)]
  simp only [neg_zero, zpow_zero, mul_one]

/-- `logExpLUT S M s` is strictly positive for all `S, M ≥ 1` and `s : ℤ`. -/
lemma logExpLUT_pos {S M : ℕ} (hS : 0 < S) (hM : 0 < M) (s : ℤ) :
    0 < logExpLUT S M s := by
  rw [logExpLUT_def, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hS, hM⟩ hn)]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hceil := Nat.ceil_pos.mpr (by positivity :
    0 < (M : ℝ) * (2 : ℝ) ^ (-(((s - 1) % (S : ℤ) + 1 : ℤ) : ℝ) / (S : ℝ)))
  exact mul_pos (Nat.cast_pos.mpr hceil) (by positivity)

/-- `logExpLUT S M s` is always nonnegative. -/
lemma logExpLUT_nonneg (S M : ℕ) (s : ℤ) : 0 ≤ logExpLUT S M s := by
  by_cases h : 0 < S ∧ 0 < M
  · exact (logExpLUT_pos h.1 h.2 s).le
  · rw [logExpLUT_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]

/-- Shift periodicity: adding `k * S` to the index multiplies `logExpLUT S M s` by `2 ^ (-k)`. -/
lemma logExpLUT_add_mul (S M : ℕ) (s k : ℤ) :
    logExpLUT S M (s + k * S) = (2 : ℝ) ^ (-k) * logExpLUT S M s := by
  by_cases h : 0 < S ∧ 0 < M
  · obtain ⟨hS, hM⟩ := h
    obtain ⟨hr1, hrS, hrs⟩ := int_decomp_Icc hS s
    set d : ℤ := (s - 1) / (S : ℤ)
    set r : ℤ := (s - 1) % (S : ℤ) + 1
    have hrs' : r + (d + k) * S = s + k * S := by linear_combination hrs
    rw [logExpLUT_eq_of_decomp hS hM hr1 hrS hrs, logExpLUT_eq_of_decomp hS hM hr1 hrS hrs',
      neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  · rw [logExpLUT_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
      logExpLUT_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), mul_zero]

private lemma logExpLUT_succ_le {S M : ℕ} (hS : 0 < S) (hM : 0 < M) (s : ℤ) :
    logExpLUT S M (s + 1) ≤ logExpLUT S M s := by
  obtain ⟨hr1, hrS, hrs⟩ := int_decomp_Icc hS s
  set d : ℤ := (s - 1) / (S : ℤ)
  set r : ℤ := (s - 1) % (S : ℤ) + 1
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hM_nonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rcases lt_or_eq_of_le hrS with hr_lt | hr_eq
  · have hrs1 : (r + 1) + d * S = s + 1 := by linear_combination hrs
    rw [logExpLUT_eq_of_decomp hS hM hr1 hrS hrs,
      logExpLUT_eq_of_decomp hS hM (by omega) (by omega) hrs1]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (div_le_div_of_nonneg_right (by push_cast; linarith) hS_pos.le)) hM_nonneg)))
      (by positivity)
  · rw [hr_eq] at hrs
    have hrs_next : (1 : ℤ) + (d + 1) * S = s + 1 := by linear_combination hrs
    rw [logExpLUT_eq_of_decomp hS hM (by exact_mod_cast hS) le_rfl hrs,
      logExpLUT_eq_of_decomp hS hM le_rfl (by exact_mod_cast hS) hrs_next]
    simp only [Int.cast_natCast, Int.cast_one]
    have hrpow_lt : (2 : ℝ) ^ (-(1 : ℝ) / (S : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hS_pos)
    have hceil_le : Nat.ceil ((M : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (S : ℝ))) ≤
        2 * Nat.ceil ((M : ℝ) * (2 : ℝ) ^ (-(S : ℝ) / (S : ℝ))) := by
      rw [Nat.ceil_le, neg_div_self hS_pos.ne', Real.rpow_neg_one]; push_cast
      have h1 := mul_le_of_le_one_right hM_nonneg hrpow_lt.le
      have h2 := Nat.le_ceil ((M : ℝ) * (2 : ℝ)⁻¹); linarith
    rw [show (2 : ℝ) ^ (-(d + 1)) = (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-d) by
      rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, mul_comm], ← mul_assoc]
    have hcast : (Nat.ceil ((M : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (S : ℝ))) : ℝ) ≤
        2 * (Nat.ceil ((M : ℝ) * (2 : ℝ) ^ (-(S : ℝ) / (S : ℝ))) : ℝ) := by
      exact_mod_cast hceil_le
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma antitone_int_of_add_one_le {f : ℤ → ℝ} (h : ∀ s : ℤ, f (s + 1) ≤ f s) :
    Antitone f := by
  intro a b hab
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hb : b = a + k := by omega
  clear hab hk; subst hb
  induction k with
  | zero => simp only [CharP.cast_eq_zero, add_zero, le_rfl]
  | succ k ih => rw [Nat.cast_add, Nat.cast_one, ← add_assoc]; exact (h (a + k)).trans ih

/-- Global antitonicity: `logExpLUT S M` is antitone on `ℤ`. -/
lemma logExpLUT_antitone (S M : ℕ) : Antitone (logExpLUT S M) := by
  by_cases h : 0 < S ∧ 0 < M
  · exact antitone_int_of_add_one_le (logExpLUT_succ_le h.1 h.2)
  · intro s₁ s₂ _
    rw [logExpLUT_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
      logExpLUT_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]

/-- Strict table bound characterization: `logExpLUT S M s < M` holds on all `1 ≤ s ≤ S` if and
only if it holds at `s = 1`. -/
lemma logExpLUT_lt_iff {S M : ℕ} (hS : 0 < S) :
    (∀ s : ℤ, 1 ≤ s → s ≤ S → logExpLUT S M s < M) ↔ logExpLUT S M 1 < M :=
  ⟨fun h ↦ h 1 le_rfl (by exact_mod_cast hS), fun h1 _ hs1 _ ↦
    (logExpLUT_antitone S M hs1).trans_lt h1⟩

/-- Sufficient condition for strict table bound: if `0 < S` and `2 * S ≤ M`, then
`logExpLUT S M 1 < M` (via Bernoulli's inequality on `(1 - 1 / (2 * S)) ^ S ≥ 1 / 2`). -/
lemma logExpLUT_one_lt_of_two_mul_le {S M : ℕ} (hS : 0 < S) (hSM : 2 * S ≤ M) :
    logExpLUT S M 1 < M := by
  have hM : 0 < M := by omega
  rw [logExpLUT_eq_of_mem_Icc hS hM le_rfl (by exact_mod_cast hS)]
  simp only [Int.cast_one]
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hM_ge : (2 : ℝ) * S ≤ M := by exact_mod_cast hSM
  have hrpow_le : (2 : ℝ) ^ (-(1 : ℝ) / (S : ℝ)) ≤ 1 - 1 / (2 * (S : ℝ)) := by
    have h1 : 1 / (2 * (S : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    refine le_of_pow_le_pow_left₀ hS.ne' (by linarith) ?_
    have hlhs : ((2 : ℝ) ^ (-(1 : ℝ) / (S : ℝ))) ^ S = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        neg_div, neg_mul, div_mul_cancel₀ _ hS_pos.ne', Real.rpow_neg_one, one_div]
    have hbern : 1 / 2 ≤ (1 - 1 / (2 * (S : ℝ))) ^ S := by
      have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 / (2 * (S : ℝ)))) S
      have hsimp : 1 + (S : ℝ) * (-(1 / (2 * (S : ℝ)))) = 1 / 2 := by field_simp; ring
      rw [hsimp, ← sub_eq_add_neg] at hb; exact hb
    exact hlhs.le.trans hbern
  have hmul_le : (M : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / (S : ℝ)) ≤ ((M - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hM, Nat.cast_one]
    have h1 := mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg M)
    have h2 : (1 : ℝ) ≤ (M : ℝ) * (1 / (2 * (S : ℝ))) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
    linarith
  exact_mod_cast (Nat.lt_of_le_of_lt (Nat.ceil_le.mpr hmul_le) (Nat.sub_lt hM Nat.one_pos))

/-- When `S = 2 ^ a` and `M = 2 ^ bM` are both powers of two, `S < M` implies `2 * S ≤ M` and
hence `logExpLUT S M 1 < M`. -/
lemma logExpLUT_one_lt_of_pow_two_lt {S M a bM : ℕ}
    (hS : S = 2 ^ a) (hM : M = 2 ^ bM) (hSM : S < M) :
    logExpLUT S M 1 < M := by
  have hS_pos : 0 < S := hS ▸ Nat.two_pow_pos a
  have ha_lt : a < bM := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hS ▸ hM ▸ hSM)
  have h2SM : 2 * S ≤ M := by
    rw [hS, hM, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) ha_lt
  exact logExpLUT_one_lt_of_two_mul_le hS_pos h2SM

end LogExpLUT

section LgBounds

/-- Witness inequality showing `Δ = S * Nat.clog 2 n` always satisfies the defining bound for
`lgPlus S M n`. -/
lemma lgPlus_bound_mem (S M n : ℕ) (s : ℤ) :
    (n : ℝ) * logExpLUT S M (s + ((S * Nat.clog 2 n : ℕ) : ℤ)) ≤ logExpLUT S M s := by
  rw [show s + ((S * Nat.clog 2 n : ℕ) : ℤ) = s + (Nat.clog 2 n : ℤ) * (S : ℤ) by push_cast; ring,
    logExpLUT_add_mul, ← mul_assoc]
  have hclog : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have hpow_mul : (n : ℝ) * (2 : ℝ) ^ (-(Nat.clog 2 n : ℤ)) ≤ 1 := by
    calc (n : ℝ) * (2 : ℝ) ^ (-(Nat.clog 2 n : ℤ))
        ≤ (2 : ℝ) ^ Nat.clog 2 n * (2 : ℝ) ^ (-(Nat.clog 2 n : ℤ)) :=
          mul_le_mul_of_nonneg_right hclog (by positivity)
      _ = 1 := by
          rw [← zpow_natCast (2 : ℝ) (Nat.clog 2 n),
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  exact mul_le_of_le_one_left (logExpLUT_nonneg S M s) hpow_mul

/-- Witness inequality showing `Δ = 0` always satisfies the defining bound for `lgMinus S M n`
when `0 < n`. -/
lemma lgMinus_zero_mem (S M : ℕ) {n : ℕ} (hn : 0 < n) (s : ℤ) :
    logExpLUT S M s ≤ (n : ℝ) * logExpLUT S M (s + ((0 : ℕ) : ℤ)) := by
  rw [Nat.cast_zero, add_zero]
  exact le_mul_of_one_le_left (logExpLUT_nonneg S M s) (by exact_mod_cast hn)

private lemma lt_lgMinus_bound_of_mem {S M n : ℕ} (hS : 0 < S) (hM : 0 < M)
    {s : ℕ} (hs1 : 1 ≤ s) (hsS : s ≤ S) {Δ : ℕ}
    (hΔ : logExpLUT S M s ≤ (n : ℝ) * logExpLUT S M ((s : ℤ) + (Δ : ℤ))) :
    Δ < S * (Nat.clog 2 (n * M) + 1) + 1 := by
  by_contra hnot
  set K : ℕ := Nat.clog 2 (n * M) + 1
  have hs_le : (1 : ℤ) + (K : ℤ) * (S : ℤ) ≤ (s : ℤ) + (Δ : ℤ) := by
    have hmul : K * S ≤ Δ := by rw [Nat.mul_comm]; omega
    have h1 : (1 : ℤ) ≤ s := by exact_mod_cast hs1
    have h2 : (K : ℤ) * (S : ℤ) ≤ Δ := by exact_mod_cast hmul
    linarith
  have h1_le_M : logExpLUT S M 1 ≤ M := by
    rw [logExpLUT_eq_of_mem_Icc hS hM le_rfl (by exact_mod_cast hS), Int.cast_one]
    exact_mod_cast Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg M)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2)
        (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) (Nat.cast_nonneg S))))
  have hpowK_real : 2 * ((n : ℝ) * M) ≤ (2 : ℝ) ^ K := by
    have hc := Nat.le_pow_clog (by decide : 1 < 2) (n * M)
    exact_mod_cast (by rw [show K = Nat.clog 2 (n * M) + 1 by rfl, pow_succ']; omega :
      2 * (n * M) ≤ 2 ^ K)
  have hposK : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hrhs_le : (n : ℝ) * logExpLUT S M ((s : ℤ) + (Δ : ℤ)) ≤ 1 / 2 := by
    calc (n : ℝ) * logExpLUT S M ((s : ℤ) + (Δ : ℤ))
        ≤ (n : ℝ) * logExpLUT S M (1 + (K : ℤ) * S) :=
          mul_le_mul_of_nonneg_left (logExpLUT_antitone S M hs_le) (Nat.cast_nonneg n)
      _ = (n : ℝ) * ((2 : ℝ) ^ (-(K : ℤ)) * logExpLUT S M 1) := by rw [logExpLUT_add_mul]
      _ ≤ (n : ℝ) * ((2 : ℝ) ^ (-(K : ℤ)) * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1_le_M (by positivity)) (Nat.cast_nonneg n)
      _ = (2 * ((n : ℝ) * M)) / (2 * (2 : ℝ) ^ K) := by rw [zpow_neg, zpow_natCast]; ring
      _ ≤ (2 : ℝ) ^ K / (2 * (2 : ℝ) ^ K) := div_le_div_of_nonneg_right hpowK_real (by positivity)
      _ = 1 / 2 := by field_simp
  have hlhs_ge : (1 : ℝ) ≤ logExpLUT S M s := by
    have h1_le_S : (1 : ℝ) ≤ logExpLUT S M S := by
      rw [logExpLUT_eq_of_mem_Icc hS hM (by exact_mod_cast hS) le_rfl, Int.cast_natCast,
        neg_div_self (Nat.cast_pos.mpr hS).ne', Real.rpow_neg_one]
      have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      exact_mod_cast Nat.ceil_pos.mpr (by positivity)
    exact h1_le_S.trans (logExpLUT_antitone S M (by exact_mod_cast hsS : (s : ℤ) ≤ S))
  linarith

/-- Upward logarithmic lookup table `Lg⁺(n)` of equation (7): for `S, M, n ≥ 1`, the maximum over
`s ∈ {1, ..., S}` of the minimum `Δ ∈ ℕ` satisfying `n * F(s + Δ) ≤ F(s)`. -/
noncomputable def lgPlus (S M n : ℕ) : ℕ := by
  classical
  exact if h : 0 < S ∧ 0 < M ∧ 0 < n then
    ((Finset.Icc 1 S).image fun s : ℕ ↦
      ((Finset.range (S * Nat.clog 2 n + 1)).filter fun Δ : ℕ ↦
        (n : ℝ) * logExpLUT S M ((s : ℤ) + (Δ : ℤ)) ≤ logExpLUT S M (s : ℤ)).min'
        ⟨S * Nat.clog 2 n, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), lgPlus_bound_mem S M n s⟩⟩).max'
      (Finset.image_nonempty.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h.1⟩⟩)
  else 0

/-- Definitional unfolding of `lgPlus`. -/
lemma lgPlus_def (S M n : ℕ) :
    lgPlus S M n = by
      classical
      exact if h : 0 < S ∧ 0 < M ∧ 0 < n then
        ((Finset.Icc 1 S).image fun s : ℕ ↦
          ((Finset.range (S * Nat.clog 2 n + 1)).filter fun Δ : ℕ ↦
            (n : ℝ) * logExpLUT S M ((s : ℤ) + (Δ : ℤ)) ≤ logExpLUT S M (s : ℤ)).min'
            ⟨S * Nat.clog 2 n, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), lgPlus_bound_mem S M n s⟩⟩).max'
          (Finset.image_nonempty.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h.1⟩⟩)
      else 0 := by
  rfl

/-- Downward logarithmic lookup table `Lg⁻(n)` of equation (8): for `S, M, n ≥ 1`, the minimum over
`s ∈ {1, ..., S}` of the maximum `Δ ∈ ℕ` satisfying `F(s) ≤ n * F(s + Δ)`. -/
noncomputable def lgMinus (S M n : ℕ) : ℕ := by
  classical
  exact if h : 0 < S ∧ 0 < M ∧ 0 < n then
    ((Finset.Icc 1 S).image fun s : ℕ ↦
      ((Finset.range (S * (Nat.clog 2 (n * M) + 1) + 1)).filter fun Δ : ℕ ↦
        logExpLUT S M (s : ℤ) ≤ (n : ℝ) * logExpLUT S M ((s : ℤ) + (Δ : ℤ))).max'
        ⟨0, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), lgMinus_zero_mem S M h.2.2 s⟩⟩).min'
      (Finset.image_nonempty.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h.1⟩⟩)
  else 0

/-- Definitional unfolding of `lgMinus`. -/
lemma lgMinus_def (S M n : ℕ) :
    lgMinus S M n = by
      classical
      exact if h : 0 < S ∧ 0 < M ∧ 0 < n then
        ((Finset.Icc 1 S).image fun s : ℕ ↦
          ((Finset.range (S * (Nat.clog 2 (n * M) + 1) + 1)).filter fun Δ : ℕ ↦
            logExpLUT S M (s : ℤ) ≤ (n : ℝ) * logExpLUT S M ((s : ℤ) + (Δ : ℤ))).max'
            ⟨0, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), lgMinus_zero_mem S M h.2.2 s⟩⟩).min'
          (Finset.image_nonempty.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h.1⟩⟩)
      else 0 := by
  rfl

private noncomputable def lgPlusRow (S M n s : ℕ) : ℕ := by
  classical
  exact ((Finset.range (S * Nat.clog 2 n + 1)).filter fun Δ : ℕ ↦
    (n : ℝ) * logExpLUT S M ((s : ℤ) + (Δ : ℤ)) ≤ logExpLUT S M (s : ℤ)).min'
    ⟨S * Nat.clog 2 n, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), lgPlus_bound_mem S M n s⟩⟩

private noncomputable def lgMinusRow (S M n : ℕ) (hn : 0 < n) (s : ℕ) : ℕ := by
  classical
  exact ((Finset.range (S * (Nat.clog 2 (n * M) + 1) + 1)).filter fun Δ : ℕ ↦
    logExpLUT S M (s : ℤ) ≤ (n : ℝ) * logExpLUT S M ((s : ℤ) + (Δ : ℤ))).max'
    ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), lgMinus_zero_mem S M hn s⟩⟩

private lemma lgPlusRow_spec (S M n s : ℕ) :
    (n : ℝ) * logExpLUT S M ((s : ℤ) + (lgPlusRow S M n s : ℤ)) ≤ logExpLUT S M (s : ℤ) := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem ((Finset.range (S * Nat.clog 2 n + 1)).filter
    fun Δ : ℕ ↦ (n : ℝ) * logExpLUT S M ((s : ℤ) + (Δ : ℤ)) ≤ logExpLUT S M (s : ℤ)) _)).2

private lemma lgMinusRow_spec (S M n : ℕ) (hn : 0 < n) (s : ℕ) :
    logExpLUT S M (s : ℤ) ≤ (n : ℝ) * logExpLUT S M ((s : ℤ) + (lgMinusRow S M n hn s : ℤ)) := by
  classical
  exact (Finset.mem_filter.mp (Finset.max'_mem
    ((Finset.range (S * (Nat.clog 2 (n * M) + 1) + 1)).filter fun Δ : ℕ ↦
      logExpLUT S M (s : ℤ) ≤ (n : ℝ) * logExpLUT S M ((s : ℤ) + (Δ : ℤ))) _)).2

private lemma lgPlus_eq_of_pos {S M n : ℕ} (hS : 0 < S) (hM : 0 < M) (hn : 0 < n) :
    lgPlus S M n = by
      classical
      exact ((Finset.Icc 1 S).image (lgPlusRow S M n)).max'
        (Finset.image_nonempty.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hS⟩⟩) := by
  rw [lgPlus_def]
  simp only [hS, hM, hn, and_self, ↓reduceDIte]
  rfl

private lemma lgMinus_eq_of_pos {S M n : ℕ} (hS : 0 < S) (hM : 0 < M) (hn : 0 < n) :
    lgMinus S M n = by
      classical
      exact ((Finset.Icc 1 S).image (lgMinusRow S M n hn)).min'
        (Finset.image_nonempty.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hS⟩⟩) := by
  rw [lgMinus_def]
  simp only [hS, hM, hn, and_self, ↓reduceDIte]
  rfl

private lemma lgPlus_mem_Icc_le {S M n : ℕ} (hS : 0 < S) (hM : 0 < M) (hn : 0 < n)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 S) :
    (n : ℝ) * logExpLUT S M ((s : ℤ) + lgPlus S M n) ≤ logExpLUT S M s := by
  classical
  have hle_lg : lgPlusRow S M n s ≤ lgPlus S M n := by
    rw [lgPlus_eq_of_pos hS hM hn]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem (lgPlusRow S M n) hs)
  have hanti := logExpLUT_antitone S M (by exact_mod_cast Nat.add_le_add_left hle_lg s :
    (s : ℤ) + (lgPlusRow S M n s : ℤ) ≤ (s : ℤ) + lgPlus S M n)
  exact (mul_le_mul_of_nonneg_left hanti (Nat.cast_nonneg n)).trans (lgPlusRow_spec S M n s)

/-- Upper characterization of `lgPlus`: if `n * F(s + K) ≤ F(s)` for all `1 ≤ s ≤ S`, then
`lgPlus S M n ≤ K`. -/
lemma lgPlus_le_of_forall {S M n K : ℕ} (hS : 0 < S) (hM : 0 < M) (hn : 0 < n)
    (hK : ∀ s ∈ Finset.Icc 1 S,
      (n : ℝ) * logExpLUT S M ((s : ℤ) + (K : ℤ)) ≤ logExpLUT S M (s : ℤ)) :
    lgPlus S M n ≤ K := by
  classical
  rw [lgPlus_eq_of_pos hS hM hn]
  refine Finset.max'_le _ _ _ fun y hy ↦ ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
  rcases le_or_gt K (S * Nat.clog 2 n) with hK_le | hK_gt
  · exact Finset.min'_le _ K (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hK_le), hK s hs⟩)
  · exact (Finset.min'_le _ (S * Nat.clog 2 n) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), lgPlus_bound_mem S M n s⟩)).trans hK_gt.le

/-- Lower characterization of `lgPlus`: if `F(s) < n * F(s + K - 1)` for some `1 ≤ s ≤ S`, then
`K ≤ lgPlus S M n`. -/
lemma le_lgPlus_of_exists {S M n K : ℕ} (hS : 0 < S) (hM : 0 < M) (hn : 0 < n)
    (hK : 1 ≤ K) {s : ℕ} (hs : s ∈ Finset.Icc 1 S)
    (hlt : logExpLUT S M (s : ℤ) < (n : ℝ) * logExpLUT S M ((s : ℤ) + ((K - 1 : ℕ) : ℤ))) :
    K ≤ lgPlus S M n := by
  classical
  have hfs_ineq := lgPlusRow_spec S M n s
  have hK_le_fs : K ≤ lgPlusRow S M n s := by
    by_contra hnot
    have hle1 : lgPlusRow S M n s ≤ K - 1 := by omega
    have hanti := logExpLUT_antitone S M (by exact_mod_cast Nat.add_le_add_left hle1 s :
      (s : ℤ) + (lgPlusRow S M n s : ℤ) ≤ (s : ℤ) + ((K - 1 : ℕ) : ℤ))
    have hmul := mul_le_mul_of_nonneg_left hanti (Nat.cast_nonneg n); linarith
  have hfs_le_lg : lgPlusRow S M n s ≤ lgPlus S M n := by
    rw [lgPlus_eq_of_pos hS hM hn]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem (lgPlusRow S M n) hs)
  exact hK_le_fs.trans hfs_le_lg

private lemma le_lgMinus_mem_Icc {S M n : ℕ} (hS : 0 < S) (hM : 0 < M) (hn : 0 < n)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 S) :
    logExpLUT S M (s : ℤ) ≤ (n : ℝ) * logExpLUT S M ((s : ℤ) + lgMinus S M n) := by
  classical
  have hlg_le : lgMinus S M n ≤ lgMinusRow S M n hn s := by
    rw [lgMinus_eq_of_pos hS hM hn]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem (lgMinusRow S M n hn) hs)
  have hanti := logExpLUT_antitone S M (by exact_mod_cast Nat.add_le_add_left hlg_le s :
    (s : ℤ) + lgMinus S M n ≤ (s : ℤ) + (lgMinusRow S M n hn s : ℤ))
  exact (lgMinusRow_spec S M n hn s).trans (mul_le_mul_of_nonneg_left hanti (Nat.cast_nonneg n))

/-- Lower characterization of `lgMinus`: if `F(s) ≤ n * F(s + K)` for all `1 ≤ s ≤ S`, then
`K ≤ lgMinus S M n`. -/
lemma le_lgMinus_of_forall {S M n K : ℕ} (hS : 0 < S) (hM : 0 < M) (hn : 0 < n)
    (hK : ∀ s ∈ Finset.Icc 1 S,
      logExpLUT S M (s : ℤ) ≤ (n : ℝ) * logExpLUT S M ((s : ℤ) + (K : ℤ))) :
    K ≤ lgMinus S M n := by
  classical
  rw [lgMinus_eq_of_pos hS hM hn]
  refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
  have hs_bounds := Finset.mem_Icc.mp hs
  exact Finset.le_max' _ K (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_lgMinus_bound_of_mem hS hM hs_bounds.1 hs_bounds.2 (hK s hs)),
      hK s hs⟩)

/-- Upper characterization of `lgMinus`: if `n * F(s + K + 1) < F(s)` for some `1 ≤ s ≤ S`, then
`lgMinus S M n ≤ K`. -/
lemma lgMinus_le_of_exists {S M n K : ℕ} (hS : 0 < S) (hM : 0 < M) (hn : 0 < n)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 S)
    (hlt : (n : ℝ) * logExpLUT S M ((s : ℤ) + ((K + 1 : ℕ) : ℤ)) < logExpLUT S M (s : ℤ)) :
    lgMinus S M n ≤ K := by
  classical
  have hgs_le : lgMinusRow S M n hn s ≤ K := by
    refine Finset.max'_le _ _ _ fun Δ hΔ ↦ ?_
    have hΔ_ineq := (Finset.mem_filter.mp hΔ).2
    by_contra hnot
    have hle1 : K + 1 ≤ Δ := by omega
    have hanti := logExpLUT_antitone S M (by exact_mod_cast Nat.add_le_add_left hle1 s :
      (s : ℤ) + ((K + 1 : ℕ) : ℤ) ≤ (s : ℤ) + (Δ : ℤ))
    have hmul := mul_le_mul_of_nonneg_left hanti (Nat.cast_nonneg n); linarith
  have hlg_le : lgMinus S M n ≤ lgMinusRow S M n hn s := by
    rw [lgMinus_eq_of_pos hS hM hn]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem (lgMinusRow S M n hn) hs)
  exact hlg_le.trans hgs_le

/-- Upper bound `lgPlus S M n ≤ S * Nat.clog 2 n`. -/
lemma lgPlus_le_mul_clog (S M n : ℕ) : lgPlus S M n ≤ S * Nat.clog 2 n := by
  by_cases h : 0 < S ∧ 0 < M ∧ 0 < n
  · exact lgPlus_le_of_forall h.1 h.2.1 h.2.2 fun s _ ↦ lgPlus_bound_mem S M n s
  · rw [lgPlus_def, dite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]; exact Nat.zero_le _

/-- `lgPlus S M 1 = 0` for all `S, M : ℕ`. -/
@[simp, grind =] lemma lgPlus_one (S M : ℕ) : lgPlus S M 1 = 0 := by
  rw [← Nat.le_zero]
  simpa only [Nat.clog_one_right, mul_zero] using lgPlus_le_mul_clog S M 1

/-- Multiplicative approximation bound (equation (13)):
`n * logExpLUT S M s ≤ logExpLUT S M (s - lgPlus S M n)`. -/
lemma mul_logExpLUT_le_of_lgPlus (S M n : ℕ) (s : ℤ) :
    (n : ℝ) * logExpLUT S M s ≤ logExpLUT S M (s - lgPlus S M n) := by
  by_cases h : 0 < S ∧ 0 < M ∧ 0 < n
  · obtain ⟨hS, hM, hn⟩ := h
    obtain ⟨hr1, hrS, hrs⟩ := int_decomp_Icc hS (s - lgPlus S M n)
    set d : ℤ := (s - lgPlus S M n - 1) / (S : ℤ)
    set r : ℤ := (s - lgPlus S M n - 1) % (S : ℤ) + 1
    obtain ⟨r_nat, hr_nat⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r)
    have hr1_nat : 1 ≤ r_nat := by omega
    have hrS_nat : r_nat ≤ S := by omega
    rw [hr_nat] at hrs
    have hlg := lgPlus_mem_Icc_le hS hM hn (Finset.mem_Icc.mpr ⟨hr1_nat, hrS_nat⟩)
    have hs_eq : ((r_nat : ℤ) + lgPlus S M n) + d * S = s := by linear_combination hrs
    calc (n : ℝ) * logExpLUT S M s
        = (n : ℝ) * logExpLUT S M (((r_nat : ℤ) + lgPlus S M n) + d * S) := by rw [hs_eq]
      _ = (2 : ℝ) ^ (-d) * ((n : ℝ) * logExpLUT S M ((r_nat : ℤ) + lgPlus S M n)) := by
          rw [logExpLUT_add_mul]; ring
      _ ≤ (2 : ℝ) ^ (-d) * logExpLUT S M r_nat := mul_le_mul_of_nonneg_left hlg (by positivity)
      _ = logExpLUT S M ((r_nat : ℤ) + d * S) := (logExpLUT_add_mul S M r_nat d).symm
      _ = logExpLUT S M (s - lgPlus S M n) := by rw [hrs]
  · simp only [not_and_or, not_lt, Nat.le_zero] at h
    rcases h with rfl | rfl | rfl
    · rw [logExpLUT_def, ite_eq_right_iff.mpr (by omega),
        logExpLUT_def, ite_eq_right_iff.mpr (by omega), mul_zero]
    · rw [logExpLUT_def, ite_eq_right_iff.mpr (by omega),
        logExpLUT_def, ite_eq_right_iff.mpr (by omega), mul_zero]
    · simp only [CharP.cast_eq_zero, zero_mul]; exact logExpLUT_nonneg S M _

/-- Divisive approximation bound (equation (14)):
`logExpLUT S M s / n ≤ logExpLUT S M (s + lgMinus S M n)`. -/
lemma div_logExpLUT_le_of_lgMinus (S M n : ℕ) (s : ℤ) :
    logExpLUT S M s / (n : ℝ) ≤ logExpLUT S M (s + lgMinus S M n) := by
  by_cases h : 0 < S ∧ 0 < M ∧ 0 < n
  · obtain ⟨hS, hM, hn⟩ := h
    obtain ⟨hr1, hrS, hrs⟩ := int_decomp_Icc hS s
    set d : ℤ := (s - 1) / (S : ℤ)
    set r : ℤ := (s - 1) % (S : ℤ) + 1
    obtain ⟨r_nat, hr_nat⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r)
    have hr1_nat : 1 ≤ r_nat := by omega
    have hrS_nat : r_nat ≤ S := by omega
    rw [hr_nat] at hrs
    have hlg := le_lgMinus_mem_Icc hS hM hn (Finset.mem_Icc.mpr ⟨hr1_nat, hrS_nat⟩)
    have hs_eq : ((r_nat : ℤ) + lgMinus S M n) + d * S = s + lgMinus S M n := by
      linear_combination hrs
    have hmul : logExpLUT S M s ≤ (n : ℝ) * logExpLUT S M (s + lgMinus S M n) := by
      calc logExpLUT S M s
          = logExpLUT S M ((r_nat : ℤ) + d * S) := by rw [hrs]
        _ = (2 : ℝ) ^ (-d) * logExpLUT S M r_nat := logExpLUT_add_mul S M r_nat d
        _ ≤ (2 : ℝ) ^ (-d) * ((n : ℝ) * logExpLUT S M ((r_nat : ℤ) + lgMinus S M n)) :=
            mul_le_mul_of_nonneg_left hlg (by positivity)
        _ = (n : ℝ) * logExpLUT S M (((r_nat : ℤ) + lgMinus S M n) + d * S) := by
            rw [logExpLUT_add_mul]; ring
        _ = (n : ℝ) * logExpLUT S M (s + lgMinus S M n) := by rw [hs_eq]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by rw [mul_comm]; exact hmul)
  · simp only [not_and_or, not_lt, Nat.le_zero] at h
    rcases h with rfl | rfl | rfl
    · rw [logExpLUT_def, ite_eq_right_iff.mpr (by omega),
        logExpLUT_def, ite_eq_right_iff.mpr (by omega), zero_div]
    · rw [logExpLUT_def, ite_eq_right_iff.mpr (by omega),
        logExpLUT_def, ite_eq_right_iff.mpr (by omega), zero_div]
    · simp only [CharP.cast_eq_zero, div_zero]; exact logExpLUT_nonneg S M _

/-- Ordering of logarithmic lookup tables: `lgMinus S M n ≤ lgPlus S M n` for all `S, M, n : ℕ`. -/
lemma lgMinus_le_lgPlus (S M n : ℕ) : lgMinus S M n ≤ lgPlus S M n := by
  by_cases h : 0 < S ∧ 0 < M ∧ 0 < n
  · obtain ⟨hS, hM, hn⟩ := h
    set K : ℕ := lgMinus S M n
    rcases Nat.eq_zero_or_pos K with hK0 | hK_pos
    · rw [hK0]; exact Nat.zero_le _
    · by_contra hnot
      have hplus_le : lgPlus S M n ≤ K - 1 := by omega
      have hstep : ∀ s ∈ Finset.Icc 1 S,
          logExpLUT S M ((s : ℤ) + K) = logExpLUT S M ((s : ℤ) + ((K - 1 : ℕ) : ℤ)) := by
        intro s hs
        have hle_plus : (s : ℤ) + lgPlus S M n ≤ (s : ℤ) + ((K - 1 : ℕ) : ℤ) := by
          exact_mod_cast Nat.add_le_add_left hplus_le s
        have h1 := (mul_le_mul_of_nonneg_left (logExpLUT_antitone S M hle_plus)
          (Nat.cast_nonneg n)).trans (lgPlus_mem_Icc_le hS hM hn hs)
        have h2 := le_lgMinus_mem_Icc hS hM hn hs
        exact le_antisymm
          (logExpLUT_antitone S M (by omega : (s : ℤ) + ((K - 1 : ℕ) : ℤ) ≤ (s : ℤ) + K))
          (le_of_mul_le_mul_left (h1.trans h2) (Nat.cast_pos.mpr hn))
      have hchain : ∀ m : ℕ, m ≤ S → logExpLUT S M ((K : ℤ) + m) = logExpLUT S M K := by
        intro m hm
        induction m with
        | zero => simp only [CharP.cast_eq_zero, add_zero]
        | succ m ih =>
          have hs := hstep (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hm⟩)
          have h1 : ((m + 1 : ℕ) : ℤ) + (K : ℤ) = (K : ℤ) + ((m + 1 : ℕ) : ℤ) := by ring
          have h2 : ((m + 1 : ℕ) : ℤ) + ((K - 1 : ℕ) : ℤ) = (K : ℤ) + (m : ℤ) := by omega
          rw [h1, h2] at hs; exact hs.trans (ih (by omega))
      have hS_eq := hchain S le_rfl
      rw [show (K : ℤ) + (S : ℤ) = (K : ℤ) + 1 * (S : ℤ) by ring,
        logExpLUT_add_mul, zpow_neg_one] at hS_eq
      have hposK : 0 < logExpLUT S M K := logExpLUT_pos hS hM K
      linarith
  · rw [lgMinus_def, dite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
      lgPlus_def, dite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]

/-- `lgMinus S M 1 = 0` for all `S, M : ℕ`. -/
@[simp, grind =] lemma lgMinus_one (S M : ℕ) : lgMinus S M 1 = 0 := by
  rw [← Nat.le_zero]
  exact (lgMinus_le_lgPlus S M 1).trans_eq (lgPlus_one S M)

private lemma two_mul_logExpLUT_add_self (S M : ℕ) (s : ℤ) :
    (2 : ℝ) * logExpLUT S M (s + (S : ℤ)) = logExpLUT S M s := by
  rw [show s + (S : ℤ) = s + 1 * (S : ℤ) by ring, logExpLUT_add_mul, zpow_neg_one, ← mul_assoc]
  norm_num

/-- `lgPlus S M 2 = S` for all positive `S, M`. -/
@[simp, grind =] lemma lgPlus_two {S M : ℕ} (hS : 0 < S) (hM : 0 < M) : lgPlus S M 2 = S :=
  le_antisymm
    (lgPlus_le_of_forall (n := 2) hS hM (by decide) fun s _ ↦ by
      simpa only [Nat.cast_ofNat] using (two_mul_logExpLUT_add_self S M s).le)
    ((le_lgMinus_of_forall (n := 2) hS hM (by decide) fun s _ ↦ by
      simpa only [Nat.cast_ofNat] using (two_mul_logExpLUT_add_self S M s).ge).trans
      (lgMinus_le_lgPlus S M 2))

/-- `lgMinus S M 2 = S` for all positive `S, M`. -/
@[simp, grind =] lemma lgMinus_two {S M : ℕ} (hS : 0 < S) (hM : 0 < M) : lgMinus S M 2 = S :=
  le_antisymm ((lgMinus_le_lgPlus S M 2).trans_eq (lgPlus_two hS hM))
    (le_lgMinus_of_forall (n := 2) hS hM (by decide) fun s _ ↦ by
      simpa only [Nat.cast_ofNat] using (two_mul_logExpLUT_add_self S M s).ge)

/-- Doubling identity for `lgPlus`: `lgPlus S M (2 * n) = lgPlus S M n + S` for `0 < S, M, n`. -/
lemma lgPlus_two_mul {S M n : ℕ} (hS : 0 < S) (hM : 0 < M) (hn : 0 < n) :
    lgPlus S M (2 * n) = lgPlus S M n + S := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · simp [lgPlus_one, lgPlus_two hS hM]
  · refine le_antisymm ?_ ?_
    · refine lgPlus_le_of_forall hS hM (by omega) fun s hs ↦ ?_
      have hbase := lgPlus_mem_Icc_le hS hM hn hs
      have hid : (s : ℤ) + ((lgPlus S M n + S : ℕ) : ℤ) =
          ((s : ℤ) + (lgPlus S M n : ℤ)) + (S : ℤ) := by push_cast; ring
      rwa [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ) (n : ℝ), mul_assoc, hid,
        two_mul_logExpLUT_add_self]
    · obtain ⟨s, hs, hrow⟩ : ∃ s ∈ Finset.Icc 1 S, lgPlusRow S M n s = lgPlus S M n := by
        classical
        have hne : ((Finset.Icc 1 S).image (lgPlusRow S M n)).Nonempty :=
          Finset.image_nonempty.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hS⟩⟩
        have hmem := Finset.max'_mem _ hne
        rw [← lgPlus_eq_of_pos hS hM hn] at hmem
        exact Finset.mem_image.mp hmem
      have hpos_lg : 1 ≤ lgPlus S M n := by
        refine le_lgPlus_of_exists hS hM hn le_rfl (Finset.mem_Icc.mpr ⟨le_rfl, hS⟩) ?_
        have hf1 : 0 < logExpLUT S M (1 : ℤ) := logExpLUT_pos hS hM 1
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
        simp only [Nat.cast_one, Nat.sub_self, Nat.cast_zero, add_zero]
        nlinarith
      have hlt : logExpLUT S M (s : ℤ) <
          (n : ℝ) * logExpLUT S M ((s : ℤ) + ((lgPlus S M n - 1 : ℕ) : ℤ)) := by
        by_contra hnot
        have hle : (n : ℝ) * logExpLUT S M ((s : ℤ) + ((lgPlus S M n - 1 : ℕ) : ℤ)) ≤
            logExpLUT S M (s : ℤ) := not_lt.mp hnot
        have hle_clog : lgPlus S M n - 1 ≤ S * Nat.clog 2 n :=
          (Nat.sub_le _ 1).trans (lgPlus_le_mul_clog S M n)
        have hrow_le : lgPlusRow S M n s ≤ lgPlus S M n - 1 := by
          classical
          exact Finset.min'_le _ (lgPlus S M n - 1) (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle_clog), hle⟩)
        omega
      refine le_lgPlus_of_exists hS hM (by omega) (by omega) hs ?_
      have hsub_add : lgPlus S M n + S - 1 = lgPlus S M n - 1 + S := by omega
      have hid : (s : ℤ) + ((lgPlus S M n + S - 1 : ℕ) : ℤ) =
          ((s : ℤ) + ((lgPlus S M n - 1 : ℕ) : ℤ)) + (S : ℤ) := by
        rw [hsub_add]; push_cast; ring
      rwa [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ) (n : ℝ), mul_assoc, hid,
        two_mul_logExpLUT_add_self]

/-- Doubling identity for `lgMinus`: `lgMinus S M (2 * n) = lgMinus S M n + S` for `0 < S, M, n`. -/
lemma lgMinus_two_mul {S M n : ℕ} (hS : 0 < S) (hM : 0 < M) (hn : 0 < n) :
    lgMinus S M (2 * n) = lgMinus S M n + S := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs, hrow⟩ : ∃ s ∈ Finset.Icc 1 S, lgMinusRow S M n hn s = lgMinus S M n := by
      classical
      have hne : ((Finset.Icc 1 S).image (lgMinusRow S M n hn)).Nonempty :=
        Finset.image_nonempty.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hS⟩⟩
      have hmem := Finset.min'_mem _ hne
      rw [← lgMinus_eq_of_pos hS hM hn] at hmem
      exact Finset.mem_image.mp hmem
    have hlt : (n : ℝ) * logExpLUT S M ((s : ℤ) + ((lgMinus S M n + 1 : ℕ) : ℤ)) <
        logExpLUT S M (s : ℤ) := by
      by_contra hnot
      have hle : logExpLUT S M (s : ℤ) ≤
          (n : ℝ) * logExpLUT S M ((s : ℤ) + ((lgMinus S M n + 1 : ℕ) : ℤ)) := not_lt.mp hnot
      have hs_bounds := Finset.mem_Icc.mp hs
      have hle_row : lgMinus S M n + 1 ≤ lgMinusRow S M n hn s := by
        classical
        exact Finset.le_max' _ (lgMinus S M n + 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (lt_lgMinus_bound_of_mem hS hM hs_bounds.1 hs_bounds.2 hle), hle⟩)
      omega
    refine lgMinus_le_of_exists hS hM (by omega) hs ?_
    have hid : (s : ℤ) + ((lgMinus S M n + S + 1 : ℕ) : ℤ) =
        ((s : ℤ) + ((lgMinus S M n + 1 : ℕ) : ℤ)) + (S : ℤ) := by push_cast; ring
    rwa [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ) (n : ℝ), mul_assoc, hid,
      two_mul_logExpLUT_add_self]
  · refine le_lgMinus_of_forall hS hM (by omega) fun s hs ↦ ?_
    have hbase := le_lgMinus_mem_Icc hS hM hn hs
    have hid : (s : ℤ) + ((lgMinus S M n + S : ℕ) : ℤ) =
        ((s : ℤ) + (lgMinus S M n : ℤ)) + (S : ℤ) := by push_cast; ring
    rwa [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ) (n : ℝ), mul_assoc, hid,
      two_mul_logExpLUT_add_self]

end LgBounds

section Representability

/-- Individual branch representability bound (equations (15)–(16)): for any counts `n₀, n₁ : ℕ` and
index `s : ℤ`, `(n₁ / (n₀ + n₁)) * F(s) ≤ F(s - Lg⁺(n₁) + Lg⁻(n₀ + n₁))`. -/
lemma logRepresentability_branch (S M n₀ n₁ : ℕ) (s : ℤ) :
    ((n₁ : ℝ) / ((n₀ : ℝ) + (n₁ : ℝ))) * logExpLUT S M s ≤
      logExpLUT S M (s - lgPlus S M n₁ + lgMinus S M (n₀ + n₁)) := by
  have hdiv := div_logExpLUT_le_of_lgMinus S M (n₀ + n₁) s
  have hmul := mul_logExpLUT_le_of_lgPlus S M n₁ (s + lgMinus S M (n₀ + n₁))
  have hidx : s + (lgMinus S M (n₀ + n₁) : ℤ) - (lgPlus S M n₁ : ℤ) =
      s - (lgPlus S M n₁ : ℤ) + (lgMinus S M (n₀ + n₁) : ℤ) := by ring
  rw [hidx] at hmul
  calc ((n₁ : ℝ) / ((n₀ : ℝ) + (n₁ : ℝ))) * logExpLUT S M s
      = (n₁ : ℝ) * (logExpLUT S M s / ((n₀ + n₁ : ℕ) : ℝ)) := by push_cast; ring
    _ ≤ (n₁ : ℝ) * logExpLUT S M (s + lgMinus S M (n₀ + n₁)) :=
        mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg n₁)
    _ ≤ logExpLUT S M (s - lgPlus S M n₁ + lgMinus S M (n₀ + n₁)) := hmul

/-- Representability Lemma (Section III-B, Lemma 1, eq. (12)): for positive counts `n₀, n₁ ≥ 1`
and any index `s : ℤ`, both branch subintervals satisfy equations (15)–(16) and their sum covers
`logExpLUT S M s` without gaps. -/
theorem logRepresentability_lemma (S M : ℕ) {n₀ n₁ : ℕ} (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (s : ℤ) :
    ((n₁ : ℝ) / ((n₀ : ℝ) + (n₁ : ℝ))) * logExpLUT S M s ≤
      logExpLUT S M (s - lgPlus S M n₁ + lgMinus S M (n₀ + n₁)) ∧
    ((n₀ : ℝ) / ((n₀ : ℝ) + (n₁ : ℝ))) * logExpLUT S M s ≤
      logExpLUT S M (s - lgPlus S M n₀ + lgMinus S M (n₀ + n₁)) ∧
    logExpLUT S M s ≤
      logExpLUT S M (s - lgPlus S M n₁ + lgMinus S M (n₀ + n₁)) +
        logExpLUT S M (s - lgPlus S M n₀ + lgMinus S M (n₀ + n₁)) := by
  have hb1 := logRepresentability_branch S M n₀ n₁ s
  have hb0 := logRepresentability_branch S M n₁ n₀ s
  rw [Nat.add_comm n₁ n₀, add_comm (n₁ : ℝ) (n₀ : ℝ)] at hb0
  refine ⟨hb1, hb0, ?_⟩
  have hden : (n₀ : ℝ) + (n₁ : ℝ) ≠ 0 := by positivity
  have hsum :
      ((n₁ : ℝ) / ((n₀ : ℝ) + (n₁ : ℝ))) * logExpLUT S M s +
        ((n₀ : ℝ) / ((n₀ : ℝ) + (n₁ : ℝ))) * logExpLUT S M s = logExpLUT S M s := by
    field_simp; ring
  linarith

end Representability

section ConcreteTables

/-- Helper proving exact integer ceiling values of `logExpLUT S M r` on `1 ≤ r ≤ S` via
integer power inequalities. -/
lemma logExpLUT_eq_nat_of_pow_le {S M r c : ℕ} (hS : 0 < S) (hr1 : 1 ≤ r) (hrS : r ≤ S)
    (hc : 1 ≤ c) (hlt : (c - 1) ^ S * 2 ^ r < M ^ S) (hle : M ^ S ≤ c ^ S * 2 ^ r) :
    logExpLUT S M r = (c : ℝ) := by
  have hM : 0 < M := by
    by_contra hM0; have h0 : M = 0 := by omega
    subst h0; simp only [zero_pow hS.ne', Nat.not_lt_zero] at hlt
  rw [logExpLUT_eq_of_mem_Icc hS hM (by exact_mod_cast hr1) (by exact_mod_cast hrS),
    Int.cast_natCast]
  have hrpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((r : ℝ) / (S : ℝ)) := by positivity
  have hrpow_pow : ((2 : ℝ) ^ ((r : ℝ) / (S : ℝ))) ^ S = (2 : ℝ) ^ r := by
    have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      div_mul_cancel₀ _ hS_pos.ne', Real.rpow_natCast]
  have hupper : (M : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / (S : ℝ)) ≤ (c : ℝ) := by
    rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_inv_le_iff₀ hrpow_pos]
    refine le_of_pow_le_pow_left₀ hS.ne' (by positivity) ?_
    rw [mul_pow, hrpow_pow]; exact_mod_cast hle
  have hlower : ((c - 1 : ℕ) : ℝ) < (M : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / (S : ℝ)) := by
    rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), lt_mul_inv_iff₀ hrpow_pos]
    refine lt_of_pow_lt_pow_left₀ S (Nat.cast_nonneg M) ?_
    rw [mul_pow, hrpow_pow]; exact_mod_cast hlt
  rw [(Nat.ceil_eq_iff (by omega)).mpr ⟨hlower, hupper⟩]

/-- Fundamental table of `F_{16, 32}(r)` for `1 ≤ r ≤ 16` from Figure 3. -/
def lut1632Table : ℕ → ℕ
  | 1 => 31 | 2 => 30 | 3 => 29 | 4 => 27 | 5 => 26 | 6 => 25 | 7 => 24 | 8 => 23
  | 9 => 22 | 10 => 21 | 11 => 20 | 12 => 20 | 13 => 19 | 14 => 18 | 15 => 17 | _ => 16

/-- Definitional unfolding of `lut1632Table`. -/
lemma lut1632Table_def (r : ℕ) :
    lut1632Table r = match r with
      | 1 => 31 | 2 => 30 | 3 => 29 | 4 => 27 | 5 => 26 | 6 => 25 | 7 => 24 | 8 => 23
      | 9 => 22 | 10 => 21 | 11 => 20 | 12 => 20 | 13 => 19 | 14 => 18 | 15 => 17 | _ => 16 := by
  rfl

private lemma lut1632Table_spec : ∀ r ∈ Finset.Icc 1 16,
    1 ≤ lut1632Table r ∧ (lut1632Table r - 1) ^ 16 * 2 ^ r < 32 ^ 16 ∧
    32 ^ 16 ≤ lut1632Table r ^ 16 * 2 ^ r := by
  intro r hr
  obtain ⟨hr1, hr16⟩ := Finset.mem_Icc.mp hr
  interval_cases r <;> simp only [lut1632Table_def] <;> decide

/-- Exact agreement of `logExpLUT 16 32 r` with the Figure 3 LUT for `1 ≤ r ≤ 16`. -/
lemma logExpLUT_16_32_eq_table {r : ℕ} (hr : r ∈ Finset.Icc 1 16) :
    logExpLUT 16 32 (r : ℤ) = (lut1632Table r : ℝ) := by
  obtain ⟨hc, hlt, hle⟩ := lut1632Table_spec r hr
  obtain ⟨hr1, hr16⟩ := Finset.mem_Icc.mp hr
  exact logExpLUT_eq_nat_of_pow_le (by decide) hr1 hr16 hc hlt hle

/-- Shift evaluation of `logExpLUT 16 32` for `1 ≤ s` and `Δ : ℕ`. -/
lemma logExpLUT_16_32_shift (s Δ : ℕ) (hs1 : 1 ≤ s) :
    logExpLUT 16 32 ((s : ℤ) + (Δ : ℤ)) =
      (lut1632Table ((s + Δ - 1) % 16 + 1) : ℝ) *
        (2 : ℝ) ^ (-(((s + Δ - 1) / 16 : ℕ) : ℤ)) := by
  have hr_mem : (s + Δ - 1) % 16 + 1 ∈ Finset.Icc 1 16 :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdiv := Nat.mod_add_div (s + Δ - 1) 16
  have hrs : ((((s + Δ - 1) % 16 + 1 : ℕ) : ℤ) + (((s + Δ - 1) / 16 : ℕ) : ℤ) * (16 : ℕ)) =
      (s : ℤ) + (Δ : ℤ) := by exact_mod_cast (by omega : (s + Δ - 1) % 16 + 1 + _ * 16 = s + Δ)
  rw [← hrs, logExpLUT_add_mul, logExpLUT_16_32_eq_table hr_mem]; ring

private lemma mul_logExpLUT_16_32_le_iff {s Δ n : ℕ} (hs : s ∈ Finset.Icc 1 16) :
    (n : ℝ) * logExpLUT 16 32 ((s : ℤ) + (Δ : ℤ)) ≤ logExpLUT 16 32 (s : ℤ) ↔
      n * lut1632Table ((s + Δ - 1) % 16 + 1) ≤ lut1632Table s * 2 ^ ((s + Δ - 1) / 16) := by
  rw [logExpLUT_16_32_shift s Δ (Finset.mem_Icc.mp hs).1, logExpLUT_16_32_eq_table hs,
    zpow_neg, zpow_natCast, ← mul_assoc, mul_inv_le_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

private lemma logExpLUT_16_32_le_mul_iff {s Δ n : ℕ} (hs : s ∈ Finset.Icc 1 16) :
    logExpLUT 16 32 (s : ℤ) ≤ (n : ℝ) * logExpLUT 16 32 ((s : ℤ) + (Δ : ℤ)) ↔
      lut1632Table s * 2 ^ ((s + Δ - 1) / 16) ≤ n * lut1632Table ((s + Δ - 1) % 16 + 1) := by
  rw [logExpLUT_16_32_shift s Δ (Finset.mem_Icc.mp hs).1, logExpLUT_16_32_eq_table hs,
    zpow_neg, zpow_natCast, ← mul_assoc, le_mul_inv_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

private lemma lgMinus_16_32_eq (n K : ℕ) (hn : 0 < n)
    (hall : ∀ s ∈ Finset.Icc 1 16,
      lut1632Table s * 2 ^ ((s + K - 1) / 16) ≤ n * lut1632Table ((s + K - 1) % 16 + 1))
    (s₀ : ℕ) (hs₀ : s₀ ∈ Finset.Icc 1 16)
    (hwit : ¬ (lut1632Table s₀ * 2 ^ ((s₀ + (K + 1) - 1) / 16) ≤
      n * lut1632Table ((s₀ + (K + 1) - 1) % 16 + 1))) :
    lgMinus 16 32 n = K :=
  le_antisymm
    (lgMinus_le_of_exists (by decide) (by decide) hn hs₀ (by
      rw [← not_le, logExpLUT_16_32_le_mul_iff hs₀]; exact hwit))
    (le_lgMinus_of_forall (by decide) (by decide) hn fun s hs ↦ by
      rw [logExpLUT_16_32_le_mul_iff hs]; exact hall s hs)

/-- Exact values for Figure 3 (`S = 16, M = 32`): verifies the full 16-entry exponential LUT,
`Lg⁺(1..3) = (0, 16, 26)`, and `Lg⁻(1..5) = (0, 16, 24, 32, 36)` directly from equations (4),
(7), and (8) (see `README.md#formalization-notes` regarding the TikZ plot marks in Figure 3). -/
theorem figure3_lut16_32_table :
    (∀ r : ℕ, r ∈ Finset.Icc 1 16 → logExpLUT 16 32 (r : ℤ) = (lut1632Table r : ℝ)) ∧
    logExpLUT 16 32 1 = 31 ∧ logExpLUT 16 32 1 < 32 ∧
    lgPlus 16 32 1 = 0 ∧ lgPlus 16 32 2 = 16 ∧ lgPlus 16 32 3 = 26 ∧
    lgMinus 16 32 1 = 0 ∧ lgMinus 16 32 2 = 16 ∧ lgMinus 16 32 3 = 24 ∧
    lgMinus 16 32 4 = 32 ∧ lgMinus 16 32 5 = 36 := by
  have hs1 : (1 : ℕ) ∈ Finset.Icc 1 16 := by decide
  have hF1 : logExpLUT 16 32 1 = 31 := by
    simpa only [Nat.cast_one, lut1632Table_def, Nat.cast_ofNat] using logExpLUT_16_32_eq_table hs1
  have hplus3 : lgPlus 16 32 3 = 26 :=
    le_antisymm
      (lgPlus_le_of_forall (by decide) (by decide) (by decide) fun s hs ↦ by
        rw [mul_logExpLUT_16_32_le_iff hs]
        obtain ⟨hs1', hs16'⟩ := Finset.mem_Icc.mp hs
        interval_cases s <;> simp only [lut1632Table_def] <;> decide)
      (le_lgPlus_of_exists (by decide) (by decide) (by decide) (by decide) hs1 (by
        rw [← not_le, mul_logExpLUT_16_32_le_iff hs1]; simp only [lut1632Table_def]; decide))
  have hminus3 : lgMinus 16 32 3 = 24 :=
    lgMinus_16_32_eq 3 24 (by decide)
      (fun s hs ↦ by
        obtain ⟨hs1', hs16'⟩ := Finset.mem_Icc.mp hs
        interval_cases s <;> simp only [lut1632Table_def] <;> decide)
      12 (by decide) (by simp only [lut1632Table_def]; decide)
  have hminus4 : lgMinus 16 32 4 = 32 :=
    lgMinus_16_32_eq 4 32 (by decide)
      (fun s hs ↦ by
        obtain ⟨hs1', hs16'⟩ := Finset.mem_Icc.mp hs
        interval_cases s <;> simp only [lut1632Table_def] <;> decide)
      1 (by decide) (by simp only [lut1632Table_def]; decide)
  have hminus5 : lgMinus 16 32 5 = 36 :=
    lgMinus_16_32_eq 5 36 (by decide)
      (fun s hs ↦ by
        obtain ⟨hs1', hs16'⟩ := Finset.mem_Icc.mp hs
        interval_cases s <;> simp only [lut1632Table_def] <;> decide)
      12 (by decide) (by simp only [lut1632Table_def]; decide)
  exact ⟨fun r hr ↦ logExpLUT_16_32_eq_table hr, hF1, by linarith,
    lgPlus_one 16 32, lgPlus_two (by decide) (by decide), hplus3,
    lgMinus_one 16 32, lgMinus_two (by decide) (by decide), hminus3, hminus4, hminus5⟩

/-- Verification of all remaining Figure 3 `Lg⁻` TikZ discrepancies (`S = 16, M = 32`,
`n ∈ {8, 9, 10, 16, 18, 19, 20, 32}`), confirming the true values `(48, 50, 52, 64, 66, 67,
68, 80)` directly from equations (4) and (8). -/
theorem figure3_lut16_32_lgMinus_tikz_discrepancies :
    lgMinus 16 32 8 = 48 ∧ lgMinus 16 32 9 = 50 ∧ lgMinus 16 32 10 = 52 ∧
    lgMinus 16 32 16 = 64 ∧ lgMinus 16 32 18 = 66 ∧ lgMinus 16 32 19 = 67 ∧
    lgMinus 16 32 20 = 68 ∧ lgMinus 16 32 32 = 80 := by
  have htab := figure3_lut16_32_table
  have hm4 : lgMinus 16 32 4 = 32 := htab.2.2.2.2.2.2.2.2.2.1
  have hm5 : lgMinus 16 32 5 = 36 := htab.2.2.2.2.2.2.2.2.2.2
  have hm8 : lgMinus 16 32 8 = 48 := by
    rw [show (8 : ℕ) = 2 * 4 by rfl, lgMinus_two_mul (by decide) (by decide) (by decide), hm4]
  have hm9 : lgMinus 16 32 9 = 50 :=
    lgMinus_16_32_eq 9 50 (by decide)
      (fun s hs ↦ by
        obtain ⟨hs1', hs16'⟩ := Finset.mem_Icc.mp hs
        interval_cases s <;> simp only [lut1632Table_def] <;> decide)
      1 (by decide) (by simp only [lut1632Table_def]; decide)
  have hm10 : lgMinus 16 32 10 = 52 := by
    rw [show (10 : ℕ) = 2 * 5 by rfl, lgMinus_two_mul (by decide) (by decide) (by decide), hm5]
  have hm16 : lgMinus 16 32 16 = 64 := by
    rw [show (16 : ℕ) = 2 * 8 by rfl, lgMinus_two_mul (by decide) (by decide) (by decide), hm8]
  have hm18 : lgMinus 16 32 18 = 66 := by
    rw [show (18 : ℕ) = 2 * 9 by rfl, lgMinus_two_mul (by decide) (by decide) (by decide), hm9]
  have hm19 : lgMinus 16 32 19 = 67 :=
    lgMinus_16_32_eq 19 67 (by decide)
      (fun s hs ↦ by
        obtain ⟨hs1', hs16'⟩ := Finset.mem_Icc.mp hs
        interval_cases s <;> simp only [lut1632Table_def] <;> decide)
      1 (by decide) (by simp only [lut1632Table_def]; decide)
  have hm20 : lgMinus 16 32 20 = 68 := by
    rw [show (20 : ℕ) = 2 * 10 by rfl, lgMinus_two_mul (by decide) (by decide) (by decide), hm10]
  have hm32 : lgMinus 16 32 32 = 80 := by
    rw [show (32 : ℕ) = 2 * 16 by rfl, lgMinus_two_mul (by decide) (by decide) (by decide), hm16]
  exact ⟨hm8, hm9, hm10, hm16, hm18, hm19, hm20, hm32⟩

/-- Counterexample to the claim in Section III-A (line 402) that `S < M` ensures `F(s) < M` for
`1 ≤ s ≤ S`: at `(S, M) = (6, 8)` (`M = 2 ^ 3`, `S < M`), `F_{6, 8}(1) = ⌈8 * 2 ^ (-1/6)⌉ = 8`. -/
theorem erratum_S_lt_M_counterexample :
    6 < 8 ∧ 8 = 2 ^ 3 ∧ logExpLUT 6 8 1 = 8 ∧ ¬ (logExpLUT 6 8 1 < 8) := by
  have hF1 : logExpLUT 6 8 1 = 8 :=
    logExpLUT_eq_nat_of_pow_le (r := 1) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num)
  exact ⟨by decide, by decide, hF1, by linarith⟩

end ConcreteTables

end Papers.arxiv_2207_04040

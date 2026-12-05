module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kapur, Sung-Pil Hong, "The College
   Application Problem", arXiv:2205.01869, https://arxiv.org/abs/2205.01869. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Fixed-Point Arithmetic Grids and Complementary Cost-Minimization DP (Sections 4.4 & 5.1)

Formalizes fixed-point downward rounding (`fpRound`, `fpRound10`, `fpRound2`), decimal and binary
precision/step-size bounds (`fptasPrecision`, `fptasStep`, `fptasPrecision2`, `fptasStep2`), and
the complementary minimum-cost DP table `G[j, v]` (Eq. (25)–(26)) from Sections 4.4 and 5.1 of
Max Kapur and Sung-Pil Hong, *The College Application Problem* (`arXiv:2205.01869`, 2022-05-03).
All declarations live in `namespace Papers.arxiv_2205_01869`.

## Main declarations

* `fpRound`, `fpRound10`, `fpRound2`, `fpRound_intCast_mul`, `fpRound2_mul_two_zpow`,
  `fptasPrecision`, `fptasStep`, `fptasPrecision2`, `fptasStep2`, `fptasStep_le`,
  `div_fptasStep_lt`, `fptasGridSize_lt`, `fptasStep2_le`, `div_fptasStep2_lt`: fixed-point
  downward rounding and logarithmic step/grid bounds.
* `fptasDelta`, `fptasPrevIdx`, `fptasPrevIdx_le`, `le_one_sub_mul_fptasPrevIdx`,
  `fptasCostSorted`, `fptasCostSorted_mono_k`, `fptasCostSorted_antitone_j`: complementary
  minimum-cost DP table `G[j, v]` over `WithTop ℝ`.

## Source correspondence

* Section 4.4 (lines 1376–1432): `fpRound`, `fpRound10`, `fptasPrecision`, `fptasStep`,
  `fptasStep_pos`, `fptasStep_le`, `div_fptasStep_lt`, `fptasGridSize_lt`, `fptasDelta`,
  `fptasPrevIdx`, `fptasCostSorted`, `fptasCostSorted_mono_k`, `fptasCostSorted_antitone_j`.
* Section 5.1 binary integer-scaling note (line 1656): `fpRound2`, `fpRound2_mul_two_zpow`,
  `fptasPrecision2`, `fptasStep2`, `fptasStep2_le`, `div_fptasStep2_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_01869

/-! ### 1. Fixed-Point Arithmetic and Precision Choice -/

section FixedPoint

/-- Downward fixed-point rounding `s * ⌊x / s⌋` at grid step `s`. -/
noncomputable def fpRound (s x : ℝ) : ℝ := s * ⌊x / s⌋
/-- Definitional formula for `fpRound`. -/
theorem fpRound_def (s x : ℝ) : fpRound s x = s * ⌊x / s⌋ := rfl
/-- Rounding `0` yields `0`. -/
@[simp, grind =] theorem fpRound_zero (s : ℝ) : fpRound s 0 = 0 := by simp [fpRound_def]
/-- Downward rounding never exceeds its input when `0 < s`. -/
theorem fpRound_le {s : ℝ} (hs : 0 < s) (x : ℝ) : fpRound s x ≤ x :=
  (mul_le_mul_of_nonneg_left (Int.floor_le _) hs.le).trans_eq (mul_div_cancel₀ x hs.ne')
/-- Input `x` lies strictly below `fpRound s x + s` when `0 < s`. -/
theorem lt_fpRound_add {s : ℝ} (hs : 0 < s) (x : ℝ) : x < fpRound s x + s := by
  rw [fpRound_def]; calc x = s * (x / s) := (mul_div_cancel₀ x hs.ne').symm
    _ < s * ((⌊x / s⌋ : ℝ) + 1) := mul_lt_mul_of_pos_left (Int.lt_floor_add_one _) hs
    _ = s * (⌊x / s⌋ : ℝ) + s := by ring
/-- Downward rounding preserves nonnegativity when `0 ≤ s` and `0 ≤ x`. -/
theorem fpRound_nonneg {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) : 0 ≤ fpRound s x := by
  rw [fpRound_def]; rcases hs.eq_or_lt with rfl | h; · simp
  exact mul_nonneg h.le (by exact_mod_cast Int.floor_nonneg.mpr (div_nonneg hx h.le))
/-- Downward rounding is monotone when `0 ≤ s`. -/
theorem fpRound_monotone {s : ℝ} (hs : 0 ≤ s) : Monotone (fpRound s) := fun _ _ hxy ↦
  mul_le_mul_of_nonneg_left
    (Int.cast_le.mpr (Int.floor_mono (div_le_div_of_nonneg_right hxy hs))) hs
/-- A natural multiple `(k : ℝ) * s` lies at or below `fpRound s x` iff it lies at or below `x`. -/
theorem fpRound_mul_nat_le_iff {s : ℝ} (hs : 0 < s) (k : ℕ) (x : ℝ) :
    (k : ℝ) * s ≤ fpRound s x ↔ (k : ℝ) * s ≤ x := by
  rw [fpRound_def, mul_comm (k : ℝ) s, mul_le_mul_iff_right₀ hs]
  have hc : (k : ℝ) = ((k : ℤ) : ℝ) := by simp
  rw [hc, Int.cast_le, Int.le_floor, ← hc, le_div_iff₀ hs, mul_comm]
/-- For `0 < s` and `0 ≤ x`, `fpRound s x` equals `(Nat.floor (x / s) : ℝ) * s`. -/
theorem fpRound_eq_natFloor_mul {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    fpRound s x = (Nat.floor (x / s) : ℝ) * s := by
  have hy := div_nonneg hx hs.le
  rw [fpRound_def, Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hy,
    by exact_mod_cast Nat.lt_floor_add_one (x / s)⟩, Int.cast_natCast, mul_comm]
/-- Downward rounding fixes exact integer multiples `(n : ℝ) * s` when `s ≠ 0`. -/
theorem fpRound_intCast_mul {s : ℝ} (hs : s ≠ 0) (n : ℤ) :
    fpRound s ((n : ℝ) * s) = (n : ℝ) * s := by
  rw [fpRound_def, mul_div_cancel_right₀ _ hs, Int.floor_intCast, mul_comm]

/-- Base-10 fixed-point downward rounding `10^{-P} ⌊10^P x⌋`. -/
noncomputable def fpRound10 (P : ℤ) (x : ℝ) : ℝ := fpRound ((10 : ℝ) ^ (-P)) x
/-- Definitional formula for `fpRound10`. -/
theorem fpRound10_def (P : ℤ) (x : ℝ) : fpRound10 P x = fpRound ((10 : ℝ) ^ (-P)) x := rfl
/-- Base-2 fixed-point downward rounding `2^{-P} ⌊2^P x⌋` (binary integer-scaling variant). -/
noncomputable def fpRound2 (P : ℤ) (x : ℝ) : ℝ := fpRound ((2 : ℝ) ^ (-P)) x
/-- Definitional formula for `fpRound2`. -/
theorem fpRound2_def (P : ℤ) (x : ℝ) : fpRound2 P x = fpRound ((2 : ℝ) ^ (-P)) x := rfl
/-- Scaling base-2 rounded values by `2^P` recovers integer floor `⌊2^P * x⌋`. -/
theorem fpRound2_mul_two_zpow (P : ℤ) (x : ℝ) :
    (2 : ℝ) ^ P * fpRound2 P x = ⌊(2 : ℝ) ^ P * x⌋ := by
  rw [fpRound2_def, fpRound_def, ← mul_assoc, zpow_neg,
    mul_inv_cancel₀ (zpow_ne_zero P (by norm_num)), one_mul, div_inv_eq_mul, mul_comm x]

/-- Decimal precision `P = ⌈log_{10}(m^2 / (ε * \bar U))⌉` of Algorithm 4. -/
noncomputable def fptasPrecision (m : ℕ) (ε Ubar : ℝ) : ℤ :=
  ⌈Real.logb 10 ((m : ℝ) ^ 2 / (ε * Ubar))⌉
/-- Definitional formula for `fptasPrecision`. -/
theorem fptasPrecision_def (m : ℕ) (ε Ubar : ℝ) :
    fptasPrecision m ε Ubar = ⌈Real.logb 10 ((m : ℝ) ^ 2 / (ε * Ubar))⌉ := rfl
/-- Fixed-point grid step `s = 10^{-P}` of Algorithm 4. -/
noncomputable def fptasStep (m : ℕ) (ε Ubar : ℝ) : ℝ := (10 : ℝ) ^ (-fptasPrecision m ε Ubar)
/-- Definitional formula for `fptasStep`. -/
theorem fptasStep_def (m : ℕ) (ε Ubar : ℝ) :
    fptasStep m ε Ubar = (10 : ℝ) ^ (-fptasPrecision m ε Ubar) := rfl
/-- Binary precision `P_2 = ⌈log_2(m^2 / (ε * \bar U))⌉` for the base-2 variant. -/
noncomputable def fptasPrecision2 (m : ℕ) (ε Ubar : ℝ) : ℤ :=
  ⌈Real.logb 2 ((m : ℝ) ^ 2 / (ε * Ubar))⌉
/-- Definitional formula for `fptasPrecision2`. -/
theorem fptasPrecision2_def (m : ℕ) (ε Ubar : ℝ) :
    fptasPrecision2 m ε Ubar = ⌈Real.logb 2 ((m : ℝ) ^ 2 / (ε * Ubar))⌉ := rfl
/-- Fixed-point grid step `2^{-P_2}` for the base-2 variant. -/
noncomputable def fptasStep2 (m : ℕ) (ε Ubar : ℝ) : ℝ := (2 : ℝ) ^ (-fptasPrecision2 m ε Ubar)
/-- Definitional formula for `fptasStep2`. -/
theorem fptasStep2_def (m : ℕ) (ε Ubar : ℝ) :
    fptasStep2 m ε Ubar = (2 : ℝ) ^ (-fptasPrecision2 m ε Ubar) := rfl

private lemma zpow_neg_ceil_logb_le {b : ℝ} (hb : 1 < b) {m : ℕ} (hm : 1 ≤ m)
    {ε Ubar : ℝ} (hε : 0 < ε) (hU : 0 < Ubar) :
    b ^ (-⌈Real.logb b ((m : ℝ) ^ 2 / (ε * Ubar))⌉) ≤ ε * Ubar / (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have harg : 0 < (m : ℝ) ^ 2 / (ε * Ubar) := div_pos (sq_pos_of_pos hm_pos) (mul_pos hε hU)
  have hle : (m : ℝ) ^ 2 / (ε * Ubar) ≤ b ^ (⌈Real.logb b ((m : ℝ) ^ 2 / (ε * Ubar))⌉ : ℤ) := by
    rw [← Real.rpow_intCast, ← Real.logb_le_iff_le_rpow hb harg]; exact Int.le_ceil _
  rw [zpow_neg, inv_eq_one_div, div_le_iff₀ (zpow_pos (zero_lt_one.trans hb) _)]
  exact (by field_simp : (1 : ℝ) = (ε * Ubar / (m : ℝ) ^ 2) * ((m : ℝ) ^ 2 / (ε * Ubar))).trans_le
    (mul_le_mul_of_nonneg_left hle (div_pos (mul_pos hε hU) (sq_pos_of_pos hm_pos)).le)
private lemma div_zpow_neg_ceil_logb_lt {b : ℝ} (hb : 1 < b) {m : ℕ} (hm : 1 ≤ m)
    {ε Ubar : ℝ} (hε : 0 < ε) (hU : 0 < Ubar) :
    Ubar / b ^ (-⌈Real.logb b ((m : ℝ) ^ 2 / (ε * Ubar))⌉) < b * (m : ℝ) ^ 2 / ε := by
  have harg : 0 < (m : ℝ) ^ 2 / (ε * Ubar) :=
    div_pos (sq_pos_of_pos (Nat.cast_pos.mpr hm)) (mul_pos hε hU)
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hlt : b ^ (⌈Real.logb b ((m : ℝ) ^ 2 / (ε * Ubar))⌉ : ℤ) <
      b * ((m : ℝ) ^ 2 / (ε * Ubar)) := by
    rw [← Real.rpow_intCast]
    exact (Real.rpow_lt_rpow_of_exponent_lt hb (Int.ceil_lt_add_one _)).trans_eq (by
      rw [Real.rpow_add hb_pos, Real.rpow_logb hb_pos hb.ne' harg, Real.rpow_one, mul_comm])
  rw [zpow_neg, div_inv_eq_mul]; exact (mul_lt_mul_of_pos_left hlt hU).trans_eq (by field_simp)

/-- The fixed-point grid step `fptasStep m ε Ubar` is strictly positive. -/
theorem fptasStep_pos (m : ℕ) (ε Ubar : ℝ) : 0 < fptasStep m ε Ubar :=
  fptasStep_def m ε Ubar ▸ zpow_pos (by norm_num) _
/-- Step-size upper bound `fptasStep m ε Ubar ≤ ε * Ubar / m^2`. -/
theorem fptasStep_le {m : ℕ} {ε Ubar : ℝ} (hm : 1 ≤ m) (hε : 0 < ε) (hU : 0 < Ubar) :
    fptasStep m ε Ubar ≤ ε * Ubar / (m : ℝ) ^ 2 :=
  fptasStep_def m ε Ubar ▸ fptasPrecision_def m ε Ubar ▸
    zpow_neg_ceil_logb_le (by norm_num) hm hε hU
/-- Strict grid-ratio bound `Ubar / fptasStep m ε Ubar < 10 * m^2 / ε`. -/
theorem div_fptasStep_lt {m : ℕ} {ε Ubar : ℝ} (hm : 1 ≤ m) (hε : 0 < ε) (hU : 0 < Ubar) :
    Ubar / fptasStep m ε Ubar < 10 * (m : ℝ) ^ 2 / ε :=
  fptasStep_def m ε Ubar ▸ fptasPrecision_def m ε Ubar ▸
    div_zpow_neg_ceil_logb_lt (by norm_num) hm hε hU
/-- Finite grid cardinality bound `⌊Ubar / s⌋ + 1 < 10 * m^2 / ε + 1`. -/
theorem fptasGridSize_lt {m : ℕ} {ε Ubar : ℝ} (hm : 1 ≤ m) (hε : 0 < ε) (hU : 0 < Ubar) :
    ((Nat.floor (Ubar / fptasStep m ε Ubar) + 1 : ℕ) : ℝ) < 10 * (m : ℝ) ^ 2 / ε + 1 := by
  push_cast; have hfl := Nat.floor_le (div_nonneg hU.le (fptasStep_pos m ε Ubar).le)
  linarith [div_fptasStep_lt hm hε hU]
/-- The binary fixed-point grid step `fptasStep2 m ε Ubar` is strictly positive. -/
theorem fptasStep2_pos (m : ℕ) (ε Ubar : ℝ) : 0 < fptasStep2 m ε Ubar :=
  fptasStep2_def m ε Ubar ▸ zpow_pos (by norm_num) _
/-- Step-size upper bound for the base-2 variant: `fptasStep2 m ε Ubar ≤ ε * Ubar / m^2`. -/
theorem fptasStep2_le {m : ℕ} {ε Ubar : ℝ} (hm : 1 ≤ m) (hε : 0 < ε) (hU : 0 < Ubar) :
    fptasStep2 m ε Ubar ≤ ε * Ubar / (m : ℝ) ^ 2 :=
  fptasStep2_def m ε Ubar ▸ fptasPrecision2_def m ε Ubar ▸
    zpow_neg_ceil_logb_le (by norm_num) hm hε hU
/-- Strict grid-ratio bound for the base-2 variant: `Ubar / fptasStep2 m ε Ubar < 2 * m^2 / ε`. -/
theorem div_fptasStep2_lt {m : ℕ} {ε Ubar : ℝ} (hm : 1 ≤ m) (hε : 0 < ε) (hU : 0 < Ubar) :
    Ubar / fptasStep2 m ε Ubar < 2 * (m : ℝ) ^ 2 / ε :=
  fptasStep2_def m ε Ubar ▸ fptasPrecision2_def m ε Ubar ▸
    div_zpow_neg_ceil_logb_lt (by norm_num) hm hε hU

end FixedPoint

/-! ### 2. Complementary Minimum-Cost Dynamic Program (Eq. (25)–(26)) -/

section CostMinDP
variable {m : ℕ}

/-- Valuation decrement `Δ_j(v)` in Eq. (26): `⊤` when `fj = 1`, else
`fpRound s (fj / (1 - fj) * (tj - v))`. -/
noncomputable def fptasDelta (s tj fj : ℝ) (v : ℝ) : WithTop ℝ :=
  if fj = 1 then ⊤ else ↑(fpRound s (fj / (1 - fj) * (tj - v)))
/-- Definitional formula for `fptasDelta`. -/
theorem fptasDelta_def (s tj fj v : ℝ) :
    fptasDelta s tj fj v = if fj = 1 then ⊤ else ↑(fpRound s (fj / (1 - fj) * (tj - v))) := rfl
/-- At `fj = 1`, `fptasDelta` evaluates to `⊤`. -/
@[simp, grind =] theorem fptasDelta_one (s tj v : ℝ) : fptasDelta s tj 1 v = ⊤ := by
  simp [fptasDelta_def]
/-- When `fj ≠ 1`, `fptasDelta` evaluates to the rounded decrement coerced to `WithTop ℝ`. -/
@[simp] theorem fptasDelta_ne_one {s tj fj : ℝ} (hfj : fj ≠ 1) (v : ℝ) :
    fptasDelta s tj fj v = ↑(fpRound s (fj / (1 - fj) * (tj - v))) := by
  simp [fptasDelta_def, hfj]

/-- Subproblem grid index corresponding to `v - Δ_j(v)` clamped at `0` for `v = (k : ℝ) * s`. -/
noncomputable def fptasPrevIdx (s tj fj : ℝ) (k : ℕ) : ℕ :=
  match fptasDelta s tj fj ((k : ℝ) * s) with
  | ⊤ => 0 | (Δ : ℝ) => Nat.floor (((k : ℝ) * s - Δ) / s)
/-- Definitional formula for `fptasPrevIdx`. -/
theorem fptasPrevIdx_def (s tj fj : ℝ) (k : ℕ) :
    fptasPrevIdx s tj fj k = match fptasDelta s tj fj ((k : ℝ) * s) with
      | ⊤ => 0 | (Δ : ℝ) => Nat.floor (((k : ℝ) * s - Δ) / s) := rfl
/-- At `fj = 1`, `fptasPrevIdx` equals `0`. -/
@[simp, grind =] theorem fptasPrevIdx_one (s tj : ℝ) (k : ℕ) : fptasPrevIdx s tj 1 k = 0 := by
  simp [fptasPrevIdx_def]
/-- When `fj ≠ 1`, `fptasPrevIdx` evaluates to `Nat.floor ((k * s - fpRound s ...) / s)`. -/
theorem fptasPrevIdx_ne_one {s tj fj : ℝ} (hfj : fj ≠ 1) (k : ℕ) :
    fptasPrevIdx s tj fj k =
      Nat.floor (((k : ℝ) * s - fpRound s (fj / (1 - fj) * (tj - (k : ℝ) * s))) / s) := by
  simp [fptasPrevIdx_def, hfj]

/-- The predecessor grid index `fptasPrevIdx s tj fj k` never exceeds `k`. -/
theorem fptasPrevIdx_le {s tj fj : ℝ} (hs : 0 < s) (hfj0 : 0 ≤ fj) (hfj1 : fj ≤ 1)
    {k : ℕ} (hk : (k : ℝ) * s ≤ tj) : fptasPrevIdx s tj fj k ≤ k := by
  by_cases h1 : fj = 1; · subst h1; simp
  rw [fptasPrevIdx_ne_one h1]
  have hΔ := fpRound_nonneg hs.le (mul_nonneg (div_nonneg hfj0
    (sub_pos.mpr (lt_of_le_of_ne hfj1 h1)).le) (sub_nonneg.mpr hk))
  exact Nat.floor_le_of_le ((div_le_iff₀ hs).mpr (by linarith))
private lemma fptasPrevIdx_mono_k {s tj fj : ℝ} (hs : 0 < s) (hfj0 : 0 ≤ fj) (hfj1 : fj ≤ 1) :
    Monotone (fptasPrevIdx s tj fj) := fun k₁ k₂ hk ↦ by
  by_cases h1 : fj = 1; · subst h1; simp
  rw [fptasPrevIdx_ne_one h1, fptasPrevIdx_ne_one h1]
  have hΔ := fpRound_monotone hs.le (mul_le_mul_of_nonneg_left
    (by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hs.le] :
      tj - (k₂ : ℝ) * s ≤ tj - (k₁ : ℝ) * s)
    (div_nonneg hfj0 (sub_pos.mpr (lt_of_le_of_ne hfj1 h1)).le))
  exact Nat.floor_mono (div_le_div_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hs.le, hΔ]) hs.le)
/-- Rounding `Δ_j(v)` downward preserves `(k : ℝ) * s ≤ (1 - fj) * (k' * s) + fj * tj`. -/
theorem le_one_sub_mul_fptasPrevIdx {s tj fj : ℝ} (hs : 0 < s) (hfj0 : 0 ≤ fj)
    (hfj1 : fj ≤ 1) {k : ℕ} (hk : (k : ℝ) * s ≤ tj) :
    (k : ℝ) * s ≤ (1 - fj) * ((fptasPrevIdx s tj fj k : ℝ) * s) + fj * tj := by
  by_cases h1 : fj = 1; · subst h1; simpa using hk
  rw [fptasPrevIdx_ne_one h1]
  set q := fj / (1 - fj) * (tj - (k : ℝ) * s); set Δ := fpRound s q
  have hsub : (k : ℝ) * s - Δ ≤ (Nat.floor (((k : ℝ) * s - Δ) / s) : ℝ) * s := by
    have hdiv : ((k : ℝ) * s - Δ) / s = (((k : ℤ) - ⌊q / s⌋ : ℤ) : ℝ) := by
      simp only [Δ, fpRound_def, Int.cast_sub, Int.cast_natCast]; field_simp [hs.ne']
    by_cases hnn : 0 ≤ ((k : ℝ) * s - Δ) / s
    · have hz : (0 : ℤ) ≤ (k : ℤ) - ⌊q / s⌋ := by rw [hdiv] at hnn; exact_mod_cast hnn
      rw [show (Nat.floor (((k : ℝ) * s - Δ) / s) : ℝ) = ((k : ℝ) * s - Δ) / s from by
        rw [hdiv, ← Int.toNat_of_nonneg hz, Int.cast_natCast, Nat.floor_natCast],
        div_mul_cancel₀ _ hs.ne']
    · have hneg := (div_lt_iff₀ hs).mp (lt_of_not_ge hnn)
      exact (by linarith : (k : ℝ) * s - Δ ≤ 0).trans (mul_nonneg (Nat.cast_nonneg _) hs.le)
  have h1mj : 0 < 1 - fj := sub_pos.mpr (lt_of_le_of_ne hfj1 h1)
  have hmul : (1 - fj) * Δ ≤ fj * (tj - (k : ℝ) * s) :=
    (mul_le_mul_of_nonneg_left (fpRound_le hs _) h1mj.le).trans_eq
      (by simp only [q]; field_simp [h1mj.ne'])
  linarith [mul_le_mul_of_nonneg_left hsub h1mj.le]

/-- Complementary minimum-cost DP table `G[j, k \cdot s] \in \mathbb{R} \cup \{\infty\}`
(Eq. (25)–(26)) indexed by sorted school prefix `j` and grid index `k`. -/
noncomputable def fptasCostSorted (t' f' g' : Fin m → ℝ) (s : ℝ) : ℕ → ℕ → WithTop ℝ
  | _, 0 => 0
  | 0, _ + 1 => ⊤
  | j + 1, k + 1 =>
    if hj : j < m then
      if t' ⟨j, hj⟩ < ((k + 1 : ℕ) : ℝ) * s then ⊤
      else min (fptasCostSorted t' f' g' s j (k + 1)) ((g' ⟨j, hj⟩ : WithTop ℝ) +
        fptasCostSorted t' f' g' s j (fptasPrevIdx s (t' ⟨j, hj⟩) (f' ⟨j, hj⟩) (k + 1)))
    else fptasCostSorted t' f' g' s j (k + 1)
/-- At grid index `0`, `fptasCostSorted` equals `0` for every prefix `j`. -/
@[simp, grind =] theorem fptasCostSorted_k_zero (t' f' g' : Fin m → ℝ) (s : ℝ) (j : ℕ) :
    fptasCostSorted t' f' g' s j 0 = 0 := by cases j <;> simp [fptasCostSorted]
/-- At prefix `0` and grid index `k + 1`, `fptasCostSorted` equals `⊤`. -/
@[simp, grind =] theorem fptasCostSorted_zero_succ (t' f' g' : Fin m → ℝ) (s : ℝ) (k : ℕ) :
    fptasCostSorted t' f' g' s 0 (k + 1) = ⊤ := rfl
/-- Step recurrence equation for `fptasCostSorted` at `(j + 1, k + 1)`. -/
theorem fptasCostSorted_succ_succ (t' f' g' : Fin m → ℝ) (s : ℝ) (j k : ℕ) :
    fptasCostSorted t' f' g' s (j + 1) (k + 1) =
      if hj : j < m then
        if t' ⟨j, hj⟩ < ((k + 1 : ℕ) : ℝ) * s then ⊤
        else min (fptasCostSorted t' f' g' s j (k + 1)) ((g' ⟨j, hj⟩ : WithTop ℝ) +
          fptasCostSorted t' f' g' s j (fptasPrevIdx s (t' ⟨j, hj⟩) (f' ⟨j, hj⟩) (k + 1)))
      else fptasCostSorted t' f' g' s j (k + 1) := rfl
/-- When `j < m` and `t' ⟨j, hj⟩ < (k + 1 : ℝ) * s`, `fptasCostSorted` equals `⊤`. -/
theorem fptasCostSorted_succ_of_lt (t' f' g' : Fin m → ℝ) (s : ℝ) {j k : ℕ}
    (hj : j < m) (ht : t' ⟨j, hj⟩ < ((k + 1 : ℕ) : ℝ) * s) :
    fptasCostSorted t' f' g' s (j + 1) (k + 1) = ⊤ := by
  simp only [fptasCostSorted_succ_succ, hj, ↓reduceDIte, ht, ↓reduceIte]
/-- When `j < m` and `(k + 1 : ℝ) * s ≤ t' ⟨j, hj⟩`, `fptasCostSorted` takes the `min` branch. -/
theorem fptasCostSorted_succ_of_le (t' f' g' : Fin m → ℝ) (s : ℝ) {j k : ℕ}
    (hj : j < m) (ht : ((k + 1 : ℕ) : ℝ) * s ≤ t' ⟨j, hj⟩) :
    fptasCostSorted t' f' g' s (j + 1) (k + 1) =
      min (fptasCostSorted t' f' g' s j (k + 1)) ((g' ⟨j, hj⟩ : WithTop ℝ) +
        fptasCostSorted t' f' g' s j (fptasPrevIdx s (t' ⟨j, hj⟩) (f' ⟨j, hj⟩) (k + 1))) := by
  simp only [fptasCostSorted_succ_succ, hj, ↓reduceDIte, not_lt_of_ge ht, ↓reduceIte]
/-- Stabilization of `fptasCostSorted` for prefix lengths `j ≥ m`. -/
theorem fptasCostSorted_succ_of_ge (t' f' g' : Fin m → ℝ) (s : ℝ) {j : ℕ}
    (hj : m ≤ j) (k : ℕ) :
    fptasCostSorted t' f' g' s (j + 1) k = fptasCostSorted t' f' g' s j k := by
  cases k with | zero => simp | succ k =>
    simp only [fptasCostSorted_succ_succ, not_lt_of_ge hj, ↓reduceDIte]

/-- Nonnegativity of `fptasCostSorted` whenever `∀ i, 0 ≤ g' i`. -/
theorem fptasCostSorted_nonneg (t' f' : Fin m → ℝ) {g' : Fin m → ℝ}
    (hg' : ∀ i, 0 ≤ g' i) (s : ℝ) (j k : ℕ) : 0 ≤ fptasCostSorted t' f' g' s j k := by
  induction j generalizing k with
  | zero => cases k <;> simp
  | succ j ih =>
    cases k with | zero => simp | succ k =>
      rw [fptasCostSorted_succ_succ]; split_ifs
      · exact le_top
      · exact le_min (ih _) (by simpa using add_le_add (WithTop.coe_nonneg.mpr (hg' _)) (ih _))
      · exact ih _

/-- Monotonicity of `fptasCostSorted` in the grid index `k` when `0 < s`, `0 ≤ f' ≤ 1`, and
`0 ≤ g'`. -/
theorem fptasCostSorted_mono_k (t' : Fin m → ℝ) {f' g' : Fin m → ℝ}
    (hf' : ∀ i, 0 ≤ f' i ∧ f' i ≤ 1) (hg' : ∀ i, 0 ≤ g' i) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    Monotone (fptasCostSorted t' f' g' s j) := fun k₁ k₂ hk ↦ by
  induction j generalizing k₁ k₂ with
  | zero =>
    cases k₁ with
    | zero => cases k₂ <;> simp
    | succ k₁ => obtain ⟨k₂', rfl⟩ : ∃ k₂', k₂ = k₂' + 1 := ⟨k₂ - 1, by omega⟩; simp
  | succ j ih =>
    cases k₁ with
    | zero => rw [fptasCostSorted_k_zero]; exact fptasCostSorted_nonneg t' f' hg' s (j + 1) k₂
    | succ k₁ =>
      obtain ⟨k₂', rfl⟩ : ∃ k₂', k₂ = k₂' + 1 := ⟨k₂ - 1, by omega⟩
      by_cases hj : j < m
      · by_cases ht₂ : t' ⟨j, hj⟩ < ((k₂' + 1 : ℕ) : ℝ) * s
        · rw [fptasCostSorted_succ_of_lt t' f' g' s hj ht₂]; exact le_top
        · have ht₂' : ((k₂' + 1 : ℕ) : ℝ) * s ≤ t' ⟨j, hj⟩ := not_lt.mp ht₂
          rw [fptasCostSorted_succ_of_le t' f' g' s hj
              ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hs.le).trans ht₂'),
            fptasCostSorted_succ_of_le t' f' g' s hj ht₂']
          exact min_le_min (ih _ _ hk) (add_le_add_right
            (ih _ _ (fptasPrevIdx_mono_k hs (hf' ⟨j, hj⟩).1 (hf' ⟨j, hj⟩).2 hk)) _)
      · rw [fptasCostSorted_succ_of_ge t' f' g' s (not_lt.mp hj),
          fptasCostSorted_succ_of_ge t' f' g' s (not_lt.mp hj)]; exact ih _ _ hk

private lemma fptasCostSorted_eq_top_of_lt (t' f' g' : Fin m → ℝ) (s : ℝ) {j k : ℕ}
    (hbound : ∀ i : Fin m, i.1 < j → t' i < ((k + 1 : ℕ) : ℝ) * s) :
    fptasCostSorted t' f' g' s j (k + 1) = ⊤ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases hj : j < m
    · rw [fptasCostSorted_succ_of_lt t' f' g' s hj (hbound ⟨j, hj⟩ (Nat.lt_succ_self j))]
    · rw [fptasCostSorted_succ_of_ge t' f' g' s (not_lt.mp hj)]
      exact ih fun i hi ↦ hbound i (Nat.lt_succ_of_lt hi)

/-- Antitonicity of `fptasCostSorted` in the school prefix `j` when `t'` is monotone ascending. -/
theorem fptasCostSorted_antitone_j {t' : Fin m → ℝ} (ht' : Monotone t')
    (f' g' : Fin m → ℝ) (s : ℝ) (k : ℕ) : Antitone (fun j ↦ fptasCostSorted t' f' g' s j k) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  cases k with | zero => simp | succ k =>
    by_cases hj : j < m
    · by_cases hlt : t' ⟨j, hj⟩ < ((k + 1 : ℕ) : ℝ) * s
      · rw [fptasCostSorted_eq_top_of_lt t' f' g' s fun i hi ↦
          (ht' (Fin.le_def.mpr hi.le)).trans_lt hlt]; exact le_top
      · rw [fptasCostSorted_succ_of_le t' f' g' s hj (not_lt.mp hlt)]; exact min_le_left _ _
    · rw [fptasCostSorted_succ_of_ge t' f' g' s (not_lt.mp hj)]

end CostMinDP

end Papers.arxiv_2205_01869

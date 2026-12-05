module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Wang, Ziyang Lu, Zhaojun Lan, Gennian
   Ge, Yiwei Zhang, "Coding schemes for locally balanced constraints", arXiv:2201.12238 (v1),
   https://arxiv.org/abs/2201.12238. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12238.FastOctDP

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exact Table 4 Parameters and Bounded-Horizon Optimality for Graph-Search Coding

This module verifies all parameter entries `(s', m')` reported in Table 4 (Section IV,
, lines 288–302) of Wang, Lu, Lan, Ge, and Zhang (`arXiv:2201.12238v1`) for
`4 ≤ ℓ ≤ 14` (`Even ℓ`) and `δ ∈ {1, 2}` under standard Lean axioms, together with bounded-horizon
rate optimality theorems (`ℓ - 1 ≤ m ≤ 15` for the ten entries attaining their maximum on
`m ≤ 15`, and `ℓ - 1 ≤ m ≤ 14` together with the `m = 15` rate improvement `13 / 15 > 12 / 14`
for `(ℓ, δ) ∈ {(12, 2), (14, 2)}`). The closed-form `(ℓ, δ) = (4, 2)` entry (`s' / m' = 3 / 3 = 1`
across all `m ≥ 3`) is proved in `Papers.arxiv_2201_12238.SuffixCoreReduction`.

## Main declarations

- Exact Table 4 out-degree exponents `algorithm1OutDegExp ℓ δ m' = s'`:
  `algorithm1OutDegExp_four_one_thirteen`, `algorithm1OutDegExp_six_one_fifteen`,
  `algorithm1OutDegExp_eight_one_thirteen`, `algorithm1OutDegExp_ten_one_fifteen`,
  `algorithm1OutDegExp_twelve_one_fifteen`, `algorithm1OutDegExp_fourteen_one_fifteen`,
  `algorithm1OutDegExp_six_two_fifteen`, `algorithm1OutDegExp_eight_two_fourteen`,
  `algorithm1OutDegExp_ten_two_nine`, `algorithm1OutDegExp_twelve_two_fourteen`, and
  `algorithm1OutDegExp_fourteen_two_fourteen`.
- Bounded-horizon rate optimality theorems:
  `graphSearchRate_four_one_optimal_le_fifteen`, `graphSearchRate_six_one_optimal_le_fifteen`,
  `graphSearchRate_eight_one_optimal_le_fifteen`, `graphSearchRate_ten_one_optimal_le_fifteen`,
  `graphSearchRate_twelve_one_optimal_le_fifteen`,
  `graphSearchRate_fourteen_one_optimal_le_fifteen`,
  `graphSearchRate_six_two_optimal_le_fifteen`, `graphSearchRate_eight_two_optimal_le_fifteen`,
  `graphSearchRate_ten_two_optimal_le_fifteen`,
  `graphSearchRate_twelve_two_optimal_le_fourteen`, and
  `graphSearchRate_fourteen_two_optimal_le_fourteen`.
- Horizon-15 improvements for `(12, 2)` and `(14, 2)`:
  `algorithm1OutDegExp_twelve_two_fifteen`, `graphSearchRate_twelve_two_fourteen_lt_fifteen`,
  `algorithm1OutDegExp_fourteen_two_fifteen`, and
  `graphSearchRate_fourteen_two_fourteen_lt_fifteen`.

## Source correspondence

Corresponds to Table 4 (lines 288–302) of Section IV in
`Coding-for-locally-balanced-ISIT.tex`.

## Formalization Notes

Table 4 reports computer-search rates without stating the search horizon on the block length `m`:
the ten entries other than `(12, 2)` and `(14, 2)` maximize `s(m) / m` over `ℓ - 1 ≤ m ≤ 15`,
whereas for `(12, 2)` and `(14, 2)` the reported `12 / 14` maximizes `s(m) / m` over `m ≤ 14`
while `m = 15` already achieves `algorithm1OutDegExp ℓ 2 15 = 13` with strictly larger rate
`13 / 15 > 12 / 14`.
-/

public section

namespace Papers.arxiv_2201_12238

section TableFourVerification

private lemma rate_le_of_nat_mul_le {s m s' m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (hle : s * m' ≤ s' * m) :
    (s : ℝ) / (m : ℝ) ≤ (s' : ℝ) / (m' : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hle

private lemma mul_le_of_le {a u m' b : ℕ} (ha : a ≤ u) (hu : u * m' ≤ b) : a * m' ≤ b :=
  le_trans (Nat.mul_le_mul_right m' ha) hu

private lemma algorithm1OutDegExp_eq_of_octFix_peelEmpty {q δ m s kFix kEmp : ℕ}
    (hℓ : Even (q + 5)) (hδ : 0 < δ) (hm : q + 4 ≤ m)
    (hfix : octCheckFixLower q δ m s kFix = true)
    (hemp : octCheckPeelEmpty q δ m s kEmp = true) :
    algorithm1OutDegExp (q + 5) δ m = s :=
  le_antisymm (algorithm1OutDegExp_le_of_octPeelEmpty hm kEmp hemp)
    (le_algorithm1OutDegExp_of_octFix hℓ hδ hm kFix hfix)

private lemma algorithm1OutDegExp_eq_of_octCert_peelEmpty {q δ m s cert kEmp : ℕ}
    (hℓ : Even (q + 5)) (hδ : 0 < δ) (hm : q + 4 ≤ m)
    (hcert : octCheckCertLower q δ m s cert = true)
    (hemp : octCheckPeelEmpty q δ m s kEmp = true) :
    algorithm1OutDegExp (q + 5) δ m = s :=
  le_antisymm (algorithm1OutDegExp_le_of_octPeelEmpty hm kEmp hemp)
    (le_algorithm1OutDegExp_of_octCert hℓ hδ hm hcert)

private def packWords64BE : ℕ → List ℕ → ℕ
  | acc, [] => acc
  | acc, w :: ws => forceNat (acc * 18446744073709551616 + w) fun acc' ↦ packWords64BE acc' ws

/-! ### `(ℓ, δ) = (4, 1)`: `s(13) = 11` (rate `11 / 13`) -/

/-- Exact Table 4 value `algorithm1OutDegExp 4 1 13 = 11` (rate `11 / 13`). -/
theorem algorithm1OutDegExp_four_one_thirteen : algorithm1OutDegExp 4 1 13 = 11 := by
  rw [algorithm1OutDegExp_eq_suffixCoreExp 4 1 13 (by decide) (by decide)]
  decide

private lemma suffixCoreExp_four_one_le (m : ℕ) (hm1 : 3 ≤ m) (hm2 : m ≤ 15) :
    suffixCoreExp 4 1 m * 13 ≤ 11 * m := by
  interval_cases m <;> decide

/-- Bounded-horizon optimality of `m' = 13` (rate `11 / 13`) for `(ℓ, δ) = (4, 1)` on
`3 ≤ m ≤ 15`. -/
theorem graphSearchRate_four_one_optimal_le_fifteen (m : ℕ) (hm1 : 3 ≤ m) (hm2 : m ≤ 15) :
    (algorithm1OutDegExp 4 1 m : ℝ) / (m : ℝ) ≤
      (algorithm1OutDegExp 4 1 13 : ℝ) / (13 : ℝ) := by
  rw [algorithm1OutDegExp_four_one_thirteen,
    algorithm1OutDegExp_eq_suffixCoreExp 4 1 m (by decide) hm1]
  exact rate_le_of_nat_mul_le (by omega) (by decide) (suffixCoreExp_four_one_le m hm1 hm2)

/-! ### `(ℓ, δ) = (6, 1)`: `s(15) = 12` (rate `12 / 15 = 4 / 5`) -/

/-- Exact Table 4 value `algorithm1OutDegExp 6 1 15 = 12` (rate `12 / 15`). -/
theorem algorithm1OutDegExp_six_one_fifteen : algorithm1OutDegExp 6 1 15 = 12 :=
  algorithm1OutDegExp_eq_of_octFix_peelEmpty (q := 1) (by decide) (by decide) (by decide)
    (kFix := 3) (kEmp := 1) (by decide) (by decide)

private lemma six_one_ub_5 : algorithm1OutDegExp 6 1 5 ≤ 4 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 1 (by decide)
private lemma six_one_ub_6 : algorithm1OutDegExp 6 1 6 ≤ 4 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 2 (by decide)
private lemma six_one_ub_7 : algorithm1OutDegExp 6 1 7 ≤ 5 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 2 (by decide)
private lemma six_one_ub_8 : algorithm1OutDegExp 6 1 8 ≤ 6 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 2 (by decide)
private lemma six_one_ub_9 : algorithm1OutDegExp 6 1 9 ≤ 7 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 1 (by decide)
private lemma six_one_ub_10 : algorithm1OutDegExp 6 1 10 ≤ 8 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 1 (by decide)
private lemma six_one_ub_11 : algorithm1OutDegExp 6 1 11 ≤ 8 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 3 (by decide)
private lemma six_one_ub_12 : algorithm1OutDegExp 6 1 12 ≤ 9 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 2 (by decide)
private lemma six_one_ub_13 : algorithm1OutDegExp 6 1 13 ≤ 10 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 2 (by decide)
private lemma six_one_ub_14 : algorithm1OutDegExp 6 1 14 ≤ 11 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 2 (by decide)

/-- Bounded-horizon optimality of `m' = 15` (rate `12 / 15`) for `(ℓ, δ) = (6, 1)` on
`5 ≤ m ≤ 15`. -/
theorem graphSearchRate_six_one_optimal_le_fifteen (m : ℕ) (hm1 : 5 ≤ m) (hm2 : m ≤ 15) :
    (algorithm1OutDegExp 6 1 m : ℝ) / (m : ℝ) ≤
      (algorithm1OutDegExp 6 1 15 : ℝ) / (15 : ℝ) := by
  rw [algorithm1OutDegExp_six_one_fifteen]
  refine rate_le_of_nat_mul_le (by omega) (by decide) ?_
  interval_cases m
  · exact mul_le_of_le six_one_ub_5 (by decide)
  · exact mul_le_of_le six_one_ub_6 (by decide)
  · exact mul_le_of_le six_one_ub_7 (by decide)
  · exact mul_le_of_le six_one_ub_8 (by decide)
  · exact mul_le_of_le six_one_ub_9 (by decide)
  · exact mul_le_of_le six_one_ub_10 (by decide)
  · exact mul_le_of_le six_one_ub_11 (by decide)
  · exact mul_le_of_le six_one_ub_12 (by decide)
  · exact mul_le_of_le six_one_ub_13 (by decide)
  · exact mul_le_of_le six_one_ub_14 (by decide)
  · rw [algorithm1OutDegExp_six_one_fifteen]

/-! ### `(ℓ, δ) = (8, 1)`: `s(13) = 10` (rate `10 / 13`) -/

/-- Exact Table 4 value `algorithm1OutDegExp 8 1 13 = 10` (rate `10 / 13`). -/
theorem algorithm1OutDegExp_eight_one_thirteen : algorithm1OutDegExp 8 1 13 = 10 :=
  algorithm1OutDegExp_eq_of_octFix_peelEmpty (q := 3) (by decide) (by decide) (by decide)
    (kFix := 4) (kEmp := 2) (by decide) (by decide)

private lemma eight_one_ub_7 : algorithm1OutDegExp 8 1 7 ≤ 5 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 3) (by decide) 2 (by decide)
private lemma eight_one_ub_8 : algorithm1OutDegExp 8 1 8 ≤ 6 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 3) (by decide) 2 (by decide)
private lemma eight_one_ub_9 : algorithm1OutDegExp 8 1 9 ≤ 6 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 3) (by decide) 4 (by decide)
private lemma eight_one_ub_10 : algorithm1OutDegExp 8 1 10 ≤ 7 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 3) (by decide) 3 (by decide)
private lemma eight_one_ub_11 : algorithm1OutDegExp 8 1 11 ≤ 8 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 3) (by decide) 2 (by decide)
private lemma eight_one_ub_12 : algorithm1OutDegExp 8 1 12 ≤ 9 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 3) (by decide) 2 (by decide)
private lemma eight_one_ub_14 : algorithm1OutDegExp 8 1 14 ≤ 10 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 3) (by decide) 5 (by decide)
private lemma eight_one_ub_15 : algorithm1OutDegExp 8 1 15 ≤ 11 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 3) (by decide) 4 (by decide)

/-- Bounded-horizon optimality of `m' = 13` (rate `10 / 13`) for `(ℓ, δ) = (8, 1)` on
`7 ≤ m ≤ 15`. -/
theorem graphSearchRate_eight_one_optimal_le_fifteen (m : ℕ) (hm1 : 7 ≤ m) (hm2 : m ≤ 15) :
    (algorithm1OutDegExp 8 1 m : ℝ) / (m : ℝ) ≤
      (algorithm1OutDegExp 8 1 13 : ℝ) / (13 : ℝ) := by
  rw [algorithm1OutDegExp_eight_one_thirteen]
  refine rate_le_of_nat_mul_le (by omega) (by decide) ?_
  interval_cases m
  · exact mul_le_of_le eight_one_ub_7 (by decide)
  · exact mul_le_of_le eight_one_ub_8 (by decide)
  · exact mul_le_of_le eight_one_ub_9 (by decide)
  · exact mul_le_of_le eight_one_ub_10 (by decide)
  · exact mul_le_of_le eight_one_ub_11 (by decide)
  · exact mul_le_of_le eight_one_ub_12 (by decide)
  · rw [algorithm1OutDegExp_eight_one_thirteen]
  · exact mul_le_of_le eight_one_ub_14 (by decide)
  · exact mul_le_of_le eight_one_ub_15 (by decide)

/-! ### `(ℓ, δ) = (10, 1)`: `s(15) = 11` (rate `11 / 15`) -/

/-- Exact Table 4 value `algorithm1OutDegExp 10 1 15 = 11` (rate `11 / 15`). -/
theorem algorithm1OutDegExp_ten_one_fifteen : algorithm1OutDegExp 10 1 15 = 11 :=
  algorithm1OutDegExp_eq_of_octFix_peelEmpty (q := 5) (by decide) (by decide) (by decide)
    (kFix := 4) (kEmp := 3) (by decide) (by decide)

private lemma ten_one_ub_9 : algorithm1OutDegExp 10 1 9 ≤ 6 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 5) (by decide) 4 (by decide)
private lemma ten_one_ub_10 : algorithm1OutDegExp 10 1 10 ≤ 7 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 5) (by decide) 3 (by decide)
private lemma ten_one_ub_11 : algorithm1OutDegExp 10 1 11 ≤ 8 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 5) (by decide) 2 (by decide)
private lemma ten_one_ub_12 : algorithm1OutDegExp 10 1 12 ≤ 8 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 5) (by decide) 20 (by decide)
private lemma ten_one_ub_13 : algorithm1OutDegExp 10 1 13 ≤ 9 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 5) (by decide) 6 (by decide)
private lemma ten_one_ub_14 : algorithm1OutDegExp 10 1 14 ≤ 10 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 5) (by decide) 4 (by decide)

/-- Bounded-horizon optimality of `m' = 15` (rate `11 / 15`) for `(ℓ, δ) = (10, 1)` on
`9 ≤ m ≤ 15`. -/
theorem graphSearchRate_ten_one_optimal_le_fifteen (m : ℕ) (hm1 : 9 ≤ m) (hm2 : m ≤ 15) :
    (algorithm1OutDegExp 10 1 m : ℝ) / (m : ℝ) ≤
      (algorithm1OutDegExp 10 1 15 : ℝ) / (15 : ℝ) := by
  rw [algorithm1OutDegExp_ten_one_fifteen]
  refine rate_le_of_nat_mul_le (by omega) (by decide) ?_
  interval_cases m
  · exact mul_le_of_le ten_one_ub_9 (by decide)
  · exact mul_le_of_le ten_one_ub_10 (by decide)
  · exact mul_le_of_le ten_one_ub_11 (by decide)
  · exact mul_le_of_le ten_one_ub_12 (by decide)
  · exact mul_le_of_le ten_one_ub_13 (by decide)
  · exact mul_le_of_le ten_one_ub_14 (by decide)
  · rw [algorithm1OutDegExp_ten_one_fifteen]

/-! ### `(ℓ, δ) = (12, 1)`: `s(15) = 11` (rate `11 / 15`) -/

/-- Exact Table 4 value `algorithm1OutDegExp 12 1 15 = 11` (rate `11 / 15`). -/
theorem algorithm1OutDegExp_twelve_one_fifteen : algorithm1OutDegExp 12 1 15 = 11 :=
  algorithm1OutDegExp_eq_of_octFix_peelEmpty (q := 7) (by decide) (by decide) (by decide)
    (kFix := 5) (kEmp := 3) (by decide) (by decide)

private lemma twelve_one_ub_11 : algorithm1OutDegExp 12 1 11 ≤ 8 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 7) (by decide) 2 (by decide)
private lemma twelve_one_ub_12 : algorithm1OutDegExp 12 1 12 ≤ 8 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 7) (by decide) 9 (by decide)
private lemma twelve_one_ub_13 : algorithm1OutDegExp 12 1 13 ≤ 9 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 7) (by decide) 5 (by decide)
private lemma twelve_one_ub_14 : algorithm1OutDegExp 12 1 14 ≤ 10 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 7) (by decide) 3 (by decide)

/-- Bounded-horizon optimality of `m' = 15` (rate `11 / 15`) for `(ℓ, δ) = (12, 1)` on
`11 ≤ m ≤ 15`. -/
theorem graphSearchRate_twelve_one_optimal_le_fifteen (m : ℕ) (hm1 : 11 ≤ m) (hm2 : m ≤ 15) :
    (algorithm1OutDegExp 12 1 m : ℝ) / (m : ℝ) ≤
      (algorithm1OutDegExp 12 1 15 : ℝ) / (15 : ℝ) := by
  rw [algorithm1OutDegExp_twelve_one_fifteen]
  refine rate_le_of_nat_mul_le (by omega) (by decide) ?_
  interval_cases m
  · exact mul_le_of_le twelve_one_ub_11 (by decide)
  · exact mul_le_of_le twelve_one_ub_12 (by decide)
  · exact mul_le_of_le twelve_one_ub_13 (by decide)
  · exact mul_le_of_le twelve_one_ub_14 (by decide)
  · rw [algorithm1OutDegExp_twelve_one_fifteen]

/-! ### `(ℓ, δ) = (14, 1)`: `s(15) = 11` (rate `11 / 15`) -/

private def cert14_1_15 : ℕ := packWords64BE 0 [
  0x70017177c, 0x17003f3ffc, 0x1f3ffe1f7c7c00, 0x0,
  0x17003f3ffc, 0x3f013f3ffe, 0x13f3ffe3ffefee0, 0x1f013f3ffe,
  0x13f3ffe3ffefee0, 0x13f3ffe3ffefee0, 0x1ffefee07ee00000, 0x0,
  0x17003f3ffc, 0x3f013f3ffe, 0x13f3ffe3ffefee0, 0x13f033f3ffe,
  0x33f3fff3fffffe8, 0x13f3fff3ffffff8, 0x3ffffff8fee8e000, 0x17013f3ffe,
  0x13f3fff3ffffff8, 0x13f3fff3ffffff8, 0x3ffffff8fff8e000, 0x3f3fff3ffffff8,
  0x3ffffff8fff8e800, 0x1ffffff87ff8e000, 0x7ee0c00000000000, 0x0,
  0x700171f7c, 0x17013f3ffe, 0x13f3ffe3ffefee0, 0x1f013f3ffe,
  0x13f3fff3ffffff8, 0x13f3fff3ffffff8, 0x3ffffff8fff8e000, 0x17013f3ffe,
  0x13f3fff3ffffff8, 0x13f3fff3ffffffc, 0x3ffffffcfffcf800, 0x3f3fff3ffffffc,
  0x3ffffffcfffcf800, 0x1ffffffcfffcf800, 0x7ff8e80000000000, 0x7001f3ffe,
  0x3f3fff3ffffff8, 0x3f3fff3ffffffc, 0x3ffffffcfffcf800, 0x1f3fff3ffffffc,
  0x3ffffffcfffcfc00, 0x1ffffffcfffcfc00, 0x7ffcf800e0000000, 0x171fff1ffffffc,
  0x1ffffffcfffcfc00, 0x1ffffffcfffcfc00, 0x7ffcf800e0000000, 0x77f7ff87ffcf800,
  0x7ff8e800c0000000, 0x3ee0e00000000000, 0x0, 0x0,
  0x7077c, 0x300171ffe, 0x1f3ffe1ffefee0, 0x7001f3ffe,
  0x3f3fff3ffffff8, 0x3f3fff3ffffff8, 0x3ffffff8fff8e800, 0x7001f3ffe,
  0x3f3fff3ffffff8, 0x3f3fff3ffffffc, 0x3ffffffcfffcf800, 0x1f3fff3ffffffc,
  0x3ffffffcfffcfc00, 0x1ffffffcfffcfc00, 0x7ffcf800e0000000, 0x171ffe,
  0x1f3fff3ffffff8, 0x1f3fff3ffffffc, 0x3ffffffcfffcfc00, 0x1f3fff3ffffffc,
  0x3ffffffcfffcfc80, 0x1ffffffcfffcfc80, 0x7ffcfc80e8000000, 0x71fff1ffffffc,
  0x1ffffffcfffcfc80, 0x1ffffffcfffcfc80, 0x7ffcfc80f8000000, 0x77f7ffc7ffcfc80,
  0x7ffcfc80e8000000, 0x3ef8e800e0000000, 0x0, 0x3077e,
  0x71ffe1ffffff8, 0x171fff1ffffffc, 0x1ffffffcfffcfc00, 0x71fff1ffffffc,
  0x1ffffffcfffcfc80, 0x1ffffffcfffcfc80, 0x7ffcfc80e8000000, 0x7177f1ffffffc,
  0x1ffffffcfffcfc80, 0x17fffffcfffcfcc0, 0x7ffcfcc0fc800000, 0x77f7ffc7ffcfc80,
  0x7ffcfc80fc000000, 0x3ffcfc00e8000000, 0x0, 0x77e077f7ff8,
  0x77f7ffc7ffcfc80, 0x77f7ffc7ffcfc80, 0x7ffcfc80f8000000, 0x77f7ffc7ffcfc80,
  0x7ffcfc80fc000000, 0x3ffcfc00e8000000, 0x0, 0x3e3ef87ffcf800,
  0x3ffcfc00e8000000, 0x3ee8e800e0000000, 0x0, 0x0,
  0x0, 0x0, 0x0]

/-- Exact Table 4 value `algorithm1OutDegExp 14 1 15 = 11` (rate `11 / 15`). -/
theorem algorithm1OutDegExp_fourteen_one_fifteen : algorithm1OutDegExp 14 1 15 = 11 :=
  algorithm1OutDegExp_eq_of_octCert_peelEmpty (q := 9) (by decide) (by decide) (by decide)
    (cert := cert14_1_15) (kEmp := 3) (by decide) (by decide)

private lemma fourteen_one_ub_13 : algorithm1OutDegExp 14 1 13 ≤ 9 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 9) (by decide) 4 (by decide)
private lemma fourteen_one_ub_14 : algorithm1OutDegExp 14 1 14 ≤ 10 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 9) (by decide) 3 (by decide)

/-- Bounded-horizon optimality of `m' = 15` (rate `11 / 15`) for `(ℓ, δ) = (14, 1)` on
`13 ≤ m ≤ 15`. -/
theorem graphSearchRate_fourteen_one_optimal_le_fifteen (m : ℕ) (hm1 : 13 ≤ m) (hm2 : m ≤ 15) :
    (algorithm1OutDegExp 14 1 m : ℝ) / (m : ℝ) ≤
      (algorithm1OutDegExp 14 1 15 : ℝ) / (15 : ℝ) := by
  rw [algorithm1OutDegExp_fourteen_one_fifteen]
  refine rate_le_of_nat_mul_le (by omega) (by decide) ?_
  interval_cases m
  · exact mul_le_of_le fourteen_one_ub_13 (by decide)
  · exact mul_le_of_le fourteen_one_ub_14 (by decide)
  · rw [algorithm1OutDegExp_fourteen_one_fifteen]

/-! ### `(ℓ, δ) = (6, 2)`: `s(15) = 14` (rate `14 / 15`) -/

/-- Exact Table 4 value `algorithm1OutDegExp 6 2 15 = 14` (rate `14 / 15`). -/
theorem algorithm1OutDegExp_six_two_fifteen : algorithm1OutDegExp 6 2 15 = 14 :=
  algorithm1OutDegExp_eq_of_octFix_peelEmpty (q := 1) (by decide) (by decide) (by decide)
    (kFix := 1) (kEmp := 1) (by decide) (by decide)

private lemma six_two_ub_5 : algorithm1OutDegExp 6 2 5 ≤ 4 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 1 (by decide)
private lemma six_two_ub_6 : algorithm1OutDegExp 6 2 6 ≤ 5 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 1 (by decide)
private lemma six_two_ub_7 : algorithm1OutDegExp 6 2 7 ≤ 6 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 1 (by decide)
private lemma six_two_ub_8 : algorithm1OutDegExp 6 2 8 ≤ 7 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 1 (by decide)
private lemma six_two_ub_9 : algorithm1OutDegExp 6 2 9 ≤ 8 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 1 (by decide)
private lemma six_two_ub_10 : algorithm1OutDegExp 6 2 10 ≤ 9 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 1 (by decide)
private lemma six_two_ub_11 : algorithm1OutDegExp 6 2 11 ≤ 10 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 1 (by decide)
private lemma six_two_ub_12 : algorithm1OutDegExp 6 2 12 ≤ 11 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 1 (by decide)
private lemma six_two_ub_13 : algorithm1OutDegExp 6 2 13 ≤ 12 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 1 (by decide)
private lemma six_two_ub_14 : algorithm1OutDegExp 6 2 14 ≤ 13 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 1) (by decide) 1 (by decide)

/-- Bounded-horizon optimality of `m' = 15` (rate `14 / 15`) for `(ℓ, δ) = (6, 2)` on
`5 ≤ m ≤ 15`. -/
theorem graphSearchRate_six_two_optimal_le_fifteen (m : ℕ) (hm1 : 5 ≤ m) (hm2 : m ≤ 15) :
    (algorithm1OutDegExp 6 2 m : ℝ) / (m : ℝ) ≤
      (algorithm1OutDegExp 6 2 15 : ℝ) / (15 : ℝ) := by
  rw [algorithm1OutDegExp_six_two_fifteen]
  refine rate_le_of_nat_mul_le (by omega) (by decide) ?_
  interval_cases m
  · exact mul_le_of_le six_two_ub_5 (by decide)
  · exact mul_le_of_le six_two_ub_6 (by decide)
  · exact mul_le_of_le six_two_ub_7 (by decide)
  · exact mul_le_of_le six_two_ub_8 (by decide)
  · exact mul_le_of_le six_two_ub_9 (by decide)
  · exact mul_le_of_le six_two_ub_10 (by decide)
  · exact mul_le_of_le six_two_ub_11 (by decide)
  · exact mul_le_of_le six_two_ub_12 (by decide)
  · exact mul_le_of_le six_two_ub_13 (by decide)
  · exact mul_le_of_le six_two_ub_14 (by decide)
  · rw [algorithm1OutDegExp_six_two_fifteen]

/-! ### `(ℓ, δ) = (8, 2)`: `s(14) = 13` (rate `13 / 14`) -/

/-- Exact Table 4 value `algorithm1OutDegExp 8 2 14 = 13` (rate `13 / 14`). -/
theorem algorithm1OutDegExp_eight_two_fourteen : algorithm1OutDegExp 8 2 14 = 13 :=
  algorithm1OutDegExp_eq_of_octFix_peelEmpty (q := 3) (by decide) (by decide) (by decide)
    (kFix := 3) (kEmp := 1) (by decide) (by decide)

private lemma eight_two_ub_7 : algorithm1OutDegExp 8 2 7 ≤ 6 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 3) (by decide) 1 (by decide)
private lemma eight_two_ub_8 : algorithm1OutDegExp 8 2 8 ≤ 7 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 3) (by decide) 1 (by decide)
private lemma eight_two_ub_9 : algorithm1OutDegExp 8 2 9 ≤ 8 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 3) (by decide) 1 (by decide)
private lemma eight_two_ub_10 : algorithm1OutDegExp 8 2 10 ≤ 9 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 3) (by decide) 1 (by decide)
private lemma eight_two_ub_11 : algorithm1OutDegExp 8 2 11 ≤ 10 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 3) (by decide) 1 (by decide)
private lemma eight_two_ub_12 : algorithm1OutDegExp 8 2 12 ≤ 11 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 3) (by decide) 1 (by decide)
private lemma eight_two_ub_13 : algorithm1OutDegExp 8 2 13 ≤ 12 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 3) (by decide) 1 (by decide)
private lemma eight_two_ub_15 : algorithm1OutDegExp 8 2 15 ≤ 13 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 3) (by decide) 6 (by decide)

/-- Bounded-horizon optimality of `m' = 14` (rate `13 / 14`) for `(ℓ, δ) = (8, 2)` on
`7 ≤ m ≤ 15`. -/
theorem graphSearchRate_eight_two_optimal_le_fifteen (m : ℕ) (hm1 : 7 ≤ m) (hm2 : m ≤ 15) :
    (algorithm1OutDegExp 8 2 m : ℝ) / (m : ℝ) ≤
      (algorithm1OutDegExp 8 2 14 : ℝ) / (14 : ℝ) := by
  rw [algorithm1OutDegExp_eight_two_fourteen]
  refine rate_le_of_nat_mul_le (by omega) (by decide) ?_
  interval_cases m
  · exact mul_le_of_le eight_two_ub_7 (by decide)
  · exact mul_le_of_le eight_two_ub_8 (by decide)
  · exact mul_le_of_le eight_two_ub_9 (by decide)
  · exact mul_le_of_le eight_two_ub_10 (by decide)
  · exact mul_le_of_le eight_two_ub_11 (by decide)
  · exact mul_le_of_le eight_two_ub_12 (by decide)
  · exact mul_le_of_le eight_two_ub_13 (by decide)
  · rw [algorithm1OutDegExp_eight_two_fourteen]
  · exact mul_le_of_le eight_two_ub_15 (by decide)

/-! ### `(ℓ, δ) = (10, 2)`: `s(9) = 8` (rate `8 / 9`) -/

/-- Exact Table 4 value `algorithm1OutDegExp 10 2 9 = 8` (rate `8 / 9`). -/
theorem algorithm1OutDegExp_ten_two_nine : algorithm1OutDegExp 10 2 9 = 8 :=
  algorithm1OutDegExp_eq_of_octFix_peelEmpty (q := 5) (by decide) (by decide) (by decide)
    (kFix := 11) (kEmp := 1) (by decide) (by decide)

private lemma ten_two_ub_10 : algorithm1OutDegExp 10 2 10 ≤ 8 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 5) (by decide) 8 (by decide)
private lemma ten_two_ub_11 : algorithm1OutDegExp 10 2 11 ≤ 9 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 5) (by decide) 6 (by decide)
private lemma ten_two_ub_12 : algorithm1OutDegExp 10 2 12 ≤ 10 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 5) (by decide) 4 (by decide)
private lemma ten_two_ub_13 : algorithm1OutDegExp 10 2 13 ≤ 11 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 5) (by decide) 4 (by decide)
private lemma ten_two_ub_14 : algorithm1OutDegExp 10 2 14 ≤ 12 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 5) (by decide) 3 (by decide)
private lemma ten_two_ub_15 : algorithm1OutDegExp 10 2 15 ≤ 13 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 5) (by decide) 3 (by decide)

/-- Bounded-horizon optimality of `m' = 9` (rate `8 / 9`) for `(ℓ, δ) = (10, 2)` on
`9 ≤ m ≤ 15`. -/
theorem graphSearchRate_ten_two_optimal_le_fifteen (m : ℕ) (hm1 : 9 ≤ m) (hm2 : m ≤ 15) :
    (algorithm1OutDegExp 10 2 m : ℝ) / (m : ℝ) ≤
      (algorithm1OutDegExp 10 2 9 : ℝ) / (9 : ℝ) := by
  rw [algorithm1OutDegExp_ten_two_nine]
  refine rate_le_of_nat_mul_le (by omega) (by decide) ?_
  interval_cases m
  · rw [algorithm1OutDegExp_ten_two_nine]
  · exact mul_le_of_le ten_two_ub_10 (by decide)
  · exact mul_le_of_le ten_two_ub_11 (by decide)
  · exact mul_le_of_le ten_two_ub_12 (by decide)
  · exact mul_le_of_le ten_two_ub_13 (by decide)
  · exact mul_le_of_le ten_two_ub_14 (by decide)
  · exact mul_le_of_le ten_two_ub_15 (by decide)

/-! ### `(ℓ, δ) = (12, 2)`: `s(14) = 12` (rate `12 / 14`) and `s(15) = 13` -/

/-- Exact Table 4 value `algorithm1OutDegExp 12 2 14 = 12` (rate `12 / 14`). -/
theorem algorithm1OutDegExp_twelve_two_fourteen : algorithm1OutDegExp 12 2 14 = 12 :=
  algorithm1OutDegExp_eq_of_octFix_peelEmpty (q := 7) (by decide) (by decide) (by decide)
    (kFix := 3) (kEmp := 3) (by decide) (by decide)

private lemma twelve_two_ub_11 : algorithm1OutDegExp 12 2 11 ≤ 9 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 7) (by decide) 4 (by decide)
private lemma twelve_two_ub_12 : algorithm1OutDegExp 12 2 12 ≤ 10 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 7) (by decide) 3 (by decide)
private lemma twelve_two_ub_13 : algorithm1OutDegExp 12 2 13 ≤ 11 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 7) (by decide) 3 (by decide)

/-- Bounded-horizon optimality of `m' = 14` (rate `12 / 14`) for `(ℓ, δ) = (12, 2)` on
`11 ≤ m ≤ 14`. -/
theorem graphSearchRate_twelve_two_optimal_le_fourteen (m : ℕ) (hm1 : 11 ≤ m) (hm2 : m ≤ 14) :
    (algorithm1OutDegExp 12 2 m : ℝ) / (m : ℝ) ≤
      (algorithm1OutDegExp 12 2 14 : ℝ) / (14 : ℝ) := by
  rw [algorithm1OutDegExp_twelve_two_fourteen]
  refine rate_le_of_nat_mul_le (by omega) (by decide) ?_
  interval_cases m
  · exact mul_le_of_le twelve_two_ub_11 (by decide)
  · exact mul_le_of_le twelve_two_ub_12 (by decide)
  · exact mul_le_of_le twelve_two_ub_13 (by decide)
  · rw [algorithm1OutDegExp_twelve_two_fourteen]

/-- Exact value `algorithm1OutDegExp 12 2 15 = 13` at block length `m = 15`. -/
theorem algorithm1OutDegExp_twelve_two_fifteen : algorithm1OutDegExp 12 2 15 = 13 :=
  algorithm1OutDegExp_eq_of_octFix_peelEmpty (q := 7) (by decide) (by decide) (by decide)
    (kFix := 3) (kEmp := 2) (by decide) (by decide)

/-- At `m = 15`, `(ℓ, δ) = (12, 2)` achieves rate `13 / 15 > 12 / 14`. -/
theorem graphSearchRate_twelve_two_fourteen_lt_fifteen :
    (algorithm1OutDegExp 12 2 14 : ℝ) / (14 : ℝ) <
      (algorithm1OutDegExp 12 2 15 : ℝ) / (15 : ℝ) := by
  rw [algorithm1OutDegExp_twelve_two_fourteen, algorithm1OutDegExp_twelve_two_fifteen]
  norm_num

/-! ### `(ℓ, δ) = (14, 2)`: `s(14) = 12` (rate `12 / 14`) and `s(15) = 13` -/

private def cert14_2_14 : ℕ := packWords64BE 0 [
  0x3f, 0x7077f, 0x7177f177f7fff, 0x7177f,
  0x171fff1fffffff, 0x171fff1fffffff, 0x1ffffffffffffffe, 0x17177f,
  0x171fff1fffffff, 0x171fff1fffffff, 0x1ffffffffffffffe, 0x171fff1fffffff,
  0x3ffffffffffffffe, 0x1ffffffffffffffe, 0xfffffffefffefee0, 0x17177f,
  0x171fff1fffffff, 0x171fff3fffffff, 0x3ffffffffffffffe, 0x171fff3fffffff,
  0x3fffffffffffffff, 0x3fffffffffffffff, 0xffffffffffffffe8, 0x171fff3fffffff,
  0x3fffffffffffffff, 0x3fffffffffffffff, 0xffffffffffffffe8, 0x1fffffffffffffff,
  0xfffffffffffffff8, 0xfffffffffffffff8, 0xffffffe8fee8e000, 0x7177f,
  0x171fff1fffffff, 0x171fff1fffffff, 0x1fffffffffffffff, 0x171fff3fffffff,
  0x3fffffffffffffff, 0x3fffffffffffffff, 0xfffffffffffffff8, 0x171fff1fffffff,
  0x3fffffffffffffff, 0x3fffffffffffffff, 0xfffffffffffffff8, 0x1fffffffffffffff,
  0xfffffffffffffff8, 0xfffffffffffffff8, 0xfffffff8ffe8e800, 0x171fff1fffffff,
  0x1fffffffffffffff, 0x1fffffffffffffff, 0xfffffffffffffff8, 0x1fffffffffffffff,
  0xfffffffffffffff8, 0xfffffffffffffff8, 0xfffffff8fff8e800, 0x1fffffffffffffff,
  0xfffffffffffffff8, 0xfffffffffffffff8, 0xfffffff8fff8e800, 0x7ffffffffffffff8,
  0xfffffff8fff8e800, 0xffffffe8fee8e800, 0xfee0e00000000000, 0x7077f,
  0x17177f17ffffff, 0x171fff1fffffff, 0x1ffffffffffffffe, 0x171fff1fffffff,
  0x1fffffffffffffff, 0x1fffffffffffffff, 0xfffffffffffffff8, 0x171fff1fffffff,
  0x1fffffffffffffff, 0x1fffffffffffffff, 0xfffffffffffffff8, 0x1fffffffffffffff,
  0xfffffffffffffff8, 0xfffffffffffffff8, 0xfffffff8fff8e800, 0x1717ff1fffffff,
  0x1fffffffffffffff, 0x1fffffffffffffff, 0xfffffffffffffff8, 0x1fffffffffffffff,
  0xfffffffffffffffc, 0xfffffffffffffffc, 0xfffffff8fff8e800, 0x1fffffffffffffff,
  0xfffffffffffffffc, 0xfffffffffffffffc, 0xfffffffcfff8e800, 0xfffffffffffffff8,
  0xfffffff8fff8e800, 0xfffffff8fff8e800, 0xfee8e00000000000, 0x7177f17ffffff,
  0x1fffffffffffffff, 0x1fffffffffffffff, 0xfffffffffffffff8, 0x17ffffffffffffff,
  0xfffffffffffffffc, 0xfffffffffffffffc, 0xfffffffcfff8e800, 0x17ffffffffffffff,
  0xfffffffffffffffc, 0xfffffffffffffffc, 0xfffffffcfff8e800, 0x7ffffffffffffffc,
  0xfffffffcfff8e800, 0xfffffff8fff8e800, 0xfee8e80000000000, 0x77f7fff7fffffff,
  0x7ffffffffffffff8, 0x7ffffffffffffffc, 0xfffffff8fff8e800, 0x7ffffffffffffff8,
  0xfffffff8fff8e800, 0xfffffff8fff8e800, 0xfee8e80000000000, 0x7ffffffffffffff8,
  0xfffffff8fff8e800, 0xfffffff8fff8e800, 0xfee8e00000000000, 0xfffefee8fee8e000,
  0xfee0e00000000000, 0xfc00000000000000, 0x0]

private def cert14_2_15 : ℕ := packWords64BE 0 [
  0x3077f, 0x7077f077f7fff, 0x7077f, 0x7177f17ffffff,
  0x1717ff1fffffff, 0x1ffffffffffffffe, 0x7177f, 0x1717ff1fffffff,
  0x171fff1fffffff, 0x1ffffffffffffffe, 0x171fff1fffffff, 0x1ffffffffffffffe,
  0x1ffffffffffffffe, 0xfffffffefffefee0, 0x7177f, 0x1717ff1fffffff,
  0x171fff1fffffff, 0x1ffffffffffffffe, 0x171fff1fffffff, 0x1fffffffffffffff,
  0x1fffffffffffffff, 0xfffffffffffffee8, 0x171fff1fffffff, 0x1fffffffffffffff,
  0x1fffffffffffffff, 0xffffffffffffffe8, 0x1fffffffffffffff, 0xffffffffffffffe8,
  0xffffffffffffffe8, 0xffffffe8fee0e000, 0x7077f, 0x1717ff1fffffff,
  0x171fff1fffffff, 0x1ffffffffffffffe, 0x171fff1fffffff, 0x1fffffffffffffff,
  0x1fffffffffffffff, 0xffffffffffffffe8, 0x171fff1fffffff, 0x1fffffffffffffff,
  0x1fffffffffffffff, 0xfffffffffffffff8, 0x1fffffffffffffff, 0xfffffffffffffff8,
  0xfffffffffffffff8, 0xfffffff8fee8e000, 0x717ff1fffffff, 0x1fffffffffffffff,
  0x1fffffffffffffff, 0xfffffffffffffff8, 0x1fffffffffffffff, 0xfffffffffffffff8,
  0xfffffffffffffff8, 0xfffffff8ffe8e000, 0x17ffffffffffffff, 0xfffffffffffffff8,
  0xfffffffffffffff8, 0xfffffff8ffe8e000, 0x7ffffffffffffff8, 0xfffffff8ffe8e000,
  0xfffffee8fee8e000, 0xfee0c00000000000, 0x3077f, 0x7177f177fffff,
  0x717ff1fffffff, 0x1ffffffffffffffe, 0x717ff1fffffff, 0x1fffffffffffffff,
  0x1fffffffffffffff, 0xffffffffffffffe8, 0x717ff1fffffff, 0x1fffffffffffffff,
  0x1fffffffffffffff, 0xfffffffffffffff8, 0x1fffffffffffffff, 0xfffffffffffffff8,
  0xfffffffffffffff8, 0xfffffff8ffe8e000, 0x7177f1fffffff, 0x1fffffffffffffff,
  0x1fffffffffffffff, 0xfffffffffffffff8, 0x1fffffffffffffff, 0xfffffffffffffff8,
  0xfffffffffffffff8, 0xfffffff8fff8e800, 0x17ffffffffffffff, 0xfffffffffffffff8,
  0xfffffffffffffff8, 0xfffffff8fff8e800, 0x7ffffffffffffff8, 0xfffffff8fff8e800,
  0xfffffff8ffe8e800, 0xfee0e00000000000, 0x7077f17ffffff, 0x17ffffffffffffff,
  0x17ffffffffffffff, 0xfffffffffffffff8, 0x17ffffffffffffff, 0xfffffffffffffff8,
  0xfffffffffffffff8, 0xfffffff8fff8e800, 0x177fffffffffffff, 0xfffffffffffffff8,
  0xfffffffffffffff8, 0xfffffff8fff8e800, 0x7ffffffffffffff8, 0xfffffff8fff8e800,
  0xfffffff8ffe8e800, 0xfee8e00000000000, 0x77f7fff7fffffff, 0x7ffffffffffffff8,
  0x7ffffffffffffff8, 0xfffffff8fff8e800, 0x7ffffffffffffff8, 0xfffffff8fff8e800,
  0xfffffff8ffe8e800, 0xfee8e00000000000, 0x7ffffffffffffff8, 0xfffffff8ffe8e800,
  0xffffffe8fee8e000, 0xfee0e00000000000, 0xfffefee0fee0e000, 0xfee0c00000000000,
  0x0, 0x0]

/-- Exact Table 4 value `algorithm1OutDegExp 14 2 14 = 12` (rate `12 / 14`). -/
theorem algorithm1OutDegExp_fourteen_two_fourteen : algorithm1OutDegExp 14 2 14 = 12 :=
  algorithm1OutDegExp_eq_of_octCert_peelEmpty (q := 9) (by decide) (by decide) (by decide)
    (cert := cert14_2_14) (kEmp := 2) (by decide) (by decide)

private lemma fourteen_two_ub_13 : algorithm1OutDegExp 14 2 13 ≤ 11 :=
  algorithm1OutDegExp_le_of_octPeelEmpty (q := 9) (by decide) 3 (by decide)

/-- Bounded-horizon optimality of `m' = 14` (rate `12 / 14`) for `(ℓ, δ) = (14, 2)` on
`13 ≤ m ≤ 14`. -/
theorem graphSearchRate_fourteen_two_optimal_le_fourteen (m : ℕ) (hm1 : 13 ≤ m) (hm2 : m ≤ 14) :
    (algorithm1OutDegExp 14 2 m : ℝ) / (m : ℝ) ≤
      (algorithm1OutDegExp 14 2 14 : ℝ) / (14 : ℝ) := by
  rw [algorithm1OutDegExp_fourteen_two_fourteen]
  refine rate_le_of_nat_mul_le (by omega) (by decide) ?_
  interval_cases m
  · exact mul_le_of_le fourteen_two_ub_13 (by decide)
  · rw [algorithm1OutDegExp_fourteen_two_fourteen]

/-- Exact value `algorithm1OutDegExp 14 2 15 = 13` at block length `m = 15`. -/
theorem algorithm1OutDegExp_fourteen_two_fifteen : algorithm1OutDegExp 14 2 15 = 13 :=
  algorithm1OutDegExp_eq_of_octCert_peelEmpty (q := 9) (by decide) (by decide) (by decide)
    (cert := cert14_2_15) (kEmp := 2) (by decide) (by decide)

/-- At `m = 15`, `(ℓ, δ) = (14, 2)` achieves rate `13 / 15 > 12 / 14`. -/
theorem graphSearchRate_fourteen_two_fourteen_lt_fifteen :
    (algorithm1OutDegExp 14 2 14 : ℝ) / (14 : ℝ) <
      (algorithm1OutDegExp 14 2 15 : ℝ) / (15 : ℝ) := by
  rw [algorithm1OutDegExp_fourteen_two_fourteen, algorithm1OutDegExp_fourteen_two_fifteen]
  norm_num

end TableFourVerification

end Papers.arxiv_2201_12238

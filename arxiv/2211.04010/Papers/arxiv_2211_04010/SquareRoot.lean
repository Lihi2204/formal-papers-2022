module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Weslley da Silva Pereira, Ali Lotfi, and Julien Langou, "Numerical analysis of Givens rotation",
arXiv:2211.04010 (v1), https://arxiv.org/abs/2211.04010. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.Gamma

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square Root of Rounding Errors (`arXiv:2211.04010v1`, Section 2)

Formalization of Section 2 (`\label{sec:squareRoot}`) of Weslley da Silva Pereira, Ali Lotfi, and
Julien Langou, *Numerical analysis of Givens rotation* (`arXiv:2211.04010v1`).

This module connects Section 2's results on $\gamma_x$, $\bar{\alpha}(x)$, $\alpha(x)$, and
$\sqrt{1 + \theta_n}$ to `PaperLib.NumericalAnalysis.FloatingPoint.Gamma` and verifies:
- Lemma `\label{th:squareRootOnePlusGamma}` (`sqrt_one_add_highamGamma`,
  `sqrtGammaPlusAlpha_mem_Ioo`).
- Lemma `\label{th:squareRootOneMinusGamma}` (`sqrt_one_sub_highamGamma`,
  `sqrtGammaMinusAlpha_mem_Ioo`).
- Theorem `\label{th:squareRootOnePlusTheta}` (`abs_sqrt_one_add_sub_one_le_highamGamma`,
  `abs_sqrt_one_add_sub_one_le_highamGamma_half_succ`), including the sharp boundary check
  at $n u = 1/2$ and a counterexample showing that the strict upper bound $\alpha(x) < 1$ fails
  at $x u = 1/2$ (where $\alpha(x) = 1$, matching the open interval $x \in (0, 1/(2u))$ in the
  source lemma).
- Single- and double-precision thresholds (`singlePrecisionUnitRoundoff`,
  `doublePrecisionUnitRoundoff`), verifying the paper's stated small-$n$ bounds in IEEE-754
  single ($p = 24$, $u = 2^{-24}$) and double ($p = 53$, $u = 2^{-53}$) precision, together with
  Remark `\label{th:squareRootSmallN}` ($\gamma_3 / \gamma_4 < 3/4$ and the $16 u$ relative-error
  comparison for $n = 1, \dots, 20$ in single precision).

## Main declarations

- `Papers.arxiv_2211_04010.singlePrecisionUnitRoundoff`,
  `Papers.arxiv_2211_04010.doublePrecisionUnitRoundoff`.
- `Papers.arxiv_2211_04010.sqrt_one_add_gamma_eq`,
  `Papers.arxiv_2211_04010.sqrt_one_sub_gamma_eq`,
  `Papers.arxiv_2211_04010.abs_sqrt_one_add_theta_sub_one_le`,
  `Papers.arxiv_2211_04010.abs_sqrt_one_add_theta_sub_one_le_half_succ`.
- `Papers.arxiv_2211_04010.half_succ_cond_single_of_le`,
  `Papers.arxiv_2211_04010.half_succ_cond_double_of_le`,
  `Papers.arxiv_2211_04010.not_half_succ_cond_single_at_4731`,
  `Papers.arxiv_2211_04010.not_half_succ_cond_double_at_109588317`.
- `Papers.arxiv_2211_04010.highamGamma_three_div_four_lt`,
  `Papers.arxiv_2211_04010.abs_highamGamma_alpha_sub_half_div_lt`,
  `Papers.arxiv_2211_04010.abs_highamGamma_alpha_sub_half_div_half_lt`.

## Source correspondence

All references are to `main.tex` (`arXiv:2211.04010v1`):
- Section 2 (`\label{sec:squareRoot}`):
  - `\label{th:squareRootOnePlusGamma}`, `\label{eq:squareRootOnePlusGamma}`:
    `sqrt_one_add_gamma_eq`.
  - `\label{th:squareRootOneMinusGamma}`, `\label{eq:squareRootOneMinusGamma}`:
    `sqrt_one_sub_gamma_eq`.
  - `\label{th:squareRootOnePlusTheta}`: `abs_sqrt_one_add_theta_sub_one_le`,
    `abs_sqrt_one_add_theta_sub_one_le_half_succ`.
  - Paragraph after `\label{th:squareRootOnePlusTheta}` (single/double precision thresholds):
    `half_succ_cond_single_of_le`, `half_succ_cond_double_of_le`,
    `not_half_succ_cond_single_at_4731`, `not_half_succ_cond_double_at_109588317`.
  - Remark `\label{th:squareRootSmallN}`: `highamGamma_three_div_four_lt`,
    `abs_highamGamma_alpha_sub_half_div_lt`,
    `abs_highamGamma_alpha_sub_half_div_half_lt`.
-/

public section

open FloatingPoint

namespace Papers.arxiv_2211_04010

/-! ### IEEE-754 single and double precision unit roundoffs -/

section PrecisionConstants

/-- IEEE-754 single-precision (binary32, $p = 24$) unit roundoff $u = 2^{-24}$. -/
noncomputable def singlePrecisionUnitRoundoff : ℝ := unitRoundoff 24

/-- Definitional expansion of `singlePrecisionUnitRoundoff`. -/
theorem singlePrecisionUnitRoundoff_def :
    singlePrecisionUnitRoundoff = unitRoundoff 24 := by rfl

/-- Exact value `singlePrecisionUnitRoundoff = 1 / 2^24`. -/
@[simp, grind =] theorem singlePrecisionUnitRoundoff_eq :
    singlePrecisionUnitRoundoff = (1 : ℝ) / 2 ^ 24 := by
  rw [singlePrecisionUnitRoundoff_def, unitRoundoff_def, zpow_neg, zpow_natCast, one_div]

/-- IEEE-754 double-precision (binary64, $p = 53$) unit roundoff $u = 2^{-53}$. -/
noncomputable def doublePrecisionUnitRoundoff : ℝ := binary64UnitRoundoff

/-- Definitional expansion of `doublePrecisionUnitRoundoff`. -/
theorem doublePrecisionUnitRoundoff_def :
    doublePrecisionUnitRoundoff = binary64UnitRoundoff := by rfl

/-- Exact value `doublePrecisionUnitRoundoff = 1 / 2^53`. -/
@[simp, grind =] theorem doublePrecisionUnitRoundoff_eq :
    doublePrecisionUnitRoundoff = (1 : ℝ) / 2 ^ 53 := by
  rw [doublePrecisionUnitRoundoff_def, binary64UnitRoundoff_def,
    unitRoundoff_def, zpow_neg, zpow_natCast, one_div]

/-- `0 < singlePrecisionUnitRoundoff`. -/
theorem singlePrecisionUnitRoundoff_pos : 0 < singlePrecisionUnitRoundoff := by
  rw [singlePrecisionUnitRoundoff_def]; exact unitRoundoff_pos 24

/-- `0 < doublePrecisionUnitRoundoff`. -/
theorem doublePrecisionUnitRoundoff_pos : 0 < doublePrecisionUnitRoundoff := by
  rw [doublePrecisionUnitRoundoff_def, binary64UnitRoundoff_def]; exact unitRoundoff_pos _

end PrecisionConstants

/-! ### Section 2 lemmas and main theorem -/

section SquareRootLemmas

/-- Exact square-root identity for `1 + γ_x` and open-interval bounds on `bar_α(x)`
(Section 2, first lemma): for `0 < u` and `0 < x < 1 / u`,
`√(1 + γ_x(u)) = 1 + γ_{bar_α(x) * x}(u)` and `1 / 2 < bar_α(x) < 1`. -/
theorem sqrt_one_add_gamma_eq {u x : ℝ} (hu : 0 < u) (hx0 : 0 < x) (hxu : x < 1 / u) :
    Real.sqrt (1 + highamGamma u x) = 1 + highamGamma u (sqrtGammaPlusAlpha u x * x) ∧
      1 / 2 < sqrtGammaPlusAlpha u x ∧ sqrtGammaPlusAlpha u x < 1 := by
  have h0 : 0 < x * u := mul_pos hx0 hu
  have h1 : x * u < 1 := (lt_div_iff₀ hu).mp hxu
  exact ⟨sqrt_one_add_highamGamma h0 h1, sqrtGammaPlusAlpha_mem_Ioo h0 h1⟩

/-- Exact square-root identity for `1 - γ_x` and open-interval bounds on `α(x)`
(Section 2, second lemma): for `0 < u` and `0 < x < 1 / (2 * u)`,
`√(1 - γ_x(u)) = 1 - γ_{α(x) * x}(u)` and `1 / 2 < α(x) < 1`. -/
theorem sqrt_one_sub_gamma_eq {u x : ℝ} (hu : 0 < u) (hx0 : 0 < x) (hxu : x < 1 / (2 * u)) :
    Real.sqrt (1 - highamGamma u x) = 1 - highamGamma u (sqrtGammaMinusAlpha u x * x) ∧
      1 / 2 < sqrtGammaMinusAlpha u x ∧ sqrtGammaMinusAlpha u x < 1 := by
  have h0 : 0 < x * u := mul_pos hx0 hu
  have h1 : x * u < 1 / 2 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * u)).mp hxu
    linarith
  exact ⟨sqrt_one_sub_highamGamma h0 h1.le, sqrtGammaMinusAlpha_mem_Ioo h0 h1⟩

/-- Sharp square-root perturbation bound (Section 2, main theorem, first part):
for `0 < u`, `n > 0`, `n * u ≤ 1 / 2`, and `1 + θ = √(1 + θ_n)` with `IsThetaProd u n θ_n`,
`|θ| ≤ γ_{α(n) * n}(u)`. -/
theorem abs_sqrt_one_add_theta_sub_one_le {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 0 < n)
    (hnu : (n : ℝ) * u ≤ 1 / 2) {θ θn : ℝ} (hθn : IsThetaProd u n θn)
    (hθ : 1 + θ = Real.sqrt (1 + θn)) :
    |θ| ≤ highamGamma u (sqrtGammaMinusAlpha u n * n) :=
  abs_sqrt_one_add_sub_one_le_highamGamma hu hn hnu hθn hθ

/-- Integer-index square-root perturbation bound (Section 2, main theorem, second part):
for `0 ≤ u`, `n * u ≤ 1 / 2`, `(⌊n/2⌋ + 1) * u < 1`, and
`(3 - 2 * n * u) * (⌊n/2⌋ + 1)^2 * u ≤ 2 + ⌊n/2⌋ - ⌈n/2⌉`, any `θ` with
`1 + θ = √(1 + θ_n)` and `IsThetaProd u n θ_n` satisfies `|θ| ≤ γ_{⌊n/2⌋ + 1}(u)`. -/
theorem abs_sqrt_one_add_theta_sub_one_le_half_succ {u : ℝ} (hu : 0 ≤ u) {n : ℕ}
    (hnu : (n : ℝ) * u ≤ 1 / 2)
    (hku : ((n / 2 + 1 : ℕ) : ℝ) * u < 1)
    (hcond : (3 - 2 * (n : ℝ) * u) * ((n / 2 + 1 : ℕ) : ℝ) ^ 2 * u ≤
      (2 : ℝ) + (n / 2 : ℕ) - ((n + 1) / 2 : ℕ))
    {θ θn : ℝ} (hθn : IsThetaProd u n θn) (hθ : 1 + θ = Real.sqrt (1 + θn)) :
    |θ| ≤ highamGamma u (n / 2 + 1 : ℕ) :=
  abs_sqrt_one_add_sub_one_le_highamGamma_half_succ hu hnu hku hcond hθn hθ

/-- Non-vacuity witness for the Section 2 main theorem at `u = 2^-24` and `n = 6`
(the exact case used for real and complex Givens rotations): `|θ| ≤ γ_4(u)` holds for all
`6`-factor signed relative-error products. -/
theorem abs_sqrt_one_add_theta_six_single {θ θ6 : ℝ}
    (hθ6 : IsThetaProd singlePrecisionUnitRoundoff 6 θ6)
    (hθ : 1 + θ = Real.sqrt (1 + θ6)) :
    |θ| ≤ highamGamma singlePrecisionUnitRoundoff 4 := by
  have h := abs_sqrt_one_add_theta_sub_one_le_half_succ
    (u := singlePrecisionUnitRoundoff) (n := 6)
    singlePrecisionUnitRoundoff_pos.le
    (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) hθ6 hθ
  simpa using h

end SquareRootLemmas

/-! ### IEEE-754 single- and double-precision thresholds and Remark 1 -/

section PrecisionThresholds

/-- The integer-index square-root criterion holds in IEEE-754 single precision (`u = 2^-24`)
for every `n ≤ 4729` (in particular, for every `n ≤ 4728`). -/
theorem half_succ_cond_single_of_le {n : ℕ} (hn : n ≤ 4729) :
    let u := singlePrecisionUnitRoundoff
    (n : ℝ) * u ≤ 1 / 2 ∧
      ((n / 2 + 1 : ℕ) : ℝ) * u < 1 ∧
      (3 - 2 * (n : ℝ) * u) * ((n / 2 + 1 : ℕ) : ℝ) ^ 2 * u ≤
        (2 : ℝ) + (n / 2 : ℕ) - ((n + 1) / 2 : ℕ) := by
  dsimp only
  rw [singlePrecisionUnitRoundoff_eq]
  have hnR : (n : ℝ) ≤ 4729 := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  by_cases h4729 : n = 4729
  · subst h4729; norm_num
  · by_cases h4728 : n = 4728
    · subst h4728; norm_num
    · have hn_le : n ≤ 4727 := by omega
      have hk_nat : n / 2 + 1 ≤ 2364 := by omega
      have hkR : ((n / 2 + 1 : ℕ) : ℝ) ≤ 2364 := by exact_mod_cast hk_nat
      have hk0 : (0 : ℝ) ≤ ((n / 2 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hrhs_ge : (1 : ℝ) ≤ (2 : ℝ) + (n / 2 : ℕ) - ((n + 1) / 2 : ℕ) := by
        have hnat : (n + 1) / 2 ≤ n / 2 + 1 := by omega
        have hcast : (((n + 1) / 2 : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      have hsq : ((n / 2 + 1 : ℕ) : ℝ) ^ 2 ≤ 2364 ^ 2 :=
        pow_le_pow_left₀ hk0 hkR 2
      have h3 : 3 - 2 * (n : ℝ) * ((1 : ℝ) / 2 ^ 24) ≤ 3 := by nlinarith
      have hprod : (3 - 2 * (n : ℝ) * ((1 : ℝ) / 2 ^ 24)) * ((n / 2 + 1 : ℕ) : ℝ) ^ 2 ≤
          3 * 2364 ^ 2 := by nlinarith
      have hnum : (3 * 2364 ^ 2 : ℝ) * ((1 : ℝ) / 2 ^ 24) ≤ 1 := by norm_num
      nlinarith

/-- Sharpness in IEEE-754 single precision (`u = 2^-24`): the odd-index condition fails at
`n = 4731`. -/
theorem not_half_succ_cond_single_at_4731 :
    let u := singlePrecisionUnitRoundoff
    ¬ ((3 - 2 * (4731 : ℝ) * u) * ((4731 / 2 + 1 : ℕ) : ℝ) ^ 2 * u ≤
      (2 : ℝ) + (4731 / 2 : ℕ) - ((4731 + 1) / 2 : ℕ)) := by
  dsimp only
  rw [singlePrecisionUnitRoundoff_eq]
  norm_num

/-- The integer-index square-root criterion holds in IEEE-754 double precision (`u = 2^-53`)
for every `n ≤ 109588315` (and at `n = 109588316`, which is even so the right-hand side is `2`). -/
theorem half_succ_cond_double_of_le {n : ℕ} (hn : n ≤ 109588316) :
    let u := doublePrecisionUnitRoundoff
    (n : ℝ) * u ≤ 1 / 2 ∧
      ((n / 2 + 1 : ℕ) : ℝ) * u < 1 ∧
      (3 - 2 * (n : ℝ) * u) * ((n / 2 + 1 : ℕ) : ℝ) ^ 2 * u ≤
        (2 : ℝ) + (n / 2 : ℕ) - ((n + 1) / 2 : ℕ) := by
  dsimp only
  rw [doublePrecisionUnitRoundoff_eq]
  have hnR : (n : ℝ) ≤ 109588316 := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  by_cases hlast : n = 109588316
  · subst hlast
    norm_num
  · have hn_le : n ≤ 109588315 := by omega
    have hk_nat : n / 2 + 1 ≤ 54794158 := by omega
    have hkR : ((n / 2 + 1 : ℕ) : ℝ) ≤ 54794158 := by exact_mod_cast hk_nat
    have hk0 : (0 : ℝ) ≤ ((n / 2 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hrhs_ge : (1 : ℝ) ≤ (2 : ℝ) + (n / 2 : ℕ) - ((n + 1) / 2 : ℕ) := by
      have hnat : (n + 1) / 2 ≤ n / 2 + 1 := by omega
      have hcast : (((n + 1) / 2 : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    have hsq : ((n / 2 + 1 : ℕ) : ℝ) ^ 2 ≤ 54794158 ^ 2 :=
      pow_le_pow_left₀ hk0 hkR 2
    have h3 : 3 - 2 * (n : ℝ) * ((1 : ℝ) / 2 ^ 53) ≤ 3 := by nlinarith
    have hprod : (3 - 2 * (n : ℝ) * ((1 : ℝ) / 2 ^ 53)) * ((n / 2 + 1 : ℕ) : ℝ) ^ 2 ≤
        3 * 54794158 ^ 2 := by nlinarith
    have hnum : (3 * 54794158 ^ 2 : ℝ) * ((1 : ℝ) / 2 ^ 53) ≤ 1 := by norm_num
    nlinarith

/-- Sharpness in IEEE-754 double precision (`u = 2^-53`): the odd-index condition fails at
`n = 109588317`. -/
theorem not_half_succ_cond_double_at_109588317 :
    let u := doublePrecisionUnitRoundoff
    ¬ ((3 - 2 * (109588317 : ℝ) * u) * ((109588317 / 2 + 1 : ℕ) : ℝ) ^ 2 * u ≤
      (2 : ℝ) + (109588317 / 2 : ℕ) - ((109588317 + 1) / 2 : ℕ)) := by
  dsimp only
  rw [doublePrecisionUnitRoundoff_eq]
  norm_num

/-- **Remark 1 ratio bound**: for every `0 < u < 1 / 4`, `γ_3(u) / γ_4(u) < 3 / 4` (in particular,
this holds in IEEE-754 single and double precision). -/
theorem highamGamma_three_div_four_lt {u : ℝ} (hu : 0 < u) (hu4 : 4 * u < 1) :
    highamGamma u 3 / highamGamma u 4 < 3 / 4 := by
  have hu3 : 3 * u < 1 := by linarith
  have h3_pos : 0 < 1 - 3 * u := by linarith
  have h4_pos : 0 < 1 - 4 * u := by linarith
  have hg4_pos : 0 < highamGamma u 4 := highamGamma_pos (by linarith) hu4
  rw [div_lt_iff₀ hg4_pos, highamGamma_def, highamGamma_def]
  rw [mul_div_assoc', div_lt_div_iff₀ h3_pos h4_pos]
  nlinarith

private lemma singlePrecision_alpha_bounds {n : ℕ} (hn1 : 1 ≤ n) (hn20 : n ≤ 20) :
    let u := singlePrecisionUnitRoundoff
    let w := (n : ℝ) * u
    0 < w ∧ w ≤ 20 * u ∧
      highamGamma u ((n : ℝ) / 2) ≤ highamGamma u (sqrtGammaMinusAlpha u n * n) ∧
      highamGamma u ((n : ℝ) / 2) = (w / 2) / (1 - w / 2) ∧
      highamGamma u (sqrtGammaMinusAlpha u n * n) ≤ w / (2 - (51 : ℝ) / 20 * w) := by
  dsimp only
  set u := singlePrecisionUnitRoundoff
  have hu_eq : u = (1 : ℝ) / 2 ^ 24 := singlePrecisionUnitRoundoff_eq
  have hu : 0 < u := singlePrecisionUnitRoundoff_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_le : (n : ℝ) ≤ 20 := by exact_mod_cast hn20
  set w : ℝ := (n : ℝ) * u
  have hw_pos : 0 < w := mul_pos hn_pos hu
  have hw_le20u : w ≤ 20 * u := mul_le_mul_of_nonneg_right hn_le hu.le
  have hw_le : w ≤ 20 / 2 ^ 24 := by linarith [hu_eq]
  have hw_half : w < 1 / 2 := by linarith
  have hα_mem := sqrtGammaMinusAlpha_mem_Ioo hw_pos hw_half
  have hα_inv := sqrtGammaMinusAlpha_eq_inv hw_pos hw_half.le
  have hrad_ge : (1 - (31 : ℝ) / 20 * w) ^ 2 ≤ 1 - w * (3 - 2 * w) := by
    have hdiff : 1 - w * (3 - 2 * w) - (1 - (31 : ℝ) / 20 * w) ^ 2 =
        w * (1 / 10 - (161 : ℝ) / 400 * w) := by ring
    have hpos_fac : 0 ≤ 1 / 10 - (161 : ℝ) / 400 * w := by linarith
    nlinarith
  have hsqrt_ge : 1 - (31 : ℝ) / 20 * w ≤ Real.sqrt (1 - w * (3 - 2 * w)) :=
    Real.le_sqrt_of_sq_le hrad_ge
  have hdenom_pos : 0 < 2 - (31 : ℝ) / 20 * w := by linarith
  have hα_le : sqrtGammaMinusAlpha u n ≤ 1 / (2 - (31 : ℝ) / 20 * w) := by
    rw [hα_inv]
    exact one_div_le_one_div_of_le hdenom_pos (by linarith)
  have hαn_ge : (n : ℝ) / 2 ≤ sqrtGammaMinusAlpha u n * n := by nlinarith [hα_mem.1]
  have hαw_lt : sqrtGammaMinusAlpha u n * n * u < 1 := by
    have : sqrtGammaMinusAlpha u n * n * u = sqrtGammaMinusAlpha u n * w := by ring
    rw [this]; nlinarith [hα_mem.2]
  have hγ_ge : highamGamma u ((n : ℝ) / 2) ≤ highamGamma u (sqrtGammaMinusAlpha u n * n) :=
    highamGamma_mono hu.le hαn_ge hαw_lt
  set y : ℝ := sqrtGammaMinusAlpha u n * n * u
  have hy_eq : y = sqrtGammaMinusAlpha u n * w := by ring
  have hy_le : y ≤ w / (2 - (31 : ℝ) / 20 * w) := by
    rw [hy_eq, div_eq_mul_inv]
    have := mul_le_mul_of_nonneg_right hα_le hw_pos.le
    simpa [one_div, mul_comm] using this
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hαw_lt
  have h25_pos : 0 < 2 - (51 : ℝ) / 20 * w := by linarith
  have hγy_ub : highamGamma u (sqrtGammaMinusAlpha u n * n) ≤ w / (2 - (51 : ℝ) / 20 * w) := by
    rw [highamGamma_def]
    change y / (1 - y) ≤ w / (2 - (51 : ℝ) / 20 * w)
    rw [div_le_div_iff₀ h1y_pos h25_pos]
    have hmul : y * (2 - (31 : ℝ) / 20 * w) ≤ w := (le_div_iff₀ hdenom_pos).mp hy_le
    nlinarith
  have hγhalf_eq : highamGamma u ((n : ℝ) / 2) = (w / 2) / (1 - w / 2) := by
    rw [highamGamma_def]
    have : (n : ℝ) / 2 * u = w / 2 := by ring
    rw [this]
  exact ⟨hw_pos, hw_le20u, hγ_ge, hγhalf_eq, hγy_ub⟩

/-- **Remark 1 single-precision comparison**: for `1 ≤ n ≤ 20` in IEEE-754 single precision
(`u = 2^-24`), the relative difference between `γ_{α(n) n}(u)` and `γ_{n/2}(u)` (relative to
`γ_{α(n) n}(u)`) is strictly less than `16 * u`. -/
theorem abs_highamGamma_alpha_sub_half_div_lt {n : ℕ} (hn1 : 1 ≤ n) (hn20 : n ≤ 20) :
    let u := singlePrecisionUnitRoundoff
    |highamGamma u (sqrtGammaMinusAlpha u n * n) - highamGamma u ((n : ℝ) / 2)| /
        highamGamma u (sqrtGammaMinusAlpha u n * n) < 16 * u := by
  dsimp only
  obtain ⟨hw_pos, hw_le20u, hγ_ge, hγhalf_eq, hγy_ub⟩ :=
    singlePrecision_alpha_bounds hn1 hn20
  set u := singlePrecisionUnitRoundoff
  have hu_eq : u = (1 : ℝ) / 2 ^ 24 := singlePrecisionUnitRoundoff_eq
  set w : ℝ := (n : ℝ) * u
  have hw_le : w ≤ 20 / 2 ^ 24 := by linarith [hu_eq]
  have h25_pos : 0 < 2 - (51 : ℝ) / 20 * w := by linarith
  have h1w2_pos : 0 < 1 - w / 2 := by linarith
  have hγhalf_pos : 0 < highamGamma u ((n : ℝ) / 2) := by
    rw [hγhalf_eq]; exact div_pos (by linarith) h1w2_pos
  have hγ_pos : 0 < highamGamma u (sqrtGammaMinusAlpha u n * n) := lt_of_lt_of_le hγhalf_pos hγ_ge
  rw [abs_of_nonneg (sub_nonneg.mpr hγ_ge), div_lt_iff₀ hγ_pos]
  have h16u_pos : 0 ≤ 1 - 16 * u := by rw [hu_eq]; norm_num
  have hstrict : (1 - 16 * u) * (w / (2 - (51 : ℝ) / 20 * w)) < (w / 2) / (1 - w / 2) := by
    rw [mul_div_assoc', div_lt_div_iff₀ h25_pos h1w2_pos]
    have h8uw : 8 * u * w < (1 : ℝ) / 2 * u := by
      have : 8 * u * w ≤ 160 * u ^ 2 := by nlinarith
      have h160 : 160 * u ^ 2 < (1 : ℝ) / 2 * u := by rw [hu_eq]; norm_num
      linarith
    have hkey : (1 - 16 * u) * (1 - w / 2) < 1 - (51 : ℝ) / 40 * w := by linarith
    nlinarith
  have hstep : (1 - 16 * u) * highamGamma u (sqrtGammaMinusAlpha u n * n) ≤
      (1 - 16 * u) * (w / (2 - (51 : ℝ) / 20 * w)) :=
    mul_le_mul_of_nonneg_left hγy_ub h16u_pos
  linarith

/-- **Remark 1 single-precision comparison (relative to `γ_{n/2}`)**: for `1 ≤ n ≤ 20` in
IEEE-754 single precision (`u = 2^-24`), the relative difference between `γ_{α(n) n}(u)` and
`γ_{n/2}(u)` divided by `γ_{n/2}(u)` is also strictly less than `16 * u`. -/
theorem abs_highamGamma_alpha_sub_half_div_half_lt {n : ℕ} (hn1 : 1 ≤ n) (hn20 : n ≤ 20) :
    let u := singlePrecisionUnitRoundoff
    |highamGamma u (sqrtGammaMinusAlpha u n * n) - highamGamma u ((n : ℝ) / 2)| /
        highamGamma u ((n : ℝ) / 2) < 16 * u := by
  dsimp only
  obtain ⟨hw_pos, hw_le20u, hγ_ge, hγhalf_eq, hγy_ub⟩ :=
    singlePrecision_alpha_bounds hn1 hn20
  set u := singlePrecisionUnitRoundoff
  have hu_eq : u = (1 : ℝ) / 2 ^ 24 := singlePrecisionUnitRoundoff_eq
  set w : ℝ := (n : ℝ) * u
  have hw_le : w ≤ 20 / 2 ^ 24 := by linarith [hu_eq]
  have h25_pos : 0 < 2 - (51 : ℝ) / 20 * w := by linarith
  have h1w2_pos : 0 < 1 - w / 2 := by linarith
  have hγhalf_pos : 0 < highamGamma u ((n : ℝ) / 2) := by
    rw [hγhalf_eq]; exact div_pos (by linarith) h1w2_pos
  rw [abs_of_nonneg (sub_nonneg.mpr hγ_ge), div_lt_iff₀ hγhalf_pos]
  have hstrict : w / (2 - (51 : ℝ) / 20 * w) < (1 + 16 * u) * ((w / 2) / (1 - w / 2)) := by
    rw [mul_div_assoc', div_lt_div_iff₀ h25_pos h1w2_pos]
    have h816 : (204 : ℝ) / 5 * u * w < u := by
      have : (204 : ℝ) / 5 * u * w ≤ 816 * u ^ 2 := by nlinarith
      have h816u : 816 * u ^ 2 < u := by rw [hu_eq]; norm_num
      linarith
    have hkey : 2 * (1 - w / 2) < (1 + 16 * u) * (2 - (51 : ℝ) / 20 * w) := by linarith
    nlinarith
  have hlt : highamGamma u (sqrtGammaMinusAlpha u n * n) <
      (1 + 16 * u) * highamGamma u ((n : ℝ) / 2) := by
    calc highamGamma u (sqrtGammaMinusAlpha u n * n)
        ≤ w / (2 - (51 : ℝ) / 20 * w) := hγy_ub
      _ < (1 + 16 * u) * ((w / 2) / (1 - w / 2)) := hstrict
      _ = (1 + 16 * u) * highamGamma u ((n : ℝ) / 2) := by rw [← hγhalf_eq]
  linarith

end PrecisionThresholds

end Papers.arxiv_2211_04010

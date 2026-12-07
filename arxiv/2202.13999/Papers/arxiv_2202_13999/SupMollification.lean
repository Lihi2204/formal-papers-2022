module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon-Christian Klein, "Using the Dafermos
   Entropy Rate Criterion in Numerical Schemes", arXiv:2202.13999,
   https://arxiv.org/abs/2202.13999, DOI: https://doi.org/10.1007/s10543-022-00927-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Quintic Smoothstep, Cut-Hat Kernels, and Sup-Mollification

This module formalizes the analytical and discrete sup-mollification machinery from Section 3 of
Simon-Christian Klein, *Using the Dafermos Entropy Rate Criterion in Numerical Schemes*
(`arXiv:2202.13999v1`, `gtscheme.tex`):

1. **Perlin's quintic smoothstep (`smoothStep5`)**: clamped quintic transition
   $H_{\mathrm{sm}}(x) = 6 x^5 - 15 x^4 + 10 x^3$ on $[0, 1]$ with derivatives `smoothStep5Deriv`
   and `smoothStep5Deriv2`, symmetry, monotonicity, $C^2$ regularity, $(15 / 8)$-Lipschitz bound,
   and failure of $C^3$ regularity.
2. **Cut-hat kernel (`cutHat`, `rescaledCutHat`)**: $h(x) = \max(0, \min(1, 2 x + 2, -2 x + 2))$
   and $h(x / R)$, with plateau/support bounds, $2$-Lipschitz continuity, and shift bound $2 / R$.
3. **Minkowski set operations (`minkowskiSum`, `minkowskiProd`)**: additivity and nonnegative
   multiplicativity of `sSup`, plus a negative-set sharpness counterexample.
4. **Continuum sup-mollification (`minkowskiFunProd`, `supMollify`, `supNorm`)**: commutativity,
   boundedness, global `sSup` multiplicativity, supremum-difference, $L^\infty$-Lipschitz, and
   translation slope inequalities.
5. **Plateau condition inequality**: bounded negative-$f(x_0)$ counterexample, sharp repaired bound
   under $0 \le f(x_0)$, and `rescaledCutHat` plateau persistence.
6. **Discrete sup-mollification (`zeroPadFin`, `zeroExtendStep`, `paperDiscreteSupMollify`,
   `intervalCoordFwd`, `intervalCoordInv`, `gridSupMollify`)**: two counterexamples to the single-
   shift step formula, exact two-shift continuum formula on open subcells, affine `[a, b]`
   coordinate transforms, and `ℤ`-grid `gridSupMollify` with `ℓ^∞`-Lipschitz, discrete slope,
   discrete plateau, and finite-stencil `[-P, P]` reduction theorems.

## Main declarations

- `Papers.arxiv_2202_13999.smoothStep5`, `smoothStep5Deriv`, `smoothStep5Deriv2`,
  `contDiff_two_smoothStep5`, `lipschitzWith_smoothStep5`, `not_contDiff_three_smoothStep5`.
- `Papers.arxiv_2202_13999.cutHat`, `rescaledCutHat`, `lipschitzWith_cutHat`,
  `abs_rescaledCutHat_add_one_sub_le`, `abs_cutHat_unit_shift_witness`.
- `Papers.arxiv_2202_13999.minkowskiSum`, `minkowskiProd`, `sSup_minkowskiSum`,
  `sSup_minkowskiProd`, `sSup_minkowskiProd_neg_counterexample`.
- `Papers.arxiv_2202_13999.minkowskiFunProd`, `supMollify`, `supNorm`,
  `sSup_range_supMollify`, `abs_sSup_range_sub_le`, `supNorm_supMollify_sub_le`,
  `abs_supMollify_add_sub_le`.
- `Papers.arxiv_2202_13999.plateau_condition_neg_counterexample`,
  `le_supMollify_of_plateau`, `le_supMollify_of_strict_plateau`, `le_supMollify_rescaledCutHat`.
- `Papers.arxiv_2202_13999.zeroPadFin`, `zeroExtendStep`, `paperDiscreteSupMollify`,
  `continuum_vs_paperDiscreteSupMollify_nonneg_counterexample`,
  `continuum_vs_paperDiscreteSupMollify_closed_const_counterexample`,
  `supMollify_zeroExtendStep_eq_twoShiftMax`, `intervalCoordFwd`, `intervalCoordInv`,
  `supMollify_comp_intervalCoordInv`, `supMollify_comp_intervalCoordInv_kernel`,
  `supMollify_comp_intervalCoordInv_zero`, `gridSupMollify`, `sSup_abs_gridSupMollify_sub_le`,
  `abs_gridSupMollify_add_one_sub_le`, `le_gridSupMollify_of_plateau`,
  `gridSupMollify_eq_sup'_Icc`.

## Source correspondence

- `gtscheme.tex` (`arXiv:2202.13999v1`), Section 3:
  - Lemma 2 (`gtscheme.tex`, lines 227–237): `smoothStep5`, `smoothStep5Deriv`,
    `smoothStep5Deriv2`, `hasDerivAt_smoothStep5`, `deriv_smoothStep5`,
    `hasDerivAt_smoothStep5Deriv`, `deriv_deriv_smoothStep5`, `contDiff_two_smoothStep5`,
    `deriv_smoothStep5_zero`, `deriv_smoothStep5_one`, `deriv_deriv_smoothStep5_zero`,
    `deriv_deriv_smoothStep5_one`, `lipschitzWith_smoothStep5`, `not_contDiff_three_smoothStep5`.
  - Definition 4 & Lemma 3 (`gtscheme.tex`, lines 260–276): `minkowskiSum`,
    `minkowskiProd`, `sSup_minkowskiSum`, `sSup_minkowskiProd`,
    `sSup_minkowskiProd_neg_counterexample`.
  - Definitions 5–6 & Lemmas 4–7 (`gtscheme.tex`, lines 278–374):
    `minkowskiFunProd`, `supMollify`, `supNorm`, `supMollify_comm`, `supMollify_eq_sSup_swap`,
    `isBounded_range_supMollify`, `sSup_range_supMollify`, `abs_sSup_range_sub_le`,
    `supNorm_supMollify_sub_le`, `abs_supMollify_add_sub_le`.
  - Lemma 8 (lines 376–392): `plateau_condition_neg_counterexample`, `le_supMollify_of_plateau`,
    `le_supMollify_of_strict_plateau`, `le_supMollify_rescaledCutHat`.
  - Definition 7 (lines 394–415): `zeroPadFin`, `zeroExtendStep`, `paperDiscreteSupMollify`,
    `continuum_vs_paperDiscreteSupMollify_nonneg_counterexample`,
    `continuum_vs_paperDiscreteSupMollify_closed_const_counterexample`,
    `supMollify_zeroExtendStep_eq_twoShiftMax`, `intervalCoordFwd`, `intervalCoordInv`,
    `supMollify_comp_intervalCoordInv`, `supMollify_comp_intervalCoordInv_kernel`,
    `supMollify_comp_intervalCoordInv_zero`, `gridSupMollify`, `sSup_abs_gridSupMollify_sub_le`,
    `abs_gridSupMollify_add_one_sub_le`, `le_gridSupMollify_of_plateau`,
    `gridSupMollify_eq_sup'_Icc`.
  - Example 1 (lines 448–450): `cutHat`, `rescaledCutHat`, `lipschitzWith_cutHat`,
    `abs_cutHat_sub_le`, `abs_rescaledCutHat_add_one_sub_le`, `rescaledCutHat_eq_one_of_abs_le`,
    `rescaledCutHat_eq_zero_of_le_abs`, `abs_cutHat_unit_shift_witness`.

## Formalization Notes

1. **Lemma 8 (`gtscheme.tex:376–392`)**: line 387 multiplies $g(x - y) > c$ by $f(x_0)$ without
   requiring $0 \le f(x_0)$, which reverses for $f(x_0) < 0$
   (`plateau_condition_neg_counterexample`); repaired under $0 \le f(x_0)$ in
   `le_supMollify_of_plateau`.
2. **Definition 7 (`gtscheme.tex:394–415`)**: on open subcells $(i / n, (i + 1) / n)$,
   $Z f \circledast Z g$ differs from $\max_j \tilde f_j \tilde g_{i - j}$ because two subcells sum
   across two adjacent cells (`continuum_vs_paperDiscreteSupMollify_nonneg_counterexample`) and
   zero-padding clamps negative step products up to $0$
   (`continuum_vs_paperDiscreteSupMollify_closed_const_counterexample`); the exact two-shift formula
   is proved in `supMollify_zeroExtendStep_eq_twoShiftMax`. On $[a, b]$, pulling back both factors
   by $\varphi^{-1}$ shifts arguments by $a$ (`supMollify_comp_intervalCoordInv`), with exact
   equivariance in `supMollify_comp_intervalCoordInv_kernel` and
   `supMollify_comp_intervalCoordInv_zero`.
-/

public section

noncomputable section

open Set
open scoped Topology

namespace Papers.arxiv_2202_13999

/-! ### 1. Perlin's Quintic Smoothstep -/

/-- Perlin's quintic smoothstep $H_{\mathrm{sm}}$, equal to `0` on `(-∞, 0]`,
`6 * x ^ 5 - 15 * x ^ 4 + 10 * x ^ 3` on `(0, 1)`, and `1` on `[1, ∞)`. -/
def smoothStep5 (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x < 1 then 6 * x ^ 5 - 15 * x ^ 4 + 10 * x ^ 3 else 1

/-- Explicit first derivative of `smoothStep5`, equal to `30 * x ^ 2 * (1 - x) ^ 2` on `(0, 1)`
and `0` elsewhere. -/
def smoothStep5Deriv (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then 30 * x ^ 2 * (1 - x) ^ 2 else 0

/-- Explicit second derivative of `smoothStep5`, equal to `60 * x * (x - 1) * (2 * x - 1)` on
`(0, 1)` and `0` elsewhere. -/
def smoothStep5Deriv2 (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then 60 * x * (x - 1) * (2 * x - 1) else 0

theorem smoothStep5_def (x : ℝ) :
    smoothStep5 x =
      if x ≤ 0 then 0 else if x < 1 then 6 * x ^ 5 - 15 * x ^ 4 + 10 * x ^ 3 else 1 := by rfl

theorem smoothStep5Deriv_def (x : ℝ) :
    smoothStep5Deriv x = if 0 < x ∧ x < 1 then 30 * x ^ 2 * (1 - x) ^ 2 else 0 := by rfl

theorem smoothStep5Deriv2_def (x : ℝ) :
    smoothStep5Deriv2 x = if 0 < x ∧ x < 1 then 60 * x * (x - 1) * (2 * x - 1) else 0 := by rfl

@[grind =] theorem smoothStep5_of_le_zero {x : ℝ} (hx : x ≤ 0) : smoothStep5 x = 0 := by
  rw [smoothStep5_def, ite_eq_left hx]

@[grind =] theorem smoothStep5_of_one_le {x : ℝ} (hx : 1 ≤ x) : smoothStep5 x = 1 := by
  rw [smoothStep5_def, ite_eq_right (by linarith), ite_eq_right (by linarith)]

@[grind =] theorem smoothStep5_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    smoothStep5 x = 6 * x ^ 5 - 15 * x ^ 4 + 10 * x ^ 3 := by
  rcases hx0.eq_or_lt with rfl | hpos
  · rw [smoothStep5_of_le_zero le_rfl]; norm_num
  · rcases hx1.eq_or_lt with rfl | hlt
    · rw [smoothStep5_of_one_le le_rfl]; norm_num
    · rw [smoothStep5_def, ite_eq_right (not_le.mpr hpos), ite_eq_left hlt]

@[simp, grind =] theorem smoothStep5_zero : smoothStep5 0 = 0 := smoothStep5_of_le_zero le_rfl
@[simp, grind =] theorem smoothStep5_one : smoothStep5 1 = 1 := smoothStep5_of_one_le le_rfl

@[grind =] theorem smoothStep5_one_half : smoothStep5 (1 / 2) = 1 / 2 := by
  rw [smoothStep5_of_mem_Icc (by norm_num) (by norm_num)]; norm_num

@[grind =] theorem smoothStep5Deriv_of_le_zero {x : ℝ} (hx : x ≤ 0) : smoothStep5Deriv x = 0 := by
  rw [smoothStep5Deriv_def, ite_eq_right (fun h ↦ not_lt_of_ge hx h.1)]

@[grind =] theorem smoothStep5Deriv_of_one_le {x : ℝ} (hx : 1 ≤ x) : smoothStep5Deriv x = 0 := by
  rw [smoothStep5Deriv_def, ite_eq_right (fun h ↦ not_lt_of_ge hx h.2)]

@[grind =] theorem smoothStep5Deriv_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    smoothStep5Deriv x = 30 * x ^ 2 * (1 - x) ^ 2 := by
  rcases hx0.eq_or_lt with rfl | hpos
  · rw [smoothStep5Deriv_of_le_zero le_rfl]; norm_num
  · rcases hx1.eq_or_lt with rfl | hlt
    · rw [smoothStep5Deriv_of_one_le le_rfl]; norm_num
    · rw [smoothStep5Deriv_def, ite_eq_left ⟨hpos, hlt⟩]

@[simp, grind =] theorem smoothStep5Deriv_zero : smoothStep5Deriv 0 = 0 :=
  smoothStep5Deriv_of_le_zero le_rfl

@[simp, grind =] theorem smoothStep5Deriv_one : smoothStep5Deriv 1 = 0 :=
  smoothStep5Deriv_of_one_le le_rfl

@[grind =] theorem smoothStep5Deriv_one_half : smoothStep5Deriv (1 / 2) = 15 / 8 := by
  rw [smoothStep5Deriv_of_mem_Icc (by norm_num) (by norm_num)]; norm_num

@[grind =] theorem smoothStep5Deriv2_of_le_zero {x : ℝ} (hx : x ≤ 0) : smoothStep5Deriv2 x = 0 := by
  rw [smoothStep5Deriv2_def, ite_eq_right (fun h ↦ not_lt_of_ge hx h.1)]

@[grind =] theorem smoothStep5Deriv2_of_one_le {x : ℝ} (hx : 1 ≤ x) : smoothStep5Deriv2 x = 0 := by
  rw [smoothStep5Deriv2_def, ite_eq_right (fun h ↦ not_lt_of_ge hx h.2)]

@[grind =] theorem smoothStep5Deriv2_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    smoothStep5Deriv2 x = 60 * x * (x - 1) * (2 * x - 1) := by
  rcases hx0.eq_or_lt with rfl | hpos
  · rw [smoothStep5Deriv2_of_le_zero le_rfl]; norm_num
  · rcases hx1.eq_or_lt with rfl | hlt
    · rw [smoothStep5Deriv2_of_one_le le_rfl]; norm_num
    · rw [smoothStep5Deriv2_def, ite_eq_left ⟨hpos, hlt⟩]

@[simp, grind =] theorem smoothStep5Deriv2_zero : smoothStep5Deriv2 0 = 0 :=
  smoothStep5Deriv2_of_le_zero le_rfl

@[simp, grind =] theorem smoothStep5Deriv2_one : smoothStep5Deriv2 1 = 0 :=
  smoothStep5Deriv2_of_one_le le_rfl

@[grind =] theorem smoothStep5Deriv2_one_half : smoothStep5Deriv2 (1 / 2) = 0 := by
  rw [smoothStep5Deriv2_of_mem_Icc (by norm_num) (by norm_num)]; norm_num

/-- Point-reflection symmetry of `smoothStep5` around `(1 / 2, 1 / 2)`. -/
theorem smoothStep5_one_sub (x : ℝ) : smoothStep5 (1 - x) = 1 - smoothStep5 x := by
  rcases le_or_gt x 0 with h0 | h0
  · rw [smoothStep5_of_le_zero h0, smoothStep5_of_one_le (by linarith), sub_zero]
  · rcases le_or_gt 1 x with h1 | h1
    · rw [smoothStep5_of_one_le h1, smoothStep5_of_le_zero (by linarith), sub_self]
    · rw [smoothStep5_of_mem_Icc (by linarith) (by linarith), smoothStep5_of_mem_Icc h0.le h1.le]
      ring

theorem smoothStep5Deriv_one_sub (x : ℝ) : smoothStep5Deriv (1 - x) = smoothStep5Deriv x := by
  rcases le_or_gt x 0 with h0 | h0
  · rw [smoothStep5Deriv_of_le_zero h0, smoothStep5Deriv_of_one_le (by linarith)]
  · rcases le_or_gt 1 x with h1 | h1
    · rw [smoothStep5Deriv_of_one_le h1, smoothStep5Deriv_of_le_zero (by linarith)]
    · rw [smoothStep5Deriv_of_mem_Icc (by linarith) (by linarith),
        smoothStep5Deriv_of_mem_Icc h0.le h1.le]; ring

theorem smoothStep5Deriv2_one_sub (x : ℝ) : smoothStep5Deriv2 (1 - x) = -smoothStep5Deriv2 x := by
  rcases le_or_gt x 0 with h0 | h0
  · rw [smoothStep5Deriv2_of_le_zero h0, smoothStep5Deriv2_of_one_le (by linarith), neg_zero]
  · rcases le_or_gt 1 x with h1 | h1
    · rw [smoothStep5Deriv2_of_one_le h1, smoothStep5Deriv2_of_le_zero (by linarith), neg_zero]
    · rw [smoothStep5Deriv2_of_mem_Icc (by linarith) (by linarith),
        smoothStep5Deriv2_of_mem_Icc h0.le h1.le]; ring

/-- `smoothStep5` is nonnegative everywhere on `ℝ`. -/
theorem smoothStep5_nonneg (x : ℝ) : 0 ≤ smoothStep5 x := by
  rcases le_or_gt x 0 with h0 | h0
  · rw [smoothStep5_of_le_zero h0]
  · rcases le_or_gt 1 x with h1 | h1
    · rw [smoothStep5_of_one_le h1]; norm_num
    · rw [smoothStep5_of_mem_Icc h0.le h1.le,
        show 6 * x ^ 5 - 15 * x ^ 4 + 10 * x ^ 3 = x ^ 3 * (6 * (x - 5 / 4) ^ 2 + 5 / 8) by ring]
      exact mul_nonneg (pow_nonneg h0.le 3) (by positivity)

/-- `smoothStep5` is bounded above by `1` everywhere on `ℝ`. -/
theorem smoothStep5_le_one (x : ℝ) : smoothStep5 x ≤ 1 := by
  linarith [smoothStep5_one_sub x, smoothStep5_nonneg (1 - x)]

theorem smoothStep5Deriv_nonneg (x : ℝ) : 0 ≤ smoothStep5Deriv x := by
  rw [smoothStep5Deriv_def]
  split_ifs
  · positivity
  · rfl

theorem smoothStep5Deriv_le_fifteen_div_eight (x : ℝ) : smoothStep5Deriv x ≤ 15 / 8 := by
  rw [smoothStep5Deriv_def]
  split_ifs with h
  · have hprod : 0 ≤ x * (1 - x) := mul_nonneg h.1.le (by linarith [h.2])
    have hpos : 0 ≤ 30 * (x - 1 / 2) ^ 2 * (1 / 4 + x * (1 - x)) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
    linarith [show 15 / 8 - 30 * x ^ 2 * (1 - x) ^ 2 =
      30 * (x - 1 / 2) ^ 2 * (1 / 4 + x * (1 - x)) by ring]
  · norm_num

private lemma hasDerivAt_smoothStep5_poly (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 6 * t ^ 5 - 15 * t ^ 4 + 10 * t ^ 3)
      (30 * x ^ 2 * (1 - x) ^ 2) x := by
  convert (((hasDerivAt_pow 5 x).const_mul (6 : ℝ)).sub
    ((hasDerivAt_pow 4 x).const_mul (15 : ℝ))).add
    ((hasDerivAt_pow 3 x).const_mul (10 : ℝ)) using 1; ring

private lemma hasDerivAt_smoothStep5Deriv_poly (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 30 * t ^ 2 * (1 - t) ^ 2) (60 * x * (x - 1) * (2 * x - 1)) x := by
  rw [show (fun t : ℝ ↦ 30 * t ^ 2 * (1 - t) ^ 2) =
    fun t : ℝ ↦ 30 * t ^ 4 - 60 * t ^ 3 + 30 * t ^ 2 from funext fun _ ↦ by ring]
  convert (((hasDerivAt_pow 4 x).const_mul (30 : ℝ)).sub
    ((hasDerivAt_pow 3 x).const_mul (60 : ℝ))).add
    ((hasDerivAt_pow 2 x).const_mul (30 : ℝ)) using 1; ring

private lemma hasDerivAt_clamped {f f' p : ℝ → ℝ} {c : ℝ}
    (hf_le : ∀ t ≤ 0, f t = 0) (hf_ge : ∀ t, 1 ≤ t → f t = c)
    (hf_Icc : ∀ t, 0 ≤ t → t ≤ 1 → f t = p t)
    (hdf_le : ∀ t ≤ 0, f' t = 0) (hdf_ge : ∀ t, 1 ≤ t → f' t = 0)
    (hp : ∀ t, 0 ≤ t → t ≤ 1 → HasDerivAt p (f' t) t) (x : ℝ) :
    HasDerivAt f (f' x) x := by
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · rw [hdf_le x hx0.le]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx0] with t ht using hf_le t ht.le
  · have h0 : f' 0 = 0 := hdf_le 0 le_rfl
    rw [h0]
    have hleft : HasDerivWithinAt f 0 (Set.Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun t ht ↦ hf_le t ht)
        (hf_le 0 le_rfl)
    have hright : HasDerivWithinAt f 0 (Set.Ici 0) 0 := by
      have hp0 : HasDerivAt p 0 0 := by convert hp 0 le_rfl zero_le_one using 1; exact h0.symm
      have heq : f =ᶠ[𝓝[≥] (0 : ℝ)] p := by
        filter_upwards [Icc_mem_nhdsGE zero_lt_one] with t ht using hf_Icc t ht.1 ht.2
      exact hp0.hasDerivWithinAt.congr_of_eventuallyEq heq (hf_Icc 0 le_rfl zero_le_one)
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion; exact hasDerivWithinAt_univ.mp hunion
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · refine (hp x hx0.le hx1.le).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht using hf_Icc t ht.1.le ht.2.le
    · have h1 : f' 1 = 0 := hdf_ge 1 le_rfl
      rw [h1]
      have hleft : HasDerivWithinAt f 0 (Set.Iic 1) 1 := by
        have hp1 : HasDerivAt p 0 1 := by convert hp 1 zero_le_one le_rfl using 1; exact h1.symm
        have heq : f =ᶠ[𝓝[≤] (1 : ℝ)] p := by
          filter_upwards [Icc_mem_nhdsLE zero_lt_one] with t ht using hf_Icc t ht.1 ht.2
        exact hp1.hasDerivWithinAt.congr_of_eventuallyEq heq (hf_Icc 1 zero_le_one le_rfl)
      have hright : HasDerivWithinAt f 0 (Set.Ici 1) 1 :=
        (hasDerivAt_const (1 : ℝ) c).hasDerivWithinAt.congr (fun t ht ↦ hf_ge t ht)
          (hf_ge 1 le_rfl)
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici] at hunion; exact hasDerivWithinAt_univ.mp hunion
    · rw [hdf_ge x hx1.le]
      refine (hasDerivAt_const x c).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx1] with t ht using hf_ge t ht.le

/-- `smoothStep5` is everywhere differentiable on `ℝ` with derivative `smoothStep5Deriv`. -/
theorem hasDerivAt_smoothStep5 (x : ℝ) : HasDerivAt smoothStep5 (smoothStep5Deriv x) x :=
  hasDerivAt_clamped (fun _ ht ↦ smoothStep5_of_le_zero ht) (fun _ ht ↦ smoothStep5_of_one_le ht)
    (fun _ h0 h1 ↦ smoothStep5_of_mem_Icc h0 h1) (fun _ ht ↦ smoothStep5Deriv_of_le_zero ht)
    (fun _ ht ↦ smoothStep5Deriv_of_one_le ht)
    (fun t h0 h1 ↦ by
      rw [smoothStep5Deriv_of_mem_Icc h0 h1]; exact hasDerivAt_smoothStep5_poly t) x

theorem differentiable_smoothStep5 : Differentiable ℝ smoothStep5 :=
  fun x ↦ (hasDerivAt_smoothStep5 x).differentiableAt

@[simp, grind =] theorem deriv_smoothStep5 (x : ℝ) : deriv smoothStep5 x = smoothStep5Deriv x :=
  (hasDerivAt_smoothStep5 x).deriv

/-- The first derivative of `smoothStep5` vanishes at `0`. -/
theorem deriv_smoothStep5_zero : deriv smoothStep5 0 = 0 := by simp

/-- The first derivative of `smoothStep5` vanishes at `1`. -/
theorem deriv_smoothStep5_one : deriv smoothStep5 1 = 0 := by simp

theorem continuous_smoothStep5 : Continuous smoothStep5 := differentiable_smoothStep5.continuous

/-- `smoothStep5` is globally monotone increasing on `ℝ`. -/
theorem monotone_smoothStep5 : Monotone smoothStep5 :=
  monotone_of_deriv_nonneg differentiable_smoothStep5 fun x ↦ by
    rw [deriv_smoothStep5]; exact smoothStep5Deriv_nonneg x

/-- `smoothStep5` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_smoothStep5_Icc : StrictMonoOn smoothStep5 (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuous_smoothStep5.continuousOn ?_
  intro x hx; rw [interior_Icc] at hx
  rw [deriv_smoothStep5, smoothStep5Deriv_of_mem_Icc hx.1.le hx.2.le]
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hx.1)) (sq_pos_of_pos (sub_pos.mpr hx.2))

/-- `smoothStep5Deriv` is everywhere differentiable on `ℝ` with derivative `smoothStep5Deriv2`. -/
theorem hasDerivAt_smoothStep5Deriv (x : ℝ) :
    HasDerivAt smoothStep5Deriv (smoothStep5Deriv2 x) x :=
  hasDerivAt_clamped (fun _ ht ↦ smoothStep5Deriv_of_le_zero ht)
    (fun _ ht ↦ smoothStep5Deriv_of_one_le ht) (fun _ h0 h1 ↦ smoothStep5Deriv_of_mem_Icc h0 h1)
    (fun _ ht ↦ smoothStep5Deriv2_of_le_zero ht) (fun _ ht ↦ smoothStep5Deriv2_of_one_le ht)
    (fun t h0 h1 ↦ by
      rw [smoothStep5Deriv2_of_mem_Icc h0 h1]; exact hasDerivAt_smoothStep5Deriv_poly t) x

theorem differentiable_smoothStep5Deriv : Differentiable ℝ smoothStep5Deriv :=
  fun x ↦ (hasDerivAt_smoothStep5Deriv x).differentiableAt

@[simp, grind =]
theorem deriv_smoothStep5Deriv (x : ℝ) : deriv smoothStep5Deriv x = smoothStep5Deriv2 x :=
  (hasDerivAt_smoothStep5Deriv x).deriv

/-- The second derivative of `smoothStep5` equals `smoothStep5Deriv2` everywhere on `ℝ`. -/
theorem deriv_deriv_smoothStep5 (x : ℝ) : deriv (deriv smoothStep5) x = smoothStep5Deriv2 x := by
  rw [show deriv smoothStep5 = smoothStep5Deriv from funext deriv_smoothStep5,
    deriv_smoothStep5Deriv]

/-- The second derivative of `smoothStep5` vanishes at `0`. -/
theorem deriv_deriv_smoothStep5_zero : deriv (deriv smoothStep5) 0 = 0 := by
  rw [deriv_deriv_smoothStep5, smoothStep5Deriv2_zero]

/-- The second derivative of `smoothStep5` vanishes at `1`. -/
theorem deriv_deriv_smoothStep5_one : deriv (deriv smoothStep5) 1 = 0 := by
  rw [deriv_deriv_smoothStep5, smoothStep5Deriv2_one]

theorem continuous_smoothStep5Deriv2 : Continuous smoothStep5Deriv2 := by
  have hinner : Continuous (fun x : ℝ ↦ if x ≤ 1 then 60 * x * (x - 1) * (2 * x - 1) else 0) :=
    continuous_if_le continuous_id continuous_const
      ((((continuous_const.mul continuous_id).mul (continuous_id.sub continuous_const)).mul
        ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn)
      continuousOn_const fun x hx ↦ by rw [hx]; norm_num
  have houter : Continuous (fun x : ℝ ↦
      if x ≤ 0 then 0 else if x ≤ 1 then 60 * x * (x - 1) * (2 * x - 1) else 0) :=
    continuous_if_le continuous_id continuous_const continuousOn_const
      hinner.continuousOn fun x hx ↦ by rw [hx]; norm_num
  refine houter.congr fun x ↦ ?_
  rcases le_or_gt x 0 with h0 | h0
  · rw [ite_eq_left h0, smoothStep5Deriv2_of_le_zero h0]
  · rw [ite_eq_right h0.not_ge]
    rcases le_or_gt x 1 with h1 | h1
    · rw [ite_eq_left h1, smoothStep5Deriv2_of_mem_Icc h0.le h1]
    · rw [ite_eq_right h1.not_ge, smoothStep5Deriv2_of_one_le h1.le]

/-- Perlin's quintic smoothstep `smoothStep5` is globally $C^2$ on `ℝ`. -/
theorem contDiff_two_smoothStep5 : ContDiff ℝ 2 smoothStep5 := by
  have h1 : ContDiff ℝ 1 smoothStep5Deriv := by
    rw [contDiff_one_iff_deriv]
    exact ⟨differentiable_smoothStep5Deriv,
      by simpa only [show deriv smoothStep5Deriv = smoothStep5Deriv2 from
        funext deriv_smoothStep5Deriv] using continuous_smoothStep5Deriv2⟩
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) smoothStep5
  rw [contDiff_succ_iff_deriv]
  exact ⟨differentiable_smoothStep5, by simp,
    by rwa [show deriv smoothStep5 = smoothStep5Deriv from funext deriv_smoothStep5]⟩

/-- `smoothStep5` is globally `(15 / 8)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_smoothStep5 : LipschitzWith (15 / 8 : NNReal) smoothStep5 := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_smoothStep5 fun x ↦ ?_
  rw [deriv_smoothStep5, ← NNReal.coe_le_coe, coe_nnNorm,
    Real.norm_of_nonneg (smoothStep5Deriv_nonneg x)]
  push_cast; exact smoothStep5Deriv_le_fifteen_div_eight x

theorem not_differentiableAt_smoothStep5Deriv2_zero :
    ¬ DifferentiableAt ℝ smoothStep5Deriv2 0 := by
  intro h
  have hd := h.hasDerivAt
  have hleft : HasDerivWithinAt smoothStep5Deriv2 0 (Set.Iic 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun _ ht ↦ smoothStep5Deriv2_of_le_zero ht) smoothStep5Deriv2_zero
  have hright : HasDerivWithinAt smoothStep5Deriv2 60 (Set.Ici 0) 0 := by
    have hpoly : HasDerivAt (fun t : ℝ ↦ 60 * t * (t - 1) * (2 * t - 1)) 60 0 := by
      rw [show (fun t : ℝ ↦ 60 * t * (t - 1) * (2 * t - 1)) =
        fun t : ℝ ↦ 120 * t ^ 3 - 180 * t ^ 2 + 60 * t from funext fun _ ↦ by ring]
      have p1 : HasDerivAt (fun t : ℝ ↦ 60 * t) 60 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul 60
      convert (((hasDerivAt_pow 3 (0 : ℝ)).const_mul (120 : ℝ)).sub
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (180 : ℝ))).add p1 using 1; norm_num
    have heq : smoothStep5Deriv2 =ᶠ[𝓝[≥] (0 : ℝ)] fun t ↦ 60 * t * (t - 1) * (2 * t - 1) := by
      filter_upwards [Icc_mem_nhdsGE zero_lt_one] with t ht
      exact smoothStep5Deriv2_of_mem_Icc ht.1 ht.2
    exact hpoly.hasDerivWithinAt.congr_of_eventuallyEq heq
      (by rw [smoothStep5Deriv2_zero]; norm_num)
  have ha := (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
    (hleft.derivWithin (uniqueDiffWithinAt_Iic 0))
  have hb := (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hright.derivWithin (uniqueDiffWithinAt_Ici 0))
  linarith

/-- Sharpness of $C^2$ regularity: `smoothStep5` is not globally $C^3$ on `ℝ`. -/
theorem not_contDiff_three_smoothStep5 : ¬ ContDiff ℝ 3 smoothStep5 := by
  intro h
  have h2 : ContDiff ℝ 2 (deriv smoothStep5) :=
    (contDiff_succ_iff_deriv.mp (h : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) smoothStep5)).2.2
  have h1 : ContDiff ℝ 1 (deriv (deriv smoothStep5)) :=
    (contDiff_succ_iff_deriv.mp (h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) _)).2.2
  have hd : Differentiable ℝ (deriv (deriv smoothStep5)) := h1.differentiable one_ne_zero
  rw [show deriv (deriv smoothStep5) = smoothStep5Deriv2 from funext deriv_deriv_smoothStep5] at hd
  exact not_differentiableAt_smoothStep5Deriv2_zero (hd 0)

/-! ### 2. Cut-Hat Mollifier Kernel -/

/-- The cut-hat mollifier kernel $h(x) = \max(0, \min(1, 2 x + 2, -2 x + 2))$ on `ℝ`. -/
def cutHat (x : ℝ) : ℝ := max 0 (min 1 (min (2 * x + 2) (-2 * x + 2)))

/-- The spatially rescaled cut-hat kernel $h(x / R)$. -/
def rescaledCutHat (R x : ℝ) : ℝ := cutHat (x / R)

theorem cutHat_def (x : ℝ) : cutHat x = max 0 (min 1 (min (2 * x + 2) (-2 * x + 2))) := by rfl
theorem rescaledCutHat_def (R x : ℝ) : rescaledCutHat R x = cutHat (x / R) := by rfl

private lemma cutHat_eq_abs (x : ℝ) : cutHat x = max 0 (min 1 (2 - 2 * |x|)) := by
  rw [cutHat_def]; congr 2
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, min_eq_right (by linarith)]; ring
  · rw [abs_of_neg hx, min_eq_left (by linarith)]; ring

@[simp, grind =] theorem cutHat_zero : cutHat 0 = 1 := by rw [cutHat_eq_abs]; norm_num

@[simp, grind =] theorem rescaledCutHat_zero_right (R : ℝ) : rescaledCutHat R 0 = 1 := by
  rw [rescaledCutHat_def, zero_div, cutHat_zero]

@[simp, grind =] theorem cutHat_neg (x : ℝ) : cutHat (-x) = cutHat x := by
  rw [cutHat_eq_abs, cutHat_eq_abs, abs_neg]

theorem cutHat_nonneg (x : ℝ) : 0 ≤ cutHat x := le_max_left 0 _
theorem cutHat_le_one (x : ℝ) : cutHat x ≤ 1 := max_le zero_le_one (min_le_left 1 _)

/-- `cutHat` equals `1` on `[-1 / 2, 1 / 2]`. -/
theorem cutHat_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : cutHat x = 1 := by
  rw [cutHat_eq_abs, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- `cutHat` vanishes whenever `1 ≤ |x|`. -/
theorem cutHat_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : cutHat x = 0 := by
  have hle : 2 - 2 * |x| ≤ 0 := by linarith
  rw [cutHat_eq_abs, min_eq_right (hle.trans zero_le_one), max_eq_left hle]

/-- Pointwise `2`-Lipschitz estimate for `cutHat`. -/
theorem abs_cutHat_sub_le (x y : ℝ) : |cutHat x - cutHat y| ≤ 2 * |x - y| := by
  have hmax : ∀ c a b : ℝ, |max c a - max c b| ≤ |a - b| := fun c a b ↦ by
    rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_le]
      exact ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
    · rw [max_eq_left ha, max_eq_right hb, abs_le]
      exact ⟨by linarith [neg_abs_le (a - b)], by linarith [abs_nonneg (a - b)]⟩
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  have hmin : ∀ c a b : ℝ, |min c a - min c b| ≤ |a - b| := fun c a b ↦ by
    rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb, abs_le]
      exact ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
    · rw [min_eq_right ha, min_eq_left hb, abs_le]
      exact ⟨by linarith [neg_abs_le (a - b)], by linarith [abs_nonneg (a - b)]⟩
    · rw [min_eq_right ha, min_eq_right hb]
  rw [cutHat_eq_abs, cutHat_eq_abs]
  calc
    |max 0 (min 1 (2 - 2 * |x|)) - max 0 (min 1 (2 - 2 * |y|))|
        ≤ |min 1 (2 - 2 * |x|) - min 1 (2 - 2 * |y|)| := hmax 0 _ _
    _ ≤ |(2 - 2 * |x|) - (2 - 2 * |y|)| := hmin 1 _ _
    _ = 2 * |(|y| - |x|)| := by
        rw [show (2 - 2 * |x|) - (2 - 2 * |y|) = 2 * (|y| - |x|) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * |x - y| := by
        rw [abs_sub_comm x y]
        exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub y x) (by norm_num)

/-- `cutHat` is globally `2`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_cutHat : LipschitzWith 2 cutHat :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [Real.dist_eq] using abs_cutHat_sub_le x y

/-- A unit spatial shift of `rescaledCutHat R` changes its value by at most `2 / R`. -/
theorem abs_rescaledCutHat_add_one_sub_le {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |rescaledCutHat R (x + 1) - rescaledCutHat R x| ≤ 2 / R := by
  rw [rescaledCutHat_def, rescaledCutHat_def]
  calc
    |cutHat ((x + 1) / R) - cutHat (x / R)|
        ≤ 2 * |(x + 1) / R - x / R| := abs_cutHat_sub_le _ _
    _ = 2 * |1 / R| := by rw [show (x + 1) / R - x / R = 1 / R by ring]
    _ = 2 / R := by rw [abs_of_pos (one_div_pos.mpr hR)]; ring

/-- `rescaledCutHat R` equals `1` on `[-R / 2, R / 2]`. -/
theorem rescaledCutHat_eq_one_of_abs_le {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R / 2) :
    rescaledCutHat R x = 1 := by
  rw [rescaledCutHat_def]; refine cutHat_of_abs_le_half ?_
  rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]; linarith

/-- `rescaledCutHat R` vanishes whenever `R ≤ |x|`. -/
theorem rescaledCutHat_eq_zero_of_le_abs {R x : ℝ} (hR : 0 < R) (hx : R ≤ |x|) :
    rescaledCutHat R x = 0 := by
  rw [rescaledCutHat_def]; refine cutHat_of_one_le_abs ?_
  rw [abs_div, abs_of_pos hR, le_div_iff₀ hR]; linarith

/-- Unrescaled unit-shift attainment: `cutHat` jumps by `1` between `-3 / 2` and `-1 / 2`. -/
theorem abs_cutHat_unit_shift_witness : |cutHat (-1 / 2) - cutHat (-3 / 2)| = 1 := by
  rw [cutHat_of_abs_le_half (by norm_num), cutHat_of_one_le_abs (by norm_num)]; norm_num

/-! ### 3. Minkowski Sum and Product of Sets -/

/-- Minkowski sum $A \oplus B = \{a + b \mid a \in A,\; b \in B\}$ of subsets of `ℝ`. -/
def minkowskiSum (A B : Set ℝ) : Set ℝ := Set.image2 (· + ·) A B

/-- Minkowski product $A \odot B = \{a \cdot b \mid a \in A,\; b \in B\}$ of subsets of `ℝ`. -/
def minkowskiProd (A B : Set ℝ) : Set ℝ := Set.image2 (· * ·) A B

theorem minkowskiSum_def (A B : Set ℝ) : minkowskiSum A B = Set.image2 (· + ·) A B := by rfl
theorem minkowskiProd_def (A B : Set ℝ) : minkowskiProd A B = Set.image2 (· * ·) A B := by rfl

@[simp, grind =] theorem mem_minkowskiSum_iff {A B : Set ℝ} {x : ℝ} :
    x ∈ minkowskiSum A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x := Set.mem_image2

@[simp, grind =] theorem mem_minkowskiProd_iff {A B : Set ℝ} {x : ℝ} :
    x ∈ minkowskiProd A B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = x := Set.mem_image2

theorem minkowskiSum_comm (A B : Set ℝ) : minkowskiSum A B = minkowskiSum B A := by
  rw [minkowskiSum_def, minkowskiSum_def, Set.image2_swap]; simp only [add_comm]

theorem minkowskiProd_comm (A B : Set ℝ) : minkowskiProd A B = minkowskiProd B A := by
  rw [minkowskiProd_def, minkowskiProd_def, Set.image2_swap]; simp only [mul_comm]

theorem bddAbove_minkowskiSum {A B : Set ℝ} (hbA : BddAbove A) (hbB : BddAbove B) :
    BddAbove (minkowskiSum A B) := by
  rcases hbA with ⟨MA, hMA⟩; rcases hbB with ⟨MB, hMB⟩
  exact ⟨MA + MB, fun _ ⟨a, ha, b, hb, h⟩ ↦ h ▸ add_le_add (hMA ha) (hMB hb)⟩

theorem bddAbove_minkowskiProd {A B : Set ℝ} (hbA : BddAbove A) (hbB : BddAbove B)
    (hA0 : ∀ a ∈ A, 0 ≤ a) (hB0 : ∀ b ∈ B, 0 ≤ b) :
    BddAbove (minkowskiProd A B) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · rw [minkowskiProd_def, Set.image2_empty_left]; exact bddAbove_empty
  · rcases hbA with ⟨MA, hMA⟩; rcases hbB with ⟨MB, hMB⟩
    have hMA0 : 0 ≤ MA := (hA0 a₀ ha₀).trans (hMA ha₀)
    exact ⟨MA * MB, fun _ ⟨a, ha, b, hb, h⟩ ↦ h ▸ mul_le_mul (hMA ha) (hMB hb) (hB0 b hb) hMA0⟩

/-- Additivity of `sSup` under `minkowskiSum` for nonempty bounded-above subsets of `ℝ`. -/
theorem sSup_minkowskiSum {A B : Set ℝ} (hA : A.Nonempty) (hbA : BddAbove A)
    (hB : B.Nonempty) (hbB : BddAbove B) :
    sSup (minkowskiSum A B) = sSup A + sSup B := by
  have hbAB : BddAbove (minkowskiSum A B) := bddAbove_minkowskiSum hbA hbB
  refine le_antisymm ?_ ?_
  · refine csSup_le (hA.image2 hB) ?_
    rintro x ⟨a, ha, b, hb, rfl⟩; exact add_le_add (le_csSup hbA ha) (le_csSup hbB hb)
  · have hsubB : ∀ b ∈ B, b ≤ sSup (minkowskiSum A B) - sSup A := fun b hb ↦ by
      have hsubA : sSup A ≤ sSup (minkowskiSum A B) - b :=
        csSup_le hA fun a ha ↦ le_sub_iff_add_le.mpr (le_csSup hbAB ⟨a, ha, b, hb, rfl⟩)
      linarith
    linarith [csSup_le hB hsubB]

/-- Multiplicativity of `sSup` under `minkowskiProd` for nonempty bounded-above subsets of `ℝ≥0`. -/
theorem sSup_minkowskiProd {A B : Set ℝ} (hA : A.Nonempty) (hbA : BddAbove A)
    (hB : B.Nonempty) (hbB : BddAbove B) (hA0 : ∀ a ∈ A, 0 ≤ a) (hB0 : ∀ b ∈ B, 0 ≤ b) :
    sSup (minkowskiProd A B) = sSup A * sSup B := by
  have hbAB : BddAbove (minkowskiProd A B) := bddAbove_minkowskiProd hbA hbB hA0 hB0
  have hneAB : (minkowskiProd A B).Nonempty := hA.image2 hB
  rcases hA with ⟨a₀, ha₀⟩; rcases hB with ⟨b₀, hb₀⟩
  have hSA0 : 0 ≤ sSup A := (hA0 a₀ ha₀).trans (le_csSup hbA ha₀)
  have hS0 : 0 ≤ sSup (minkowskiProd A B) :=
    (mul_nonneg (hA0 a₀ ha₀) (hB0 b₀ hb₀)).trans (le_csSup hbAB ⟨a₀, ha₀, b₀, hb₀, rfl⟩)
  refine le_antisymm ?_ ?_
  · refine csSup_le hneAB ?_
    rintro x ⟨a, ha, b, hb, rfl⟩
    exact mul_le_mul (le_csSup hbA ha) (le_csSup hbB hb) (hB0 b hb) hSA0
  · rcases hSA0.eq_or_lt with hSAz | hSApos
    · rw [← hSAz, zero_mul]; exact hS0
    · have hB_div : ∀ b ∈ B, b ≤ sSup (minkowskiProd A B) / sSup A := fun b hb ↦ by
        rcases (hB0 b hb).eq_or_lt with rfl | hbpos
        · exact div_nonneg hS0 hSApos.le
        · have hA_div : sSup A ≤ sSup (minkowskiProd A B) / b :=
            csSup_le ⟨a₀, ha₀⟩ fun a ha ↦
              (le_div_iff₀ hbpos).mpr (le_csSup hbAB ⟨a, ha, b, hb, rfl⟩)
          exact (le_div_iff₀ hSApos).mpr (by linarith [(le_div_iff₀ hbpos).mp hA_div])
      linarith [(le_div_iff₀ hSApos).mp (csSup_le ⟨b₀, hb₀⟩ hB_div)]

/-- Nonnegativity sharpness witness: for $A = \{-2, -1\}$, $\sup(A \odot A) = 4 \ne 1 =
(\sup A)(\sup A)$. -/
theorem sSup_minkowskiProd_neg_counterexample :
    sSup (minkowskiProd ({-2, -1} : Set ℝ) {-2, -1}) = 4 ∧
      sSup ({-2, -1} : Set ℝ) * sSup ({-2, -1} : Set ℝ) = 1 ∧
      sSup (minkowskiProd ({-2, -1} : Set ℝ) {-2, -1}) ≠
        sSup ({-2, -1} : Set ℝ) * sSup ({-2, -1} : Set ℝ) := by
  have hsA : sSup ({-2, -1} : Set ℝ) = -1 := by rw [csSup_pair]; norm_num
  have hle : ∀ x ∈ minkowskiProd ({-2, -1} : Set ℝ) {-2, -1}, x ≤ 4 := by
    rintro x ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  have hmem : (4 : ℝ) ∈ minkowskiProd ({-2, -1} : Set ℝ) {-2, -1} :=
    ⟨-2, Or.inl rfl, -2, Or.inl rfl, by norm_num⟩
  have hprod : sSup (minkowskiProd ({-2, -1} : Set ℝ) {-2, -1}) = 4 :=
    le_antisymm (csSup_le ⟨4, hmem⟩ hle) (le_csSup ⟨4, hle⟩ hmem)
  refine ⟨hprod, ?_, ?_⟩ <;> rw [hsA] <;> norm_num [hprod]

/-! ### 4. Minkowski Product of Functions and Continuum Sup-Mollification -/

/-- Pointwise Minkowski product set $(f \odot g)(x) = \{f(x - y) g(y) \mid y \in \mathbb{R}\}$. -/
def minkowskiFunProd (f g : ℝ → ℝ) (x : ℝ) : Set ℝ := Set.range (fun y ↦ f (x - y) * g y)

/-- Continuum sup-mollification $(f \circledast g)(x) = \sup_{y \in \mathbb{R}} f(x - y) g(y)$. -/
def supMollify (f g : ℝ → ℝ) (x : ℝ) : ℝ := sSup (minkowskiFunProd f g x)

/-- Uniform supremum norm $\|f\|_\infty = \sup_{x \in \mathbb{R}} |f(x)|$. -/
def supNorm (f : ℝ → ℝ) : ℝ := sSup (Set.range (fun x ↦ |f x|))

theorem minkowskiFunProd_def (f g : ℝ → ℝ) (x : ℝ) :
    minkowskiFunProd f g x = Set.range (fun y ↦ f (x - y) * g y) := by rfl

theorem supMollify_def (f g : ℝ → ℝ) (x : ℝ) :
    supMollify f g x = sSup (minkowskiFunProd f g x) := by rfl

theorem supNorm_def (f : ℝ → ℝ) : supNorm f = sSup (Set.range (fun x ↦ |f x|)) := by rfl

@[simp, grind =] theorem mem_minkowskiFunProd_iff {f g : ℝ → ℝ} {x z : ℝ} :
    z ∈ minkowskiFunProd f g x ↔ ∃ y : ℝ, f (x - y) * g y = z := Set.mem_range

theorem supNorm_nonneg (f : ℝ → ℝ) : 0 ≤ supNorm f :=
  Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _)

private lemma bddAbove_range_abs_of_isBounded {α : Type*} {f : α → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) :
    BddAbove (Set.range (fun x ↦ |f x|)) := by
  rcases Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hf with ⟨R, hR⟩
  exact ⟨R, by rintro _ ⟨x, rfl⟩; simpa [Metric.mem_closedBall, Real.dist_eq] using hR ⟨x, rfl⟩⟩

private lemma abs_apply_le_sSup_range_abs {α : Type*} {f : α → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (x : α) :
    |f x| ≤ sSup (Set.range (fun z ↦ |f z|)) :=
  le_csSup (bddAbove_range_abs_of_isBounded hf) ⟨x, rfl⟩

private lemma sSup_range_abs_nonneg {α : Type*} (f : α → ℝ) :
    0 ≤ sSup (Set.range (fun x ↦ |f x|)) :=
  Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _)

private lemma isBounded_range_of_abs_le {α : Type*} {f : α → ℝ} {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : Bornology.IsBounded (Set.range f) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  exact ⟨M, by rintro _ ⟨x, rfl⟩; simpa [Metric.mem_closedBall, Real.dist_eq] using hM x⟩

private lemma abs_sSup_range_sub_le_gen {α : Type*} [Nonempty α] {f g : α → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (hg : Bornology.IsBounded (Set.range g)) :
    |sSup (Set.range f) - sSup (Set.range g)| ≤ sSup (Set.range (fun x ↦ |f x - g x|)) := by
  have hdiff_bdd : BddAbove (Set.range (fun x ↦ |f x - g x|)) :=
    bddAbove_range_abs_of_isBounded (isBounded_range_of_abs_le (M :=
      sSup (Set.range (fun z ↦ |f z|)) + sSup (Set.range (fun z ↦ |g z|))) fun x ↦
      (abs_sub _ _).trans
        (add_le_add (abs_apply_le_sSup_range_abs hf x) (abs_apply_le_sSup_range_abs hg x)))
  have hhalf : ∀ {u v : α → ℝ},
      BddAbove (Set.range v) → BddAbove (Set.range (fun x ↦ |u x - v x|)) →
      sSup (Set.range u) - sSup (Set.range v) ≤ sSup (Set.range (fun x ↦ |u x - v x|)) := by
    intro u v hbv hbuv
    have hle : sSup (Set.range u) ≤
        sSup (Set.range v) + sSup (Set.range (fun x ↦ |u x - v x|)) := by
      refine csSup_le (Set.range_nonempty u) ?_
      rintro _ ⟨x, rfl⟩
      linarith [le_csSup hbv ⟨x, rfl⟩, le_abs_self (u x - v x), le_csSup hbuv ⟨x, rfl⟩]
    linarith
  have hswap : (fun x ↦ |g x - f x|) = (fun x ↦ |f x - g x|) :=
    funext fun x ↦ abs_sub_comm (g x) (f x)
  rw [abs_sub_le_iff]
  refine ⟨hhalf hg.bddAbove hdiff_bdd, ?_⟩
  have h2 := hhalf (u := g) (v := f) hf.bddAbove (by rwa [hswap])
  rwa [hswap] at h2

theorem abs_le_supNorm {f : ℝ → ℝ} (hf : Bornology.IsBounded (Set.range f)) (x : ℝ) :
    |f x| ≤ supNorm f := abs_apply_le_sSup_range_abs hf x

theorem minkowskiFunProd_eq_range_swap (f g : ℝ → ℝ) (x : ℝ) :
    minkowskiFunProd f g x = Set.range (fun y ↦ f y * g (x - y)) := by
  ext z; simp only [mem_minkowskiFunProd_iff, Set.mem_range]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨x - y, by simpa [sub_sub_cancel] using hy⟩,
    fun ⟨y, hy⟩ ↦ ⟨x - y, by simpa [sub_sub_cancel] using hy⟩⟩

theorem minkowskiFunProd_comm (f g : ℝ → ℝ) (x : ℝ) :
    minkowskiFunProd f g x = minkowskiFunProd g f x := by
  rw [minkowskiFunProd_eq_range_swap, minkowskiFunProd_def]; simp only [mul_comm]

/-- Commutativity of continuum sup-mollification: `f ⊛ g = g ⊛ f`. -/
theorem supMollify_comm (f g : ℝ → ℝ) : supMollify f g = supMollify g f :=
  funext fun x ↦ by rw [supMollify_def, supMollify_def, minkowskiFunProd_comm]

/-- Re-indexed supremum representation `(f ⊛ g)(x) = sSup {f y * g (x - y) | y : ℝ}`. -/
theorem supMollify_eq_sSup_swap (f g : ℝ → ℝ) (x : ℝ) :
    supMollify f g x = sSup (Set.range (fun y ↦ f y * g (x - y))) := by
  rw [supMollify_def, minkowskiFunProd_eq_range_swap]

private lemma isBounded_range_shiftedProd {f g : ℝ → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (hg : Bornology.IsBounded (Set.range g)) (x : ℝ) :
    Bornology.IsBounded (Set.range (fun y ↦ f y * g (x - y))) :=
  isBounded_range_of_abs_le (M := supNorm f * supNorm g) fun y ↦ by
    rw [abs_mul]
    exact mul_le_mul (abs_le_supNorm hf y) (abs_le_supNorm hg (x - y))
      (abs_nonneg _) (supNorm_nonneg f)

/-- `supMollify` preserves boundedness of the range when both input functions are bounded. -/
theorem isBounded_range_supMollify {f g : ℝ → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (hg : Bornology.IsBounded (Set.range g)) :
    Bornology.IsBounded (Set.range (supMollify f g)) := by
  refine isBounded_range_of_abs_le (M := supNorm f * supNorm g) fun x ↦ ?_
  rw [supMollify_eq_sSup_swap, abs_le]
  have hsub := isBounded_range_shiftedProd hf hg x
  have hpt : ∀ y, |f y * g (x - y)| ≤ supNorm f * supNorm g := fun y ↦ by
    rw [abs_mul]
    exact mul_le_mul (abs_le_supNorm hf y) (abs_le_supNorm hg (x - y))
      (abs_nonneg _) (supNorm_nonneg f)
  refine ⟨(abs_le.mp (hpt 0)).1.trans (le_csSup hsub.bddAbove ⟨0, rfl⟩), ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩; exact (le_abs_self _).trans (hpt y)

/-- Multiplicativity of the global supremum under `supMollify` for nonnegative bounded-above
functions `f, g : ℝ → ℝ`: $\sup_x (f \circledast g)(x) = (\sup_z f(z)) (\sup_z g(z))$. -/
theorem sSup_range_supMollify {f g : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g)) :
    sSup (Set.range (supMollify f g)) = sSup (Set.range f) * sSup (Set.range g) := by
  have hrf0 : ∀ a ∈ Set.range f, 0 ≤ a := by rintro _ ⟨x, rfl⟩; exact hf0 x
  have hrg0 : ∀ b ∈ Set.range g, 0 ≤ b := by rintro _ ⟨x, rfl⟩; exact hg0 x
  have hbprod : BddAbove (minkowskiProd (Set.range f) (Set.range g)) :=
    bddAbove_minkowskiProd hf hg hrf0 hrg0
  rw [← sSup_minkowskiProd (Set.range_nonempty f) hf (Set.range_nonempty g) hg hrf0 hrg0]
  have hle_pt : ∀ x, supMollify f g x ≤ sSup (minkowskiProd (Set.range f) (Set.range g)) := by
    intro x; rw [supMollify_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩; exact le_csSup hbprod ⟨f (x - y), ⟨x - y, rfl⟩, g y, ⟨y, rfl⟩, rfl⟩
  have hbdd_moll : BddAbove (Set.range (supMollify f g)) :=
    ⟨_, by rintro _ ⟨x, rfl⟩; exact hle_pt x⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hle_pt x)) ?_
  refine csSup_le ((Set.range_nonempty f).image2 (Set.range_nonempty g)) ?_
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  have hb_sub : BddAbove (minkowskiFunProd f g (a + b)) :=
    hbprod.mono (by rintro _ ⟨y, rfl⟩; exact ⟨_, ⟨a + b - y, rfl⟩, _, ⟨y, rfl⟩, rfl⟩)
  have h1 : f a * g b ≤ supMollify f g (a + b) := by
    rw [supMollify_def]; exact le_csSup hb_sub ⟨b, by simp⟩
  exact h1.trans (le_csSup hbdd_moll ⟨a + b, rfl⟩)

/-- Supremum-difference inequality for bounded functions `f, g : ℝ → ℝ`:
$|\sup_x f(x) - \sup_y g(y)| \le \sup_x |f(x) - g(x)|$. -/
theorem abs_sSup_range_sub_le {f g : ℝ → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (hg : Bornology.IsBounded (Set.range g)) :
    |sSup (Set.range f) - sSup (Set.range g)| ≤ sSup (Set.range (fun x ↦ |f x - g x|)) :=
  abs_sSup_range_sub_le_gen hf hg

/-- Uniform $L^\infty$-Lipschitz continuity of `supMollify` in its first argument:
$\|f_1 \circledast g - f_2 \circledast g\|_\infty \le \|g\|_\infty \|f_1 - f_2\|_\infty$. -/
theorem supNorm_supMollify_sub_le {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : Bornology.IsBounded (Set.range f₁)) (hf₂ : Bornology.IsBounded (Set.range f₂))
    (hg : Bornology.IsBounded (Set.range g)) :
    supNorm (fun x ↦ supMollify f₁ g x - supMollify f₂ g x) ≤
      supNorm g * supNorm (fun x ↦ f₁ x - f₂ x) := by
  have hf12 : Bornology.IsBounded (Set.range (fun x ↦ f₁ x - f₂ x)) :=
    isBounded_range_of_abs_le (M := supNorm f₁ + supNorm f₂) fun x ↦
      (abs_sub _ _).trans (add_le_add (abs_le_supNorm hf₁ x) (abs_le_supNorm hf₂ x))
  rw [supNorm_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩; dsimp only
  rw [supMollify_eq_sSup_swap f₁ g x, supMollify_eq_sSup_swap f₂ g x]
  refine (abs_sSup_range_sub_le (isBounded_range_shiftedProd hf₁ hg x)
    (isBounded_range_shiftedProd hf₂ hg x)).trans (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨y, rfl⟩; dsimp only
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul (abs_le_supNorm hg (x - y)) (abs_le_supNorm hf12 y)
    (abs_nonneg _) (supNorm_nonneg g)

/-- Slope condition inequality for `supMollify`: if $\sup_x |g(x + h) - g(x)| \le M$, then
$|(f \circledast g)(x + h) - (f \circledast g)(x)| \le M \|f\|_\infty$. -/
theorem abs_supMollify_add_sub_le {f g : ℝ → ℝ} {h M : ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (hg : Bornology.IsBounded (Set.range g))
    (hslope : sSup (Set.range (fun x ↦ |g (x + h) - g x|)) ≤ M) (x : ℝ) :
    |supMollify f g (x + h) - supMollify f g x| ≤ M * supNorm f := by
  have hg_diff : Bornology.IsBounded (Set.range (fun z ↦ g (z + h) - g z)) :=
    isBounded_range_of_abs_le (M := supNorm g + supNorm g) fun z ↦
      (abs_sub _ _).trans (add_le_add (abs_le_supNorm hg (z + h)) (abs_le_supNorm hg z))
  have hpoint : ∀ z, |g (z + h) - g z| ≤ M :=
    fun z ↦ (abs_apply_le_sSup_range_abs hg_diff z).trans hslope
  rw [supMollify_eq_sSup_swap f g (x + h), supMollify_eq_sSup_swap f g x]
  refine (abs_sSup_range_sub_le (isBounded_range_shiftedProd hf hg (x + h))
    (isBounded_range_shiftedProd hf hg x)).trans (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨y, rfl⟩; dsimp only
  rw [show x + h - y = (x - y) + h by ring, ← mul_sub, abs_mul, mul_comm]
  exact mul_le_mul (hpoint (x - y)) (abs_le_supNorm hf y)
    (abs_nonneg _) ((abs_nonneg _).trans (hpoint 0))

/-! ### 5. Plateau Condition Inequality: Discrepancy Witness and Repaired Bound -/

/-- Counterexample to the plateau condition inequality when $0 \le f(x_0)$ is omitted:
bounded functions $f(x) = -1$ and $g(x) = 2 + \mathrm{cutHat}(x)$ with $x_0 = 0$,
$\varepsilon = 1 / 4 > 0$, and $c = 3 / 2$ satisfy $g(z) > c$ on $[-\varepsilon, \varepsilon]$,
yet $(f \circledast g)(0) = -2 < -3 / 2 = c \, f(0)$. -/
theorem plateau_condition_neg_counterexample :
    Bornology.IsBounded (Set.range (Function.const ℝ (-1 : ℝ))) ∧
      Bornology.IsBounded (Set.range (fun x : ℝ ↦ 2 + cutHat x)) ∧
      (0 : ℝ) < 1 / 4 ∧
      (∀ z ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4), (3 / 2 : ℝ) < 2 + cutHat z) ∧
      (0 : ℝ) ∈ Set.Icc ((0 : ℝ) - 1 / 4) ((0 : ℝ) + 1 / 4) ∧
      supMollify (Function.const ℝ (-1 : ℝ)) (fun x ↦ 2 + cutHat x) 0 = -2 ∧
      supMollify (Function.const ℝ (-1 : ℝ)) (fun x ↦ 2 + cutHat x) 0 <
        (3 / 2 : ℝ) * Function.const ℝ (-1 : ℝ) 0 := by
  have hbf : Bornology.IsBounded (Set.range (Function.const ℝ (-1 : ℝ))) :=
    isBounded_range_of_abs_le (M := 1) fun _ ↦ by norm_num
  have hbg : Bornology.IsBounded (Set.range (fun x : ℝ ↦ 2 + cutHat x)) :=
    isBounded_range_of_abs_le (M := 3) fun x ↦ by
      rw [abs_le]; exact ⟨by linarith [cutHat_nonneg x], by linarith [cutHat_le_one x]⟩
  have heval : supMollify (Function.const ℝ (-1 : ℝ)) (fun x ↦ 2 + cutHat x) 0 = -2 := by
    rw [supMollify_def]
    have hle :
        ∀ z ∈ minkowskiFunProd (Function.const ℝ (-1 : ℝ)) (fun x ↦ 2 + cutHat x) 0, z ≤ -2 := by
      rintro _ ⟨y, rfl⟩; dsimp only [Function.const_apply]; linarith [cutHat_nonneg y]
    have hmem :
        (-2 : ℝ) ∈ minkowskiFunProd (Function.const ℝ (-1 : ℝ)) (fun x ↦ 2 + cutHat x) 0 :=
      ⟨1, by dsimp only [Function.const_apply]; rw [cutHat_of_one_le_abs (by norm_num)]; norm_num⟩
    exact le_antisymm (csSup_le (Set.range_nonempty _) hle) (le_csSup ⟨-2, hle⟩ hmem)
  refine ⟨hbf, hbg, by norm_num, fun z _ ↦ by linarith [cutHat_nonneg z], by norm_num, heval, ?_⟩
  rw [heval, Function.const_apply]; norm_num

/-- Sharp repaired plateau condition inequality: if `f, g : ℝ → ℝ` are bounded, `0 ≤ f x₀`, and
`c ≤ g z` on `[-ε, ε]`, then `c * f x₀ ≤ supMollify f g x` for every `x ∈ [x₀ - ε, x₀ + ε]`. -/
theorem le_supMollify_of_plateau {f g : ℝ → ℝ} {x₀ ε c : ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (hg : Bornology.IsBounded (Set.range g))
    (hf0 : 0 ≤ f x₀) (hg_plat : ∀ z ∈ Set.Icc (-ε) ε, c ≤ g z)
    {x : ℝ} (hx : x ∈ Set.Icc (x₀ - ε) (x₀ + ε)) :
    c * f x₀ ≤ supMollify f g x := by
  rw [supMollify_eq_sSup_swap]
  have hmul : c * f x₀ ≤ f x₀ * g (x - x₀) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hg_plat (x - x₀) ⟨by linarith [hx.1], by linarith [hx.2]⟩) hf0
  exact hmul.trans (le_csSup (isBounded_range_shiftedProd hf hg x).bddAbove ⟨x₀, rfl⟩)

/-- Strict-plateau specialization of `le_supMollify_of_plateau` under `∀ z ∈ [-ε, ε], c < g z`. -/
theorem le_supMollify_of_strict_plateau {f g : ℝ → ℝ} {x₀ ε c : ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (hg : Bornology.IsBounded (Set.range g))
    (hf0 : 0 ≤ f x₀) (hg_plat : ∀ z ∈ Set.Icc (-ε) ε, c < g z)
    {x : ℝ} (hx : x ∈ Set.Icc (x₀ - ε) (x₀ + ε)) :
    c * f x₀ ≤ supMollify f g x :=
  le_supMollify_of_plateau hf hg hf0 (fun z hz ↦ (hg_plat z hz).le) hx

/-- Plateau persistence for `rescaledCutHat R` (`0 < R`): whenever `f` is bounded and `0 ≤ f x₀`,
`f x₀ ≤ supMollify f (rescaledCutHat R) x` on `[x₀ - R / 2, x₀ + R / 2]`. -/
theorem le_supMollify_rescaledCutHat {f : ℝ → ℝ} {R x₀ : ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (hR : 0 < R) (hf0 : 0 ≤ f x₀)
    {x : ℝ} (hx : x ∈ Set.Icc (x₀ - R / 2) (x₀ + R / 2)) :
    f x₀ ≤ supMollify f (rescaledCutHat R) x := by
  have hbg : Bornology.IsBounded (Set.range (rescaledCutHat R)) :=
    isBounded_range_of_abs_le (M := 1) fun z ↦ by
      rw [rescaledCutHat_def, abs_of_nonneg (cutHat_nonneg _)]; exact cutHat_le_one _
  have hplat : ∀ z ∈ Set.Icc (-(R / 2)) (R / 2), (1 : ℝ) ≤ rescaledCutHat R z := fun z hz ↦ by
    rw [rescaledCutHat_eq_one_of_abs_le hR (abs_le.mpr hz)]
  simpa using le_supMollify_of_plateau hf hbg hf0 hplat hx

/-! ### 6. Discrete Sup-Mollification, Coordinate Equivariance, and Grid Operators -/

/-- Zero-padded extension $\tilde f : \mathbb{Z} \to \mathbb{R}$ of `f : Fin n → ℝ`. -/
def zeroPadFin (n : ℕ) (f : Fin n → ℝ) (i : ℤ) : ℝ :=
  if h : 0 ≤ i ∧ i < (n : ℤ) then f ⟨i.toNat, by omega⟩ else 0

/-- Zero-extended uniform step function $Z f : \mathbb{R} \to \mathbb{R}$ on `[0, 1)`. -/
def zeroExtendStep (n : ℕ) (f : Fin n → ℝ) (x : ℝ) : ℝ :=
  if h : 0 < n ∧ 0 ≤ x ∧ x < 1 then
    f ⟨⌊x * (n : ℝ)⌋₊, (Nat.floor_lt (mul_nonneg h.2.1 (Nat.cast_nonneg n))).mpr
      (by have : (0 : ℝ) < n := Nat.cast_pos.mpr h.1; nlinarith [h.2.2])⟩
  else 0

/-- Single-shift discrete sup-mollification formula
$\max_{j \in \{0, \dots, n - 1\}} \tilde f_j \tilde g_{i - j}$. -/
def paperDiscreteSupMollify (n : ℕ) [NeZero n] (f g : Fin n → ℝ) (i : Fin n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin n ↦ zeroPadFin n f j.1 * zeroPadFin n g ((i.1 : ℤ) - j.1))

theorem zeroPadFin_def (n : ℕ) (f : Fin n → ℝ) (i : ℤ) :
    zeroPadFin n f i =
      if h : 0 ≤ i ∧ i < (n : ℤ) then f ⟨i.toNat, by omega⟩ else 0 := by rfl

theorem zeroExtendStep_def (n : ℕ) (f : Fin n → ℝ) (x : ℝ) :
    zeroExtendStep n f x =
      if h : 0 < n ∧ 0 ≤ x ∧ x < 1 then
        f ⟨⌊x * (n : ℝ)⌋₊, (Nat.floor_lt (mul_nonneg h.2.1 (Nat.cast_nonneg n))).mpr
          (by have : (0 : ℝ) < n := Nat.cast_pos.mpr h.1; nlinarith [h.2.2])⟩
      else 0 := by rfl

@[simp, grind =] theorem zeroPadFin_natCast (n : ℕ) (f : Fin n → ℝ) (i : Fin n) :
    zeroPadFin n f (i.1 : ℤ) = f i := by
  unfold zeroPadFin
  rw [dite_eq_left ⟨Int.natCast_nonneg i.1, by exact_mod_cast i.2⟩]; congr 1

theorem zeroPadFin_of_neg {n : ℕ} (f : Fin n → ℝ) {i : ℤ} (hi : i < 0) :
    zeroPadFin n f i = 0 := by unfold zeroPadFin; exact dite_eq_right (by omega)

theorem zeroPadFin_of_ge {n : ℕ} (f : Fin n → ℝ) {i : ℤ} (hi : (n : ℤ) ≤ i) :
    zeroPadFin n f i = 0 := by unfold zeroPadFin; exact dite_eq_right (by omega)

theorem zeroPadFin_nonneg {n : ℕ} {f : Fin n → ℝ} (hf : ∀ j, 0 ≤ f j) (i : ℤ) :
    0 ≤ zeroPadFin n f i := by
  unfold zeroPadFin; split_ifs
  · exact hf _
  · rfl

theorem paperDiscreteSupMollify_def (n : ℕ) [NeZero n] (f g : Fin n → ℝ) (i : Fin n) :
    paperDiscreteSupMollify n f g i =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n ↦ zeroPadFin n f j.1 * zeroPadFin n g ((i.1 : ℤ) - j.1)) := by rfl

private lemma paperDiscreteSupMollify_two (f g : Fin 2 → ℝ) (i : Fin 2) :
    paperDiscreteSupMollify 2 f g i =
      max (f 0 * zeroPadFin 2 g i.1) (f 1 * zeroPadFin 2 g ((i.1 : ℤ) - 1)) := by
  have hf0 : zeroPadFin 2 f (0 : ℤ) = f 0 := zeroPadFin_natCast 2 f 0
  have hf1 : zeroPadFin 2 f (1 : ℤ) = f 1 := zeroPadFin_natCast 2 f 1
  rw [paperDiscreteSupMollify_def]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_) (max_le ?_ ?_)
  · fin_cases j <;> simp [hf0, hf1]
  · simp
  · simp

@[simp, grind =] theorem zeroExtendStep_of_lt_zero {n : ℕ} (f : Fin n → ℝ) {x : ℝ} (hx : x < 0) :
    zeroExtendStep n f x = 0 := by
  unfold zeroExtendStep; exact dite_eq_right (fun h ↦ not_le_of_gt hx h.2.1)

@[simp, grind =] theorem zeroExtendStep_of_one_le {n : ℕ} (f : Fin n → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    zeroExtendStep n f x = 0 := by
  unfold zeroExtendStep; exact dite_eq_right (fun h ↦ not_lt_of_ge hx h.2.2)

theorem zeroExtendStep_of_not_mem_Ico {n : ℕ} (f : Fin n → ℝ) {x : ℝ}
    (hx : x ∉ Set.Ico (0 : ℝ) 1) : zeroExtendStep n f x = 0 := by
  rcases lt_or_ge x 0 with h0 | h0
  · exact zeroExtendStep_of_lt_zero f h0
  · exact zeroExtendStep_of_one_le f (by by_contra hlt; exact hx ⟨h0, not_le.mp hlt⟩)

/-- On the $i$-th subcell `[i / n, (i + 1) / n)`, `zeroExtendStep n f` takes value `f i`. -/
theorem zeroExtendStep_of_mem_Ico {n : ℕ} (f : Fin n → ℝ) {i : Fin n} {x : ℝ}
    (hx : x ∈ Set.Ico ((i.1 : ℝ) / n) (((i.1 : ℝ) + 1) / n)) :
    zeroExtendStep n f x = f i := by
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg i.1) hn_real.le).trans hx.1
  have hx1 : x < 1 :=
    hx.2.trans_le ((div_le_one hn_real).mpr (by exact_mod_cast Nat.succ_le_of_lt i.2))
  unfold zeroExtendStep; rw [dite_eq_left ⟨i.pos, hx0, hx1⟩]
  exact congrArg f (Fin.ext ((Nat.floor_eq_iff (mul_nonneg hx0 hn_real.le)).mpr
    ⟨(div_le_iff₀ hn_real).mp hx.1, (lt_div_iff₀ hn_real).mp hx.2⟩))

@[simp, grind =] theorem zeroExtendStep_div {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    zeroExtendStep n f ((i.1 : ℝ) / n) = f i := by
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  exact zeroExtendStep_of_mem_Ico f
    ⟨le_rfl, (div_lt_div_iff_of_pos_right hn_real).mpr (by linarith)⟩

/-- Counterexample 1 (nonnegative step vectors on open subcells): for $n = 2$ and
$f = g = (1, 0)$, on the entire open second cell $x \in (1 / 2, 1)$ one has
$(Z f \circledast Z g)(x) = 1$, whereas `paperDiscreteSupMollify 2 ![1, 0] ![1, 0] 1 = 0`. -/
theorem continuum_vs_paperDiscreteSupMollify_nonneg_counterexample :
    paperDiscreteSupMollify 2 ![1, 0] ![1, 0] 1 = 0 ∧
      ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1,
        supMollify (zeroExtendStep 2 ![1, 0]) (zeroExtendStep 2 ![1, 0]) x = 1 ∧
          supMollify (zeroExtendStep 2 ![1, 0]) (zeroExtendStep 2 ![1, 0]) x ≠
            paperDiscreteSupMollify 2 ![1, 0] ![1, 0] 1 := by
  have hdisc : paperDiscreteSupMollify 2 ![1, 0] ![1, 0] 1 = 0 := by
    have h0 : zeroPadFin 2 ![1, 0] (0 : ℤ) = 1 := zeroPadFin_natCast 2 ![1, 0] 0
    have h1 : zeroPadFin 2 ![1, 0] (1 : ℤ) = 0 := zeroPadFin_natCast 2 ![1, 0] 1
    rw [paperDiscreteSupMollify_two]; simp [h0, h1]
  refine ⟨hdisc, fun x hx ↦ ?_⟩
  have hstep_bounds : ∀ z : ℝ, 0 ≤ zeroExtendStep 2 ![1, 0] z ∧ zeroExtendStep 2 ![1, 0] z ≤ 1 := by
    intro z
    by_cases hz : z ∈ Set.Ico (0 : ℝ) 1
    · rcases lt_or_ge z (1 / 2) with hz2 | hz2
      · rw [zeroExtendStep_of_mem_Ico (i := 0) ![1, 0] ⟨by simpa using hz.1, by simpa using hz2⟩]
        norm_num
      · rw [zeroExtendStep_of_mem_Ico (i := 1) ![1, 0]
          ⟨by simpa using hz2, by simpa [one_add_one_eq_two] using hz.2⟩]; norm_num
    · rw [zeroExtendStep_of_not_mem_Ico ![1, 0] hz]; norm_num
  have hcont : supMollify (zeroExtendStep 2 ![1, 0]) (zeroExtendStep 2 ![1, 0]) x = 1 := by
    rw [supMollify_def]
    have hle : ∀ w ∈ minkowskiFunProd (zeroExtendStep 2 ![1, 0]) (zeroExtendStep 2 ![1, 0]) x,
        w ≤ 1 := by
      rintro _ ⟨y, rfl⟩; dsimp only; nlinarith [hstep_bounds (x - y), hstep_bounds y]
    have hmem :
        (1 : ℝ) ∈ minkowskiFunProd (zeroExtendStep 2 ![1, 0]) (zeroExtendStep 2 ![1, 0]) x := by
      refine ⟨x / 2, ?_⟩; dsimp only
      have hhalf : x / 2 ∈ Set.Ico (((0 : Fin 2).1 : ℝ) / 2) ((((0 : Fin 2).1 : ℝ) + 1) / 2) :=
        ⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩
      rw [show x - x / 2 = x / 2 by ring, zeroExtendStep_of_mem_Ico ![1, 0] hhalf]; norm_num
    exact le_antisymm (csSup_le (Set.range_nonempty _) hle) (le_csSup ⟨1, hle⟩ hmem)
  exact ⟨hcont, by rw [hcont, hdisc]; norm_num⟩

/-- Counterexample 2 (closed-interval constant step functions with negative values): for
$f = -\mathbf{1}_{[0, 1]}$ and $g = \mathbf{1}_{[0, 1]}$, $(f \circledast g)(x) = 0$ for every
$x \in [1 / 2, 1]$, whereas `paperDiscreteSupMollify 2 ![-1, -1] ![1, 1] 1 = -1`. -/
theorem continuum_vs_paperDiscreteSupMollify_closed_const_counterexample :
    paperDiscreteSupMollify 2 ![-1, -1] ![1, 1] 1 = -1 ∧
      ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1,
        supMollify (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (-1 : ℝ)))
          (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) x = 0 ∧
          supMollify (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (-1 : ℝ)))
            (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) x ≠
              paperDiscreteSupMollify 2 ![-1, -1] ![1, 1] 1 := by
  have hdisc : paperDiscreteSupMollify 2 ![-1, -1] ![1, 1] 1 = -1 := by
    have hg0 : zeroPadFin 2 ![1, 1] (0 : ℤ) = 1 := zeroPadFin_natCast 2 ![1, 1] 0
    have hg1 : zeroPadFin 2 ![1, 1] (1 : ℤ) = 1 := zeroPadFin_natCast 2 ![1, 1] 1
    rw [paperDiscreteSupMollify_two]; simp [hg0, hg1]
  refine ⟨hdisc, fun x _ ↦ ?_⟩
  have hle : ∀ w ∈ minkowskiFunProd
      (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (-1 : ℝ)))
      (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) x, w ≤ 0 := by
    rintro _ ⟨y, rfl⟩; dsimp only
    by_cases h1 : x - y ∈ Set.Icc (0 : ℝ) 1 <;> by_cases h2 : y ∈ Set.Icc (0 : ℝ) 1 <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2]
  have hcont : supMollify (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (-1 : ℝ)))
      (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) x = 0 := by
    rw [supMollify_def]
    exact le_antisymm (csSup_le (Set.range_nonempty _) hle) (le_csSup ⟨0, hle⟩ ⟨2, by simp⟩)
  exact ⟨hcont, by rw [hcont, hdisc]; norm_num⟩

/-- Exact continuum step-function sup-mollification formula on open subcells: for `n ≥ 1`,
nonnegative vectors `f, g : Fin n → ℝ`, cell index `i : Fin n`, and every
`x ∈ (i / n, (i + 1) / n)`, $(Z f \circledast Z g)(x)$ equals the two-shift maximum
$\max_j \max(\tilde f_j \tilde g_{i - j},\; \tilde f_j \tilde g_{i - 1 - j})$. -/
theorem supMollify_zeroExtendStep_eq_twoShiftMax (n : ℕ) [NeZero n]
    {f g : Fin n → ℝ} (hf0 : ∀ j, 0 ≤ f j) (hg0 : ∀ j, 0 ≤ g j)
    (i : Fin n) {x : ℝ}
    (hx : x ∈ Set.Ioo ((i.1 : ℝ) / n) (((i.1 : ℝ) + 1) / n)) :
    supMollify (zeroExtendStep n f) (zeroExtendStep n g) x =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦
        max (zeroPadFin n f j.1 * zeroPadFin n g ((i.1 : ℤ) - j.1))
            (zeroPadFin n f j.1 * zeroPadFin n g ((i.1 : ℤ) - 1 - j.1))) := by
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let term : Fin n → ℝ := fun j ↦
    max (zeroPadFin n f j.1 * zeroPadFin n g ((i.1 : ℤ) - j.1))
        (zeroPadFin n f j.1 * zeroPadFin n g ((i.1 : ℤ) - 1 - j.1))
  have hM0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty term :=
    (le_max_of_le_left (mul_nonneg (zeroPadFin_nonneg hf0 _) (zeroPadFin_nonneg hg0 _))).trans
      (Finset.le_sup' (f := term) (Finset.mem_univ (0 : Fin n)))
  have hupper : ∀ y : ℝ,
      zeroExtendStep n f y * zeroExtendStep n g (x - y) ≤
        Finset.univ.sup' Finset.univ_nonempty term := by
    intro y
    by_cases hy : y ∈ Set.Ico (0 : ℝ) 1
    · by_cases hxy : x - y ∈ Set.Ico (0 : ℝ) 1
      · let j : Fin n := ⟨⌊y * (n : ℝ)⌋₊,
          (Nat.floor_lt (mul_nonneg hy.1 hn_real.le)).mpr (by nlinarith [hy.2])⟩
        let k : Fin n := ⟨⌊(x - y) * (n : ℝ)⌋₊,
          (Nat.floor_lt (mul_nonneg hxy.1 hn_real.le)).mpr (by nlinarith [hxy.2])⟩
        have hy_fl := Nat.floor_le (mul_nonneg hy.1 hn_real.le)
        have hy_lt := Nat.lt_floor_add_one (y * (n : ℝ))
        have hxy_fl := Nat.floor_le (mul_nonneg hxy.1 hn_real.le)
        have hxy_lt := Nat.lt_floor_add_one ((x - y) * (n : ℝ))
        rw [zeroExtendStep_of_mem_Ico (i := j) f ⟨(div_le_iff₀ hn_real).mpr hy_fl,
            (lt_div_iff₀ hn_real).mpr hy_lt⟩,
          zeroExtendStep_of_mem_Ico (i := k) g ⟨(div_le_iff₀ hn_real).mpr hxy_fl,
            (lt_div_iff₀ hn_real).mpr hxy_lt⟩]
        have hxn_gt : (i.1 : ℝ) < x * (n : ℝ) := (div_lt_iff₀ hn_real).mp hx.1
        have hxn_lt : x * (n : ℝ) < (i.1 : ℝ) + 1 := (lt_div_iff₀ hn_real).mp hx.2
        have hnat1 : j.1 + k.1 < i.1 + 1 := by
          exact_mod_cast (by linarith [add_le_add hy_fl hxy_fl] :
            (j.1 : ℝ) + (k.1 : ℝ) < (i.1 : ℝ) + 1)
        have hnat2 : i.1 < j.1 + k.1 + 2 := by
          exact_mod_cast (by linarith [add_lt_add hy_lt hxy_lt] :
            (i.1 : ℝ) < (j.1 : ℝ) + (k.1 : ℝ) + 2)
        rcases (by omega : (k.1 : ℤ) = (i.1 : ℤ) - j.1 ∨ (k.1 : ℤ) = (i.1 : ℤ) - 1 - j.1) with
          hk_eq | hk_eq
        · rw [← zeroPadFin_natCast n f j, ← zeroPadFin_natCast n g k, hk_eq]
          exact (le_max_left _ _).trans (Finset.le_sup' (f := term) (Finset.mem_univ j))
        · rw [← zeroPadFin_natCast n f j, ← zeroPadFin_natCast n g k, hk_eq]
          exact (le_max_right _ _).trans (Finset.le_sup' (f := term) (Finset.mem_univ j))
      · rw [zeroExtendStep_of_not_mem_Ico g hxy, mul_zero]; exact hM0
    · rw [zeroExtendStep_of_not_mem_Ico f hy, zero_mul]; exact hM0
  rw [supMollify_eq_sSup_swap]
  have hbdd : BddAbove (Set.range (fun y ↦ zeroExtendStep n f y * zeroExtendStep n g (x - y))) :=
    ⟨_, by rintro _ ⟨y, rfl⟩; exact hupper y⟩
  have h0_le :
      0 ≤ sSup (Set.range (fun y ↦ zeroExtendStep n f y * zeroExtendStep n g (x - y))) :=
    le_csSup hbdd ⟨-1, by dsimp only; rw [zeroExtendStep_of_lt_zero f (by norm_num), zero_mul]⟩
  have hcell : ∀ (j k : Fin n) (y₀ : ℝ),
      y₀ ∈ Set.Ico ((j.1 : ℝ) / n) (((j.1 : ℝ) + 1) / n) →
      x - y₀ ∈ Set.Ico ((k.1 : ℝ) / n) (((k.1 : ℝ) + 1) / n) →
      f j * g k ≤ sSup (Set.range (fun y ↦ zeroExtendStep n f y * zeroExtendStep n g (x - y))) :=
    fun j k y₀ hy₀ hxy₀ ↦ le_csSup hbdd ⟨y₀, by
      dsimp only; rw [zeroExtendStep_of_mem_Ico f hy₀, zeroExtendStep_of_mem_Ico g hxy₀]⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact hupper y)) ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ max_le ?_ ?_
  · rw [zeroPadFin_natCast]
    by_cases hk : 0 ≤ (i.1 : ℤ) - j.1 ∧ (i.1 : ℤ) - j.1 < (n : ℤ)
    · let k : Fin n := ⟨((i.1 : ℤ) - j.1).toNat, by omega⟩
      have hk_cast : (k.1 : ℤ) = (i.1 : ℤ) - j.1 := by simp [k]; omega
      have hjk_real : (j.1 : ℝ) + (k.1 : ℝ) = (i.1 : ℝ) := by
        exact_mod_cast (by omega : (j.1 : ℤ) + (k.1 : ℤ) = (i.1 : ℤ))
      rw [← hk_cast, zeroPadFin_natCast]
      have hstep_j : ((j.1 : ℝ) + 1) / n - (j.1 : ℝ) / n = ((i.1 : ℝ) + 1) / n - (i.1 : ℝ) / n := by
        ring
      have hstep_k : ((k.1 : ℝ) + 1) / n - (k.1 : ℝ) / n = ((i.1 : ℝ) + 1) / n - (i.1 : ℝ) / n := by
        ring
      have hdiv : (i.1 : ℝ) / n = (j.1 : ℝ) / n + (k.1 : ℝ) / n := by rw [← hjk_real, add_div]
      exact hcell j k ((j.1 : ℝ) / n + (x - (i.1 : ℝ) / n) / 2)
        ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2, hstep_j]⟩
        ⟨by linarith [hx.1, hx.2, hdiv], by linarith [hx.1, hx.2, hstep_k, hdiv]⟩
    · unfold zeroPadFin; rw [dite_eq_right hk, mul_zero]; exact h0_le
  · rw [zeroPadFin_natCast]
    by_cases hk : 0 ≤ (i.1 : ℤ) - 1 - j.1 ∧ (i.1 : ℤ) - 1 - j.1 < (n : ℤ)
    · let k : Fin n := ⟨((i.1 : ℤ) - 1 - j.1).toNat, by omega⟩
      have hk_cast : (k.1 : ℤ) = (i.1 : ℤ) - 1 - j.1 := by simp [k]; omega
      have hjk_real : (j.1 : ℝ) + 1 + ((k.1 : ℝ) + 1) = (i.1 : ℝ) + 1 := by
        exact_mod_cast (by omega : (j.1 : ℤ) + 1 + ((k.1 : ℤ) + 1) = (i.1 : ℤ) + 1)
      rw [← hk_cast, zeroPadFin_natCast]
      have hstep_j : ((j.1 : ℝ) + 1) / n - (j.1 : ℝ) / n = ((i.1 : ℝ) + 1) / n - (i.1 : ℝ) / n := by
        ring
      have hstep_k : ((k.1 : ℝ) + 1) / n - (k.1 : ℝ) / n = ((i.1 : ℝ) + 1) / n - (i.1 : ℝ) / n := by
        ring
      have hdiv : ((i.1 : ℝ) + 1) / n = ((j.1 : ℝ) + 1) / n + ((k.1 : ℝ) + 1) / n := by
        rw [← hjk_real, add_div]
      exact hcell j k (((j.1 : ℝ) + 1) / n - (((i.1 : ℝ) + 1) / n - x) / 2)
        ⟨by linarith [hx.1, hx.2, hstep_j], by linarith [hx.1, hx.2]⟩
        ⟨by linarith [hx.1, hx.2, hstep_k, hdiv], by linarith [hx.1, hx.2, hdiv]⟩
    · unfold zeroPadFin; rw [dite_eq_right hk, mul_zero]; exact h0_le

/-- Forward affine coordinate map $\varphi(x) = (x - a) / (b - a)$ sending `[a, b]` to `[0, 1]`. -/
def intervalCoordFwd (a b x : ℝ) : ℝ := (x - a) / (b - a)

/-- Inverse affine coordinate map $\varphi^{-1}(y) = a + y (b - a)$ sending `[0, 1]` to `[a, b]`. -/
def intervalCoordInv (a b y : ℝ) : ℝ := a + y * (b - a)

theorem intervalCoordFwd_def (a b x : ℝ) : intervalCoordFwd a b x = (x - a) / (b - a) := by rfl
theorem intervalCoordInv_def (a b y : ℝ) : intervalCoordInv a b y = a + y * (b - a) := by rfl

@[simp, grind =]
theorem intervalCoordFwd_intervalCoordInv {a b : ℝ} (hab : a < b) (y : ℝ) :
    intervalCoordFwd a b (intervalCoordInv a b y) = y := by
  rw [intervalCoordFwd_def, intervalCoordInv_def, add_sub_cancel_left,
    mul_div_cancel_right₀ y (sub_ne_zero.mpr hab.ne')]

@[simp, grind =]
theorem intervalCoordInv_intervalCoordFwd {a b : ℝ} (hab : a < b) (x : ℝ) :
    intervalCoordInv a b (intervalCoordFwd a b x) = x := by
  rw [intervalCoordInv_def, intervalCoordFwd_def,
    div_mul_cancel₀ (x - a) (sub_ne_zero.mpr hab.ne'), add_sub_cancel]

/-- Pulling back both factors by `intervalCoordInv a b` (`a < b`) shifts `supMollify` by `a`. -/
theorem supMollify_comp_intervalCoordInv {a b : ℝ} (hab : a < b) (f g : ℝ → ℝ) (x : ℝ) :
    supMollify (f ∘ intervalCoordInv a b) (g ∘ intervalCoordInv a b) (intervalCoordFwd a b x) =
      supMollify f g (x + a) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [supMollify_def, supMollify_def]; congr 1; ext z
  simp only [mem_minkowskiFunProd_iff, Function.comp_apply]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨intervalCoordInv a b v, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨intervalCoordFwd a b y, ?_⟩⟩
  · rwa [← show intervalCoordInv a b (intervalCoordFwd a b x - v) =
      x + a - intervalCoordInv a b v by
      rw [intervalCoordInv_def, intervalCoordInv_def, intervalCoordFwd_def, sub_mul,
        div_mul_cancel₀ (x - a) hne]; ring]
  · rw [intervalCoordInv_intervalCoordFwd hab y]
    rwa [show intervalCoordInv a b (intervalCoordFwd a b x - intervalCoordFwd a b y) = x + a - y by
      rw [intervalCoordInv_def, intervalCoordFwd_def, intervalCoordFwd_def, sub_mul,
        div_mul_cancel₀ (x - a) hne, div_mul_cancel₀ (y - a) hne]; ring]

/-- Exact affine equivariance of `supMollify` on `[a, b]` (`a < b`) when `f` is pulled back by
`intervalCoordInv a b` and the kernel `g` is rescaled linearly by `b - a`. -/
theorem supMollify_comp_intervalCoordInv_kernel {a b : ℝ} (hab : a < b) (f g : ℝ → ℝ) (x : ℝ) :
    supMollify (f ∘ intervalCoordInv a b) (fun y ↦ g (y * (b - a))) (intervalCoordFwd a b x) =
      supMollify f g x := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [supMollify_def, supMollify_def]; congr 1; ext z
  simp only [mem_minkowskiFunProd_iff, Function.comp_apply]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v * (b - a), ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y / (b - a), ?_⟩⟩
  · rwa [← show intervalCoordInv a b (intervalCoordFwd a b x - v) = x - v * (b - a) by
      rw [intervalCoordInv_def, intervalCoordFwd_def, sub_mul, div_mul_cancel₀ (x - a) hne]; ring]
  · have hmul : y / (b - a) * (b - a) = y := div_mul_cancel₀ y hne
    rwa [show intervalCoordInv a b (intervalCoordFwd a b x - y / (b - a)) = x - y by
      rw [intervalCoordInv_def, intervalCoordFwd_def, sub_mul, div_mul_cancel₀ (x - a) hne, hmul]
      ring, hmul]

/-- Exact linear-rescaling equivariance of `supMollify` on `[0, b]` (`0 < b`). -/
theorem supMollify_comp_intervalCoordInv_zero {b : ℝ} (hb : 0 < b) (f g : ℝ → ℝ) (x : ℝ) :
    supMollify (f ∘ intervalCoordInv 0 b) (g ∘ intervalCoordInv 0 b) (intervalCoordFwd 0 b x) =
      supMollify f g x := by simpa using supMollify_comp_intervalCoordInv hb f g x

/-- Discrete `ℤ`-grid sup-mollification
$(r \circledast h)_i = \sup_{j \in \mathbb{Z}} r_j h_{i - j}$. -/
def gridSupMollify (r h : ℤ → ℝ) (i : ℤ) : ℝ :=
  sSup (Set.range (fun j : ℤ ↦ r j * h (i - j)))

theorem gridSupMollify_def (r h : ℤ → ℝ) (i : ℤ) :
    gridSupMollify r h i = sSup (Set.range (fun j : ℤ ↦ r j * h (i - j))) := by rfl

theorem gridSupMollify_eq_sSup_swap (r h : ℤ → ℝ) (i : ℤ) :
    gridSupMollify r h i = sSup (Set.range (fun k : ℤ ↦ r (i - k) * h k)) := by
  rw [gridSupMollify_def]; congr 1; ext z; simp only [Set.mem_range]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨i - j, by simpa [sub_sub_cancel] using hj⟩,
    fun ⟨k, hk⟩ ↦ ⟨i - k, by simpa [sub_sub_cancel] using hk⟩⟩

theorem gridSupMollify_comm (r h : ℤ → ℝ) : gridSupMollify r h = gridSupMollify h r :=
  funext fun i ↦ by rw [gridSupMollify_eq_sSup_swap, gridSupMollify_def]; simp only [mul_comm]

private lemma isBounded_range_gridProd {r h : ℤ → ℝ}
    (hr : Bornology.IsBounded (Set.range r)) (hh : Bornology.IsBounded (Set.range h)) (i : ℤ) :
    Bornology.IsBounded (Set.range (fun j : ℤ ↦ r j * h (i - j))) :=
  isBounded_range_of_abs_le (M :=
    sSup (Set.range (fun j : ℤ ↦ |r j|)) * sSup (Set.range (fun k : ℤ ↦ |h k|))) fun j ↦ by
    rw [abs_mul]
    exact mul_le_mul (abs_apply_le_sSup_range_abs hr j) (abs_apply_le_sSup_range_abs hh (i - j))
      (abs_nonneg _) (sSup_range_abs_nonneg r)

/-- `gridSupMollify` preserves boundedness of the range on `ℤ`. -/
theorem isBounded_range_gridSupMollify {r h : ℤ → ℝ}
    (hr : Bornology.IsBounded (Set.range r)) (hh : Bornology.IsBounded (Set.range h)) :
    Bornology.IsBounded (Set.range (gridSupMollify r h)) := by
  let M := sSup (Set.range (fun j : ℤ ↦ |r j|)) * sSup (Set.range (fun k : ℤ ↦ |h k|))
  refine isBounded_range_of_abs_le (M := M) fun i ↦ ?_
  rw [gridSupMollify_def, abs_le]
  have hsub := isBounded_range_gridProd hr hh i
  have hpt : ∀ j : ℤ, |r j * h (i - j)| ≤ M := fun j ↦ by
    rw [abs_mul]
    exact mul_le_mul (abs_apply_le_sSup_range_abs hr j) (abs_apply_le_sSup_range_abs hh (i - j))
      (abs_nonneg _) (sSup_range_abs_nonneg r)
  refine ⟨(abs_le.mp (hpt 0)).1.trans (le_csSup hsub.bddAbove ⟨0, rfl⟩), ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨j, rfl⟩; exact (le_abs_self _).trans (hpt j)

/-- `gridSupMollify r h` is nonnegative whenever `r` and `h` are nonnegative on `ℤ`. -/
theorem gridSupMollify_nonneg {r h : ℤ → ℝ} (hr0 : ∀ j, 0 ≤ r j) (hh0 : ∀ k, 0 ≤ h k) (i : ℤ) :
    0 ≤ gridSupMollify r h i :=
  Real.sSup_nonneg (by rintro _ ⟨j, rfl⟩; exact mul_nonneg (hr0 j) (hh0 (i - j)))

/-- `gridSupMollify r h` is bounded above by `1` when `r ≤ 1` and `h` takes values in `[0, 1]`. -/
theorem gridSupMollify_le_one {r h : ℤ → ℝ}
    (hr1 : ∀ j, r j ≤ 1) (hh0 : ∀ k, 0 ≤ h k) (hh1 : ∀ k, h k ≤ 1) (i : ℤ) :
    gridSupMollify r h i ≤ 1 := by
  rw [gridSupMollify_def]; refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨j, rfl⟩; dsimp only; nlinarith [hr1 j, hh0 (i - j), hh1 (i - j)]

/-- `gridSupMollify r h` maps `[0, 1]`-valued grid functions into `[0, 1]`. -/
theorem gridSupMollify_mem_Icc {r h : ℤ → ℝ}
    (hr : ∀ j, r j ∈ Set.Icc (0 : ℝ) 1) (hh : ∀ k, h k ∈ Set.Icc (0 : ℝ) 1) (i : ℤ) :
    gridSupMollify r h i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨gridSupMollify_nonneg (fun j ↦ (hr j).1) (fun k ↦ (hh k).1) i,
    gridSupMollify_le_one (fun j ↦ (hr j).2) (fun k ↦ (hh k).1) (fun k ↦ (hh k).2) i⟩

/-- Discrete `ℓ^∞`-Lipschitz continuity of `gridSupMollify` in its first argument. -/
theorem sSup_abs_gridSupMollify_sub_le {r₁ r₂ h : ℤ → ℝ}
    (hr₁ : Bornology.IsBounded (Set.range r₁)) (hr₂ : Bornology.IsBounded (Set.range r₂))
    (hh : Bornology.IsBounded (Set.range h)) :
    sSup (Set.range (fun i : ℤ ↦ |gridSupMollify r₁ h i - gridSupMollify r₂ h i|)) ≤
      sSup (Set.range (fun k : ℤ ↦ |h k|)) *
        sSup (Set.range (fun j : ℤ ↦ |r₁ j - r₂ j|)) := by
  have hr12 : Bornology.IsBounded (Set.range (fun j : ℤ ↦ r₁ j - r₂ j)) :=
    isBounded_range_of_abs_le (M :=
      sSup (Set.range (fun j : ℤ ↦ |r₁ j|)) + sSup (Set.range (fun j : ℤ ↦ |r₂ j|))) fun j ↦
      (abs_sub _ _).trans
        (add_le_add (abs_apply_le_sSup_range_abs hr₁ j) (abs_apply_le_sSup_range_abs hr₂ j))
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨i, rfl⟩; dsimp only; rw [gridSupMollify_def, gridSupMollify_def]
  refine (abs_sSup_range_sub_le_gen (isBounded_range_gridProd hr₁ hh i)
    (isBounded_range_gridProd hr₂ hh i)).trans (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨j, rfl⟩; dsimp only; rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul (abs_apply_le_sSup_range_abs hh (i - j))
    (abs_apply_le_sSup_range_abs hr12 j) (abs_nonneg _) (sSup_range_abs_nonneg h)

/-- Discrete unit-step slope inequality for `gridSupMollify`: if `∀ k, |h (k + 1) - h k| ≤ M`,
then `|gridSupMollify r h (i + 1) - gridSupMollify r h i| ≤ M * sSup_j |r j|`. -/
theorem abs_gridSupMollify_add_one_sub_le {r h : ℤ → ℝ} {M : ℝ}
    (hr : Bornology.IsBounded (Set.range r)) (hh : Bornology.IsBounded (Set.range h))
    (hslope : ∀ k : ℤ, |h (k + 1) - h k| ≤ M) (i : ℤ) :
    |gridSupMollify r h (i + 1) - gridSupMollify r h i| ≤
      M * sSup (Set.range (fun j : ℤ ↦ |r j|)) := by
  rw [gridSupMollify_def, gridSupMollify_def]
  refine (abs_sSup_range_sub_le_gen (isBounded_range_gridProd hr hh (i + 1))
    (isBounded_range_gridProd hr hh i)).trans (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨j, rfl⟩; dsimp only
  rw [show i + 1 - j = (i - j) + 1 by ring, ← mul_sub, abs_mul, mul_comm]
  exact mul_le_mul (hslope (i - j)) (abs_apply_le_sSup_range_abs hr j)
    (abs_nonneg _) ((abs_nonneg _).trans (hslope 0))

/-- Discrete plateau inequality for `gridSupMollify`: if `r` and `h` are bounded, `0 ≤ r j₀`, and
`c ≤ h (i - j₀)`, then `c * r j₀ ≤ gridSupMollify r h i`. -/
theorem le_gridSupMollify_of_plateau {r h : ℤ → ℝ} {c : ℝ}
    (hr : Bornology.IsBounded (Set.range r)) (hh : Bornology.IsBounded (Set.range h))
    {j₀ i : ℤ} (hr0 : 0 ≤ r j₀) (hh_plat : c ≤ h (i - j₀)) :
    c * r j₀ ≤ gridSupMollify r h i := by
  rw [gridSupMollify_def]
  have hmul : c * r j₀ ≤ r j₀ * h (i - j₀) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hh_plat hr0
  exact hmul.trans (le_csSup (isBounded_range_gridProd hr hh i).bddAbove ⟨j₀, rfl⟩)

/-- Finite-stencil reduction for `gridSupMollify`: when `0 ≤ P`, `r` and `h` are nonnegative, and
`h k = 0` for `P < |k|`, `gridSupMollify r h i` equals the maximum over `Finset.Icc (-P) P`. -/
theorem gridSupMollify_eq_sup'_Icc {r h : ℤ → ℝ} {P : ℤ} (hP : 0 ≤ P)
    (hr0 : ∀ j : ℤ, 0 ≤ r j) (hh0 : ∀ k : ℤ, 0 ≤ h k)
    (hsupp : ∀ k : ℤ, P < |k| → h k = 0) (i : ℤ) :
    gridSupMollify r h i =
      (Finset.Icc (-P) P).sup' (Finset.nonempty_Icc.mpr (by omega))
        (fun k : ℤ ↦ r (i - k) * h k) := by
  have hne : (Finset.Icc (-P) P).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  let F := (Finset.Icc (-P) P).sup' hne (fun k : ℤ ↦ r (i - k) * h k)
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-P) P := Finset.mem_Icc.mpr ⟨by omega, hP⟩
  have hF0 : 0 ≤ F :=
    (mul_nonneg (hr0 (i - 0)) (hh0 0)).trans
      (Finset.le_sup' (f := fun k : ℤ ↦ r (i - k) * h k) h0_mem)
  have hupper : ∀ k : ℤ, r (i - k) * h k ≤ F := fun k ↦ by
    by_cases hk : |k| ≤ P
    · exact Finset.le_sup' (f := fun m : ℤ ↦ r (i - m) * h m) (Finset.mem_Icc.mpr (abs_le.mp hk))
    · push Not at hk; rw [hsupp k hk, mul_zero]; exact hF0
  rw [gridSupMollify_eq_sSup_swap]
  have hbdd : BddAbove (Set.range (fun k : ℤ ↦ r (i - k) * h k)) :=
    ⟨F, by rintro _ ⟨k, rfl⟩; exact hupper k⟩
  exact le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact hupper k))
    (Finset.sup'_le hne _ fun k _ ↦ le_csSup hbdd ⟨k, rfl⟩)

end Papers.arxiv_2202_13999

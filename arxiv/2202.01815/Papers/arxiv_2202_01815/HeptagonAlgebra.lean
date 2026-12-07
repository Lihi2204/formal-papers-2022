module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Lassak, "Position of the centroid of a planar convex body", arXiv:2202.01815 (v4),
https://arxiv.org/abs/2202.01815. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Algebraic and Analytic Estimates for Lassak's Heptagon Centroid Bound

This module formalizes all algebraic and single- and bivariate real-analysis estimates from
Parts 1–8 of Marek Lassak, *Position of the centroid of a planar convex body*
(`arXiv:2202.01815v4`).

## Main declarations

- `Papers.«arxiv-2202.01815».lassakCubicPoly`, `Papers.«arxiv-2202.01815».lassakW0`,
  `Papers.«arxiv-2202.01815».lassakW0_def`, `Papers.«arxiv-2202.01815».lassakCubicPoly_lassakW0`,
  `Papers.«arxiv-2202.01815».lassakW0_gt`, `Papers.«arxiv-2202.01815».lassakW0_lt`,
  `Papers.«arxiv-2202.01815».lassakCubicPoly_nonneg_iff`,
  `Papers.«arxiv-2202.01815».lassakCubicPoly_nonpos_iff`:
  the threshold cubic $w^3 + w^2 - 2w - 4$, its unique real root $w_0 \in (1.65, 1.66)$, and its
  sign characterization on $[1, 2]$.
- `Papers.«arxiv-2202.01815».heptagonNu`, `Papers.«arxiv-2202.01815».heptagonDelta`,
  `Papers.«arxiv-2202.01815».heptagonCenY`, `Papers.«arxiv-2202.01815».heptagonDelta_pos`,
  `Papers.«arxiv-2202.01815».partOne_ratio_eq_heptagonCenY`:
  Part 1 numerator, denominator, and vertical centroid coordinate formula (Eq. (2)).
- `Papers.«arxiv-2202.01815».partTwo_ratio_le_iff`,
  `Papers.«arxiv-2202.01815».partTwo_integral_le_iff`:
  Part 2 wing-truncation inequalities (Eq. (3)).
- `Papers.«arxiv-2202.01815».heptagonQuad`, `Papers.«arxiv-2202.01815».heptagonDeriv`,
  `Papers.«arxiv-2202.01815».hasDerivAt_heptagonCenY`, `Papers.«arxiv-2202.01815».heptagonDisc`,
  `Papers.«arxiv-2202.01815».heptagonDisc_pos`, `Papers.«arxiv-2202.01815».lassakZw`,
  `Papers.«arxiv-2202.01815».lassakZw_eq_formula`, `Papers.«arxiv-2202.01815».lassakZw_two`,
  `Papers.«arxiv-2202.01815».tendsto_lassakZw_two_left`,
  `Papers.«arxiv-2202.01815».heptagonQuad_lassakZw`,
  `Papers.«arxiv-2202.01815».heptagonDeriv_lassakZw`,
  `Papers.«arxiv-2202.01815».heptagonCenY_sub_eq`,
  `Papers.«arxiv-2202.01815».isMaxOn_heptagonCenY_lassakZw`:
  repaired derivative formula (Eq. (4)), rationalized maximizer $z_w$ (Eq. (5)) continuous at
  $w = 2$ with $z_2 = 5/7$, exact quadratic remainder identity, and global maximization on $[0, 1]$.
- `Papers.«arxiv-2202.01815».lassakZw_ge_five_sevenths`,
  `Papers.«arxiv-2202.01815».lassakZw_le_one_iff`, `Papers.«arxiv-2202.01815».heptagonBoundPoly`,
  `Papers.«arxiv-2202.01815».heptagonBoundPoly_nonpos`,
  `Papers.«arxiv-2202.01815».heptagonCenY_le_four_div_21`,
  `Papers.«arxiv-2202.01815».heptagonCenY_lassakZw_le`:
  Part 4 bounds $5/7 \le z_w \le 1$ (for $w \in [w_0, 2]$) and bivariate polynomial bound (Eq. (7))
  establishing $\mathrm{cen}_y(G) \le 4/21$ (Eq. (6)).
- `Papers.«arxiv-2202.01815».two_thirds_p1Y_eq_heptagonCenY`,
  `Papers.«arxiv-2202.01815».triangleP1A6M1CenY_le`,
  `Papers.«arxiv-2202.01815».heptagonCenY_one_eq`, `Papers.«arxiv-2202.01815».heptagonCenY_one_le`,
  `Papers.«arxiv-2202.01815».heptagonCenY_one_le_two_thirds_m1`:
  Part 5 envelope identity $\frac{2}{3} p_{1,y}(z_w) = \mathrm{cen}_y(G(z_w))$ and Part 7–8
  algebraic bounds.
- `Papers.«arxiv-2202.01815».part7_cleared_radical_eq`,
  `Papers.«arxiv-2202.01815».part7_ineq_iff_quintic`,
  `Papers.«arxiv-2202.01815».not_printed_eq4_deriv`,
  `Papers.«arxiv-2202.01815».not_part5_linear_lower_bound`,
  `Papers.«arxiv-2202.01815».not_part7_h_equiv`:
  exact Part 7 cleared-radical equivalence and compiling counterexamples to printed algebraic
  discrepancies in `arXiv:2202.01815v4`.

## Source correspondence

Formalizes the algebraic and analytic steps of Parts 1–8 of
`arXivCentroid.tex` (`arXiv:2202.01815v4`):
Eqs. (2)–(7), the threshold root $w_0$, the maximizer $z_w$, and the algebraic estimates for
Parts 5, 7, and 8.

## Formalization notes

In `arXiv:2202.01815v4` (`arXivCentroid.tex`):
1. Eq. (4) omits a factor of $w$ in the middle numerator term $4 z (w^2 + 4w - 5)$ (repaired to
   `4 * w * z * (w ^ 2 + 4 * w - 5)` in `heptagonQuad`; refuted at $w = 7/4 \in [w_0, 2], z = 1/2$
   by `not_printed_eq4_deriv`).
2. Part 5 claims the linear lower bound $-\frac{5}{7}w + \frac{15}{7} \le z_w$ for
   $w \in [w_0, 2]$, which fails at $w = 19/10$ (`not_part5_linear_lower_bound`). We bypass
   this step cleanly using `two_thirds_p1Y_eq_heptagonCenY`.
3. For $w \in [w_0, 2]$, Part 7 asserts that substituting $z_w$ into $7 z_w (2 - 2w) \le 4w - 14$
   simplifies to $h(w) \ge 0$ for $h(w) = 49w^6 - 196w^5 + 105w^4 + 1946w^2 + 1800w - 400$
   (verified for $w \ge 1$). Clearing $(2 - w) > 0$ and the radical on $(1, 2)$ instead yields
   $0 \le (w - 2)(49w^5 - 154w^4 - 583w^3 + 1796w^2 - 1400w + 392)$ (`part7_cleared_radical_eq`),
   or equivalently across $(1, 2]$ without the extraneous factor $w - 2$,
   $49w^5 - 154w^4 - 583w^3 + 1796w^2 - 1400w + 392 \le 0$ (`part7_ineq_iff_quintic`; refuted
   against $h(w)$ by `not_part7_h_equiv`). We prove `triangleP1A6M1CenY_le` directly from
   `two_thirds_p1Y_eq_heptagonCenY`, `heptagonCenY_lassakZw_le`, and $14/9 < w_0$.
-/

@[expose] public section

open Set
open scoped Topology

namespace Papers.arxiv_2202_01815

/-! ### Part 0: Threshold cubic polynomial and root `lassakW0` -/

/-- The cubic polynomial $w^3 + w^2 - 2w - 4$ governing the threshold $w_0$. -/
def lassakCubicPoly (w : ℝ) : ℝ := w ^ 3 + w ^ 2 - 2 * w - 4

theorem lassakCubicPoly_def (w : ℝ) : lassakCubicPoly w = w ^ 3 + w ^ 2 - 2 * w - 4 := rfl

/-- The threshold parameter $w_0 \approx 1.658967$, defined by Cardano's formula for
`lassakCubicPoly`. -/
noncomputable def lassakW0 : ℝ :=
  ((44 - 3 * Real.sqrt 177) ^ ((1 : ℝ) / 3) + (44 + 3 * Real.sqrt 177) ^ ((1 : ℝ) / 3) - 1) / 3

theorem lassakW0_def :
    lassakW0 =
      ((44 - 3 * Real.sqrt 177) ^ ((1 : ℝ) / 3) +
        (44 + 3 * Real.sqrt 177) ^ ((1 : ℝ) / 3) - 1) / 3 :=
  rfl

private theorem sqrt_177_gt_13 : (13 : ℝ) < Real.sqrt 177 :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

private theorem sqrt_177_lt_14 : Real.sqrt 177 < 14 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private theorem rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- `lassakW0` is a root of `lassakCubicPoly`. -/
theorem lassakCubicPoly_lassakW0 : lassakCubicPoly lassakW0 = 0 := by
  have h14 := sqrt_177_lt_14
  have hpos1 : 0 < 44 - 3 * Real.sqrt 177 := by linarith
  have hpos2 : 0 < 44 + 3 * Real.sqrt 177 := by positivity
  set a : ℝ := (44 - 3 * Real.sqrt 177) ^ ((1 : ℝ) / 3)
  set b : ℝ := (44 + 3 * Real.sqrt 177) ^ ((1 : ℝ) / 3)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hpos1 _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hpos2 _
  have ha3 : a ^ 3 = 44 - 3 * Real.sqrt 177 := rpow_one_third_cube hpos1.le
  have hb3 : b ^ 3 = 44 + 3 * Real.sqrt 177 := rpow_one_third_cube hpos2.le
  have hsq : (Real.sqrt 177) ^ 2 = 177 := Real.sq_sqrt (by norm_num)
  have hab3 : (a * b) ^ 3 = 7 ^ 3 := by
    calc
      (a * b) ^ 3 = a ^ 3 * b ^ 3 := by ring
      _ = 44 ^ 2 - 9 * (Real.sqrt 177) ^ 2 := by rw [ha3, hb3]; ring
      _ = 7 ^ 3 := by rw [hsq]; norm_num
  have hab : a * b = 7 := by
    have hfac : (a * b - 7) * ((a * b) ^ 2 + 7 * (a * b) + 49) = 0 := by
      linear_combination hab3
    have hpos_q : 0 < (a * b) ^ 2 + 7 * (a * b) + 49 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos_q.ne')
  have h27 : 27 * lassakCubicPoly lassakW0 = 0 := by
    rw [lassakCubicPoly_def, lassakW0_def]
    change 27 * (((a + b - 1) / 3) ^ 3 + ((a + b - 1) / 3) ^ 2 - 2 * ((a + b - 1) / 3) - 4) = 0
    linear_combination ha3 + hb3 + 3 * (a + b) * hab
  linarith

private theorem lassakW0_mem_Icc : lassakW0 ∈ Set.Icc (1 : ℝ) 2 := by
  have h13 := sqrt_177_gt_13
  have h14 := sqrt_177_lt_14
  have hpos1 : 0 < 44 - 3 * Real.sqrt 177 := by linarith
  have hpos2 : 0 < 44 + 3 * Real.sqrt 177 := by positivity
  set a : ℝ := (44 - 3 * Real.sqrt 177) ^ ((1 : ℝ) / 3)
  set b : ℝ := (44 + 3 * Real.sqrt 177) ^ ((1 : ℝ) / 3)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hpos1 _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hpos2 _
  have ha3 : a ^ 3 = 44 - 3 * Real.sqrt 177 := rpow_one_third_cube hpos1.le
  have hb3 : b ^ 3 = 44 + 3 * Real.sqrt 177 := rpow_one_third_cube hpos2.le
  have ha_gt : 1 < a := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg a]
  have ha_lt : a < 2 := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg a]
  have hb_gt : 4 < b := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg b]
  have hb_lt : b < 5 := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg b]
  rw [Set.mem_Icc, lassakW0_def]
  change 1 ≤ (a + b - 1) / 3 ∧ (a + b - 1) / 3 ≤ 2
  constructor <;> linarith

private theorem strictMonoOn_lassakCubicPoly :
    StrictMonoOn lassakCubicPoly (Set.Icc (1 : ℝ) 2) := by
  intro x hx y hy hxy
  rw [lassakCubicPoly_def, lassakCubicPoly_def]
  have hdiff :
      (y ^ 3 + y ^ 2 - 2 * y - 4) - (x ^ 3 + x ^ 2 - 2 * x - 4) =
        (y - x) * (y ^ 2 + y * x + x ^ 2 + y + x - 2) := by
    ring
  have hpos_q : 0 < y ^ 2 + y * x + x ^ 2 + y + x - 2 := by nlinarith [hx.1, hy.1]
  linarith [mul_pos (sub_pos.mpr hxy) hpos_q]

/-- Lower numerical bound `33 / 20 < lassakW0` (i.e., $1.65 < w_0$). -/
theorem lassakW0_gt : (33 / 20 : ℝ) < lassakW0 := by
  have hval : lassakCubicPoly (33 / 20) < lassakCubicPoly lassakW0 := by
    rw [lassakCubicPoly_lassakW0, lassakCubicPoly_def]
    norm_num
  exact (strictMonoOn_lassakCubicPoly.lt_iff_lt
    (by norm_num : (33 / 20 : ℝ) ∈ Set.Icc (1 : ℝ) 2) lassakW0_mem_Icc).mp hval

/-- Upper numerical bound `lassakW0 < 83 / 50` (i.e., $w_0 < 1.66$). -/
theorem lassakW0_lt : lassakW0 < (83 / 50 : ℝ) := by
  have hval : lassakCubicPoly lassakW0 < lassakCubicPoly (83 / 50) := by
    rw [lassakCubicPoly_lassakW0, lassakCubicPoly_def]
    norm_num
  exact (strictMonoOn_lassakCubicPoly.lt_iff_lt
    lassakW0_mem_Icc (by norm_num : (83 / 50 : ℝ) ∈ Set.Icc (1 : ℝ) 2)).mp hval

/-- On $[1, 2]$, `0 ≤ lassakCubicPoly w` holds if and only if `lassakW0 ≤ w`. -/
theorem lassakCubicPoly_nonneg_iff {w : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) 2) :
    0 ≤ lassakCubicPoly w ↔ lassakW0 ≤ w := by
  rw [← lassakCubicPoly_lassakW0]
  exact strictMonoOn_lassakCubicPoly.le_iff_le lassakW0_mem_Icc hw

/-- On $[1, 2]$, `lassakCubicPoly w ≤ 0` holds if and only if `w ≤ lassakW0`. -/
theorem lassakCubicPoly_nonpos_iff {w : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) 2) :
    lassakCubicPoly w ≤ 0 ↔ w ≤ lassakW0 := by
  rw [← lassakCubicPoly_lassakW0]
  exact strictMonoOn_lassakCubicPoly.le_iff_le hw lassakW0_mem_Icc

/-! ### Part 1 and Part 2: Heptagon centroid Eq. (2) and truncation equivalence Eq. (3) -/

/-- Numerator $\nu(w, z)$ in Eq. (2) for the vertical centroid coordinate of the heptagon $G$. -/
noncomputable def heptagonNu (w z : ℝ) : ℝ :=
  2 * (2 + z * (2 - 2 * w) / w) * z * (2 - w) / w + w ^ 2 + w - 2

theorem heptagonNu_def (w z : ℝ) :
    heptagonNu w z = 2 * (2 + z * (2 - 2 * w) / w) * z * (2 - w) / w + w ^ 2 + w - 2 :=
  rfl

/-- Denominator $\delta(w, z)$ in Eq. (2) (three times the area of the heptagon $G$). -/
noncomputable def heptagonDelta (w z : ℝ) : ℝ :=
  6 * z * (2 - w) / w + 3 * w + 15

theorem heptagonDelta_def (w z : ℝ) :
    heptagonDelta w z = 6 * z * (2 - w) / w + 3 * w + 15 :=
  rfl

/-- Vertical centroid coordinate $\mathrm{cen}_y(G) = \nu(w, z) / \delta(w, z)$ in Eq. (2). -/
noncomputable def heptagonCenY (w z : ℝ) : ℝ :=
  heptagonNu w z / heptagonDelta w z

theorem heptagonCenY_def (w z : ℝ) :
    heptagonCenY w z = heptagonNu w z / heptagonDelta w z :=
  rfl

private theorem heptagonDelta_pos_of_nonneg {w z : ℝ} (hw1 : 0 < w) (hw2 : w ≤ 2) (hz : 0 ≤ z) :
    0 < heptagonDelta w z := by
  rw [heptagonDelta_def]
  have h1 : 0 ≤ 6 * z * (2 - w) / w := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hw2))
    hw1.le
  linarith

/-- Positivity of the denominator `heptagonDelta w z` on $[1, 2] \times [0, 1]$. -/
theorem heptagonDelta_pos {w z : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) 2)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 < heptagonDelta w z :=
  heptagonDelta_pos_of_nonneg (by linarith [hw.1]) hw.2 hz.1

/-- Simplification of the Part 1 area-weighted centroid ratio to `heptagonCenY w z` (Eq. (2)). -/
theorem partOne_ratio_eq_heptagonCenY {w z : ℝ} (hw : w ≠ 0) :
    (0 + (2 / 3 : ℝ) * (2 + z * (2 - 2 * w) / w) * z * (2 - w) / w +
      (2 + w) / 3 * (w - 1)) / (6 + 2 * z * (2 - w) / w + w - 1) =
      heptagonCenY w z := by
  rw [heptagonCenY_def, heptagonNu_def, heptagonDelta_def]
  have hnum :
      0 + (2 / 3 : ℝ) * (2 + z * (2 - 2 * w) / w) * z * (2 - w) / w + (2 + w) / 3 * (w - 1) =
        (2 * (2 + z * (2 - 2 * w) / w) * z * (2 - w) / w + w ^ 2 + w - 2) / 3 := by
    field_simp [hw]
    ring
  have hden :
      6 + 2 * z * (2 - w) / w + w - 1 = (6 * z * (2 - w) / w + 3 * w + 15) / 3 := by
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ (by norm_num)]

/-- Part 2 wing-truncation equivalence (Eq. (3), centroid form): subtracting a subset $V$ of
area $a_V \in (0, \delta)$ and centroid $c_V$ does not increase $\nu / \delta$ iff
$\nu / \delta \le c_V$. -/
theorem partTwo_ratio_le_iff {ν δ aV cV : ℝ} (hδ : 0 < δ) (ha : 0 < aV) (haδ : aV < δ) :
    (ν - aV * cV) / (δ - aV) ≤ ν / δ ↔ ν / δ ≤ cV := by
  have hsub : 0 < δ - aV := sub_pos.mpr haδ
  rw [div_le_div_iff₀ hsub hδ, div_le_iff₀ hδ]
  constructor <;> intro h
  · have hmul : aV * ν ≤ aV * (cV * δ) := by linarith
    exact le_of_mul_le_mul_left hmul ha
  · have hmul : aV * ν ≤ aV * (cV * δ) := mul_le_mul_of_nonneg_left h ha.le
    linarith

/-- Part 2 wing-truncation equivalence (Eq. (3), integral form, allowing $a_V = 0$):
$(\nu - I_V) / (\delta - a_V) \le \nu / \delta \iff (\nu / \delta) a_V \le I_V$. -/
theorem partTwo_integral_le_iff {ν δ aV intV : ℝ} (hδ : 0 < δ) (ha : 0 ≤ aV) (haδ : aV < δ) :
    (ν - intV) / (δ - aV) ≤ ν / δ ↔ (ν / δ) * aV ≤ intV := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [sub_zero, mul_zero]
    rw [div_le_div_iff_of_pos_right hδ]
    constructor <;> intro h <;> linarith
  · have hmul : intV = aV * (intV / aV) := (mul_div_cancel₀ intV ha_pos.ne').symm
    conv_lhs => rw [hmul]
    rw [partTwo_ratio_le_iff hδ ha_pos haδ, le_div_iff₀ ha_pos]

/-! ### Part 3: Repaired derivative Eq. (4) and maximizer `lassakZw` Eq. (5) -/

/-- The quadratic factor in $z$ in the repaired Eq. (4) derivative numerator (with the missing
factor $w$ restored in the middle term $4 w z (w^2 + 4w - 5)$). -/
def heptagonQuad (w z : ℝ) : ℝ :=
  4 * z ^ 2 * (-w ^ 2 + 3 * w - 2) + 4 * w * z * (w ^ 2 + 4 * w - 5) +
    (w ^ 4 - w ^ 3 - 12 * w ^ 2)

theorem heptagonQuad_def (w z : ℝ) :
    heptagonQuad w z =
      4 * z ^ 2 * (-w ^ 2 + 3 * w - 2) + 4 * w * z * (w ^ 2 + 4 * w - 5) +
        (w ^ 4 - w ^ 3 - 12 * w ^ 2) :=
  rfl

/-- Repaired derivative $\frac{\partial}{\partial z} \mathrm{cen}_y(G)$ from Eq. (4). -/
noncomputable def heptagonDeriv (w z : ℝ) : ℝ :=
  2 * (w - 2) * heptagonQuad w z / (3 * w * (w ^ 2 - 2 * w * z + 5 * w + 4 * z) ^ 2)

theorem heptagonDeriv_def (w z : ℝ) :
    heptagonDeriv w z =
      2 * (w - 2) * heptagonQuad w z / (3 * w * (w ^ 2 - 2 * w * z + 5 * w + 4 * z) ^ 2) :=
  rfl

/-- Derivative of `heptagonCenY w` with respect to `z` on $[1, 2] \times [0, 1]$ (repaired
Eq. (4)). -/
theorem hasDerivAt_heptagonCenY {w z : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) 2)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (heptagonCenY w) (heptagonDeriv w z) z := by
  have hw_ne : w ≠ 0 := by linarith [hw.1]
  have hden_pos : 0 < heptagonDelta w z := heptagonDelta_pos hw hz
  have hq_pos : 0 < w ^ 2 - 2 * w * z + 5 * w + 4 * z := by
    have h1 : w ^ 2 - 2 * w * z + 5 * w + 4 * z = w ^ 2 + 5 * w + 2 * z * (2 - w) := by ring
    have h2 : 0 ≤ 2 * z * (2 - w) := mul_nonneg (by linarith [hz.1]) (sub_nonneg.mpr hw.2)
    nlinarith [hw.1]
  have hnu_eq : heptagonNu w = fun t : ℝ ↦
      (4 * (w - 1) * (w - 2) / w ^ 2) * t ^ 2 + (4 * (2 - w) / w) * t + (w ^ 2 + w - 2) := by
    funext t
    rw [heptagonNu_def]
    field_simp [hw_ne]
    ring
  have hde_eq : heptagonDelta w = fun t : ℝ ↦ (6 * (2 - w) / w) * t + (3 * w + 15) := by
    funext t
    rw [heptagonDelta_def]
    ring
  have hnum : HasDerivAt (heptagonNu w)
      ((4 * (w - 1) * (w - 2) / w ^ 2) * (2 * z) + (4 * (2 - w) / w)) z := by
    rw [hnu_eq]
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z := by
      have hmul := (hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)
      have hfun : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ t * t := by funext t; ring
      rw [hfun]
      convert hmul using 1
      ring
    have hlin : HasDerivAt (fun t : ℝ ↦ (4 * (2 - w) / w) * t) ((4 * (2 - w) / w) * 1) z :=
      (hasDerivAt_id' z).const_mul (4 * (2 - w) / w)
    have hq := (hsq.const_mul (4 * (w - 1) * (w - 2) / w ^ 2)).fun_add hlin
    simpa only [mul_one, add_zero] using hq.fun_add (hasDerivAt_const z (w ^ 2 + w - 2))
  have hden : HasDerivAt (heptagonDelta w) (6 * (2 - w) / w) z := by
    rw [hde_eq]
    have hlin : HasDerivAt (fun t : ℝ ↦ (6 * (2 - w) / w) * t) ((6 * (2 - w) / w) * 1) z :=
      (hasDerivAt_id' z).const_mul (6 * (2 - w) / w)
    simpa only [mul_one, add_zero] using hlin.fun_add (hasDerivAt_const z (3 * w + 15))
  have hcen_eq : heptagonCenY w = fun t : ℝ ↦ heptagonNu w t / heptagonDelta w t := rfl
  rw [hcen_eq]
  have hdiv := hnum.fun_div hden hden_pos.ne'
  convert hdiv using 1
  have hde_val : heptagonDelta w z = 3 * (w ^ 2 - 2 * w * z + 5 * w + 4 * z) / w := by
    rw [heptagonDelta_def]
    field_simp [hw_ne]
    ring
  rw [heptagonDeriv_def, heptagonQuad_def, heptagonNu_def, hde_val]
  field_simp [hw_ne, hq_pos.ne']
  ring

/-- Polynomial inside the square root in the Eq. (5) maximizer formula. -/
def heptagonDisc (w : ℝ) : ℝ :=
  2 * w ^ 4 + 4 * w ^ 3 - w ^ 2 - 6 * w + 1

theorem heptagonDisc_def (w : ℝ) :
    heptagonDisc w = 2 * w ^ 4 + 4 * w ^ 3 - w ^ 2 - 6 * w + 1 :=
  rfl

/-- Positivity of `heptagonDisc w` on $(1, 2]$. -/
theorem heptagonDisc_pos {w : ℝ} (hw : w ∈ Set.Ioc (1 : ℝ) 2) : 0 < heptagonDisc w := by
  rw [heptagonDisc_def]
  have hfac : 2 * w ^ 4 + 4 * w ^ 3 - w ^ 2 - 6 * w + 1 =
      (w - 1) * (2 * w ^ 3 + 6 * w ^ 2 + 5 * w - 1) := by ring
  rw [hfac]
  have hw1 : 0 < w - 1 := sub_pos.mpr hw.1
  have hcub : 0 < 2 * w ^ 3 + 6 * w ^ 2 + 5 * w - 1 := by nlinarith [hw.1]
  exact mul_pos hw1 hcub

/-- Rationalized maximizer $z_w$ (continuous at $w = 2$ with $z_2 = 5/7$), coinciding with Eq. (5)
for $w \in (1, 2)$. -/
noncomputable def lassakZw (w : ℝ) : ℝ :=
  w * (4 - w) * (w + 3) / (2 * (w ^ 2 + 4 * w - 5 + Real.sqrt (heptagonDisc w)))

theorem lassakZw_def (w : ℝ) :
    lassakZw w =
      w * (4 - w) * (w + 3) / (2 * (w ^ 2 + 4 * w - 5 + Real.sqrt (heptagonDisc w))) :=
  rfl

private theorem lassakZw_den_pos {w : ℝ} (hw1 : 1 < w) :
    0 < 2 * (w ^ 2 + 4 * w - 5 + Real.sqrt (heptagonDisc w)) := by
  have hp : 0 < w ^ 2 + 4 * w - 5 := by
    have hfac : w ^ 2 + 4 * w - 5 = (w - 1) * (w + 5) := by ring
    rw [hfac]
    nlinarith
  have hs : 0 ≤ Real.sqrt (heptagonDisc w) := Real.sqrt_nonneg _
  linarith

/-- Equivalence between `lassakZw w` and the printed Eq. (5) formula on $(1, 2)$. -/
theorem lassakZw_eq_formula {w : ℝ} (hw : w ∈ Set.Ioo (1 : ℝ) 2) :
    lassakZw w =
      w * (w ^ 2 + 4 * w - 5 - Real.sqrt (heptagonDisc w)) / (2 * (w ^ 2 - 3 * w + 2)) := by
  have hdisc : 0 ≤ heptagonDisc w := (heptagonDisc_pos ⟨hw.1, hw.2.le⟩).le
  have hden1 : 2 * (w ^ 2 + 4 * w - 5 + Real.sqrt (heptagonDisc w)) ≠ 0 :=
    (lassakZw_den_pos hw.1).ne'
  have hden2 : 2 * (w ^ 2 - 3 * w + 2) ≠ 0 := by
    have hfac : w ^ 2 - 3 * w + 2 = (w - 1) * (w - 2) := by ring
    rw [hfac]
    nlinarith [hw.1, hw.2]
  have hsq : (Real.sqrt (heptagonDisc w)) ^ 2 = heptagonDisc w := Real.sq_sqrt hdisc
  rw [lassakZw_def, div_eq_div_iff hden1 hden2]
  rw [heptagonDisc_def] at hsq ⊢
  linear_combination 2 * w * hsq

/-- Exact limit value `lassakZw 2 = 5 / 7`. -/
theorem lassakZw_two : lassakZw 2 = 5 / 7 := by
  rw [lassakZw_def, heptagonDisc_def]
  have h49 : Real.sqrt (2 * (2 : ℝ) ^ 4 + 4 * 2 ^ 3 - 2 ^ 2 - 6 * 2 + 1) = 7 := by
    norm_num
  rw [h49]
  norm_num

/-- Left-hand limit $\lim_{w \to 2^-} z_w = 5/7$. -/
theorem tendsto_lassakZw_two_left : Filter.Tendsto lassakZw (𝓝[<] 2) (𝓝 (5 / 7)) := by
  have hdisc_cont : ContinuousAt heptagonDisc 2 := by
    have hfun : heptagonDisc = fun w : ℝ ↦ 2 * w ^ 4 + 4 * w ^ 3 - w ^ 2 - 6 * w + 1 := rfl
    rw [hfun]
    fun_prop
  have hcont : ContinuousAt lassakZw 2 := by
    have hfun : lassakZw = fun w : ℝ ↦
        w * (4 - w) * (w + 3) / (2 * (w ^ 2 + 4 * w - 5 + Real.sqrt (heptagonDisc w))) := rfl
    rw [hfun]
    refine ContinuousAt.div (by fun_prop) ?_ (lassakZw_den_pos (by norm_num)).ne'
    refine ContinuousAt.const_mul ?_ 2
    exact (by fun_prop : ContinuousAt (fun w : ℝ ↦ w ^ 2 + 4 * w - 5) 2).add hdisc_cont.sqrt
  rw [← lassakZw_two]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- `lassakZw w` annihilates the quadratic factor `heptagonQuad w` on $(1, 2]$. -/
theorem heptagonQuad_lassakZw {w : ℝ} (hw : w ∈ Set.Ioc (1 : ℝ) 2) :
    heptagonQuad w (lassakZw w) = 0 := by
  have hdisc : 0 ≤ heptagonDisc w := (heptagonDisc_pos hw).le
  have hden_pos : 0 < 2 * (w ^ 2 + 4 * w - 5 + Real.sqrt (heptagonDisc w)) :=
    lassakZw_den_pos hw.1
  set P : ℝ := w ^ 2 + 4 * w - 5
  set S : ℝ := Real.sqrt (heptagonDisc w)
  set R : ℝ := (4 - w) * (w + 3)
  set D : ℝ := 2 * (P + S)
  have hD : D ≠ 0 := hden_pos.ne'
  have hS2 : S ^ 2 = P ^ 2 + R * (-w ^ 2 + 3 * w - 2) := by
    dsimp only [S]
    rw [Real.sq_sqrt hdisc, heptagonDisc_def]
    dsimp only [P, R]
    ring
  have hzw : lassakZw w = w * R / D := by
    rw [lassakZw_def]
    dsimp only [P, S, R, D]
    ring
  have hmul : heptagonQuad w (lassakZw w) * D ^ 2 = 0 := by
    rw [heptagonQuad_def, hzw]
    field_simp [hD]
    dsimp only [P, R] at hS2
    linear_combination -(4 * w ^ 2 * ((4 - w) * (w + 3))) * hS2
  exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hD)

/-- `lassakZw w` is a critical point of `heptagonCenY w` on $(1, 2]$. -/
theorem heptagonDeriv_lassakZw {w : ℝ} (hw : w ∈ Set.Ioc (1 : ℝ) 2) :
    heptagonDeriv w (lassakZw w) = 0 := by
  rw [heptagonDeriv_def, heptagonQuad_lassakZw hw]
  ring

private theorem lassakZw_nonneg {w : ℝ} (hw : w ∈ Set.Ioc (1 : ℝ) 2) : 0 ≤ lassakZw w := by
  rw [lassakZw_def]
  have hnum : 0 ≤ w * (4 - w) * (w + 3) := by
    have h1 : 0 < w := by linarith [hw.1]
    have h2 : 0 ≤ 4 - w := by linarith [hw.2]
    have h3 : 0 < w + 3 := by linarith [hw.1]
    positivity
  exact div_nonneg hnum (lassakZw_den_pos hw.1).le

/-- Exact quadratic remainder identity around $z = z_w$ for $w \in (1, 2)$ and $z \in [0, 1]$. -/
theorem heptagonCenY_sub_eq {w z : ℝ} (hw : w ∈ Set.Ioo (1 : ℝ) 2)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    heptagonCenY w (lassakZw w) - heptagonCenY w z =
      4 * (w - 1) * (2 - w) / (w ^ 2 * heptagonDelta w z) * (z - lassakZw w) ^ 2 := by
  have hw_ioc : w ∈ Set.Ioc (1 : ℝ) 2 := ⟨hw.1, hw.2.le⟩
  have hw_ne : w ≠ 0 := by linarith [hw.1]
  have hdz : 0 < heptagonDelta w z := heptagonDelta_pos ⟨hw.1.le, hw.2.le⟩ hz
  have hdz0 : 0 < heptagonDelta w (lassakZw w) :=
    heptagonDelta_pos_of_nonneg (by linarith [hw.1]) hw.2.le (lassakZw_nonneg hw_ioc)
  have hquad : heptagonQuad w (lassakZw w) = 0 := heptagonQuad_lassakZw hw_ioc
  rw [heptagonCenY_def, heptagonCenY_def]
  field_simp [hw_ne, hdz.ne', hdz0.ne']
  rw [heptagonNu_def, heptagonNu_def, heptagonDelta_def, heptagonDelta_def]
  have hquad' :
      4 * (lassakZw w) ^ 2 * (-w ^ 2 + 3 * w - 2) + 4 * w * (lassakZw w) * (w ^ 2 + 4 * w - 5) +
        (w ^ 4 - w ^ 3 - 12 * w ^ 2) = 0 := by
    simpa only [← heptagonQuad_def] using hquad
  field_simp [hw_ne]
  linear_combination 6 * (2 - w) * (z - lassakZw w) * hquad'

/-- For every $w \in [w_0, 2]$, `lassakZw w` maximizes `heptagonCenY w` on $[0, 1]$. -/
theorem isMaxOn_heptagonCenY_lassakZw {w : ℝ} (hw : w ∈ Set.Icc lassakW0 2) :
    IsMaxOn (heptagonCenY w) (Set.Icc (0 : ℝ) 1) (lassakZw w) := by
  intro z hz
  rcases eq_or_lt_of_le hw.2 with rfl | hw2
  · simp only [heptagonCenY, heptagonNu, heptagonDelta]
    norm_num
  · have hw_gt : 1 < w := lt_of_lt_of_le (by linarith [lassakW0_gt]) hw.1
    have hsub := heptagonCenY_sub_eq ⟨hw_gt, hw2⟩ hz
    have hdelta : 0 < heptagonDelta w z := heptagonDelta_pos ⟨hw_gt.le, hw2.le⟩ hz
    have hnonneg :
        0 ≤ 4 * (w - 1) * (2 - w) / (w ^ 2 * heptagonDelta w z) * (z - lassakZw w) ^ 2 := by
      have hnum : 0 ≤ 4 * (w - 1) * (2 - w) := by nlinarith [hw_gt, hw2]
      have hden : 0 < w ^ 2 * heptagonDelta w z := mul_pos (sq_pos_of_pos (by linarith)) hdelta
      exact mul_nonneg (div_nonneg hnum hden.le) (sq_nonneg _)
    rw [← hsub] at hnonneg
    exact sub_nonneg.mp hnonneg

/-! ### Part 4: Bounds $5/7 \le z_w \le 1$ and Eq. (6)–(7) -/

/-- For every $w \in (1, 2]$, `5 / 7 ≤ lassakZw w`. -/
theorem lassakZw_ge_five_sevenths {w : ℝ} (hw : w ∈ Set.Ioc (1 : ℝ) 2) :
    (5 / 7 : ℝ) ≤ lassakZw w := by
  have hdisc : 0 ≤ heptagonDisc w := (heptagonDisc_pos hw).le
  have hden_pos : 0 < 2 * (w ^ 2 + 4 * w - 5 + Real.sqrt (heptagonDisc w)) :=
    lassakZw_den_pos hw.1
  rw [lassakZw_def, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 7) hden_pos]
  set R₁ : ℝ := -7 * w ^ 3 - 3 * w ^ 2 + 44 * w + 50
  have hR₁_pos : 0 ≤ R₁ := by
    dsimp only [R₁]
    nlinarith [hw.1, hw.2]
  have hS_nonneg : 0 ≤ 10 * Real.sqrt (heptagonDisc w) := by positivity
  have hsq : (Real.sqrt (heptagonDisc w)) ^ 2 = heptagonDisc w := Real.sq_sqrt hdisc
  have hdiff : R₁ ^ 2 - (10 * Real.sqrt (heptagonDisc w)) ^ 2 =
      (4 - w) * (w + 3) * (2 - w) * (7 * w + 5) * (7 * w ^ 2 + 22 * w + 20) := by
    rw [mul_pow, hsq, heptagonDisc_def]
    dsimp only [R₁]
    ring
  have hfac_nonneg :
      0 ≤ (4 - w) * (w + 3) * (2 - w) * (7 * w + 5) * (7 * w ^ 2 + 22 * w + 20) := by
    have ha : 0 ≤ 4 - w := by linarith [hw.2]
    have hb : 0 ≤ w + 3 := by linarith [hw.1]
    have hc : 0 ≤ 2 - w := sub_nonneg.mpr hw.2
    have hd : 0 ≤ 7 * w + 5 := by linarith [hw.1]
    have he : 0 ≤ 7 * w ^ 2 + 22 * w + 20 := by nlinarith [hw.1]
    positivity
  have hsq_le : (10 * Real.sqrt (heptagonDisc w)) ^ 2 ≤ R₁ ^ 2 := by linarith
  have hle : 10 * Real.sqrt (heptagonDisc w) ≤ R₁ := by nlinarith
  dsimp only [R₁] at hle
  linarith

/-- On $(1, 2]$, `lassakZw w ≤ 1` holds if and only if `lassakW0 ≤ w`. -/
theorem lassakZw_le_one_iff {w : ℝ} (hw : w ∈ Set.Ioc (1 : ℝ) 2) :
    lassakZw w ≤ 1 ↔ lassakW0 ≤ w := by
  have hdisc : 0 ≤ heptagonDisc w := (heptagonDisc_pos hw).le
  have hden_pos : 0 < 2 * (w ^ 2 + 4 * w - 5 + Real.sqrt (heptagonDisc w)) :=
    lassakZw_den_pos hw.1
  rw [lassakZw_def, div_le_one hden_pos]
  set R₂ : ℝ := -w ^ 3 - w ^ 2 + 4 * w + 10
  have hR₂_pos : 0 < R₂ := by
    dsimp only [R₂]
    nlinarith [hw.1, hw.2]
  have hS_nonneg : 0 ≤ 2 * Real.sqrt (heptagonDisc w) := by positivity
  have hsq : (Real.sqrt (heptagonDisc w)) ^ 2 = heptagonDisc w := Real.sq_sqrt hdisc
  have hdiff : (2 * Real.sqrt (heptagonDisc w)) ^ 2 - R₂ ^ 2 =
      (4 - w) * (w + 3) * (w + 2) * lassakCubicPoly w := by
    rw [mul_pow, hsq, heptagonDisc_def, lassakCubicPoly_def]
    dsimp only [R₂]
    ring
  have hfac_pos : 0 < (4 - w) * (w + 3) * (w + 2) := by
    have ha : 0 < 4 - w := by linarith [hw.2]
    have hb : 0 < w + 3 := by linarith [hw.1]
    have hc : 0 < w + 2 := by linarith [hw.1]
    positivity
  have h1 : w * (4 - w) * (w + 3) ≤ 2 * (w ^ 2 + 4 * w - 5 + Real.sqrt (heptagonDisc w)) ↔
      R₂ ≤ 2 * Real.sqrt (heptagonDisc w) := by
    dsimp only [R₂]
    constructor <;> intro h <;> linarith
  have h2 : R₂ ≤ 2 * Real.sqrt (heptagonDisc w) ↔ R₂ ^ 2 ≤ (2 * Real.sqrt (heptagonDisc w)) ^ 2 :=
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  have h3 : R₂ ^ 2 ≤ (2 * Real.sqrt (heptagonDisc w)) ^ 2 ↔ 0 ≤ lassakCubicPoly w := by
    constructor <;> intro h
    · nlinarith
    · nlinarith
  rw [h1, h2, h3]
  exact lassakCubicPoly_nonneg_iff ⟨hw.1.le, hw.2⟩

/-- Bivariate bounding polynomial in Eq. (7) representing $\frac{w^2}{3}(21\nu - 4\delta)$. -/
def heptagonBoundPoly (w z : ℝ) : ℝ :=
  28 * z ^ 2 * (w ^ 2 - 3 * w + 2) + 20 * z * w * (2 - w) + w ^ 2 * (7 * w ^ 2 + 3 * w - 34)

theorem heptagonBoundPoly_def (w z : ℝ) :
    heptagonBoundPoly w z =
      28 * z ^ 2 * (w ^ 2 - 3 * w + 2) + 20 * z * w * (2 - w) + w ^ 2 * (7 * w ^ 2 + 3 * w - 34) :=
  rfl

/-- Nonpositivity of `heptagonBoundPoly w z` on the rectangle $[1, 2] \times [5/7, 1]$. -/
theorem heptagonBoundPoly_nonpos {w z : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) 2)
    (hz : z ∈ Set.Icc (5 / 7 : ℝ) 1) : heptagonBoundPoly w z ≤ 0 := by
  rw [heptagonBoundPoly_def]
  set G : ℝ := 28 * z ^ 2 * (w - 1) - 20 * z * w + w ^ 2 * (7 * w + 17)
  have hfac :
      28 * z ^ 2 * (w ^ 2 - 3 * w + 2) + 20 * z * w * (2 - w) +
          w ^ 2 * (7 * w ^ 2 + 3 * w - 34) = (w - 2) * G := by
    dsimp only [G]
    ring
  rw [hfac]
  have hG : 0 ≤ G := by
    rcases le_or_gt (9 * w) 14 with h9 | h9
    · have hdiff :
          G - (7 * w ^ 3 + 17 * w ^ 2 + 8 * w - 28) =
            (1 - z) * (20 * w - 28 * (z + 1) * (w - 1)) := by
        dsimp only [G]
        ring
      have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
      have hlin : 0 ≤ 20 * w - 28 * (z + 1) * (w - 1) := by
        have hw1 : 0 ≤ w - 1 := sub_nonneg.mpr hw.1
        have hz1 : z + 1 ≤ 2 := by linarith [hz.2]
        nlinarith
      have hcub : 0 ≤ 7 * w ^ 3 + 17 * w ^ 2 + 8 * w - 28 := by nlinarith [hw.1]
      nlinarith [mul_nonneg h1z hlin]
    · have hw1 : 0 < 28 * (w - 1) := by linarith
      have hcs :
          28 * (w - 1) * G =
            (28 * (w - 1) * z - 10 * w) ^ 2 + 4 * w ^ 2 * (49 * w ^ 2 + 70 * w - 144) := by
        dsimp only [G]
        ring
      have hquad : 0 ≤ 49 * w ^ 2 + 70 * w - 144 := by nlinarith
      have hprod : 0 ≤ 28 * (w - 1) * G := by
        rw [hcs]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) hquad)
      exact nonneg_of_mul_nonneg_right hprod hw1
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw.2) hG

/-- Uniform upper bound `heptagonCenY w z ≤ 4 / 21` on $[1, 2] \times [5/7, 1]$ (Eq. (6)). -/
theorem heptagonCenY_le_four_div_21 {w z : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) 2)
    (hz : z ∈ Set.Icc (5 / 7 : ℝ) 1) : heptagonCenY w z ≤ 4 / 21 := by
  have hw_ne : w ≠ 0 := by linarith [hw.1]
  have hdelta : 0 < heptagonDelta w z :=
    heptagonDelta_pos hw ⟨by linarith [hz.1], hz.2⟩
  rw [heptagonCenY_def, div_le_div_iff₀ hdelta (by norm_num : (0 : ℝ) < 21)]
  have hid :
      21 * heptagonNu w z - 4 * heptagonDelta w z = 3 * heptagonBoundPoly w z / w ^ 2 := by
    rw [heptagonNu_def, heptagonDelta_def, heptagonBoundPoly_def]
    field_simp [hw_ne]
    ring
  have hpoly : heptagonBoundPoly w z ≤ 0 := heptagonBoundPoly_nonpos hw hz
  have hle : 3 * heptagonBoundPoly w z / w ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg w)
  linarith

/-- Sharp upper bound `heptagonCenY w (lassakZw w) ≤ 4 / 21` for $w \in [w_0, 2]$. -/
theorem heptagonCenY_lassakZw_le {w : ℝ} (hw : w ∈ Set.Icc lassakW0 2) :
    heptagonCenY w (lassakZw w) ≤ 4 / 21 := by
  have hw_gt : 1 < w := lt_of_lt_of_le (by linarith [lassakW0_gt]) hw.1
  have hw_ioc : w ∈ Set.Ioc (1 : ℝ) 2 := ⟨hw_gt, hw.2⟩
  have hz_mem : lassakZw w ∈ Set.Icc (5 / 7 : ℝ) 1 :=
    ⟨lassakZw_ge_five_sevenths hw_ioc, (lassakZw_le_one_iff hw_ioc).mpr hw.1⟩
  exact heptagonCenY_le_four_div_21 ⟨hw_gt.le, hw.2⟩ hz_mem

/-! ### Parts 5, 7, and 8: Envelope identity and algebraic triangle/pentagon bounds -/

/-- Part 5 envelope identity: at the critical point $z = z_w$, two-thirds of the vertical
coordinate of $p_1(z_w)$ equals $\mathrm{cen}_y(G(z_w))$. -/
theorem two_thirds_p1Y_eq_heptagonCenY {w : ℝ} (hw : w ∈ Set.Ioo (1 : ℝ) 2) :
    (2 / 3 : ℝ) * (lassakZw w * (2 - 2 * w) / w + 1) = heptagonCenY w (lassakZw w) := by
  have hw_ioc : w ∈ Set.Ioc (1 : ℝ) 2 := ⟨hw.1, hw.2.le⟩
  have hw_ne : w ≠ 0 := by linarith [hw.1]
  have hdelta : 0 < heptagonDelta w (lassakZw w) :=
    heptagonDelta_pos_of_nonneg (by linarith [hw.1]) hw.2.le (lassakZw_nonneg hw_ioc)
  have hquad : heptagonQuad w (lassakZw w) = 0 := heptagonQuad_lassakZw hw_ioc
  rw [heptagonCenY_def]
  field_simp [hw_ne, hdelta.ne']
  rw [heptagonNu_def, heptagonDelta_def]
  have hquad' :
      4 * (lassakZw w) ^ 2 * (-w ^ 2 + 3 * w - 2) + 4 * w * (lassakZw w) * (w ^ 2 + 4 * w - 5) +
        (w ^ 4 - w ^ 3 - 12 * w ^ 2) = 0 := by
    simpa only [← heptagonQuad_def] using hquad
  field_simp [hw_ne]
  linear_combination -3 * hquad'

/-- Part 7 algebraic bound: for $w \in [w_0, 2]$, the vertical centroid of the outer triangle
$p_1 a_6 m_1$ at $z = z_w$ is at most $4 / 21$. -/
theorem triangleP1A6M1CenY_le {w : ℝ} (hw : w ∈ Set.Icc lassakW0 2) :
    (lassakZw w * (2 - 2 * w) / w + 1 + (2 - w) / w) / 3 ≤ 4 / 21 := by
  have hw_gt : 1 < w := lt_of_lt_of_le (by linarith [lassakW0_gt]) hw.1
  have hp1 : (2 / 3 : ℝ) * (lassakZw w * (2 - 2 * w) / w + 1) ≤ 4 / 21 := by
    rcases eq_or_lt_of_le hw.2 with rfl | hw2
    · rw [lassakZw_two]
      norm_num
    · rw [two_thirds_p1Y_eq_heptagonCenY ⟨hw_gt, hw2⟩]
      exact heptagonCenY_lassakZw_le hw
  have hp1_le : lassakZw w * (2 - 2 * w) / w + 1 ≤ 2 / 7 := by linarith
  have hm1_le : (2 - w) / w ≤ 2 / 7 := by
    have hw_14_9 : (14 : ℝ) ≤ 9 * w := by linarith [lassakW0_gt, hw.1]
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < w)]
    linarith
  linarith

/-- Part 8 pentagon centroid formula at $z = 1$. -/
theorem heptagonCenY_one_eq {w : ℝ} (hw : w ≠ 0) :
    heptagonCenY w 1 = (w ^ 4 + w ^ 3 - 2 * w ^ 2 - 4 * w + 8) / (3 * w * (w ^ 2 + 3 * w + 4)) := by
  rw [heptagonCenY_def, heptagonNu_def, heptagonDelta_def]
  have hquad : 0 < w ^ 2 + 3 * w + 4 := by nlinarith [sq_nonneg (w + 3 / 2)]
  have hden1 : 6 * (1 : ℝ) * (2 - w) / w + 3 * w + 15 ≠ 0 := by
    have hfac : 6 * (1 : ℝ) * (2 - w) / w + 3 * w + 15 = 3 * (w ^ 2 + 3 * w + 4) / w := by
      field_simp [hw]
      ring
    rw [hfac]
    exact div_ne_zero (by positivity) hw
  have hden2 : 3 * w * (w ^ 2 + 3 * w + 4) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) hw) hquad.ne'
  rw [div_eq_div_iff hden1 hden2]
  field_simp [hw]
  ring

/-- Part 8 upper bound: for every $w \in [1, 2]$, `heptagonCenY w 1 ≤ 4 / 21`. -/
theorem heptagonCenY_one_le {w : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) 2) :
    heptagonCenY w 1 ≤ 4 / 21 :=
  heptagonCenY_le_four_div_21 hw ⟨by norm_num, le_rfl⟩

/-- Part 8 comparison bound: for $w \in [1, w_0]$, the pentagon centroid `heptagonCenY w 1` is at
most $\frac{2}{3} \frac{2 - w}{w} = \frac{4 - 2w}{3w}$. -/
theorem heptagonCenY_one_le_two_thirds_m1 {w : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) lassakW0) :
    heptagonCenY w 1 ≤ (2 / 3 : ℝ) * ((2 - w) / w) := by
  have hw2 : w ≤ 2 := hw.2.trans lassakW0_mem_Icc.2
  have hw_pos : 0 < w := by linarith [hw.1]
  have hq_pos : 0 < w ^ 2 + 3 * w + 4 := by nlinarith [hw.1]
  have hden_pos : 0 < 3 * w * (w ^ 2 + 3 * w + 4) := by positivity
  rw [heptagonCenY_one_eq hw_pos.ne']
  have hrhs : (2 / 3 : ℝ) * ((2 - w) / w) =
      (4 - 2 * w) * (w ^ 2 + 3 * w + 4) / (3 * w * (w ^ 2 + 3 * w + 4)) := by
    field_simp [hw_pos.ne', hq_pos.ne']
    ring
  rw [hrhs, div_le_div_iff_of_pos_right hden_pos]
  have hfac :
      (4 - 2 * w) * (w ^ 2 + 3 * w + 4) - (w ^ 4 + w ^ 3 - 2 * w ^ 2 - 4 * w + 8) =
        -(w + 2) * lassakCubicPoly w := by
    rw [lassakCubicPoly_def]
    ring
  have hcub : lassakCubicPoly w ≤ 0 :=
    (lassakCubicPoly_nonpos_iff ⟨hw.1, hw2⟩).mpr hw.2
  have hnonneg : 0 ≤ -(w + 2) * lassakCubicPoly w := by nlinarith [hw.1]
  linarith

/-! ### Algebraic counterexamples for printed proof discrepancies in `arXiv:2202.01815v4` -/

/-- Counterexample showing that the printed Eq. (4) expression (missing the factor `w` in the
middle term `4 * z * (w^2 + 4*w - 5)`) is not the derivative of `heptagonCenY w` inside
`[w_0, 2]` at `w = 7/4, z = 1/2`. -/
theorem not_printed_eq4_deriv :
    (7 / 4 : ℝ) ∈ Set.Icc lassakW0 2 ∧
      ¬ HasDerivAt (heptagonCenY (7 / 4))
        (2 * ((7 / 4 : ℝ) - 2) *
          (4 * (1 / 2 : ℝ) ^ 2 * (-(7 / 4) ^ 2 + 3 * (7 / 4) - 2) +
            4 * (1 / 2) * ((7 / 4) ^ 2 + 4 * (7 / 4) - 5) +
            ((7 / 4) ^ 4 - (7 / 4) ^ 3 - 12 * (7 / 4) ^ 2)) /
          (3 * (7 / 4) *
            ((7 / 4) ^ 2 - 2 * (7 / 4) * (1 / 2) + 5 * (7 / 4) + 4 * (1 / 2)) ^ 2))
        (1 / 2) := by
  refine ⟨⟨by linarith [lassakW0_lt], by norm_num⟩, ?_⟩
  intro hbad
  have hgood := hasDerivAt_heptagonCenY
    (by norm_num : (7 / 4 : ℝ) ∈ Set.Icc (1 : ℝ) 2)
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  have heq := hgood.unique hbad
  rw [heptagonDeriv_def, heptagonQuad_def] at heq
  norm_num at heq

/-- Counterexample showing that the printed Part 5 linear lower bound
`-5 / 7 * w + 15 / 7 ≤ lassakZw w` fails inside $[w_0, 2]$ at $w = 19 / 10$. -/
theorem not_part5_linear_lower_bound :
    (19 / 10 : ℝ) ∈ Set.Icc lassakW0 2 ∧
      ¬ ((-5 / 7 : ℝ) * (19 / 10) + 15 / 7 ≤ lassakZw (19 / 10)) := by
  refine ⟨⟨by linarith [lassakW0_lt], by norm_num⟩, ?_⟩
  rw [not_le, lassakZw_def, heptagonDisc_def]
  have hden : 0 < 2 * ((19 / 10 : ℝ) ^ 2 + 4 * (19 / 10) - 5 +
      Real.sqrt (2 * (19 / 10) ^ 4 + 4 * (19 / 10) ^ 3 - (19 / 10) ^ 2 - 6 * (19 / 10) + 1)) :=
    lassakZw_den_pos (by norm_num)
  rw [div_lt_iff₀ hden]
  set r : ℝ :=
    Real.sqrt (2 * (19 / 10 : ℝ) ^ 4 + 4 * (19 / 10) ^ 3 - (19 / 10) ^ 2 - 6 * (19 / 10) + 1)
  have hr_sq : r ^ 2 = 394902 / 10000 := by
    dsimp only [r]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hr_gt : (137094 / 22000 : ℝ) < r := by
    have hr_pos : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith [hr_sq]
  linarith

/-- Exact polynomial identity obtained by clearing the radical in the Part 7 inequality
`7 * z_w * (2 - 2 * w) ≤ 4 * w - 14` on `(1, 2)`: the nonnegativity condition
`0 ≤ 49 * w^2 * heptagonDisc w - (7*w^3 + 32*w^2 - 57*w + 28)^2` factors as
`0 ≤ (w - 2) * (49*w^5 - 154*w^4 - 583*w^3 + 1796*w^2 - 1400*w + 392)`. -/
theorem part7_cleared_radical_eq (w : ℝ) :
    49 * w ^ 2 * heptagonDisc w - (7 * w ^ 3 + 32 * w ^ 2 - 57 * w + 28) ^ 2 =
      (w - 2) * (49 * w ^ 5 - 154 * w ^ 4 - 583 * w ^ 3 +
        1796 * w ^ 2 - 1400 * w + 392) := by
  rw [heptagonDisc_def]
  ring

/-- Cancellation-free polynomial equivalence for the Part 7 inequality across `(1, 2]`:
`7 * lassakZw w * (2 - 2 * w) ≤ 4 * w - 14` holds if and only if
`49 * w^5 - 154 * w^4 - 583 * w^3 + 1796 * w^2 - 1400 * w + 392 ≤ 0`. -/
theorem part7_ineq_iff_quintic {w : ℝ} (hw : w ∈ Set.Ioc (1 : ℝ) 2) :
    7 * lassakZw w * (2 - 2 * w) ≤ 4 * w - 14 ↔
      49 * w ^ 5 - 154 * w ^ 4 - 583 * w ^ 3 + 1796 * w ^ 2 - 1400 * w + 392 ≤ 0 := by
  have hw1 : 1 < w := hw.1
  have hw2 : w ≤ 2 := hw.2
  have hden : 0 < 2 * (w ^ 2 + 4 * w - 5 + Real.sqrt (heptagonDisc w)) :=
    lassakZw_den_pos hw1
  have hdisc_pos : 0 < heptagonDisc w := heptagonDisc_pos hw
  set r : ℝ := Real.sqrt (heptagonDisc w)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = heptagonDisc w := Real.sq_sqrt hdisc_pos.le
  have hstep1 : 7 * lassakZw w * (2 - 2 * w) ≤ 4 * w - 14 ↔
      2 * (14 - 4 * w) * r ≤ -14 * w ^ 4 + 36 * w ^ 3 + 158 * w ^ 2 - 320 * w + 140 := by
    rw [lassakZw_def, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hden]
    constructor <;> intro h <;> linarith
  have hlhs_nonneg : 0 ≤ 2 * (14 - 4 * w) * r := by nlinarith
  have hrhs_pos : 0 < -14 * w ^ 4 + 36 * w ^ 3 + 158 * w ^ 2 - 320 * w + 140 := by
    have hfac : -14 * w ^ 4 + 36 * w ^ 3 + 158 * w ^ 2 - 320 * w + 140 =
        2 * (w - 1) * (24 + (w - 1) * (94 + 4 * w - 7 * w ^ 2)) := by ring
    have hq : 0 < 94 + 4 * w - 7 * w ^ 2 := by nlinarith
    have hm : 0 < 24 + (w - 1) * (94 + 4 * w - 7 * w ^ 2) := by nlinarith
    rw [hfac]
    nlinarith
  rw [hstep1]
  have hsq_iff :
      2 * (14 - 4 * w) * r ≤ -14 * w ^ 4 + 36 * w ^ 3 + 158 * w ^ 2 - 320 * w + 140 ↔
        (2 * (14 - 4 * w) * r) ^ 2 ≤
          (-14 * w ^ 4 + 36 * w ^ 3 + 158 * w ^ 2 - 320 * w + 140) ^ 2 := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hsq_iff]
  have hdiff :
      (-14 * w ^ 4 + 36 * w ^ 3 + 158 * w ^ 2 - 320 * w + 140) ^ 2 -
          (2 * (14 - 4 * w) * r) ^ 2 =
        -4 * (4 - w) * (w - 1) * (w + 3) *
          (49 * w ^ 5 - 154 * w ^ 4 - 583 * w ^ 3 + 1796 * w ^ 2 - 1400 * w + 392) := by
    have hsq_r : (2 * (14 - 4 * w) * r) ^ 2 = (2 * (14 - 4 * w)) ^ 2 * r ^ 2 := by ring
    rw [hsq_r, hr_sq, heptagonDisc_def]
    ring
  have hfac_pos : 0 < 4 * (4 - w) * (w - 1) * (w + 3) := by nlinarith
  constructor
  · intro h
    have hnn : 0 ≤ -4 * (4 - w) * (w - 1) * (w + 3) *
        (49 * w ^ 5 - 154 * w ^ 4 - 583 * w ^ 3 + 1796 * w ^ 2 - 1400 * w + 392) := by
      linarith [hdiff]
    nlinarith
  · intro h
    have hnn : 0 ≤ -4 * (4 - w) * (w - 1) * (w + 3) *
        (49 * w ^ 5 - 154 * w ^ 4 - 583 * w ^ 3 + 1796 * w ^ 2 - 1400 * w + 392) := by
      nlinarith
    linarith [hdiff]

/-- Counterexample showing that the printed Part 7 polynomial `h(w)` neither matches the cleared
radical polynomial at `w = 7 / 4 ∈ [w_0, 2]` nor agrees in truth value with
`7 * z_w * (2 - 2 * w) ≤ 4 * w - 14` across `(1, 2]` (failing at `w = 7 / 5`). -/
theorem not_part7_h_equiv :
    (7 / 4 : ℝ) ∈ Set.Icc lassakW0 2 ∧
      49 * (7 / 4 : ℝ) ^ 2 * heptagonDisc (7 / 4) -
          (7 * (7 / 4) ^ 3 + 32 * (7 / 4) ^ 2 - 57 * (7 / 4) + 28) ^ 2 ≠
        49 * (7 / 4 : ℝ) ^ 6 - 196 * (7 / 4) ^ 5 + 105 * (7 / 4) ^ 4 +
          1946 * (7 / 4) ^ 2 + 1800 * (7 / 4) - 400 ∧
      (7 / 5 : ℝ) ∈ Set.Ioc (1 : ℝ) 2 ∧
        ¬ (7 * lassakZw (7 / 5) * (2 - 2 * (7 / 5)) ≤ 4 * (7 / 5) - 14 ↔
          0 ≤ 49 * (7 / 5 : ℝ) ^ 6 - 196 * (7 / 5) ^ 5 + 105 * (7 / 5) ^ 4 +
            1946 * (7 / 5) ^ 2 + 1800 * (7 / 5) - 400) := by
  refine ⟨⟨by linarith [lassakW0_lt], by norm_num⟩, ?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [heptagonDisc_def]
    norm_num
  · rw [part7_ineq_iff_quintic ⟨by norm_num, by norm_num⟩]
    norm_num

end Papers.arxiv_2202_01815

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Filonov, Michael Levitin, Iosif
   Polterovich, David A. Sher, "Pólya’s conjecture for Euclidean balls", arXiv:2203.07696 (v4),
   https://arxiv.org/abs/2203.07696, DOI: https://doi.org/10.1007/s00222-023-01198-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselPhaseBounds.Phase

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Verified Rational Certificates for the Planar Neumann Lattice Count

This module formalizes the pure-rational interval-stepping algorithm and the 13-step rational
certificate from Section 8 of Filonov, Levitin, Polterovich, and Sher (*Pólya's conjecture for
Euclidean balls*, `arXiv:2203.07696v4`), together with the auxiliary verified rational enclosures
used across Sections 1, 6, 8, and 9:

1. **Degree-12 and degree-14 cosine Taylor bounds**: pure-`ℚ` polynomials `cosUpperQ` and
   `cosLowerQ` ($T_{12}[\cos]$ and $T_{14}[\cos]$) and real counterparts `cosUpperR` and
   `cosLowerR`, strict alternating bounds `cosLowerR x < Real.cos x < cosUpperR x` on `(0, ∞)` and
   `(0, π / 2]`, verified rational `Real.arccos` enclosures, and explicit rational bounds
   `piLowerQ = 333 / 106 < π < 355 / 113 = piUpperQ` via `3 * Real.arccos (1 / 2)`.
2. **Monotone interval-stepping lemmas**: the real interval-stepping lemma
   `step_interval_gt_sq_div_four` and its pure-rational margin counterparts
   `rat_step_sq_div_four_lt` and `rat_step_interval_gt_sq_div_four`.
3. **Planar Neumann lattice sum and 13-step Table 1 certificate**: the planar Neumann phase lattice
   sum `rawNeumannLatticeSum`, global monotonicity `monotone_rawNeumannLatticeSum` via
   `Real.realBesselPhase`, the rational lower bound `underlineG`, computable certificate predicates
   `IsAbscissaTermCert` and `IsAbscissaCert`, the certified rational sum `underlinePN2`, soundness
   `underlinePN2_le_rawNeumannLatticeSum`, and the 13-step Table 1 enclosure proving
   `lam ^ 2 / 4 < (rawNeumannLatticeSum lam : ℝ)` on `[3, 495 / 34)` and `[3, 14]`.
4. **Auxiliary verified rational enclosures**: `three_lt_two_mul_sqrt_three`,
   `three_mul_pi_sub_eight_pos`, `Lambda1_lt_fourteen`, `Lambda1_lt_495_div_34`,
   `r1_arccos_five_sixths_lt_Lambda1`, and `r1_pi_div_three_lt_two_mul_sqrt_three`.

## Main declarations

* `Papers.arxiv_2203_07696.cosUpperQ`, `Papers.arxiv_2203_07696.cosLowerQ`,
  `Papers.arxiv_2203_07696.cosUpperR`,
  `Papers.arxiv_2203_07696.cosLowerR`, `Papers.arxiv_2203_07696.cast_cosUpperQ`,
  `Papers.arxiv_2203_07696.cast_cosLowerQ`.
* `Papers.arxiv_2203_07696.cosLowerR_lt_cos_of_pos`,
  `Papers.arxiv_2203_07696.cos_lt_cosUpperR_of_pos`,
  `Papers.arxiv_2203_07696.cosLowerR_lt_cos`, `Papers.arxiv_2203_07696.cos_lt_cosUpperR`.
* `Papers.arxiv_2203_07696.lt_arccos_of_lt_cosLowerQ`,
  `Papers.arxiv_2203_07696.arccos_lt_of_cosUpperQ_lt`,
  `Papers.arxiv_2203_07696.arccos_mem_Ioo_of_cosUpperQ_lt_of_lt_cosLowerQ`,
  `Papers.arxiv_2203_07696.arccos_mem_Ioo_of_le_of_cosUpperQ_lt_of_lt_cosLowerQ`.
* `Papers.arxiv_2203_07696.piLowerQ`, `Papers.arxiv_2203_07696.piUpperQ`,
  `Papers.arxiv_2203_07696.piLowerQ_lt_pi`,
  `Papers.arxiv_2203_07696.pi_lt_piUpperQ`.
* `Papers.arxiv_2203_07696.step_interval_gt_sq_div_four`,
  `Papers.arxiv_2203_07696.rat_step_sq_div_four_lt`,
  `Papers.arxiv_2203_07696.rat_step_interval_gt_sq_div_four`.
* `Papers.arxiv_2203_07696.rawNeumannLatticeSum`,
  `Papers.arxiv_2203_07696.monotone_rawNeumannLatticeSum`,
  `Papers.arxiv_2203_07696.underlineG`, `Papers.arxiv_2203_07696.IsAbscissaTermCert`,
  `Papers.arxiv_2203_07696.IsAbscissaCert`, `Papers.arxiv_2203_07696.underlinePN2`,
  `Papers.arxiv_2203_07696.underlinePN2_le_rawNeumannLatticeSum`.
* `Papers.arxiv_2203_07696.table1Abscissa`, `Papers.arxiv_2203_07696.table1Margin`,
  `Papers.arxiv_2203_07696.table1Step`,
  `Papers.arxiv_2203_07696.table1WitnessRow`, `Papers.arxiv_2203_07696.table1Witness`,
  `Papers.arxiv_2203_07696.isAbscissaCert_table1Witness`,
  `Papers.arxiv_2203_07696.underlinePN2_table1Witness_margin`,
  `Papers.arxiv_2203_07696.sq_div_four_lt_rawNeumannLatticeSum_of_mem_Ico`,
  `Papers.arxiv_2203_07696.sq_div_four_lt_rawNeumannLatticeSum_of_mem_Icc`.
* `Papers.arxiv_2203_07696.three_lt_two_mul_sqrt_three`,
  `Papers.arxiv_2203_07696.three_mul_pi_sub_eight_pos`,
  `Papers.arxiv_2203_07696.Lambda1_lt_fourteen`,
  `Papers.arxiv_2203_07696.Lambda1_lt_495_div_34`,
  `Papers.arxiv_2203_07696.r1_arccos_five_sixths_lt_Lambda1`,
  `Papers.arxiv_2203_07696.r1_pi_div_three_lt_two_mul_sqrt_three`.

## Source correspondence

* `polya_balls_journal_arXiv_v4.tex`:
  - `\label{sec:Neumann2computer}`, lines 1564–1577: `cosUpperQ`, `cosLowerQ`, `cosUpperR`,
    `cosLowerR`, `cosLowerR_lt_cos`, `cos_lt_cosUpperR`,
    `arccos_mem_Ioo_of_cosUpperQ_lt_of_lt_cosLowerQ`, `piLowerQ`, `piUpperQ`, `piLowerQ_lt_pi`,
    `pi_lt_piUpperQ`.
  - `\label{sec:Neumann2computer}`, lines 1534–1550, `\label{eq:eL}`, `\label{eq:deltaL}`:
    `step_interval_gt_sq_div_four`, `rat_step_sq_div_four_lt`, `rat_step_interval_gt_sq_div_four`.
  - `\label{eq:Nboundneeded}`, `\label{table:2}`, lines 1524–1652: `rawNeumannLatticeSum`,
    `monotone_rawNeumannLatticeSum`, `underlineG`, `IsAbscissaTermCert`, `IsAbscissaCert`,
    `underlinePN2`, `underlinePN2_le_rawNeumannLatticeSum`, `table1Abscissa`, `table1Margin`,
    `table1Step`, `table1Witness`, `sq_div_four_lt_rawNeumannLatticeSum_of_mem_Ico`,
    `sq_div_four_lt_rawNeumannLatticeSum_of_mem_Icc`.
  - `\label{lem:Lambda0}`, `\label{eq:Lambda1}`, line 350: `three_lt_two_mul_sqrt_three`,
    `three_mul_pi_sub_eight_pos`, `Lambda1_lt_fourteen`, `Lambda1_lt_495_div_34`.
  - `\label{prop:R2}`, line 1352: `r1_arccos_five_sixths_lt_Lambda1`.
  - `\label{sec:sectors}`, line 1733: `r1_pi_div_three_lt_two_mul_sqrt_three`.
-/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators Nat Real

namespace Papers.arxiv_2203_07696

/-! ### Verified degree-12 and degree-14 cosine Taylor bounds and rational `π` bounds -/

/-- Degree-12 Maclaurin polynomial $T_{12}[\cos](x)$ over `ℚ`, providing a strict upper bound for
`Real.cos x` on `(0, ∞)`. -/
def cosUpperQ (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 7, (-1 : ℚ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j) : ℚ)

/-- Unfolding formula for `cosUpperQ`. -/
lemma cosUpperQ_def (x : ℚ) :
    cosUpperQ x = ∑ j ∈ Finset.range 7, (-1 : ℚ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j) : ℚ) :=
  rfl

/-- Degree-14 Maclaurin polynomial $T_{14}[\cos](x)$ over `ℚ`, providing a strict lower bound for
`Real.cos x` on `(0, ∞)`. -/
def cosLowerQ (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 8, (-1 : ℚ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j) : ℚ)

/-- Unfolding formula for `cosLowerQ`. -/
lemma cosLowerQ_def (x : ℚ) :
    cosLowerQ x = ∑ j ∈ Finset.range 8, (-1 : ℚ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j) : ℚ) :=
  rfl

/-- Real counterpart of the degree-12 Maclaurin polynomial $T_{12}[\cos](x)$. -/
def cosUpperR (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 7, (-1 : ℝ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)

/-- Unfolding formula for `cosUpperR`. -/
lemma cosUpperR_def (x : ℝ) :
    cosUpperR x = ∑ j ∈ Finset.range 7, (-1 : ℝ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ) :=
  rfl

/-- Real counterpart of the degree-14 Maclaurin polynomial $T_{14}[\cos](x)$. -/
def cosLowerR (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 8, (-1 : ℝ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)

/-- Unfolding formula for `cosLowerR`. -/
lemma cosLowerR_def (x : ℝ) :
    cosLowerR x = ∑ j ∈ Finset.range 8, (-1 : ℝ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ) :=
  rfl

@[simp, grind =]
theorem cosUpperQ_zero : cosUpperQ 0 = 1 := by rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]

@[simp, grind =]
theorem cosLowerQ_zero : cosLowerQ 0 = 1 := by rw [cosLowerQ_def]; norm_num [Finset.sum_range_succ]

@[simp, grind =]
theorem cosUpperR_zero : cosUpperR 0 = 1 := by rw [cosUpperR_def]; norm_num [Finset.sum_range_succ]

@[simp, grind =]
theorem cosLowerR_zero : cosLowerR 0 = 1 := by rw [cosLowerR_def]; norm_num [Finset.sum_range_succ]

@[simp, norm_cast, grind =]
theorem cast_cosUpperQ (q : ℚ) : (cosUpperQ q : ℝ) = cosUpperR (q : ℝ) := by
  rw [cosUpperQ_def, cosUpperR_def]; push_cast; rfl

@[simp, norm_cast, grind =]
theorem cast_cosLowerQ (q : ℚ) : (cosLowerQ q : ℝ) = cosLowerR (q : ℝ) := by
  rw [cosLowerQ_def, cosLowerR_def]; push_cast; rfl

private def cosPoly (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)

private def sinPoly (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * x ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)

private lemma cosPoly_zero (k : ℕ) : cosPoly k 0 = 1 := by
  rw [cosPoly, Finset.sum_range_succ']; simp

private lemma sinPoly_zero (k : ℕ) : sinPoly k 0 = 0 := by simp [sinPoly]

private lemma hasDerivAt_sinPoly (k : ℕ) (x : ℝ) :
    HasDerivAt (sinPoly k) (cosPoly k x) x := by
  unfold sinPoly cosPoly
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hd : HasDerivAt
      (fun t : ℝ ↦ (-1 : ℝ) ^ j * t ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ))
      ((-1 : ℝ) ^ j * ((2 * j + 1 : ℕ) * x ^ (2 * j)) / (Nat.factorial (2 * j + 1) : ℝ)) x :=
    (((hasDerivAt_pow (2 * j + 1) x).const_mul ((-1 : ℝ) ^ j)).div_const _)
  refine hd.congr_deriv ?_
  rw [Nat.factorial_succ (2 * j)]; push_cast
  have hpos : (0 : ℝ) < (2 * j + 1 : ℝ) := by positivity
  field_simp [hpos.ne']

private lemma hasDerivAt_cosPoly_succ (k : ℕ) (x : ℝ) :
    HasDerivAt (cosPoly (k + 1)) (-sinPoly k x) x := by
  have heq : cosPoly (k + 1) = fun t : ℝ ↦
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (j + 1) * t ^ (2 * j + 2) / (Nat.factorial (2 * j + 2) : ℝ)) + 1 := by
    ext t; rw [cosPoly, Finset.sum_range_succ']; simp [Nat.mul_add]
  rw [heq]; unfold sinPoly; rw [← Finset.sum_neg_distrib]
  refine ((HasDerivAt.fun_sum fun j _ ↦ ?_).add_const 1).congr_deriv (by ring)
  have hd : HasDerivAt
      (fun t : ℝ ↦ (-1 : ℝ) ^ (j + 1) * t ^ (2 * j + 2) / (Nat.factorial (2 * j + 2) : ℝ))
      ((-1 : ℝ) ^ (j + 1) * ((2 * j + 2 : ℕ) * x ^ (2 * j + 1)) /
        (Nat.factorial (2 * j + 2) : ℝ)) x :=
    (((hasDerivAt_pow (2 * j + 2) x).const_mul ((-1 : ℝ) ^ (j + 1))).div_const _)
  refine hd.congr_deriv ?_
  rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, Nat.factorial_succ (2 * j + 1), pow_succ]
  push_cast
  have hpos : (0 : ℝ) < (2 * j + 1 + 1 : ℝ) := by positivity
  field_simp [hpos.ne']

private lemma pos_of_hasDerivAt_pos {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hpos : ∀ t > 0, 0 < f' t) {x : ℝ} (hx : 0 < x) :
    0 < f x := by
  have hcont : Continuous f := Differentiable.continuous fun t ↦ (hd t).differentiableAt
  have hmono : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [(hd t).deriv]
      exact hpos t ht
  simpa [h0] using hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx.le hx

private lemma cosPoly_succ_lt_cos_of_sin_lt {k : ℕ} (h : ∀ t > 0, Real.sin t < sinPoly k t)
    {x : ℝ} (hx : 0 < x) : cosPoly (k + 1) x < Real.cos x := by
  suffices 0 < Real.cos x - cosPoly (k + 1) x by linarith
  exact pos_of_hasDerivAt_pos (by simp [cosPoly_zero])
    (fun t ↦ (Real.hasDerivAt_cos t).sub (hasDerivAt_cosPoly_succ k t))
    (fun t ht ↦ by linarith [h t ht]) hx

private lemma sinPoly_lt_sin_of_cosPoly_lt {k : ℕ} (h : ∀ t > 0, cosPoly k t < Real.cos t)
    {x : ℝ} (hx : 0 < x) : sinPoly k x < Real.sin x := by
  suffices 0 < Real.sin x - sinPoly k x by linarith
  exact pos_of_hasDerivAt_pos (by simp [sinPoly_zero])
    (fun t ↦ (Real.hasDerivAt_sin t).sub (hasDerivAt_sinPoly k t))
    (fun t ht ↦ sub_pos.mpr (h t ht)) hx

private lemma cos_lt_cosPoly_succ_of_sinPoly_lt {k : ℕ} (h : ∀ t > 0, sinPoly k t < Real.sin t)
    {x : ℝ} (hx : 0 < x) : Real.cos x < cosPoly (k + 1) x := by
  suffices 0 < cosPoly (k + 1) x - Real.cos x by linarith
  exact pos_of_hasDerivAt_pos (by simp [cosPoly_zero])
    (fun t ↦ (hasDerivAt_cosPoly_succ k t).sub (Real.hasDerivAt_cos t))
    (fun t ht ↦ by linarith [h t ht]) hx

private lemma sin_lt_sinPoly_of_lt_cosPoly {k : ℕ} (h : ∀ t > 0, Real.cos t < cosPoly k t)
    {x : ℝ} (hx : 0 < x) : Real.sin x < sinPoly k x := by
  suffices 0 < sinPoly k x - Real.sin x by linarith
  exact pos_of_hasDerivAt_pos (by simp [sinPoly_zero])
    (fun t ↦ (hasDerivAt_sinPoly k t).sub (Real.hasDerivAt_sin t))
    (fun t ht ↦ sub_pos.mpr (h t ht)) hx

private lemma sin_lt_sinPoly_even (m : ℕ) : ∀ t > 0, Real.sin t < sinPoly (2 * m) t := by
  induction m with
  | zero =>
    intro t ht
    simpa [sinPoly] using Real.sin_lt ht
  | succ m ih =>
    have h1 : ∀ t > 0, cosPoly (2 * m + 1) t < Real.cos t :=
      fun _ ht ↦ cosPoly_succ_lt_cos_of_sin_lt ih ht
    have h2 : ∀ t > 0, sinPoly (2 * m + 1) t < Real.sin t :=
      fun _ ht ↦ sinPoly_lt_sin_of_cosPoly_lt h1 ht
    have h3 : ∀ t > 0, Real.cos t < cosPoly (2 * m + 2) t :=
      fun _ ht ↦ cos_lt_cosPoly_succ_of_sinPoly_lt h2 ht
    exact fun _ ht ↦ sin_lt_sinPoly_of_lt_cosPoly h3 ht

/-- Strict degree-14 Taylor lower bound `cosLowerR x < Real.cos x` for every `x > 0`. -/
theorem cosLowerR_lt_cos_of_pos {x : ℝ} (hx : 0 < x) : cosLowerR x < Real.cos x := by
  change cosPoly 7 x < Real.cos x
  exact cosPoly_succ_lt_cos_of_sin_lt (sin_lt_sinPoly_even 3) hx

/-- Strict degree-12 Taylor upper bound `Real.cos x < cosUpperR x` for every `x > 0`. -/
theorem cos_lt_cosUpperR_of_pos {x : ℝ} (hx : 0 < x) : Real.cos x < cosUpperR x := by
  change Real.cos x < cosPoly 6 x
  have h1 : ∀ t > 0, cosPoly 5 t < Real.cos t :=
    fun _ ht ↦ cosPoly_succ_lt_cos_of_sin_lt (sin_lt_sinPoly_even 2) ht
  have h2 : ∀ t > 0, sinPoly 5 t < Real.sin t :=
    fun _ ht ↦ sinPoly_lt_sin_of_cosPoly_lt h1 ht
  exact cos_lt_cosPoly_succ_of_sinPoly_lt h2 hx

/-- Strict degree-14 Taylor lower bound `cosLowerR x < Real.cos x` for all
`x ∈ Set.Ioc 0 (Real.pi / 2)`. -/
theorem cosLowerR_lt_cos {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) : cosLowerR x < Real.cos x :=
  cosLowerR_lt_cos_of_pos hx.1

/-- Strict degree-12 Taylor upper bound `Real.cos x < cosUpperR x` for all
`x ∈ Set.Ioc 0 (Real.pi / 2)`. -/
theorem cos_lt_cosUpperR {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) : Real.cos x < cosUpperR x :=
  cos_lt_cosUpperR_of_pos hx.1

/-- Verified rational lower bound on `Real.arccos`: if `0 < bLow`, `(bLow : ℝ) ≤ Real.pi / 2`,
and `x < cosLowerQ bLow`, then `(bLow : ℝ) < Real.arccos (x : ℝ)`. -/
theorem lt_arccos_of_lt_cosLowerQ {bLow x : ℚ} (hb0 : 0 < bLow) (hbPi : (bLow : ℝ) ≤ Real.pi / 2)
    (hx : x < cosLowerQ bLow) : (bLow : ℝ) < Real.arccos (x : ℝ) := by
  have hb0R : (0 : ℝ) < (bLow : ℝ) := Rat.cast_pos.mpr hb0
  have hx_lt_cos : (x : ℝ) < Real.cos (bLow : ℝ) := by
    calc (x : ℝ) < (cosLowerQ bLow : ℝ) := Rat.cast_lt.mpr hx
      _ = cosLowerR (bLow : ℝ) := cast_cosLowerQ bLow
      _ < Real.cos (bLow : ℝ) := cosLowerR_lt_cos ⟨hb0R, hbPi⟩
  by_cases hxm1 : (x : ℝ) ≤ -1
  · rw [Real.arccos_of_le_neg_one hxm1]
    linarith [Real.pi_pos]
  · push Not at hxm1
    have hbl_eq : Real.arccos (Real.cos (bLow : ℝ)) = (bLow : ℝ) :=
      Real.arccos_cos hb0R.le (by linarith [Real.pi_pos])
    rw [← hbl_eq]
    exact Real.arccos_lt_arccos hxm1.le hx_lt_cos (Real.cos_le_one _)

/-- Verified rational upper bound on `Real.arccos`: if `0 < bHigh`, `(bHigh : ℝ) ≤ Real.pi / 2`,
and `cosUpperQ bHigh < x`, then `Real.arccos (x : ℝ) < (bHigh : ℝ)`. -/
theorem arccos_lt_of_cosUpperQ_lt {bHigh x : ℚ} (hb0 : 0 < bHigh)
    (hbPi : (bHigh : ℝ) ≤ Real.pi / 2) (hx : cosUpperQ bHigh < x) :
    Real.arccos (x : ℝ) < (bHigh : ℝ) := by
  have hb0R : (0 : ℝ) < (bHigh : ℝ) := Rat.cast_pos.mpr hb0
  have hcos_lt_x : Real.cos (bHigh : ℝ) < (x : ℝ) := by
    calc Real.cos (bHigh : ℝ) < cosUpperR (bHigh : ℝ) := cos_lt_cosUpperR ⟨hb0R, hbPi⟩
      _ = (cosUpperQ bHigh : ℝ) := (cast_cosUpperQ bHigh).symm
      _ < (x : ℝ) := Rat.cast_lt.mpr hx
  by_cases hx1 : 1 ≤ (x : ℝ)
  · rw [Real.arccos_of_one_le hx1]
    exact hb0R
  · push Not at hx1
    have hcos_nn : 0 ≤ Real.cos (bHigh : ℝ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hbPi⟩
    have hbh_eq : Real.arccos (Real.cos (bHigh : ℝ)) = (bHigh : ℝ) :=
      Real.arccos_cos hb0R.le (by linarith [Real.pi_pos])
    rw [← hbh_eq]
    exact Real.arccos_lt_arccos (by linarith) hcos_lt_x hx1.le

/-- Two-sided verified rational `Real.arccos` enclosure on `(0, π / 2]`: if `bLow` and `bHigh`
lie in `ℚ ∩ (0, π / 2]` with `cosUpperQ bHigh < x` and `x < cosLowerQ bLow`, then
`(bLow : ℝ) < Real.arccos (x : ℝ) < (bHigh : ℝ)`. -/
theorem arccos_mem_Ioo_of_cosUpperQ_lt_of_lt_cosLowerQ {bLow bHigh x : ℚ}
    (hbLow0 : 0 < bLow) (hbLowPi : (bLow : ℝ) ≤ Real.pi / 2)
    (hbHigh0 : 0 < bHigh) (hbHighPi : (bHigh : ℝ) ≤ Real.pi / 2)
    (hHigh : cosUpperQ bHigh < x) (hLow : x < cosLowerQ bLow) :
    (bLow : ℝ) < Real.arccos (x : ℝ) ∧ Real.arccos (x : ℝ) < (bHigh : ℝ) :=
  ⟨lt_arccos_of_lt_cosLowerQ hbLow0 hbLowPi hLow,
    arccos_lt_of_cosUpperQ_lt hbHigh0 hbHighPi hHigh⟩

/-- Bracketed two-sided verified rational `Real.arccos` enclosure: if `0 < bLow`,
`bLow ≤ bHigh`, `(bHigh : ℝ) ≤ Real.pi / 2`, `cosUpperQ bHigh < x`, and `x < cosLowerQ bLow`,
then `(bLow : ℝ) < Real.arccos (x : ℝ) < (bHigh : ℝ)`. -/
theorem arccos_mem_Ioo_of_le_of_cosUpperQ_lt_of_lt_cosLowerQ {bLow bHigh x : ℚ}
    (hbLow0 : 0 < bLow) (hle : bLow ≤ bHigh) (hbHighPi : (bHigh : ℝ) ≤ Real.pi / 2)
    (hHigh : cosUpperQ bHigh < x) (hLow : x < cosLowerQ bLow) :
    (bLow : ℝ) < Real.arccos (x : ℝ) ∧ Real.arccos (x : ℝ) < (bHigh : ℝ) :=
  arccos_mem_Ioo_of_cosUpperQ_lt_of_lt_cosLowerQ hbLow0
    ((Rat.cast_le.mpr hle).trans hbHighPi) (hbLow0.trans_le hle) hbHighPi hHigh hLow

/-- Certified rational lower bound `333 / 106 = 3 * (111 / 106)` for `Real.pi`, constructed via
`3 * Real.arccos (1 / 2)` and `cosLowerQ`. -/
def piLowerQ : ℚ := 3 * (111 / 106)

/-- Unfolding formula for `piLowerQ`. -/
lemma piLowerQ_def : piLowerQ = 3 * (111 / 106) := rfl

/-- Certified rational upper bound `355 / 113 = 3 * (355 / 339)` for `Real.pi`, constructed via
`3 * Real.arccos (1 / 2)` and `cosUpperQ`. -/
def piUpperQ : ℚ := 3 * (355 / 339)

/-- Unfolding formula for `piUpperQ`. -/
lemma piUpperQ_def : piUpperQ = 3 * (355 / 339) := rfl

private lemma arccos_one_half_eq_pi_div_three : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
  rw [← Real.cos_pi_div_three]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

/-- Strict certified lower bound `(piLowerQ : ℝ) < Real.pi`. -/
theorem piLowerQ_lt_pi : (piLowerQ : ℝ) < Real.pi := by
  have harc : ((111 / 106 : ℚ) : ℝ) < Real.arccos ((1 / 2 : ℚ) : ℝ) :=
    lt_arccos_of_lt_cosLowerQ (by norm_num) (by push_cast; linarith [Real.pi_gt_three])
      (by rw [cosLowerQ_def]; norm_num [Finset.sum_range_succ])
  push_cast at harc; rw [arccos_one_half_eq_pi_div_three] at harc
  rw [piLowerQ_def]; push_cast; linarith

/-- Strict certified upper bound `Real.pi < (piUpperQ : ℝ)`. -/
theorem pi_lt_piUpperQ : Real.pi < (piUpperQ : ℝ) := by
  have harc : Real.arccos ((1 / 2 : ℚ) : ℝ) < ((355 / 339 : ℚ) : ℝ) :=
    arccos_lt_of_cosUpperQ_lt (by norm_num) (by push_cast; linarith [Real.pi_gt_three])
      (by rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ])
  push_cast at harc; rw [arccos_one_half_eq_pi_div_three] at harc
  rw [piUpperQ_def]; push_cast; linarith

/-! ### Monotone interval-stepping lemmas -/

/-- **Interval-stepping lemma**: if `P : ℝ → ℕ` is monotone, `0 ≤ lam0`, and
`e0 = (P lam0 : ℝ) - lam0 ^ 2 / 4 > 0`, then `delta0 = √(lam0 ^ 2 + 4 * e0) - lam0 > 0`,
`lam0 + delta0 = √(lam0 ^ 2 + 4 * e0)`, and `lam ^ 2 / 4 < (P lam : ℝ)` for every
`lam ∈ Set.Ico lam0 (lam0 + delta0)`. -/
theorem step_interval_gt_sq_div_four {P : ℝ → ℕ} (hmono : Monotone P) {lam0 : ℝ}
    (hlam0 : 0 ≤ lam0) (he0 : 0 < (P lam0 : ℝ) - lam0 ^ 2 / 4) :
    let e0 : ℝ := (P lam0 : ℝ) - lam0 ^ 2 / 4
    let delta0 : ℝ := Real.sqrt (lam0 ^ 2 + 4 * e0) - lam0
    0 < delta0 ∧ lam0 + delta0 = Real.sqrt (lam0 ^ 2 + 4 * e0) ∧
      ∀ lam ∈ Ico lam0 (lam0 + delta0), lam ^ 2 / 4 < (P lam : ℝ) := by
  intro e0 delta0
  have hrad_eq : lam0 ^ 2 + 4 * e0 = 4 * (P lam0 : ℝ) := by dsimp [e0]; ring
  have hlt_sqrt : lam0 < Real.sqrt (lam0 ^ 2 + 4 * e0) := by
    conv_lhs => rw [← Real.sqrt_sq hlam0]
    exact Real.sqrt_lt_sqrt (sq_nonneg lam0) (by linarith)
  have hsum : lam0 + delta0 = Real.sqrt (lam0 ^ 2 + 4 * e0) := add_sub_cancel lam0 _
  refine ⟨sub_pos.mpr hlt_sqrt, hsum, fun lam hlam ↦ ?_⟩
  rw [hsum] at hlam
  have hlam_nn : 0 ≤ lam := hlam0.trans hlam.1
  have hsq : lam ^ 2 < lam0 ^ 2 + 4 * e0 := by
    have h1 := mul_self_lt_mul_self hlam_nn hlam.2
    rwa [← sq, ← sq, Real.sq_sqrt (by linarith [sq_nonneg lam0])] at h1
  have hP : (P lam0 : ℝ) ≤ (P lam : ℝ) := Nat.cast_le.mpr (hmono hlam.1)
  linarith

/-- Rational interval-stepping bound: if `P : ℝ → ℕ` is monotone, `0 ≤ lam0`, `pLow ≤ P lam0`,
and `lam1 ^ 2 ≤ lam0 ^ 2 + 4 * (pLow - lam0 ^ 2 / 4)`, then `lam ^ 2 / 4 < (P lam : ℝ)` for
every `lam ∈ Set.Ico (lam0 : ℝ) (lam1 : ℝ)`. -/
theorem rat_step_sq_div_four_lt {P : ℝ → ℕ} (hmono : Monotone P) {lam0 lam1 : ℚ}
    (hlam0 : 0 ≤ lam0) {pLow : ℕ} (hpLow : pLow ≤ P (lam0 : ℝ))
    (hstep : lam1 ^ 2 ≤ lam0 ^ 2 + 4 * ((pLow : ℚ) - lam0 ^ 2 / 4))
    {lam : ℝ} (hlam : lam ∈ Ico (lam0 : ℝ) (lam1 : ℝ)) :
    lam ^ 2 / 4 < (P lam : ℝ) := by
  have hlam0R : (0 : ℝ) ≤ (lam0 : ℝ) := Rat.cast_nonneg.mpr hlam0
  have hlam_nn : 0 ≤ lam := hlam0R.trans hlam.1
  have hsq_lt : lam ^ 2 < (lam1 : ℝ) ^ 2 := by
    simpa only [sq] using mul_self_lt_mul_self hlam_nn hlam.2
  have hstepR : (lam1 : ℝ) ^ 2 ≤ 4 * (pLow : ℝ) := by
    have hcast : (lam1 : ℝ) ^ 2 ≤ (lam0 : ℝ) ^ 2 + 4 * ((pLow : ℝ) - (lam0 : ℝ) ^ 2 / 4) := by
      exact_mod_cast hstep
    linarith
  have hpR : (pLow : ℝ) ≤ (P lam : ℝ) :=
    (Nat.cast_le.mpr hpLow).trans (Nat.cast_le.mpr (hmono hlam.1))
  linarith

/-- Full rational interval-stepping lemma: under `Monotone P`, `0 ≤ lam0 < lam1`,
`pLow ≤ P lam0`, and `lam1 ^ 2 ≤ lam0 ^ 2 + 4 * eLow` for `eLow = pLow - lam0 ^ 2 / 4`, the
rational margin `eLow` is strictly positive and `lam ^ 2 / 4 < (P lam : ℝ)` holds throughout
`Set.Ico (lam0 : ℝ) (lam1 : ℝ)`. -/
theorem rat_step_interval_gt_sq_div_four {P : ℝ → ℕ} (hmono : Monotone P) {lam0 lam1 : ℚ}
    (hlam0 : 0 ≤ lam0) (hlam01 : lam0 < lam1) {pLow : ℕ} (hpLow : pLow ≤ P (lam0 : ℝ))
    (hstep : lam1 ^ 2 ≤ lam0 ^ 2 + 4 * ((pLow : ℚ) - lam0 ^ 2 / 4)) :
    0 < (pLow : ℚ) - lam0 ^ 2 / 4 ∧
      ∀ lam ∈ Ico (lam0 : ℝ) (lam1 : ℝ), lam ^ 2 / 4 < (P lam : ℝ) := by
  have hsq : lam0 ^ 2 < lam1 ^ 2 := by
    simpa only [sq] using mul_self_lt_mul_self hlam0 hlam01
  exact ⟨by linarith, fun _ hlam ↦ rat_step_sq_div_four_lt hmono hlam0 hpLow hstep hlam⟩

/-! ### Planar Neumann lattice sum, rational lower bound, and 13-step Table 1 certificate -/

/-- Planar Neumann phase lattice sum
$\mathcal{P}^{\mathrm{N}}_2(\lambda) = \lfloor \lambda / \pi + 3/4 \rfloor +
2 \sum_{m=1}^{\lfloor \lambda \rfloor} \lfloor (\sqrt{\lambda^2 - m^2} - m \arccos(m/\lambda))/\pi
+ 3/4 \rfloor$ (set to `0` for `lam < 0`). -/
def rawNeumannLatticeSum (lam : ℝ) : ℕ :=
  if lam < 0 then 0
  else ⌊lam / Real.pi + 3 / 4⌋₊ +
    2 * ∑ m ∈ Finset.Icc 1 ⌊lam⌋₊,
      ⌊(Real.sqrt (lam ^ 2 - (m : ℝ) ^ 2) - (m : ℝ) * Real.arccos ((m : ℝ) / lam)) /
        Real.pi + 3 / 4⌋₊

/-- Unfolding formula for `rawNeumannLatticeSum`. -/
lemma rawNeumannLatticeSum_def (lam : ℝ) :
    rawNeumannLatticeSum lam =
      if lam < 0 then 0
      else ⌊lam / Real.pi + 3 / 4⌋₊ +
        2 * ∑ m ∈ Finset.Icc 1 ⌊lam⌋₊,
          ⌊(Real.sqrt (lam ^ 2 - (m : ℝ) ^ 2) - (m : ℝ) * Real.arccos ((m : ℝ) / lam)) /
            Real.pi + 3 / 4⌋₊ :=
  rfl

@[simp, grind =]
theorem rawNeumannLatticeSum_of_lt_zero {lam : ℝ} (hlam : lam < 0) :
    rawNeumannLatticeSum lam = 0 := by
  rw [rawNeumannLatticeSum_def, ite_eq_left_iff]
  exact fun h ↦ absurd hlam h

/-- Explicit formula for `rawNeumannLatticeSum` at nonnegative arguments `lam ≥ 0`. -/
theorem rawNeumannLatticeSum_of_nonneg {lam : ℝ} (hlam : 0 ≤ lam) :
    rawNeumannLatticeSum lam =
      ⌊lam / Real.pi + 3 / 4⌋₊ +
        2 * ∑ m ∈ Finset.Icc 1 ⌊lam⌋₊,
          ⌊(Real.sqrt (lam ^ 2 - (m : ℝ) ^ 2) - (m : ℝ) * Real.arccos ((m : ℝ) / lam)) /
            Real.pi + 3 / 4⌋₊ := by
  rw [rawNeumannLatticeSum_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_lt.mpr hlam)

@[simp, grind =]
theorem rawNeumannLatticeSum_zero : rawNeumannLatticeSum 0 = 0 := by
  rw [rawNeumannLatticeSum_of_nonneg le_rfl]
  have hf : ⌊(3 : ℝ) / 4⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  simp [hf]

/-- Representation of `rawNeumannLatticeSum` for `lam ≥ 0` in terms of `Real.realBesselPhase`. -/
theorem rawNeumannLatticeSum_eq_sum_realBesselPhase {lam : ℝ} (hlam : 0 ≤ lam) :
    rawNeumannLatticeSum lam =
      ⌊Real.realBesselPhase 0 lam / Real.pi + 3 / 4⌋₊ +
        2 * ∑ m ∈ Finset.Icc 1 ⌊lam⌋₊,
          ⌊Real.realBesselPhase (m : ℝ) lam / Real.pi + 3 / 4⌋₊ := by
  rw [rawNeumannLatticeSum_of_nonneg hlam, Real.realBesselPhase_zero_of_nonneg hlam]
  congr 2
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : (m : ℝ) ≤ lam :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le hlam)
  rw [Real.realBesselPhase_of_ge (Nat.cast_nonneg m) hm_le]

/-- Global monotonicity of `rawNeumannLatticeSum` on `ℝ`. -/
theorem monotone_rawNeumannLatticeSum : Monotone rawNeumannLatticeSum := by
  intro x y hxy
  by_cases hx : x < 0
  · rw [rawNeumannLatticeSum_of_lt_zero hx]
    exact Nat.zero_le _
  · have hx0 : 0 ≤ x := not_lt.mp hx
    have hy0 : 0 ≤ y := hx0.trans hxy
    rw [rawNeumannLatticeSum_eq_sum_realBesselPhase hx0,
      rawNeumannLatticeSum_eq_sum_realBesselPhase hy0]
    have h0 : ⌊Real.realBesselPhase 0 x / Real.pi + 3 / 4⌋₊ ≤
        ⌊Real.realBesselPhase 0 y / Real.pi + 3 / 4⌋₊ :=
      Nat.floor_mono (add_le_add_left
        (div_le_div_of_nonneg_right (Real.monotone_realBesselPhase 0 hxy) Real.pi_pos.le) _)
    have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊y⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)
    have hsum : (∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
          ⌊Real.realBesselPhase (m : ℝ) x / Real.pi + 3 / 4⌋₊) ≤
        ∑ m ∈ Finset.Icc 1 ⌊y⌋₊,
          ⌊Real.realBesselPhase (m : ℝ) y / Real.pi + 3 / 4⌋₊ := by
      calc (∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
            ⌊Real.realBesselPhase (m : ℝ) x / Real.pi + 3 / 4⌋₊)
          ≤ ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
            ⌊Real.realBesselPhase (m : ℝ) y / Real.pi + 3 / 4⌋₊ :=
            Finset.sum_le_sum fun m _ ↦ Nat.floor_mono (add_le_add_left
              (div_le_div_of_nonneg_right (Real.monotone_realBesselPhase (m : ℝ) hxy)
                Real.pi_pos.le) _)
        _ ≤ ∑ m ∈ Finset.Icc 1 ⌊y⌋₊,
            ⌊Real.realBesselPhase (m : ℝ) y / Real.pi + 3 / 4⌋₊ :=
            Finset.sum_le_sum_of_subset hsub
    exact Nat.add_le_add h0 (Nat.mul_le_mul_left 2 hsum)

/-- Exact rational lower-bound formula
$\underline{G}_\lambda(z) = (\underline{\sqrt{\lambda^2 - z^2}} - z\,\overline{\arccos}(z/\lambda))
/ \overline{\pi}$ for the planar Bessel phase divided by `π`. -/
def underlineG (piHigh sqrtLow arccosHigh z : ℚ) : ℚ :=
  (sqrtLow - z * arccosHigh) / piHigh

/-- Unfolding formula for `underlineG`. -/
lemma underlineG_def (piHigh sqrtLow arccosHigh z : ℚ) :
    underlineG piHigh sqrtLow arccosHigh z = (sqrtLow - z * arccosHigh) / piHigh :=
  rfl

@[simp, grind =]
theorem underlineG_zero_right (piHigh sqrtLow arccosHigh : ℚ) :
    underlineG piHigh sqrtLow arccosHigh 0 = sqrtLow / piHigh := by
  simp [underlineG_def]

/-- Computable rational certificate predicate for a single summand index `m` at rational parameter
`lam`, verifying `w.1 ≤ √(lam^2 - m^2)` and (for `m ≥ 1`) `Real.arccos (m / lam) < w.2`. -/
def IsAbscissaTermCert (piLow lam : ℚ) (m : ℕ) (w : ℚ × ℚ) : Prop :=
  0 ≤ w.1 ∧ w.1 ^ 2 ≤ lam ^ 2 - (m : ℚ) ^ 2 ∧
    (m = 0 ∨ (0 < w.2 ∧ 2 * w.2 ≤ piLow ∧ cosUpperQ w.2 < (m : ℚ) / lam))

@[simp, grind =]
theorem isAbscissaTermCert_iff (piLow lam : ℚ) (m : ℕ) (w : ℚ × ℚ) :
    IsAbscissaTermCert piLow lam m w ↔
      0 ≤ w.1 ∧ w.1 ^ 2 ≤ lam ^ 2 - (m : ℚ) ^ 2 ∧
        (m = 0 ∨ (0 < w.2 ∧ 2 * w.2 ≤ piLow ∧ cosUpperQ w.2 < (m : ℚ) / lam)) :=
  Iff.rfl

/-- Decidability of `IsAbscissaTermCert` for pure-rational certificate evaluation. -/
instance instDecidableIsAbscissaTermCert (piLow lam : ℚ) (m : ℕ) (w : ℚ × ℚ) :
    Decidable (IsAbscissaTermCert piLow lam m w) := by
  unfold IsAbscissaTermCert; infer_instance

/-- Computable rational certificate predicate across all indices `m ∈ {0, ..., ⌊lam⌋₊}` at a
rational abscissa `lam`. -/
def IsAbscissaCert (piLow lam : ℚ) (approx : ℕ → ℚ × ℚ) : Prop :=
  ∀ m ∈ Finset.range (⌊lam⌋₊ + 1), IsAbscissaTermCert piLow lam m (approx m)

@[simp, grind =]
theorem isAbscissaCert_iff (piLow lam : ℚ) (approx : ℕ → ℚ × ℚ) :
    IsAbscissaCert piLow lam approx ↔
      ∀ m ∈ Finset.range (⌊lam⌋₊ + 1), IsAbscissaTermCert piLow lam m (approx m) := Iff.rfl

/-- Decidability of `IsAbscissaCert` for pure-rational certificate evaluation. -/
instance instDecidableIsAbscissaCert (piLow lam : ℚ) (approx : ℕ → ℚ × ℚ) :
    Decidable (IsAbscissaCert piLow lam approx) := by
  unfold IsAbscissaCert; infer_instance

/-- Rational lower-bound lattice sum
$\underline{\mathcal{P}}^{\mathrm{N}}_2(\lambda) = \lfloor \underline{G}_\lambda(0) + 3/4 \rfloor +
2 \sum_{m=1}^{\lfloor \lambda \rfloor} \lfloor \underline{G}_\lambda(m) + 3/4 \rfloor$. -/
def underlinePN2 (piHigh lam : ℚ) (approx : ℕ → ℚ × ℚ) : ℕ :=
  ⌊underlineG piHigh (approx 0).1 (approx 0).2 0 + 3 / 4⌋₊ +
    2 * ∑ m ∈ Finset.Icc 1 ⌊lam⌋₊,
      ⌊underlineG piHigh (approx m).1 (approx m).2 (m : ℚ) + 3 / 4⌋₊

/-- Unfolding formula for `underlinePN2`. -/
lemma underlinePN2_def (piHigh lam : ℚ) (approx : ℕ → ℚ × ℚ) :
    underlinePN2 piHigh lam approx =
      ⌊underlineG piHigh (approx 0).1 (approx 0).2 0 + 3 / 4⌋₊ +
        2 * ∑ m ∈ Finset.Icc 1 ⌊lam⌋₊,
          ⌊underlineG piHigh (approx m).1 (approx m).2 (m : ℚ) + 3 / 4⌋₊ := rfl

@[simp, grind =]
theorem underlinePN2_of_lt_one {piHigh lam : ℚ} (hlam : lam < 1) (approx : ℕ → ℚ × ℚ) :
    underlinePN2 piHigh lam approx =
      ⌊underlineG piHigh (approx 0).1 (approx 0).2 0 + 3 / 4⌋₊ := by
  rw [underlinePN2_def]
  have hf : ⌊lam⌋₊ = 0 := by
    by_cases h0 : lam < 0
    · exact Nat.floor_of_nonpos h0.le
    · exact Nat.floor_eq_zero.mpr hlam
  simp [hf]

/-- Non-vacuity witness: `IsAbscissaTermCert` is satisfiable on `ℚ × ℚ` at `lam = 3, m = 1`. -/
theorem exists_isAbscissaTermCert : ∃ w : ℚ × ℚ, IsAbscissaTermCert piLowerQ 3 1 w := by
  refine ⟨(5 / 2, 5 / 4), ?_⟩
  rw [isAbscissaTermCert_iff, piLowerQ_def, cosUpperQ_def]; norm_num [Finset.sum_range_succ]

/-- Non-tautology witness: `IsAbscissaTermCert` is refutable on `ℚ × ℚ` at `lam = 3, m = 1`. -/
theorem exists_not_isAbscissaTermCert : ∃ w : ℚ × ℚ, ¬ IsAbscissaTermCert piLowerQ 3 1 w := by
  refine ⟨(3, 0), ?_⟩; rw [isAbscissaTermCert_iff]; norm_num

/-- Non-vacuity witness: `IsAbscissaCert` is satisfiable at `lam = 3`. -/
theorem exists_isAbscissaCert : ∃ approx : ℕ → ℚ × ℚ, IsAbscissaCert piLowerQ 3 approx := by
  refine ⟨fun m ↦ ([(3, 0), (5 / 2, 5 / 4), (2, 1), (0, 1 / 5)] : List (ℚ × ℚ)).getD m (0, 1), ?_⟩
  rw [isAbscissaCert_iff]
  norm_num [Finset.sum_range_succ, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one,
    or_imp, forall_and, forall_eq, isAbscissaTermCert_iff, piLowerQ_def, cosUpperQ_def]

/-- Non-tautology witness: `IsAbscissaCert` is refutable at `lam = 3`. -/
theorem exists_not_isAbscissaCert : ∃ approx : ℕ → ℚ × ℚ, ¬ IsAbscissaCert piLowerQ 3 approx := by
  refine ⟨fun _ ↦ (-1, 0), ?_⟩
  rw [isAbscissaCert_iff]; intro h; have h0 := h 0 (by simp)
  rw [isAbscissaTermCert_iff] at h0; norm_num at h0

private lemma nat_floor_rat_le_real {q : ℚ} {r : ℝ} (hqr : (q : ℝ) ≤ r) :
    ⌊q⌋₊ ≤ ⌊r⌋₊ := by
  by_cases hq : 0 ≤ q
  · refine Nat.le_floor ?_
    exact (by exact_mod_cast Nat.floor_le hq : (⌊q⌋₊ : ℝ) ≤ (q : ℝ)).trans hqr
  · rw [Nat.floor_of_nonpos (not_le.mp hq).le]
    exact Nat.zero_le _

private lemma cast_floor_rat_eq (q : ℚ) : ⌊(q : ℝ)⌋₊ = ⌊q⌋₊ := by
  by_cases hq : 0 ≤ q
  · have hqR : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq
    refine le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.floor_lt hqR).mpr (by exact_mod_cast Nat.lt_floor_add_one q)))
      (nat_floor_rat_le_real le_rfl)
  · have hq' : q ≤ 0 := (not_le.mp hq).le
    rw [Nat.floor_of_nonpos hq', Nat.floor_of_nonpos (Rat.cast_nonpos.mpr hq')]

private lemma underlineG_le_realBesselPhase_div_pi {piLow piHigh lam : ℚ}
    (hpiLow : (piLow : ℝ) < Real.pi) (hpiHigh : Real.pi < (piHigh : ℝ)) (hlam : 0 < lam)
    {m : ℕ} (hm : m ≤ ⌊lam⌋₊) {w : ℚ × ℚ} (hw : IsAbscissaTermCert piLow lam m w) :
    (underlineG piHigh w.1 w.2 (m : ℚ) : ℝ) ≤
      Real.realBesselPhase (m : ℝ) (lam : ℝ) / Real.pi := by
  rcases hw with ⟨hw1_nn, hw1_sq, hm_or⟩
  have hlamR : (0 : ℝ) < (lam : ℝ) := Rat.cast_pos.mpr hlam
  have hm_le : (m : ℝ) ≤ (lam : ℝ) := by
    have hmQ : (m : ℚ) ≤ lam := (Nat.cast_le.mpr hm).trans (Nat.floor_le hlam.le)
    exact_mod_cast hmQ
  have hsqrt : (w.1 : ℝ) ≤ Real.sqrt ((lam : ℝ) ^ 2 - (m : ℝ) ^ 2) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hw1_sq)
  have hnum_le : (w.1 - (m : ℚ) * w.2 : ℝ) ≤ Real.realBesselPhase (m : ℝ) (lam : ℝ) := by
    rw [Real.realBesselPhase_of_ge (Nat.cast_nonneg m) hm_le]
    push_cast
    rcases hm_or with rfl | ⟨hw2_pos, hw2_pi, hw2_cos⟩
    · simp only [Nat.cast_zero, zero_mul, sub_zero, zero_pow (by omega : 2 ≠ 0)] at hsqrt ⊢
      exact hsqrt
    · have hw2_le_pi2 : (w.2 : ℝ) ≤ Real.pi / 2 := by
        have hcast : 2 * (w.2 : ℝ) ≤ (piLow : ℝ) := by exact_mod_cast hw2_pi
        linarith
      have harc : Real.arccos ((m : ℝ) / (lam : ℝ)) < (w.2 : ℝ) := by
        simpa using arccos_lt_of_cosUpperQ_lt hw2_pos hw2_le_pi2 hw2_cos
      have hm_mul : (m : ℝ) * Real.arccos ((m : ℝ) / (lam : ℝ)) ≤ (m : ℝ) * (w.2 : ℝ) :=
        mul_le_mul_of_nonneg_left harc.le (Nat.cast_nonneg m)
      linarith
  have hpiHigh_pos : (0 : ℝ) < (piHigh : ℝ) := Real.pi_pos.trans hpiHigh
  rw [underlineG_def]
  push_cast
  calc ((w.1 : ℝ) - (m : ℝ) * (w.2 : ℝ)) / (piHigh : ℝ)
      ≤ Real.realBesselPhase (m : ℝ) (lam : ℝ) / (piHigh : ℝ) :=
        div_le_div_of_nonneg_right (by simpa using hnum_le) hpiHigh_pos.le
    _ ≤ Real.realBesselPhase (m : ℝ) (lam : ℝ) / Real.pi :=
        div_le_div_of_nonneg_left (Real.realBesselPhase_nonneg _ _) Real.pi_pos hpiHigh.le

/-- **Soundness of the pure-rational lattice-sum certificate**: if `(piLow : ℝ) < Real.pi < piHigh`,
`0 < lam`, and `IsAbscissaCert piLow lam approx` holds, then
`underlinePN2 piHigh lam approx ≤ rawNeumannLatticeSum (lam : ℝ)`. -/
theorem underlinePN2_le_rawNeumannLatticeSum {piLow piHigh lam : ℚ}
    (hpiLow : (piLow : ℝ) < Real.pi) (hpiHigh : Real.pi < (piHigh : ℝ)) (hlam : 0 < lam)
    {approx : ℕ → ℚ × ℚ} (hcert : IsAbscissaCert piLow lam approx) :
    underlinePN2 piHigh lam approx ≤ rawNeumannLatticeSum (lam : ℝ) := by
  have hlamR : (0 : ℝ) ≤ (lam : ℝ) := (Rat.cast_pos.mpr hlam).le
  rw [underlinePN2_def, rawNeumannLatticeSum_eq_sum_realBesselPhase hlamR, cast_floor_rat_eq]
  have h0 : ⌊underlineG piHigh (approx 0).1 (approx 0).2 0 + 3 / 4⌋₊ ≤
      ⌊Real.realBesselPhase 0 (lam : ℝ) / Real.pi + 3 / 4⌋₊ := by
    refine nat_floor_rat_le_real ?_
    push_cast
    linarith [underlineG_le_realBesselPhase_div_pi hpiLow hpiHigh hlam (Nat.zero_le _)
      (hcert 0 (Finset.mem_range.mpr (Nat.succ_pos _)))]
  have hsum : (∑ m ∈ Finset.Icc 1 ⌊lam⌋₊,
        ⌊underlineG piHigh (approx m).1 (approx m).2 (m : ℚ) + 3 / 4⌋₊) ≤
      ∑ m ∈ Finset.Icc 1 ⌊lam⌋₊,
        ⌊Real.realBesselPhase (m : ℝ) (lam : ℝ) / Real.pi + 3 / 4⌋₊ := by
    refine Finset.sum_le_sum fun m hm ↦ nat_floor_rat_le_real ?_
    have hm_le : m ≤ ⌊lam⌋₊ := (Finset.mem_Icc.mp hm).2
    push_cast
    linarith [underlineG_le_realBesselPhase_div_pi hpiLow hpiHigh hlam hm_le
      (hcert m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le)))]
  exact Nat.add_le_add h0 (Nat.mul_le_mul_left 2 hsum)

/-- Sequence of 14 rational abscissas $\lambda_1, \dots, \lambda_{14}$ partitioning `[3, 495 / 34)`
into 13 certified intervals. -/
def table1Abscissa : Fin 14 → ℚ :=
  ![3, 45 / 13, 76 / 17, 164 / 29, 187 / 27, 8, 523 / 60, 374 / 39, 239 / 23, 181 / 16, 12,
    324 / 25, 217 / 16, 495 / 34]

/-- Unfolding formula for `table1Abscissa`. -/
lemma table1Abscissa_def :
    table1Abscissa = ![3, 45 / 13, 76 / 17, 164 / 29, 187 / 27, 8, 523 / 60, 374 / 39, 239 / 23,
      181 / 16, 12, 324 / 25, 217 / 16, 495 / 34] := rfl

/-- Certified rational margins
$\underline{e}(\lambda_i) = \underline{\mathcal{P}}^{\mathrm{N}}_2(\lambda_i) - \lambda_i^2 / 4$
across the 13 interval steps. -/
def table1Margin : Fin 13 → ℚ :=
  ![3 / 4, 1355 / 676, 868 / 289, 3368 / 841, 11687 / 2916, 3, 57671 / 14400, 6098 / 1521,
    10591 / 2116, 4103 / 1024, 6, 2506 / 625, 7183 / 1024]

/-- Unfolding formula for `table1Margin`. -/
lemma table1Margin_def :
    table1Margin = ![3 / 4, 1355 / 676, 868 / 289, 3368 / 841, 11687 / 2916, 3, 57671 / 14400,
      6098 / 1521, 10591 / 2116, 4103 / 1024, 6, 2506 / 625, 7183 / 1024] := rfl

/-- Certified rational step lengths $\underline{\delta}(\lambda_i) = \lambda_{i+1} - \lambda_i$
across the 13 interval steps. -/
def table1Step : Fin 13 → ℚ :=
  ![6 / 13, 223 / 221, 584 / 493, 995 / 783, 29 / 27, 43 / 60, 227 / 260, 719 / 897, 339 / 368,
    11 / 16, 24 / 25, 241 / 400, 271 / 272]

/-- Unfolding formula for `table1Step`. -/
lemma table1Step_def :
    table1Step = ![6 / 13, 223 / 221, 584 / 493, 995 / 783, 29 / 27, 43 / 60, 227 / 260,
      719 / 897, 339 / 368, 11 / 16, 24 / 25, 241 / 400, 271 / 272] := rfl

@[simp, grind =]
theorem table1Abscissa_zero : table1Abscissa 0 = 3 := rfl

@[simp, grind =]
theorem table1Abscissa_last : table1Abscissa (Fin.last 13) = 495 / 34 := rfl

/-- Explicit list of rational `(sqrtLow, arccosHigh)` pairs for `m = 0, ..., ⌊λ_i⌋₊` at each of the
13 certified abscissas `table1Abscissa i.castSucc`. -/
def table1WitnessRow (i : Fin 13) : List (ℚ × ℚ) :=
  match i.val with
  | 0 => [(3, 0), (5 / 2, 5 / 4), (2, 1), (0, 1 / 5)]
  | 1 => [(45 / 13, 0), (3, 4 / 3), (14 / 5, 1), (1, 3 / 5)]
  | 2 => [(76 / 17, 0), (4, 7 / 5), (7 / 2, 6 / 5), (53 / 16, 16 / 19), (1, 1 / 2)]
  | 3 => [(164 / 29, 0), (11 / 2, 7 / 5), (5, 5 / 4), (9 / 2, 6 / 5), (55 / 14, 11 / 14),
      (2, 1 / 2)]
  | 4 => [(187 / 27, 0), (6, 3 / 2), (33 / 5, 4 / 3), (6, 6 / 5), (5, 1), (19 / 4, 7 / 9),
      (3, 3 / 5)]
  | 5 => [(8, 0), (7, 3 / 2), (7, 4 / 3), (7, 6 / 5), (6, 6 / 5), (6, 1), (37 / 7, 3 / 4),
      (3, 3 / 5), (0, 1 / 5)]
  | 6 => [(523 / 60, 0), (43 / 5, 3 / 2), (8, 7 / 5), (8, 5 / 4), (7, 6 / 5), (7, 1),
      (6, 5 / 6), (5, 2 / 3), (3, 1 / 2)]
  | 7 => [(374 / 39, 0), (9, 3 / 2), (9, 7 / 5), (9, 4 / 3), (17 / 2, 8 / 7), (8, 6 / 5),
      (7, 1), (13 / 2, 4 / 5), (5, 3 / 5), (3, 2 / 5)]
  | 8 => [(239 / 23, 0), (10, 3 / 2), (10, 7 / 5), (9, 4 / 3), (9, 6 / 5), (9, 6 / 5),
      (8, 1), (7, 5 / 6), (13 / 2, 7 / 10), (5, 3 / 5), (2, 1 / 3)]
  | 9 => [(181 / 16, 0), (11, 3 / 2), (11, 7 / 5), (10, 4 / 3), (10, 5 / 4), (10, 6 / 5),
      (9, 6 / 5), (8, 1), (15 / 2, 4 / 5), (34 / 5, 2 / 3), (5, 1 / 2), (2, 1 / 4)]
  | 10 => [(12, 0), (47 / 4, 3 / 2), (11, 3 / 2), (23 / 2, 4 / 3), (11, 5 / 4), (10, 6 / 5),
      (31 / 3, 21 / 20), (9, 1), (44 / 5, 1), (23 / 3, 3 / 4), (6, 3 / 5), (4, 1 / 2),
      (0, 1 / 10)]
  | 11 => [(324 / 25, 0), (12, 3 / 2), (12, 3 / 2), (12, 7 / 5), (49 / 4, 9 / 7), (11, 6 / 5),
      (34 / 3, 6 / 5), (10, 6 / 5), (10, 1), (9, 5 / 6), (8, 7 / 10), (6, 3 / 5), (4, 2 / 5)]
  | _ => [(217 / 16, 0), (13, 3 / 2), (40 / 3, 3 / 2), (13, 7 / 5), (25 / 2, 4 / 3),
      (12, 6 / 5), (12, 6 / 5), (23 / 2, 21 / 20), (10, 1), (10, 1), (9, 3 / 4),
      (23 / 3, 5 / 8), (6, 1 / 2), (3, 1 / 3)]

/-- Unfolding formula for `table1WitnessRow`. -/
theorem table1WitnessRow_def (i : Fin 13) :
    table1WitnessRow i =
      match i.val with
      | 0 => [(3, 0), (5 / 2, 5 / 4), (2, 1), (0, 1 / 5)]
      | 1 => [(45 / 13, 0), (3, 4 / 3), (14 / 5, 1), (1, 3 / 5)]
      | 2 => [(76 / 17, 0), (4, 7 / 5), (7 / 2, 6 / 5), (53 / 16, 16 / 19), (1, 1 / 2)]
      | 3 => [(164 / 29, 0), (11 / 2, 7 / 5), (5, 5 / 4), (9 / 2, 6 / 5), (55 / 14, 11 / 14),
          (2, 1 / 2)]
      | 4 => [(187 / 27, 0), (6, 3 / 2), (33 / 5, 4 / 3), (6, 6 / 5), (5, 1), (19 / 4, 7 / 9),
          (3, 3 / 5)]
      | 5 => [(8, 0), (7, 3 / 2), (7, 4 / 3), (7, 6 / 5), (6, 6 / 5), (6, 1), (37 / 7, 3 / 4),
          (3, 3 / 5), (0, 1 / 5)]
      | 6 => [(523 / 60, 0), (43 / 5, 3 / 2), (8, 7 / 5), (8, 5 / 4), (7, 6 / 5), (7, 1),
          (6, 5 / 6), (5, 2 / 3), (3, 1 / 2)]
      | 7 => [(374 / 39, 0), (9, 3 / 2), (9, 7 / 5), (9, 4 / 3), (17 / 2, 8 / 7), (8, 6 / 5),
          (7, 1), (13 / 2, 4 / 5), (5, 3 / 5), (3, 2 / 5)]
      | 8 => [(239 / 23, 0), (10, 3 / 2), (10, 7 / 5), (9, 4 / 3), (9, 6 / 5), (9, 6 / 5),
          (8, 1), (7, 5 / 6), (13 / 2, 7 / 10), (5, 3 / 5), (2, 1 / 3)]
      | 9 => [(181 / 16, 0), (11, 3 / 2), (11, 7 / 5), (10, 4 / 3), (10, 5 / 4), (10, 6 / 5),
          (9, 6 / 5), (8, 1), (15 / 2, 4 / 5), (34 / 5, 2 / 3), (5, 1 / 2), (2, 1 / 4)]
      | 10 => [(12, 0), (47 / 4, 3 / 2), (11, 3 / 2), (23 / 2, 4 / 3), (11, 5 / 4), (10, 6 / 5),
          (31 / 3, 21 / 20), (9, 1), (44 / 5, 1), (23 / 3, 3 / 4), (6, 3 / 5), (4, 1 / 2),
          (0, 1 / 10)]
      | 11 => [(324 / 25, 0), (12, 3 / 2), (12, 3 / 2), (12, 7 / 5), (49 / 4, 9 / 7), (11, 6 / 5),
          (34 / 3, 6 / 5), (10, 6 / 5), (10, 1), (9, 5 / 6), (8, 7 / 10), (6, 3 / 5), (4, 2 / 5)]
      | _ => [(217 / 16, 0), (13, 3 / 2), (40 / 3, 3 / 2), (13, 7 / 5), (25 / 2, 4 / 3),
          (12, 6 / 5), (12, 6 / 5), (23 / 2, 21 / 20), (10, 1), (10, 1), (9, 3 / 4),
          (23 / 3, 5 / 8), (6, 1 / 2), (3, 1 / 3)] := rfl

@[simp, grind =]
theorem table1WitnessRow_zero :
    table1WitnessRow 0 = [(3, 0), (5 / 2, 5 / 4), (2, 1), (0, 1 / 5)] := rfl

/-- Explicit rational `(sqrtLow, arccosHigh)` witness lookup function for each of the 13 steps,
achieving the exact integer lower bound $\lambda_i^2 / 4 + \underline{e}(\lambda_i)$. -/
def table1Witness (i : Fin 13) (m : ℕ) : ℚ × ℚ :=
  (table1WitnessRow i).getD m (0, 1)

/-- Unfolding formula for `table1Witness`. -/
lemma table1Witness_def (i : Fin 13) (m : ℕ) :
    table1Witness i m = (table1WitnessRow i).getD m (0, 1) := rfl

@[simp, grind =]
theorem table1Witness_zero_zero : table1Witness 0 0 = (3, 0) := rfl

private lemma cosUpperQ_w0 : cosUpperQ (1 / 10) = 68086941024976969543 / 68428800000000000000 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w1 : cosUpperQ (1 / 5) = 16373237266060243 / 16706250000000000 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w2 : cosUpperQ (1 / 4) = 1112354826919927 / 1148044758220800 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w3 : cosUpperQ (1 / 3) = 34364181371539 / 36365869900800 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w4 : cosUpperQ (2 / 5) = 105187818962329 / 114202880859375 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w5 : cosUpperQ (1 / 2) = 245972670919 / 280284364800 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w6 : cosUpperQ (3 / 5) = 56741823525041 / 68750000000000 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w7 : cosUpperQ (5 / 8) = 152538637673819647 / 188095653186895872 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w8 : cosUpperQ (2 / 3) = 27909642463 / 35513544825 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w9 : cosUpperQ (7 / 10) = 52337233065258114343 / 68428800000000000000 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w10 : cosUpperQ (3 / 4) = 24197864172491 / 33071248179200 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w11 : cosUpperQ (7 / 9) = 13769508500351520979 / 19326314265951052800 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w12 :
    cosUpperQ (11 / 14) = 1745132375776523821859 / 2468770430729689497600 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w13 : cosUpperQ (4 / 5) = 11366559045937 / 16314697265625 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w14 : cosUpperQ (5 / 6) = 4006355957852047 / 5958184124547072 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w15 :
    cosUpperQ (16 / 19) = 689421956674319030671 / 1035333386266173461775 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w16 : cosUpperQ 1 = 258805669 / 479001600 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w17 :
    cosUpperQ (21 / 20) = 573915165051603134141 / 1153433600000000000000 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w18 : cosUpperQ (8 / 7) = 2686941051659071 / 6474608120447775 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w19 : cosUpperQ (6 / 5) = 24328218389 / 67138671875 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w20 : cosUpperQ (5 / 4) = 14480167423807 / 45921790328832 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w21 : cosUpperQ (9 / 7) = 7673232625926311 / 27283945330611200 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w22 : cosUpperQ (4 / 3) = 58478840887 / 248594813775 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w23 : cosUpperQ (7 / 5) = 2839513602198643 / 16706250000000000 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]
private lemma cosUpperQ_w24 : cosUpperQ (3 / 2) = 81590669 / 1153433600 := by
  rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ]

private def Table1StepProp (i : Fin 13) : Prop :=
  0 < table1Abscissa i.castSucc ∧
    table1Abscissa i.succ = table1Abscissa i.castSucc + table1Step i ∧
    0 < table1Step i ∧
    (underlinePN2 piUpperQ (table1Abscissa i.castSucc) (table1Witness i) : ℚ) -
      (table1Abscissa i.castSucc) ^ 2 / 4 = table1Margin i ∧
    (table1Abscissa i.succ) ^ 2 ≤
      (table1Abscissa i.castSucc) ^ 2 + 4 * table1Margin i ∧
    IsAbscissaCert piLowerQ (table1Abscissa i.castSucc) (table1Witness i)

private lemma table1_step_lo (i : Fin 7) : Table1StepProp ⟨i.1, by omega⟩ := by
  fin_cases i <;>
    norm_num [Table1StepProp, table1Abscissa_def, table1Margin_def, table1Step_def,
      table1Witness_def, table1WitnessRow_def, underlinePN2_def, underlineG_def,
      isAbscissaCert_iff, isAbscissaTermCert_iff, piLowerQ_def, piUpperQ_def,
      Finset.sum_Icc_succ_top, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one,
      or_imp, forall_and, forall_eq, cosUpperQ_w0, cosUpperQ_w1, cosUpperQ_w2, cosUpperQ_w3,
      cosUpperQ_w4, cosUpperQ_w5, cosUpperQ_w6, cosUpperQ_w7, cosUpperQ_w8, cosUpperQ_w9,
      cosUpperQ_w10, cosUpperQ_w11, cosUpperQ_w12, cosUpperQ_w13, cosUpperQ_w14, cosUpperQ_w15,
      cosUpperQ_w16, cosUpperQ_w17, cosUpperQ_w18, cosUpperQ_w19, cosUpperQ_w20, cosUpperQ_w21,
      cosUpperQ_w22, cosUpperQ_w23, cosUpperQ_w24]

private lemma table1_step_hi (i : Fin 6) : Table1StepProp ⟨i.1 + 7, by omega⟩ := by
  fin_cases i <;>
    norm_num [Table1StepProp, table1Abscissa_def, table1Margin_def, table1Step_def,
      table1Witness_def, table1WitnessRow_def, underlinePN2_def, underlineG_def,
      isAbscissaCert_iff, isAbscissaTermCert_iff, piLowerQ_def, piUpperQ_def,
      Finset.sum_Icc_succ_top, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one,
      or_imp, forall_and, forall_eq, cosUpperQ_w0, cosUpperQ_w1, cosUpperQ_w2, cosUpperQ_w3,
      cosUpperQ_w4, cosUpperQ_w5, cosUpperQ_w6, cosUpperQ_w7, cosUpperQ_w8, cosUpperQ_w9,
      cosUpperQ_w10, cosUpperQ_w11, cosUpperQ_w12, cosUpperQ_w13, cosUpperQ_w14, cosUpperQ_w15,
      cosUpperQ_w16, cosUpperQ_w17, cosUpperQ_w18, cosUpperQ_w19, cosUpperQ_w20, cosUpperQ_w21,
      cosUpperQ_w22, cosUpperQ_w23, cosUpperQ_w24]

private lemma table1_step_cert (i : Fin 13) : Table1StepProp i := by
  rcases Nat.lt_or_ge i.1 7 with h | h
  · exact table1_step_lo ⟨i.1, h⟩
  · let j : Fin 6 := ⟨i.1 - 7, by omega⟩
    have hj : (⟨j.1 + 7, by omega⟩ : Fin 13) = i := Fin.ext (by simp [j]; omega)
    rw [← hj]
    exact table1_step_hi j

/-- Every witness row `table1Witness i` (`i : Fin 13`) satisfies the pure-rational certificate
`IsAbscissaCert piLowerQ (table1Abscissa i.castSucc) (table1Witness i)`. -/
theorem isAbscissaCert_table1Witness (i : Fin 13) :
    IsAbscissaCert piLowerQ (table1Abscissa i.castSucc) (table1Witness i) :=
  (table1_step_cert i).2.2.2.2.2

/-- Every certified rational sum
`underlinePN2 piUpperQ (table1Abscissa i.castSucc) (table1Witness i)` achieves the exact margin
`table1Margin i` above `(table1Abscissa i.castSucc) ^ 2 / 4`. -/
theorem underlinePN2_table1Witness_margin (i : Fin 13) :
    (underlinePN2 piUpperQ (table1Abscissa i.castSucc) (table1Witness i) : ℚ) -
      (table1Abscissa i.castSucc) ^ 2 / 4 = table1Margin i :=
  (table1_step_cert i).2.2.2.1

private lemma forall_mem_Ico_of_nat_chain (a : ℕ → ℝ) {Q : ℝ → Prop} :
    ∀ n : ℕ, (∀ i, i < n → ∀ x ∈ Ico (a i) (a (i + 1)), Q x) →
      ∀ x ∈ Ico (a 0) (a n), Q x
  | 0, _, _, hx => False.elim (lt_irrefl _ (hx.1.trans_lt hx.2))
  | n + 1, hstep, x, hx => by
    by_cases hmid : x < a n
    · exact forall_mem_Ico_of_nat_chain a n
        (fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi)) x ⟨hx.1, hmid⟩
    · exact hstep n (Nat.lt_succ_self n) x ⟨not_lt.mp hmid, hx.2⟩

/-- **Certified planar Neumann lattice bound on `[3, 495 / 34)`**: for all
`lam ∈ Set.Ico 3 (495 / 34)`, `lam ^ 2 / 4 < (rawNeumannLatticeSum lam : ℝ)`. -/
theorem sq_div_four_lt_rawNeumannLatticeSum_of_mem_Ico {lam : ℝ}
    (hlam : lam ∈ Ico (3 : ℝ) (495 / 34 : ℝ)) :
    lam ^ 2 / 4 < (rawNeumannLatticeSum lam : ℝ) := by
  let a : ℕ → ℝ := fun k ↦ (table1Abscissa ⟨min k 13, by omega⟩ : ℝ)
  have hchain : ∀ x ∈ Ico (a 0) (a 13), x ^ 2 / 4 < (rawNeumannLatticeSum x : ℝ) := by
    refine forall_mem_Ico_of_nat_chain a 13 fun k hk x hx ↦ ?_
    let i : Fin 13 := ⟨k, hk⟩
    have ha0 : a k = (table1Abscissa i.castSucc : ℝ) := by
      dsimp [a, i]
      congr 2
      ext
      exact Nat.min_eq_left hk.le
    have ha1 : a (k + 1) = (table1Abscissa i.succ : ℝ) := by
      dsimp [a, i]
      congr 2
      ext
      exact Nat.min_eq_left hk
    rw [ha0, ha1] at hx
    obtain ⟨hpos, _, _, hmargin, hsq, hcert⟩ := table1_step_cert i
    have hpLow : underlinePN2 piUpperQ (table1Abscissa i.castSucc) (table1Witness i) ≤
        rawNeumannLatticeSum (table1Abscissa i.castSucc : ℝ) :=
      underlinePN2_le_rawNeumannLatticeSum piLowerQ_lt_pi pi_lt_piUpperQ hpos hcert
    exact rat_step_sq_div_four_lt monotone_rawNeumannLatticeSum hpos.le hpLow
      (by rwa [hmargin]) hx
  have ha_zero : a 0 = (3 : ℝ) := by norm_num [a, table1Abscissa_def]
  have ha_last : a 13 = (495 / 34 : ℝ) := by norm_num [a, table1Abscissa_def]
  rw [ha_zero, ha_last] at hchain
  exact hchain lam hlam

/-- **Certified planar Neumann lattice bound on `[3, 14]`**: for all `lam ∈ Set.Icc 3 14`,
`lam ^ 2 / 4 < (rawNeumannLatticeSum lam : ℝ)`. -/
theorem sq_div_four_lt_rawNeumannLatticeSum_of_mem_Icc {lam : ℝ}
    (hlam : lam ∈ Icc (3 : ℝ) (14 : ℝ)) :
    lam ^ 2 / 4 < (rawNeumannLatticeSum lam : ℝ) :=
  sq_div_four_lt_rawNeumannLatticeSum_of_mem_Ico ⟨hlam.1, hlam.2.trans_lt (by norm_num)⟩

/-! ### Auxiliary verified rational enclosures -/

/-- Strict lower bound `3 < 2 * √3`. -/
theorem three_lt_two_mul_sqrt_three : (3 : ℝ) < 2 * Real.sqrt 3 := by
  have hsq : (3 : ℝ) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

/-- Strict positivity `0 < 3 * π - 8` of the denominator of $\Lambda_1 = 6\pi / (3\pi - 8)$. -/
theorem three_mul_pi_sub_eight_pos : (0 : ℝ) < 3 * Real.pi - 8 := by
  have hpi := piLowerQ_lt_pi; rw [piLowerQ_def] at hpi; push_cast at hpi; linarith

/-- Strict upper bound `6 * π / (3 * π - 8) < 14` ($\Lambda_1 < 14$). -/
theorem Lambda1_lt_fourteen : 6 * Real.pi / (3 * Real.pi - 8) < (14 : ℝ) := by
  rw [div_lt_iff₀ three_mul_pi_sub_eight_pos]
  have hpi := piLowerQ_lt_pi; rw [piLowerQ_def] at hpi; push_cast at hpi; linarith

/-- Strict upper bound `6 * π / (3 * π - 8) < 495 / 34` ($\Lambda_1 < \lambda_{14}$). -/
theorem Lambda1_lt_495_div_34 : 6 * Real.pi / (3 * Real.pi - 8) < (495 / 34 : ℝ) :=
  Lambda1_lt_fourteen.trans (by norm_num)

/-- Verified rational enclosure `0 < √11 - 5 * arccos(5 / 6)` and
`(3 * π / 2) / (√11 - 5 * arccos(5 / 6)) < 6 * π / (3 * π - 8)` ($r_1(\arccos(5/6)) < \Lambda_1$).
-/
theorem r1_arccos_five_sixths_lt_Lambda1 :
    0 < Real.sqrt 11 - 5 * Real.arccos (5 / 6) ∧
      (3 * Real.pi / 2) / (Real.sqrt 11 - 5 * Real.arccos (5 / 6)) <
        6 * Real.pi / (3 * Real.pi - 8) := by
  have hsqrt11 : (33 / 10 : ℝ) ≤ Real.sqrt 11 := Real.le_sqrt_of_sq_le (by norm_num)
  have harc56 : Real.arccos (5 / 6 : ℝ) < (10 / 17 : ℝ) := by
    have h := arccos_lt_of_cosUpperQ_lt (bHigh := 10 / 17) (x := 5 / 6) (by norm_num)
      (by push_cast; linarith [Real.pi_gt_three])
      (by rw [cosUpperQ_def]; norm_num [Finset.sum_range_succ])
    simpa using h
  have hden_gt : (61 / 170 : ℝ) < Real.sqrt 11 - 5 * Real.arccos (5 / 6) := by linarith
  have hden_pos : 0 < Real.sqrt 11 - 5 * Real.arccos (5 / 6) := by linarith
  refine ⟨hden_pos, ?_⟩
  rw [div_lt_div_iff₀ hden_pos three_mul_pi_sub_eight_pos]
  have hpi_up := pi_lt_piUpperQ; rw [piUpperQ_def] at hpi_up; push_cast at hpi_up
  have hnum_lt : 3 * Real.pi - 8 < 4 * (Real.sqrt 11 - 5 * Real.arccos (5 / 6)) := by linarith
  nlinarith [Real.pi_pos]

/-- Verified rational enclosure `0 < 6 * √3 - 2 * π` and
`(3 * π) / (6 * √3 - 2 * π) < 2 * √3` ($r_1(\pi / 3) < 2\sqrt{3}$). -/
theorem r1_pi_div_three_lt_two_mul_sqrt_three :
    0 < 6 * Real.sqrt 3 - 2 * Real.pi ∧
      (3 * Real.pi) / (6 * Real.sqrt 3 - 2 * Real.pi) < 2 * Real.sqrt 3 := by
  have hsqrt3 : (5 / 3 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hpi_up := pi_lt_piUpperQ; rw [piUpperQ_def] at hpi_up; push_cast at hpi_up
  have hden_gt : (420 / 113 : ℝ) < 6 * Real.sqrt 3 - 2 * Real.pi := by linarith
  have hden_pos : 0 < 6 * Real.sqrt 3 - 2 * Real.pi := by linarith
  refine ⟨hden_pos, ?_⟩
  rw [div_lt_iff₀ hden_pos]
  nlinarith

end Papers.arxiv_2203_07696

end

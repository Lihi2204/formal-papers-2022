/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, P. Collet, S. Méléard,
   "Large population limit of the spectrum of killed birth-and-death processes",
   arXiv:2204.10748, https://arxiv.org/abs/2204.10748, DOI:
   https://doi.org/10.1016/j.jfa.2023.110092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Standing Assumptions, Rates, Measures, and Function Spaces

This module formalizes Section 1 and Section 2 (`\label{def-lambdaKnmuKn}`, `\label{def-S1}`,
`\label{def-S2}`, `\label{sec:assumptions}`, `\label{hipopo}`, `\label{potential}`) of
Chazottes–Collet–Méléard (arXiv:2204.10748):

* Regularized slopes at $0$, potential $H(x) = \int_{x_*}^x \log(d(s)/b(s))\,\mathrm{d}s$,
  and the standing assumptions structure `BirthDeathRates`;
* Analytic consequences of Section 2: attractiveness $b'(x_*) < d'(x_*)$ and $H''(x_*) > 0$,
  sub-exponential growth, local Taylor estimates at $0$ and $x_*$, and the three series properties
  (lines 501–504);
* Discrete birth/death rates $\lambda_n^{(K)}, \mu_n^{(K)}$, stationary weights $\pi_n^{(K)}$,
  effective potential $V_n(K)$, limit spectra $S_1, S_2$, and the merged asymptotic eigenvalue
  sequence $(\eta_n)_{n \ge 0}$;
* Canonical sequence and function spaces `l2Seq`, `l2Fun`, and weighted measure `piMeasure`.

## Main declarations

* `Papers.«arxiv-2204.10748».slope0`, `Papers.«arxiv-2204.10748».potentialH`,
  `Papers.«arxiv-2204.10748».BirthDeathRates`: Section 2 standing assumptions for birth and death
  rate functions.
* `Papers.«arxiv-2204.10748».BirthDeathRates.lambdaRate`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.muRate`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.piWeight`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.potentialV`: discrete $K$-scaled rates, weights, and
  potential.
* `Papers.«arxiv-2204.10748».BirthDeathRates.setS1`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.setS2`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.etaSeq`: limiting spectra and ordered union sequence.
* `Papers.«arxiv-2204.10748».l2Seq`, `Papers.«arxiv-2204.10748».l2Fun`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.piMeasure`: canonical Hilbert spaces
  $\ell^2(\mathbb{Z}_{>0}; \mathbb{C})$, $L^2(\mathbb{R}; \mathbb{C})$, and weight measure
  $\pi^{(K)}$.

## Source correspondence

* `\label{def-lambdaKnmuKn}`: `BirthDeathRates.lambdaRate`, `BirthDeathRates.muRate`.
* `\label{def-S1}`, `\label{def-S2}`: `BirthDeathRates.setS1`, `BirthDeathRates.setS2`,
  `BirthDeathRates.etaSeq`.
* `\label{sec:assumptions}`, `\label{hipopo}`: `BirthDeathRates`,
  `BirthDeathRates.not_summable_inv_lambda_mul_piWeight`, `BirthDeathRates.summable_piWeight`,
  `BirthDeathRates.summable_inv_lambda_mul_piWeight_mul_tsum_tail`.
* `\label{potential}`: `BirthDeathRates.potentialV`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2204_10748

section FunctionSpaces

/-- Discrete measurable space structure on `ℕ+`. -/
scoped instance instMeasurableSpacePNat : MeasurableSpace ℕ+ := ⊤

/-- Every subset of `ℕ+` is measurable. -/
scoped instance instDiscreteMeasurableSpacePNat : DiscreteMeasurableSpace ℕ+ := ⟨fun _ ↦ trivial⟩

/-- The sequence Hilbert space $\ell^2(\mathbb{Z}_{>0}; \mathbb{C})$. -/
abbrev l2Seq : Type := lp (fun _ : ℕ+ ↦ ℂ) 2

/-- The Lebesgue Hilbert space $L^2(\mathbb{R}; \mathbb{C})$. -/
abbrev l2Fun : Type := Lp ℂ 2 (volume : Measure ℝ)

end FunctionSpaces

section SlopeAndPotential

/-- The regularized ratio $f(x) / x$ on $\mathbb{R}$, extended at $0$ by its right derivative
`derivWithin f (Set.Ici 0) 0`. -/
def slope0 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then derivWithin f (Set.Ici 0) 0 else f x / x

lemma slope0_def (f : ℝ → ℝ) (x : ℝ) :
    slope0 f x = if x = 0 then derivWithin f (Set.Ici 0) 0 else f x / x := by rfl

@[simp, grind =]
lemma slope0_zero (f : ℝ → ℝ) : slope0 f 0 = derivWithin f (Set.Ici 0) 0 := by
  simp [slope0]

@[simp, grind =]
lemma slope0_of_ne_zero (f : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) : slope0 f x = f x / x := by
  simp [slope0, hx]

lemma mul_slope0_eq {f : ℝ → ℝ} (hf : f 0 = 0) (x : ℝ) : x * slope0 f x = f x := by
  by_cases hx : x = 0
  · subst hx; simp [hf]
  · simp [hx, mul_div_cancel₀]

/-- The potential $H(x) = \int_{x_*}^x \log \frac{\mathrm{slope}_0 d(s)}{\mathrm{slope}_0 b(s)}
\,\mathrm{d}s$ from Section 2. -/
def potentialH (b d : ℝ → ℝ) (xStar x : ℝ) : ℝ :=
  ∫ s in xStar..x, Real.log (slope0 d s / slope0 b s)

lemma potentialH_def (b d : ℝ → ℝ) (xStar x : ℝ) :
    potentialH b d xStar x = ∫ s in xStar..x, Real.log (slope0 d s / slope0 b s) := by rfl

end SlopeAndPotential

section Assumptions

/-- Standing assumptions from Section 2 (`sec:assumptions`) on the density-dependent birth and
death rate functions $b, d : \mathbb{R}_+ \to \mathbb{R}_+$ with unique positive equilibrium
$x_* > 0$. -/
@[ext]
structure BirthDeathRates where
  /-- Per-capita scaled birth rate $b : \mathbb{R} \to \mathbb{R}$. -/
  b : ℝ → ℝ
  /-- Per-capita scaled death rate $d : \mathbb{R} \to \mathbb{R}$. -/
  d : ℝ → ℝ
  /-- Unique positive equilibrium $x_* > 0$ of $b(x) = d(x)$. -/
  xStar : ℝ
  /-- Boundary extinction condition $b(0) = 0$. -/
  b_zero : b 0 = 0
  /-- Boundary extinction condition $d(0) = 0$. -/
  d_zero : d 0 = 0
  /-- Strict positivity of $x \mapsto b(x)/x$ on $\mathbb{R}_+ = [0, \infty)$. -/
  slope_b_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < slope0 b x
  /-- Strict positivity of $x \mapsto d(x)/x$ on $\mathbb{R}_+ = [0, \infty)$. -/
  slope_d_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < slope0 d x
  /-- First differentiability of $x \mapsto b(x)/x$ on $[0, \infty)$. -/
  slope_b_diff : DifferentiableOn ℝ (slope0 b) (Set.Ici 0)
  /-- Second differentiability of $x \mapsto b(x)/x$ on $[0, \infty)$. -/
  slope_b_diff2 : DifferentiableOn ℝ (derivWithin (slope0 b) (Set.Ici 0)) (Set.Ici 0)
  /-- First differentiability of $x \mapsto d(x)/x$ on $[0, \infty)$. -/
  slope_d_diff : DifferentiableOn ℝ (slope0 d) (Set.Ici 0)
  /-- Second differentiability of $x \mapsto d(x)/x$ on $[0, \infty)$. -/
  slope_d_diff2 : DifferentiableOn ℝ (derivWithin (slope0 d) (Set.Ici 0)) (Set.Ici 0)
  /-- Monotonicity of $x \mapsto b(x)/x$ on $[0, \infty)$. -/
  slope_b_mono : MonotoneOn (slope0 b) (Set.Ici 0)
  /-- Monotonicity of $x \mapsto d(x)/x$ on $[0, \infty)$. -/
  slope_d_mono : MonotoneOn (slope0 d) (Set.Ici 0)
  /-- Deaths prevail over births at large densities: $\lim_{x \to +\infty} b(x)/d(x) = 0$. -/
  tendsto_b_div_d : Tendsto (fun x ↦ b x / d x) atTop (𝓝 0)
  /-- Births prevail at low density: $d'(0) < b'(0)$. -/
  d_deriv0_lt_b_deriv0 : derivWithin d (Set.Ici 0) 0 < derivWithin b (Set.Ici 0) 0
  /-- Positivity of the fixed point $x_*$. -/
  xStar_pos : 0 < xStar
  /-- Equilibrium condition $b(x_*) = d(x_*)$. -/
  b_eq_d_xStar : b xStar = d xStar
  /-- Uniqueness of the positive fixed point $x_*$. -/
  xStar_unique : ∀ x > 0, b x = d x → x = xStar
  /-- Genericity condition $b'(x_*) \ne d'(x_*)$. -/
  b_deriv_xStar_ne_d_deriv_xStar : deriv b xStar ≠ deriv d xStar
  /-- Integrability of $1/d(x)$ on $(x_*/2, +\infty)$. -/
  integrable_inv_d : IntegrableOn (fun x ↦ (d x)⁻¹) (Set.Ioi (xStar / 2)) volume
  /-- Uniform upper bound $\sup_{x > 0} (d'(x)/d(x) - 1/x) < +\infty$. -/
  bddAbove_dLogDeriv_sub_inv : BddAbove ((fun x ↦ deriv d x / d x - x⁻¹) '' Set.Ioi 0)
  /-- Monotonicity of $\log(d(x)/b(x))$ on $[0, \infty)$. -/
  log_d_div_b_mono : MonotoneOn (fun x ↦ Real.log (slope0 d x / slope0 b x)) (Set.Ici 0)
  /-- Uniform weighted bound $\sup_{x \ge 0} (1 + x^2) |H'''(x)| < +\infty$. -/
  bddAbove_potentialH_third_deriv :
    BddAbove ((fun x ↦
      (1 + x ^ 2) * |iteratedDerivWithin 3 (potentialH b d xStar) (Set.Ici 0) x|) '' Set.Ici 0)
  /-- Sub-exponential growth condition for $b$: $\lim_{x \to \infty} (\log b(x))/x = 0$. -/
  tendsto_log_b_div : Tendsto (fun x ↦ Real.log (b x) / x) atTop (𝓝 0)
  /-- Sub-exponential growth condition for $d$: $\lim_{x \to \infty} (\log d(x))/x = 0$. -/
  tendsto_log_d_div : Tendsto (fun x ↦ Real.log (d x) / x) atTop (𝓝 0)

namespace BirthDeathRates

variable (R : BirthDeathRates)

lemma derivWithin_b_zero_pos : 0 < derivWithin R.b (Set.Ici 0) 0 := by
  simpa only [slope0_zero] using R.slope_b_pos 0 (Set.mem_Ici.mpr le_rfl)

lemma derivWithin_d_zero_pos : 0 < derivWithin R.d (Set.Ici 0) 0 := by
  simpa only [slope0_zero] using R.slope_d_pos 0 (Set.mem_Ici.mpr le_rfl)

/-- Low-density growth gap $b'(0) - d'(0) > 0$ generating $S_2$. -/
def rate2 : ℝ := derivWithin R.b (Set.Ici 0) 0 - derivWithin R.d (Set.Ici 0) 0

lemma rate2_def : R.rate2 = derivWithin R.b (Set.Ici 0) 0 - derivWithin R.d (Set.Ici 0) 0 := by rfl

lemma rate2_pos : 0 < R.rate2 := sub_pos.mpr R.d_deriv0_lt_b_deriv0

lemma b_pos {x : ℝ} (hx : 0 < x) : 0 < R.b x := by
  have h := R.slope_b_pos x hx.le
  rw [slope0_of_ne_zero _ hx.ne'] at h
  exact (div_pos_iff_of_pos_right hx).mp h

lemma d_pos {x : ℝ} (hx : 0 < x) : 0 < R.d x := by
  have h := R.slope_d_pos x hx.le
  rw [slope0_of_ne_zero _ hx.ne'] at h
  exact (div_pos_iff_of_pos_right hx).mp h

lemma b_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ R.b x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact R.b_zero.ge
  · exact (R.b_pos hpos).le

lemma d_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ R.d x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact R.d_zero.ge
  · exact (R.d_pos hpos).le

lemma b_mono : MonotoneOn R.b (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [← mul_slope0_eq R.b_zero x, ← mul_slope0_eq R.b_zero y]
  exact mul_le_mul hxy (R.slope_b_mono hx hy hxy) (R.slope_b_pos x hx).le hy

lemma d_mono : MonotoneOn R.d (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [← mul_slope0_eq R.d_zero x, ← mul_slope0_eq R.d_zero y]
  exact mul_le_mul hxy (R.slope_d_mono hx hy hxy) (R.slope_d_pos x hx).le hy

lemma b_eqOn_mul_slope0 : Set.EqOn R.b (fun x ↦ x * slope0 R.b x) (Set.Ici 0) :=
  fun x _ ↦ (mul_slope0_eq R.b_zero x).symm

lemma d_eqOn_mul_slope0 : Set.EqOn R.d (fun x ↦ x * slope0 R.d x) (Set.Ici 0) :=
  fun x _ ↦ (mul_slope0_eq R.d_zero x).symm

lemma differentiableOn_b : DifferentiableOn ℝ R.b (Set.Ici 0) :=
  (differentiableOn_id.mul R.slope_b_diff).congr R.b_eqOn_mul_slope0

lemma differentiableOn_d : DifferentiableOn ℝ R.d (Set.Ici 0) :=
  (differentiableOn_id.mul R.slope_d_diff).congr R.d_eqOn_mul_slope0

lemma continuousOn_b : ContinuousOn R.b (Set.Ici 0) := R.differentiableOn_b.continuousOn

lemma continuousOn_d : ContinuousOn R.d (Set.Ici 0) := R.differentiableOn_d.continuousOn

lemma continuousOn_slope_b : ContinuousOn (slope0 R.b) (Set.Ici 0) := R.slope_b_diff.continuousOn

lemma continuousOn_slope_d : ContinuousOn (slope0 R.d) (Set.Ici 0) := R.slope_d_diff.continuousOn

lemma continuousOn_derivWithin_slope_b :
    ContinuousOn (derivWithin (slope0 R.b) (Set.Ici 0)) (Set.Ici 0) :=
  R.slope_b_diff2.continuousOn

lemma continuousOn_derivWithin_slope_d :
    ContinuousOn (derivWithin (slope0 R.d) (Set.Ici 0)) (Set.Ici 0) :=
  R.slope_d_diff2.continuousOn

lemma differentiableAt_b {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ R.b x :=
  R.differentiableOn_b.differentiableAt (Ici_mem_nhds hx)

lemma differentiableAt_d {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ R.d x :=
  R.differentiableOn_d.differentiableAt (Ici_mem_nhds hx)

private lemma derivWithin_mul_id_eq {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_diff : DifferentiableOn ℝ (slope0 f) (Set.Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    derivWithin f (Set.Ici 0) x =
      slope0 f x + x * derivWithin (slope0 f) (Set.Ici 0) x := by
  have h1 : HasDerivWithinAt (fun y ↦ y * slope0 f y)
      (1 * slope0 f x + x * derivWithin (slope0 f) (Set.Ici 0) x) (Set.Ici 0) x :=
    (hasDerivWithinAt_id x (Set.Ici 0)).mul (hf_diff x hx).hasDerivWithinAt
  have h2 : HasDerivWithinAt f
      (slope0 f x + x * derivWithin (slope0 f) (Set.Ici 0) x) (Set.Ici 0) x := by
    simpa only [one_mul] using h1.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun y _ ↦ (mul_slope0_eq hf0 y).symm)
      (mul_slope0_eq hf0 x).symm
  exact h2.derivWithin (uniqueDiffOn_Ici 0 x hx)

lemma differentiableOn_derivWithin_b :
    DifferentiableOn ℝ (derivWithin R.b (Set.Ici 0)) (Set.Ici 0) := by
  have hcongr : Set.EqOn (derivWithin R.b (Set.Ici 0))
      (fun x ↦ slope0 R.b x + x * derivWithin (slope0 R.b) (Set.Ici 0) x) (Set.Ici 0) :=
    fun _ hx ↦ derivWithin_mul_id_eq R.b_zero R.slope_b_diff hx
  exact (R.slope_b_diff.add (differentiableOn_id.mul R.slope_b_diff2)).congr hcongr

lemma differentiableOn_derivWithin_d :
    DifferentiableOn ℝ (derivWithin R.d (Set.Ici 0)) (Set.Ici 0) := by
  have hcongr : Set.EqOn (derivWithin R.d (Set.Ici 0))
      (fun x ↦ slope0 R.d x + x * derivWithin (slope0 R.d) (Set.Ici 0) x) (Set.Ici 0) :=
    fun _ hx ↦ derivWithin_mul_id_eq R.d_zero R.slope_d_diff hx
  exact (R.slope_d_diff.add (differentiableOn_id.mul R.slope_d_diff2)).congr hcongr

lemma b_log_ratio_xStar :
    Real.log (slope0 R.d R.xStar / slope0 R.b R.xStar) = 0 := by
  rw [slope0_of_ne_zero _ R.xStar_pos.ne', slope0_of_ne_zero _ R.xStar_pos.ne',
    R.b_eq_d_xStar, div_self (div_pos (R.d_pos R.xStar_pos) R.xStar_pos).ne', Real.log_one]

private lemma log_slope_ratio_ne_zero {x : ℝ} (hx0 : 0 < x) (hne : x ≠ R.xStar) :
    Real.log (slope0 R.d x / slope0 R.b x) ≠ 0 := by
  intro hzero
  have hp := div_pos (R.slope_d_pos x hx0.le) (R.slope_b_pos x hx0.le)
  rw [Real.log_eq_zero] at hzero
  have hdiv : slope0 R.d x / slope0 R.b x = 1 := by
    rcases hzero with h | h | h <;> linarith
  have heq : R.b x = R.d x := by
    rw [← mul_slope0_eq R.b_zero x, ← mul_slope0_eq R.d_zero x,
      (div_eq_one_iff_eq (R.slope_b_pos x hx0.le).ne').mp hdiv]
  exact hne (R.xStar_unique x hx0 heq)

/-- Below $x_*$, births strictly dominate deaths: $d(x) < b(x)$ for $x \in (0, x_*)$. -/
theorem d_lt_b_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < R.xStar) : R.d x < R.b x := by
  have hmono := R.log_d_div_b_mono hx0.le R.xStar_pos.le hx1.le
  dsimp only at hmono
  rw [R.b_log_ratio_xStar] at hmono
  have hlt0 := lt_of_le_of_ne hmono (R.log_slope_ratio_ne_zero hx0 hx1.ne)
  have hdiv_pos : 0 < slope0 R.d x / slope0 R.b x :=
    div_pos (R.slope_d_pos x hx0.le) (R.slope_b_pos x hx0.le)
  have hlt1 : slope0 R.d x / slope0 R.b x < 1 := by
    by_contra! hge
    exact hlt0.not_ge (Real.log_nonneg hge)
  have hs := (div_lt_one (R.slope_b_pos x hx0.le)).mp hlt1
  rw [slope0_of_ne_zero _ hx0.ne', slope0_of_ne_zero _ hx0.ne'] at hs
  exact (div_lt_div_iff_of_pos_right hx0).mp hs

/-- Above $x_*$, deaths strictly dominate births: $b(x) < d(x)$ for $x > x_*$. -/
theorem b_lt_d_of_gt_xStar {x : ℝ} (hx : R.xStar < x) : R.b x < R.d x := by
  have hx0 : 0 < x := R.xStar_pos.trans hx
  have hmono := R.log_d_div_b_mono R.xStar_pos.le hx0.le hx.le
  dsimp only at hmono
  rw [R.b_log_ratio_xStar] at hmono
  have hgt0 := lt_of_le_of_ne hmono (R.log_slope_ratio_ne_zero hx0 hx.ne').symm
  have hgt1 := (Real.log_pos_iff (div_pos (R.slope_d_pos x hx0.le)
    (R.slope_b_pos x hx0.le)).le).mp hgt0
  have hs := (one_lt_div (R.slope_b_pos x hx0.le)).mp hgt1
  rw [slope0_of_ne_zero _ hx0.ne', slope0_of_ne_zero _ hx0.ne'] at hs
  exact (div_lt_div_iff_of_pos_right hx0).mp hs

private lemma hasDerivAt_log_slope_ratio_xStar :
    HasDerivAt (fun s ↦ Real.log (slope0 R.d s / slope0 R.b s))
      ((deriv R.d R.xStar - deriv R.b R.xStar) / R.b R.xStar) R.xStar := by
  have hdx := (R.differentiableAt_d R.xStar_pos).hasDerivAt
  have hbx := (R.differentiableAt_b R.xStar_pos).hasDerivAt
  have hrat : HasDerivAt (fun x ↦ R.d x / R.b x)
      ((deriv R.d R.xStar * R.b R.xStar - R.d R.xStar * deriv R.b R.xStar) /
        R.b R.xStar ^ 2) R.xStar :=
    hdx.div hbx (R.b_pos R.xStar_pos).ne'
  have hrat' : HasDerivAt (fun x ↦ slope0 R.d x / slope0 R.b x)
      ((deriv R.d R.xStar * R.b R.xStar - R.d R.xStar * deriv R.b R.xStar) /
        R.b R.xStar ^ 2) R.xStar := by
    refine hrat.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds R.xStar_pos] with x hx
    rw [slope0_of_ne_zero _ hx.ne', slope0_of_ne_zero _ hx.ne']
    exact div_div_div_cancel_right₀ hx.ne' _ _
  have hlog := hrat'.log (div_pos (R.slope_d_pos R.xStar R.xStar_pos.le)
    (R.slope_b_pos R.xStar R.xStar_pos.le)).ne'
  refine hlog.congr_deriv ?_
  rw [slope0_of_ne_zero _ R.xStar_pos.ne', slope0_of_ne_zero _ R.xStar_pos.ne', R.b_eq_d_xStar]
  have hdpos : R.d R.xStar ≠ 0 := (R.d_pos R.xStar_pos).ne'
  have hxpos : R.xStar ≠ 0 := R.xStar_pos.ne'
  field_simp [hdpos, hxpos]

/-- The equilibrium $x_*$ is attractive: $b'(x_*) < d'(x_*)$ (Section 2, line 495). -/
theorem b_deriv_xStar_lt_d_deriv_xStar : deriv R.b R.xStar < deriv R.d R.xStar := by
  let g : ℝ → ℝ := fun x ↦ Real.log (slope0 R.d x / slope0 R.b x)
  have hg_diff := R.hasDerivAt_log_slope_ratio_xStar
  have hg_nonneg : 0 ≤ (deriv R.d R.xStar - deriv R.b R.xStar) / R.b R.xStar := by
    have hmono : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 ≤ c⁻¹ * (g (R.xStar + c) - g R.xStar) := by
      filter_upwards [self_mem_nhdsWithin] with c hc
      have hc0 : 0 < c := hc
      have hx0 : 0 ≤ R.xStar := R.xStar_pos.le
      have hxc0 : 0 ≤ R.xStar + c := add_nonneg hx0 hc0.le
      have hxc_le : R.xStar ≤ R.xStar + c := le_add_of_nonneg_right hc0.le
      have hsub := R.log_d_div_b_mono hx0 hxc0 hxc_le
      exact mul_nonneg (inv_nonneg.mpr hc0.le) (sub_nonneg.mpr hsub)
    exact ge_of_tendsto hg_diff.tendsto_slope_zero_right hmono
  have hle : deriv R.b R.xStar ≤ deriv R.d R.xStar := by
    have hb := R.b_pos R.xStar_pos
    have hsub : 0 ≤ deriv R.d R.xStar - deriv R.b R.xStar := by
      rw [← div_mul_cancel₀ (deriv R.d R.xStar - deriv R.b R.xStar) hb.ne']
      exact mul_nonneg hg_nonneg hb.le
    linarith
  exact lt_of_le_of_ne hle R.b_deriv_xStar_ne_d_deriv_xStar

/-- Attractive equilibrium spectral step $d'(x_*) - b'(x_*) > 0$ generating $S_1$. -/
def rate1 : ℝ := deriv R.d R.xStar - deriv R.b R.xStar

lemma rate1_def : R.rate1 = deriv R.d R.xStar - deriv R.b R.xStar := by rfl

lemma rate1_pos : 0 < R.rate1 := sub_pos.mpr R.b_deriv_xStar_lt_d_deriv_xStar

private lemma uIcc_subset_Ici_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Set.uIcc a b ⊆ Set.Ici 0 :=
  fun _ hs ↦ le_trans (le_min ha hb) hs.1

lemma hasDerivWithinAt_potentialH {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (potentialH R.b R.d R.xStar)
      (Real.log (slope0 R.d x / slope0 R.b x)) (Set.Ici 0) x := by
  have hcont : ContinuousOn (fun s ↦ Real.log (slope0 R.d s / slope0 R.b s)) (Set.Ici 0) :=
    fun s hs ↦ ((R.continuousOn_slope_d s hs).div (R.continuousOn_slope_b s hs)
      (R.slope_b_pos s hs).ne').log (div_pos (R.slope_d_pos s hs) (R.slope_b_pos s hs)).ne'
  have hint : IntervalIntegrable (fun s ↦ Real.log (slope0 R.d s / slope0 R.b s))
      volume R.xStar x :=
    (hcont.mono (uIcc_subset_Ici_zero R.xStar_pos.le hx)).intervalIntegrable
  by_cases hx0 : x = 0
  · subst hx0
    have hmeas : StronglyMeasurableAtFilter
        (fun s ↦ Real.log (slope0 R.d s / slope0 R.b s)) (𝓝[>] (0 : ℝ)) volume :=
      ⟨Set.Ioi 0, self_mem_nhdsWithin,
        ((hcont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mono_set
          Set.Subset.rfl⟩
    have hlim : ContinuousWithinAt
        (fun s ↦ Real.log (slope0 R.d s / slope0 R.b s)) (Set.Ioi 0) 0 :=
      (hcont 0 (Set.mem_Ici.mpr le_rfl)).mono Set.Ioi_subset_Ici_self
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hlim
  · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hca : ContinuousAt (fun s ↦ Real.log (slope0 R.d s / slope0 R.b s)) x :=
      (hcont x hx).continuousAt (Ici_mem_nhds hx_pos)
    have hmeas : StronglyMeasurableAtFilter
        (fun s ↦ Real.log (slope0 R.d s / slope0 R.b s)) (𝓝 x) volume :=
      ⟨Set.Ioi 0, IsOpen.mem_nhds isOpen_Ioi hx_pos,
        ((hcont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mono_set
          Set.Subset.rfl⟩
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hca).hasDerivWithinAt

lemma derivWithin_potentialH_eq {x : ℝ} (hx : 0 ≤ x) :
    derivWithin (potentialH R.b R.d R.xStar) (Set.Ici 0) x =
      Real.log (slope0 R.d x / slope0 R.b x) :=
  (R.hasDerivWithinAt_potentialH hx).derivWithin (uniqueDiffOn_Ici 0 x hx)

/-- Positivity of $H''(x_*) > 0$ (Section 2, line 495). -/
theorem potentialH_secondDeriv_xStar_pos :
    0 < iteratedDerivWithin 2 (potentialH R.b R.d R.xStar) (Set.Ici 0) R.xStar := by
  rw [iteratedDerivWithin_succ,
    show iteratedDerivWithin 1 (potentialH R.b R.d R.xStar) (Set.Ici 0) =
      derivWithin (potentialH R.b R.d R.xStar) (Set.Ici 0) from by ext y; simp]
  have hdw : HasDerivWithinAt (derivWithin (potentialH R.b R.d R.xStar) (Set.Ici 0))
      (R.rate1 / R.b R.xStar) (Set.Ici 0) R.xStar := by
    simpa only [R.rate1_def] using
      R.hasDerivAt_log_slope_ratio_xStar.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun s hs ↦ R.derivWithin_potentialH_eq hs)
        (R.derivWithin_potentialH_eq R.xStar_pos.le)
  rw [hdw.derivWithin (uniqueDiffOn_Ici 0 R.xStar R.xStar_pos.le)]
  exact div_pos R.rate1_pos (R.b_pos R.xStar_pos)

/-- Sub-exponential upper bound on $b(x) + d(x)$: for every $\varepsilon > 0$, there exists
$C > 0$ such that $b(x) + d(x) \le C e^{\varepsilon x}$ for all $x \ge 0$. -/
theorem exists_add_le_mul_exp {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ x ≥ (0 : ℝ), R.b x + R.d x ≤ C * Real.exp (ε * x) := by
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp R.tendsto_log_b_div) ε hε
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp R.tendsto_log_d_div) ε hε
  let M : ℝ := max (max M₁ M₂) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcont : ContinuousOn (fun x ↦ R.b x + R.d x) (Set.Icc 0 M) :=
    (R.continuousOn_b.add R.continuousOn_d).mono Set.Icc_subset_Ici_self
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.bddAbove_image hcont
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨2 * C, by positivity, fun x hx ↦ ?_⟩
  rcases le_or_gt x M with hxM | hMx
  · have hle : R.b x + R.d x ≤ C₀ := hC₀ ⟨x, ⟨hx, hxM⟩, rfl⟩
    have hexp : 1 ≤ Real.exp (ε * x) := Real.one_le_exp (mul_nonneg hε.le hx)
    have h1 : C₀ ≤ 2 * C := by linarith [le_max_left C₀ 1]
    calc R.b x + R.d x ≤ C₀ := hle
      _ ≤ 2 * C := h1
      _ = 2 * C * 1 := (mul_one _).symm
      _ ≤ 2 * C * Real.exp (ε * x) := mul_le_mul_of_nonneg_left hexp (by positivity)
  · have hx0 : 0 < x := hM_pos.trans hMx
    have h1 : Real.log (R.b x) / x < ε := by
      have hm := hM₁ x (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hMx.le))
      rw [Real.dist_eq, sub_zero] at hm
      exact (le_abs_self _).trans_lt hm
    have h2 : Real.log (R.d x) / x < ε := by
      have hm := hM₂ x (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hMx.le))
      rw [Real.dist_eq, sub_zero] at hm
      exact (le_abs_self _).trans_lt hm
    have hb_le : R.b x ≤ Real.exp (ε * x) := by
      rw [← Real.exp_log (R.b_pos hx0)]
      exact Real.exp_le_exp.mpr ((div_lt_iff₀ hx0).mp h1).le
    have hd_le : R.d x ≤ Real.exp (ε * x) := by
      rw [← Real.exp_log (R.d_pos hx0)]
      exact Real.exp_le_exp.mpr ((div_lt_iff₀ hx0).mp h2).le
    calc R.b x + R.d x ≤ Real.exp (ε * x) + Real.exp (ε * x) := add_le_add hb_le hd_le
      _ = 2 * 1 * Real.exp (ε * x) := by ring
      _ ≤ 2 * C * Real.exp (ε * x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
            (Real.exp_pos _).le

private lemma exists_slope_sub_zero_le {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ (slope0 f) (Set.Ici 0))
    (hf_diff2 : DifferentiableOn ℝ (derivWithin (slope0 f) (Set.Ici 0)) (Set.Ici 0))
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > 0, ∀ x ∈ Set.Icc (0 : ℝ) M,
      |slope0 f x - derivWithin f (Set.Ici 0) 0| ≤ C * x := by
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    have hx0 : x = 0 := le_antisymm hx.2 hx.1
    subst hx0
    simp
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.bddAbove_image
    ((hf_diff2.continuousOn.norm).mono Set.Icc_subset_Ici_self)
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx ↦ ?_⟩
  have hconv : Convex ℝ (Set.Icc (0 : ℝ) M) := convex_Icc 0 M
  have hdiff : DifferentiableOn ℝ (slope0 f) (Set.Icc (0 : ℝ) M) :=
    hf_diff.mono Set.Icc_subset_Ici_self
  have hbound : ∀ y ∈ Set.Icc (0 : ℝ) M,
      ‖derivWithin (slope0 f) (Set.Icc (0 : ℝ) M) y‖ ≤ max C₀ 1 := by
    intro y hy
    have hdw : derivWithin (slope0 f) (Set.Icc (0 : ℝ) M) y =
        derivWithin (slope0 f) (Set.Ici 0) y := by
      have h1 := (hf_diff y hy.1).hasDerivWithinAt
      have h2 := h1.mono (Set.Icc_subset_Ici_self (a := M) (b := 0))
      rw [h2.derivWithin (uniqueDiffOn_Icc hMpos y hy)]
    rw [hdw]
    exact (hC₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hmv := hconv.norm_image_sub_le_of_norm_derivWithin_le hdiff hbound ⟨le_rfl, hM⟩ hx
  rw [slope0_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at hmv
  exact hmv

/-- Local Lipschitz bound for `slope0 R.b` at `0`: `|slope0 R.b x - b'(0)| ≤ C * x`
on `[0, M]`. -/
theorem exists_slope_b_sub_zero_le {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > 0, ∀ x ∈ Set.Icc (0 : ℝ) M,
      |slope0 R.b x - derivWithin R.b (Set.Ici 0) 0| ≤ C * x :=
  exists_slope_sub_zero_le R.slope_b_diff R.slope_b_diff2 hM

/-- Local Lipschitz bound for `slope0 R.d` at `0`: `|slope0 R.d x - d'(0)| ≤ C * x`
on `[0, M]`. -/
theorem exists_slope_d_sub_zero_le {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > 0, ∀ x ∈ Set.Icc (0 : ℝ) M,
      |slope0 R.d x - derivWithin R.d (Set.Ici 0) 0| ≤ C * x :=
  exists_slope_sub_zero_le R.slope_d_diff R.slope_d_diff2 hM

private lemma exists_taylor_at_xStar {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf_diff2 : DifferentiableOn ℝ (derivWithin f (Set.Ici 0)) (Set.Ici 0))
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) x₀, ∃ C > 0, ∀ x, |x - x₀| ≤ δ →
      |f x - (f x₀ + deriv f x₀ * (x - x₀))| ≤ C * (x - x₀) ^ 2 := by
  have hd_diff2 : DifferentiableAt ℝ (derivWithin f (Set.Ici 0)) x₀ :=
    hf_diff2.differentiableAt (Ici_mem_nhds hx₀)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO.mp hd_diff2.hasDerivAt).bound zero_lt_one)
  let δ : ℝ := min (x₀ / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hx₀) (half_pos hδ₀)
  have hδ_lt : δ < x₀ := (min_le_left _ _).trans_lt (half_lt_self hx₀)
  let C : ℝ := |deriv (derivWithin f (Set.Ici 0)) x₀| + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, C, hC_pos, fun x hx ↦ ?_⟩
  let g : ℝ → ℝ := fun y ↦ f y - (f x₀ + deriv f x₀ * (y - x₀))
  have hIcc_pos : ∀ y ∈ Set.Icc (x₀ - δ) (x₀ + δ), 0 < y := fun _ hy ↦
    lt_of_lt_of_le (sub_pos.mpr hδ_lt) hy.1
  have hg_diff : DifferentiableOn ℝ g (Set.Icc (x₀ - δ) (x₀ + δ)) :=
    (hf_diff.mono fun y hy ↦ (hIcc_pos y hy).le).sub
      ((differentiableOn_const _).add
        ((differentiableOn_const _).mul (differentiableOn_id.sub (differentiableOn_const _))))
  have hderiv_eq : ∀ y ∈ Set.Icc (x₀ - δ) (x₀ + δ),
      derivWithin f (Set.Ici 0) y = deriv f y := fun y hy ↦
    ((hf_diff.differentiableAt
      (Ici_mem_nhds (hIcc_pos y hy))).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ici 0 y (hIcc_pos y hy).le)
  have hsub : ∀ y ∈ Set.Icc (x₀ - δ) (x₀ + δ), |deriv f y - deriv f x₀| ≤ C * |y - x₀| := by
    intro y hy
    have hyd : dist y x₀ < δ₀ := by
      rw [Real.dist_eq, abs_lt]
      have hδ_le : δ ≤ δ₀ / 2 := min_le_right _ _
      exact ⟨by linarith [hy.1, hδ_le, hδ₀], by linarith [hy.2, hδ_le, hδ₀]⟩
    have hb := hball hyd
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, hderiv_eq y hy,
      hderiv_eq x₀ ⟨by linarith, by linarith⟩, smul_eq_mul] at hb
    calc |deriv f y - deriv f x₀|
        ≤ |deriv f y - deriv f x₀ - (y - x₀) * deriv (derivWithin f (Set.Ici 0)) x₀| +
            |(y - x₀) * deriv (derivWithin f (Set.Ici 0)) x₀| := by
          simpa only [sub_add_cancel] using abs_add_le
            (deriv f y - deriv f x₀ - (y - x₀) * deriv (derivWithin f (Set.Ici 0)) x₀)
            ((y - x₀) * deriv (derivWithin f (Set.Ici 0)) x₀)
      _ ≤ |y - x₀| + |y - x₀| * |deriv (derivWithin f (Set.Ici 0)) x₀| := by
          rw [abs_mul]; exact add_le_add hb le_rfl
      _ = C * |y - x₀| := by dsimp only [C]; ring
  rcases eq_or_ne x x₀ with rfl | hxne
  · simp
  · have hlt : min x₀ x < max x₀ x := min_lt_max.mpr hxne.symm
    have hx_bounds := abs_sub_le_iff.mp hx
    have hx_mem : x ∈ Set.Icc (x₀ - δ) (x₀ + δ) :=
      ⟨by linarith [hx_bounds.2], by linarith [hx_bounds.1]⟩
    have hx₀_mem : x₀ ∈ Set.Icc (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
    have hsub_uIcc : Set.Icc (min x₀ x) (max x₀ x) ⊆ Set.Icc (x₀ - δ) (x₀ + δ) :=
      Set.uIcc_subset_Icc hx₀_mem hx_mem
    have hbound : ∀ y ∈ Set.Icc (min x₀ x) (max x₀ x),
        ‖derivWithin g (Set.Icc (min x₀ x) (max x₀ x)) y‖ ≤ C * |x - x₀| := by
      intro y hy
      have hy_mem := hsub_uIcc hy
      have hf_at := (hf_diff.differentiableAt (Ici_mem_nhds (hIcc_pos y hy_mem))).hasDerivAt
      have hlin : HasDerivAt (fun z ↦ f x₀ + deriv f x₀ * (z - x₀)) (deriv f x₀) y := by
        have h1 : HasDerivAt (fun z ↦ z - x₀) 1 y := (hasDerivAt_id y).sub_const x₀
        have h2 : HasDerivAt (fun z ↦ deriv f x₀ * (z - x₀)) (deriv f x₀ * 1) y :=
          h1.const_mul (deriv f x₀)
        simpa using h2.const_add (f x₀)
      have hdg := (hf_at.sub hlin).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt y hy)
      change derivWithin g (Set.Icc (min x₀ x) (max x₀ x)) y = deriv f y - deriv f x₀ at hdg
      rw [hdg, Real.norm_eq_abs]
      have hyx : |y - x₀| ≤ |x - x₀| := by
        rw [Set.mem_Icc] at hy
        rcases le_total x₀ x with hxx | hxx
        · rw [min_eq_left hxx, max_eq_right hxx] at hy
          rw [abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_nonneg (sub_nonneg.mpr hxx)]; linarith
        · rw [min_eq_right hxx, max_eq_left hxx] at hy
          rw [abs_of_nonpos (sub_nonpos.mpr hy.2), abs_of_nonpos (sub_nonpos.mpr hxx)]; linarith
      exact (hsub y hy_mem).trans (mul_le_mul_of_nonneg_left hyx hC_pos.le)
    have hmv := (convex_Icc (min x₀ x) (max x₀ x)).norm_image_sub_le_of_norm_derivWithin_le
      (hg_diff.mono hsub_uIcc) hbound ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨min_le_right _ _, le_max_right _ _⟩
    have hg0 : g x₀ = 0 := by simp [g]
    rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    calc |g x| ≤ C * |x - x₀| * |x - x₀| := hmv
      _ = C * (x - x₀) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Second-order Taylor bound for `R.b` around `R.xStar`. -/
theorem exists_b_taylor_xStar :
    ∃ δ ∈ Set.Ioo (0 : ℝ) R.xStar, ∃ C > 0, ∀ x, |x - R.xStar| ≤ δ →
      |R.b x - (R.b R.xStar + deriv R.b R.xStar * (x - R.xStar))| ≤ C * (x - R.xStar) ^ 2 :=
  exists_taylor_at_xStar R.differentiableOn_b R.differentiableOn_derivWithin_b R.xStar_pos

/-- Second-order Taylor bound for `R.d` around `R.xStar`. -/
theorem exists_d_taylor_xStar :
    ∃ δ ∈ Set.Ioo (0 : ℝ) R.xStar, ∃ C > 0, ∀ x, |x - R.xStar| ≤ δ →
      |R.d x - (R.d R.xStar + deriv R.d R.xStar * (x - R.xStar))| ≤ C * (x - R.xStar) ^ 2 :=
  exists_taylor_at_xStar R.differentiableOn_d R.differentiableOn_derivWithin_d R.xStar_pos

end BirthDeathRates

end Assumptions

section DiscreteRatesAndWeights

namespace BirthDeathRates

variable (R : BirthDeathRates)

/-- The scaled birth rate $\lambda_n^{(K)} = K\, b(n/K)$ (`\label{def-lambdaKnmuKn}`). -/
def lambdaRate (K n : ℕ+) : ℝ := (K : ℝ) * R.b ((n : ℝ) / K)

lemma lambdaRate_def (K n : ℕ+) : R.lambdaRate K n = (K : ℝ) * R.b ((n : ℝ) / K) := by rfl

/-- The scaled death rate $\mu_n^{(K)} = K\, d(n/K)$ (`\label{def-lambdaKnmuKn}`). -/
def muRate (K n : ℕ+) : ℝ := (K : ℝ) * R.d ((n : ℝ) / K)

lemma muRate_def (K n : ℕ+) : R.muRate K n = (K : ℝ) * R.d ((n : ℝ) / K) := by rfl

lemma lambdaRate_pos (K n : ℕ+) : 0 < R.lambdaRate K n :=
  mul_pos (Nat.cast_pos.mpr K.pos) (R.b_pos (div_pos (Nat.cast_pos.mpr n.pos)
    (Nat.cast_pos.mpr K.pos)))

lemma muRate_pos (K n : ℕ+) : 0 < R.muRate K n :=
  mul_pos (Nat.cast_pos.mpr K.pos) (R.d_pos (div_pos (Nat.cast_pos.mpr n.pos)
    (Nat.cast_pos.mpr K.pos)))

lemma lambdaRate_mono (K : ℕ+) : Monotone (R.lambdaRate K) := by
  intro m n hmn
  refine mul_le_mul_of_nonneg_left (R.b_mono ?_ ?_ ?_) (Nat.cast_nonneg _)
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn) (Nat.cast_nonneg _)

lemma muRate_mono (K : ℕ+) : Monotone (R.muRate K) := by
  intro m n hmn
  refine mul_le_mul_of_nonneg_left (R.d_mono ?_ ?_ ?_) (Nat.cast_nonneg _)
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn) (Nat.cast_nonneg _)

/-- Stationary reference weight $\pi_n^{(K)} = \frac{\lambda_1^{(K)} \cdots \lambda_{n-1}^{(K)}}
{\mu_1^{(K)} \cdots \mu_n^{(K)}}$ (with $\pi_1^{(K)} = 1 / \mu_1^{(K)}$). -/
def piWeight (K n : ℕ+) : ℝ :=
  Nat.rec (motive := fun _ ↦ ℝ) (R.muRate K 1)⁻¹
    (fun m w ↦ w * R.lambdaRate K ⟨m + 1, Nat.succ_pos m⟩ /
      R.muRate K ⟨m + 2, Nat.succ_pos (m + 1)⟩) ((n : ℕ) - 1)

@[simp, grind =]
lemma piWeight_one (K : ℕ+) : R.piWeight K 1 = (R.muRate K 1)⁻¹ := by rfl

lemma piWeight_succ (K n : ℕ+) :
    R.piWeight K (n + 1) = R.piWeight K n * R.lambdaRate K n / R.muRate K (n + 1) := by
  rcases n with ⟨m, hm⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  dsimp only [piWeight]
  change Nat.rec (motive := fun _ ↦ ℝ) (R.muRate K 1)⁻¹
      (fun m w ↦ w * R.lambdaRate K ⟨m + 1, Nat.succ_pos m⟩ /
        R.muRate K ⟨m + 2, Nat.succ_pos (m + 1)⟩) (k + 1) =
    Nat.rec (motive := fun _ ↦ ℝ) (R.muRate K 1)⁻¹
      (fun m w ↦ w * R.lambdaRate K ⟨m + 1, Nat.succ_pos m⟩ /
        R.muRate K ⟨m + 2, Nat.succ_pos (m + 1)⟩) k *
      R.lambdaRate K ⟨k + 1, hm⟩ / R.muRate K (⟨k + 1, hm⟩ + 1)
  rfl

lemma piWeight_pos (K n : ℕ+) : 0 < R.piWeight K n := by
  have hrec : ∀ k : ℕ, 0 < Nat.rec (motive := fun _ ↦ ℝ) (R.muRate K 1)⁻¹
      (fun m w ↦ w * R.lambdaRate K ⟨m + 1, Nat.succ_pos m⟩ /
        R.muRate K ⟨m + 2, Nat.succ_pos (m + 1)⟩) k := by
    intro k
    induction k with
    | zero => exact inv_pos.mpr (R.muRate_pos K 1)
    | succ k ih =>
      exact div_pos (mul_pos ih (R.lambdaRate_pos K ⟨k + 1, Nat.succ_pos k⟩))
        (R.muRate_pos K ⟨k + 2, Nat.succ_pos (k + 1)⟩)
  exact hrec ((n : ℕ) - 1)

lemma lambdaRate_mul_piWeight (K n : ℕ+) :
    R.lambdaRate K n * R.piWeight K n = R.muRate K (n + 1) * R.piWeight K (n + 1) := by
  rw [R.piWeight_succ K n, mul_div_cancel₀ _ (R.muRate_pos K (n + 1)).ne', mul_comm]

lemma muRate_one_mul_piWeight_one (K : ℕ+) :
    R.muRate K 1 * R.piWeight K 1 = 1 := by
  rw [R.piWeight_one, mul_inv_cancel₀ (R.muRate_pos K 1).ne']

private lemma exists_ratio_le_half (K : ℕ+) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ+, N₀ ≤ (n : ℕ) →
      R.lambdaRate K n / R.muRate K (n + 1) ≤ 1 / 2 ∧
        R.lambdaRate K n / R.muRate K n ≤ 1 / 2 := by
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp R.tendsto_b_div_d) (1 / 2) (by norm_num)
  let M' : ℝ := max M 0
  let N₀ : ℕ := Nat.ceil (M' * K) + 1
  refine ⟨N₀, by omega, fun n hn ↦ ?_⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hn_real : M' ≤ (n : ℝ) / K := (le_div_iff₀ hKpos).mpr <|
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_trans (Nat.le_add_right _ 1) hn)
  have hn1_le : (n : ℝ) ≤ ((n + 1 : ℕ+) : ℝ) := by
    simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]; linarith
  have hn1_real : M' ≤ ((n + 1 : ℕ+) : ℝ) / K :=
    hn_real.trans (div_le_div_of_nonneg_right hn1_le hKpos.le)
  have hbound : ∀ x, M' ≤ x → 0 < x → R.b x / R.d x ≤ 1 / 2 := fun x hx hx0 ↦ by
    have hm := hM x (le_trans (le_max_left M 0) hx)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_pos (R.b_pos hx0) (R.d_pos hx0)).le] at hm
    exact hm.le
  refine ⟨?_, ?_⟩
  · rw [R.lambdaRate_def, R.muRate_def, mul_div_mul_left _ _ hKpos.ne']
    have hble := R.b_mono (div_nonneg (Nat.cast_nonneg _) hKpos.le)
      (div_nonneg (Nat.cast_nonneg _) hKpos.le) (div_le_div_of_nonneg_right hn1_le hKpos.le)
    exact (div_le_div_of_nonneg_right hble
      (R.d_pos (div_pos (Nat.cast_pos.mpr (n + 1).pos) hKpos)).le).trans
      (hbound _ hn1_real (div_pos (Nat.cast_pos.mpr (n + 1).pos) hKpos))
  · rw [R.lambdaRate_def, R.muRate_def, mul_div_mul_left _ _ hKpos.ne']
    exact hbound _ hn_real (div_pos (Nat.cast_pos.mpr n.pos) hKpos)

private lemma summable_pnat_iff_summable_nat {f : ℕ+ → ℝ} :
    Summable f ↔ Summable (fun k : ℕ ↦ f ⟨k + 1, Nat.succ_pos k⟩) := by
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
      invFun := fun n ↦ (n : ℕ) - 1
      left_inv := fun k ↦ by simp
      right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext (by simp; omega) }
  exact (e.summable_iff (f := f)).symm

/-- Line 503 (`sec:assumptions`): $\sum_{n \ge 1} \pi_n^{(K)} < +\infty$ (finite mean extinction
time). -/
theorem summable_piWeight (K : ℕ+) : Summable (fun n : ℕ+ ↦ R.piWeight K n) := by
  obtain ⟨N₀, _, hrat⟩ := R.exists_ratio_le_half K
  rw [summable_pnat_iff_summable_nat, ← summable_nat_add_iff N₀]
  have hstep : ∀ k : ℕ, R.piWeight K ⟨k + N₀ + 1, Nat.succ_pos _⟩ ≤
      R.piWeight K ⟨N₀ + 1, Nat.succ_pos _⟩ * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      let m : ℕ+ := ⟨k + N₀ + 1, Nat.succ_pos _⟩
      have hsucc_eq : (⟨(k + 1) + N₀ + 1, Nat.succ_pos _⟩ : ℕ+) = m + (1 : ℕ+) :=
        Subtype.ext (by change (k + 1) + N₀ + 1 = (k + N₀ + 1) + 1; omega)
      rw [hsucc_eq, R.piWeight_succ K m, mul_div_assoc]
      have hm_ge : N₀ ≤ (m : ℕ) := by change N₀ ≤ k + N₀ + 1; omega
      have hle := (hrat m hm_ge).1
      calc R.piWeight K m * (R.lambdaRate K m / R.muRate K (m + 1))
          ≤ (R.piWeight K ⟨N₀ + 1, Nat.succ_pos _⟩ * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) :=
            mul_le_mul ih hle (div_nonneg (R.lambdaRate_pos _ _).le (R.muRate_pos _ _).le)
              (mul_nonneg (R.piWeight_pos _ _).le (by positivity))
        _ = R.piWeight K ⟨N₀ + 1, Nat.succ_pos _⟩ * (1 / 2 : ℝ) ^ (k + 1) := by
            rw [pow_succ]; ring
  exact Summable.of_nonneg_of_le (fun _ ↦ (R.piWeight_pos _ _).le) hstep
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

/-- Line 501 (`sec:assumptions`): $\sum_{n \ge 1} (\lambda_n^{(K)} \pi_n^{(K)})^{-1} = +\infty$
(almost sure extinction in finite time). -/
theorem not_summable_inv_lambda_mul_piWeight (K : ℕ+) :
    ¬ Summable (fun n : ℕ+ ↦ (R.lambdaRate K n * R.piWeight K n)⁻¹) := by
  intro hsum
  obtain ⟨N₀, _, hrat⟩ := R.exists_ratio_le_half K
  have hnat := summable_pnat_iff_summable_nat.mp hsum
  have htend : Tendsto (fun k : ℕ ↦ (R.lambdaRate K ⟨k + 1, Nat.succ_pos k⟩ *
      R.piWeight K ⟨k + 1, Nat.succ_pos k⟩)⁻¹) atTop (𝓝 0) := by
    have h := hnat.tendsto_cofinite_zero
    rwa [Nat.cofinite_eq_atTop] at h
  have hmono : ∀ k : ℕ,
      (R.lambdaRate K ⟨N₀ + 1, Nat.succ_pos N₀⟩ * R.piWeight K ⟨N₀ + 1, Nat.succ_pos N₀⟩)⁻¹ ≤
        (R.lambdaRate K ⟨k + N₀ + 1, Nat.succ_pos _⟩ *
          R.piWeight K ⟨k + N₀ + 1, Nat.succ_pos _⟩)⁻¹ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      let n : ℕ+ := ⟨k + N₀ + 1, Nat.succ_pos _⟩
      have hsucc_eq : (⟨(k + 1) + N₀ + 1, Nat.succ_pos _⟩ : ℕ+) = n + (1 : ℕ+) :=
        Subtype.ext (by change (k + 1) + N₀ + 1 = (k + N₀ + 1) + 1; omega)
      have hstep : (R.lambdaRate K n * R.piWeight K n)⁻¹ ≤
          (R.lambdaRate K (n + 1) * R.piWeight K (n + 1))⁻¹ := by
        have hn1_ge : N₀ ≤ ((n + 1 : ℕ+) : ℕ) := by
          change N₀ ≤ (k + N₀ + 1) + 1; omega
        have hm := (hrat (n + 1) hn1_ge).2
        have hpos := mul_pos (R.lambdaRate_pos K (n + 1)) (R.piWeight_pos K (n + 1))
        refine inv_anti₀ hpos ?_
        have hle1 : R.lambdaRate K (n + 1) ≤ R.muRate K (n + 1) :=
          (div_le_one (R.muRate_pos K _)).mp (hm.trans (by norm_num))
        exact (mul_le_mul_of_nonneg_right hle1 (R.piWeight_pos _ _).le).trans_eq
          (R.lambdaRate_mul_piWeight K n).symm
      exact ih.trans (hsucc_eq ▸ hstep)
  let c : ℝ :=
    (R.lambdaRate K ⟨N₀ + 1, Nat.succ_pos N₀⟩ * R.piWeight K ⟨N₀ + 1, Nat.succ_pos N₀⟩)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos (R.lambdaRate_pos _ _) (R.piWeight_pos _ _))
  have hcomp : Tendsto (fun k : ℕ ↦ (R.lambdaRate K ⟨k + N₀ + 1, Nat.succ_pos _⟩ *
      R.piWeight K ⟨k + N₀ + 1, Nat.succ_pos _⟩)⁻¹) atTop (𝓝 0) :=
    (htend.comp (tendsto_add_atTop_nat N₀)).congr fun k ↦ rfl
  have hle0 : c ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hcomp (Eventually.of_forall hmono)
  exact hc_pos.not_ge hle0

/-- Line 504 (`sec:assumptions`): $\sum_{n \ge 1} (\lambda_n^{(K)} \pi_n^{(K)})^{-1}
\sum_{i \ge n+1} \pi_i^{(K)} < +\infty$ (existence and uniqueness criterion for the QSD). -/
theorem summable_inv_lambda_mul_piWeight_mul_tsum_tail (K : ℕ+) :
    Summable (fun n : ℕ+ ↦
      (R.lambdaRate K n * R.piWeight K n)⁻¹ *
        ∑' k : ℕ, R.piWeight K (n + ⟨k + 1, Nat.succ_pos k⟩)) := by
  obtain ⟨N₀, _, hrat⟩ := R.exists_ratio_le_half K
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  let N₁ : ℕ := max N₀ (Nat.ceil (R.xStar / 2 * K) + 1)
  have htail_bound : ∀ n : ℕ+, N₁ ≤ (n : ℕ) →
      (R.lambdaRate K n * R.piWeight K n)⁻¹ *
          ∑' k : ℕ, R.piWeight K (n + ⟨k + 1, Nat.succ_pos k⟩) ≤
        2 / R.muRate K (n + 1) := by
    intro n hn
    have hstep : ∀ k : ℕ, (R.lambdaRate K n * R.piWeight K n)⁻¹ *
          R.piWeight K (n + ⟨k + 1, Nat.succ_pos k⟩) ≤
        (R.muRate K (n + 1))⁻¹ * (1 / 2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero =>
        have h1 : n + ⟨0 + 1, Nat.succ_pos 0⟩ = n + (1 : ℕ+) := rfl
        rw [h1, R.piWeight_succ, pow_zero, mul_one, mul_comm (R.piWeight K n)]
        have hne : R.lambdaRate K n * R.piWeight K n ≠ 0 :=
          (mul_pos (R.lambdaRate_pos K n) (R.piWeight_pos K n)).ne'
        rw [← mul_div_assoc, inv_mul_cancel₀ hne, one_div]
      | succ k ih =>
        let m : ℕ+ := n + ⟨k + 1, Nat.succ_pos k⟩
        have hp_eq : n + ⟨k + 1 + 1, Nat.succ_pos (k + 1)⟩ = m + (1 : ℕ+) :=
          Subtype.ext (by change (n : ℕ) + (k + 1 + 1) = (n : ℕ) + (k + 1) + 1; omega)
        rw [hp_eq, R.piWeight_succ K m, mul_div_assoc, ← mul_assoc]
        have hm_ge : N₀ ≤ (m : ℕ) := by
          have hn₀ : N₀ ≤ (n : ℕ) := le_trans (le_max_left _ _) hn
          have hm_eq : (m : ℕ) = (n : ℕ) + (k + 1) := rfl
          omega
        have hle := (hrat m hm_ge).1
        calc ((R.lambdaRate K n * R.piWeight K n)⁻¹ * R.piWeight K m) *
              (R.lambdaRate K m / R.muRate K (m + 1))
            ≤ ((R.muRate K (n + 1))⁻¹ * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) :=
              mul_le_mul ih hle (div_nonneg (R.lambdaRate_pos _ _).le (R.muRate_pos _ _).le)
                (mul_nonneg (inv_nonneg.mpr (R.muRate_pos _ _).le) (by positivity))
          _ = (R.muRate K (n + 1))⁻¹ * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    have hs1 : Summable (fun k : ℕ ↦ R.piWeight K (n + ⟨k + 1, Nat.succ_pos k⟩)) := by
      have h := summable_pnat_iff_summable_nat.mp (R.summable_piWeight K)
      rw [← summable_nat_add_iff (n : ℕ)] at h
      exact h.congr fun k ↦ by
        congr 1
        exact Subtype.ext (by change k + (n : ℕ) + 1 = (n : ℕ) + (k + 1); omega)
    rw [← tsum_mul_left]
    have htsum_le := (hs1.mul_left _).tsum_le_tsum hstep
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    have hgeom : ∑' i : ℕ, (R.muRate K (n + 1))⁻¹ * (1 / 2 : ℝ) ^ i = 2 / R.muRate K (n + 1) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    exact htsum_le.trans_eq hgeom
  have hsum_inv_mu : Summable (fun k : ℕ ↦ (R.muRate K ⟨k + N₁ + 2, Nat.succ_pos _⟩)⁻¹) := by
    refine summable_of_sum_range_le (fun _ ↦ (inv_pos.mpr (R.muRate_pos _ _)).le)
      (c := ∫ x in Set.Ioi (R.xStar / 2), (R.d x)⁻¹) fun N ↦ ?_
    let s : ℕ → Set ℝ :=
      fun k ↦ Set.Ioc (((k + N₁ + 1 : ℕ) : ℝ) / K) (((k + N₁ + 2 : ℕ) : ℝ) / K)
    have hsub : ∀ k, s k ⊆ Set.Ioi (R.xStar / 2) := fun k x hx ↦ by
      have hdiv : R.xStar / 2 < ((k + N₁ + 1 : ℕ) : ℝ) / K := by
        rw [lt_div_iff₀ hKpos]
        have hk_le : (Nat.ceil (R.xStar / 2 * K) + 1 : ℝ) ≤ (k + N₁ + 1 : ℕ) := by
          exact_mod_cast (by omega : Nat.ceil (R.xStar / 2 * K) + 1 ≤ k + N₁ + 1)
        linarith [Nat.le_ceil (R.xStar / 2 * K)]
      exact hdiv.trans hx.1
    have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) s := fun i _ j _ hij ↦ by
      rw [Function.onFun, Set.disjoint_iff]
      rintro x ⟨hi, hj⟩
      rcases lt_or_gt_of_ne hij with h | h
      · have hle : ((i + N₁ + 2 : ℕ) : ℝ) / K ≤ ((j + N₁ + 1 : ℕ) : ℝ) / K :=
          div_le_div_of_nonneg_right
            (by exact_mod_cast (by omega : i + N₁ + 2 ≤ j + N₁ + 1)) hKpos.le
        linarith [hi.2, hj.1]
      · have hle : ((j + N₁ + 2 : ℕ) : ℝ) / K ≤ ((i + N₁ + 1 : ℕ) : ℝ) / K :=
          div_le_div_of_nonneg_right
            (by exact_mod_cast (by omega : j + N₁ + 2 ≤ i + N₁ + 1)) hKpos.le
        linarith [hi.1, hj.2]
    have hterm : ∀ k : ℕ,
        (R.muRate K ⟨k + N₁ + 2, Nat.succ_pos _⟩)⁻¹ ≤ ∫ x in s k, (R.d x)⁻¹ := by
      intro k
      let m : ℕ+ := ⟨k + N₁ + 2, Nat.succ_pos _⟩
      have hvol : volume.real (s k) = (K : ℝ)⁻¹ := by
        simp only [s, Real.volume_real_Ioc]
        have hlt : ((k + N₁ + 1 : ℕ) : ℝ) / K ≤ ((k + N₁ + 2 : ℕ) : ℝ) / K :=
          div_le_div_of_nonneg_right
            (by exact_mod_cast (by omega : k + N₁ + 1 ≤ k + N₁ + 2)) hKpos.le
        rw [max_eq_left (sub_nonneg.mpr hlt)]
        push_cast; field_simp [hKpos.ne']; ring
      have hconst : (R.muRate K m)⁻¹ = ∫ _ in s k, (R.d ((m : ℝ) / K))⁻¹ := by
        rw [setIntegral_const, hvol, smul_eq_mul, R.muRate_def, mul_inv, mul_comm]
      rw [hconst]
      have hs_fin : volume (s k) ≠ ⊤ := by
        simp only [s, Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top.ne
      refine setIntegral_mono_on (integrableOn_const hs_fin)
        (R.integrable_inv_d.mono_set (hsub k)) measurableSet_Ioc fun x hx ↦ ?_
      have hx_pos : 0 < x := lt_trans (half_pos R.xStar_pos) (hsub k hx)
      exact inv_anti₀ (R.d_pos hx_pos) (R.d_mono hx_pos.le
        (div_nonneg (Nat.cast_nonneg _) hKpos.le) (by simpa [m, Nat.cast_add] using hx.2))
    calc ∑ k ∈ Finset.range N, (R.muRate K ⟨k + N₁ + 2, Nat.succ_pos _⟩)⁻¹
        ≤ ∑ k ∈ Finset.range N, ∫ x in s k, (R.d x)⁻¹ := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ∫ x in ⋃ k ∈ Finset.range N, s k, (R.d x)⁻¹ :=
          (integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc) hdisj
            fun k _ ↦ R.integrable_inv_d.mono_set (hsub k)).symm
      _ ≤ ∫ x in Set.Ioi (R.xStar / 2), (R.d x)⁻¹ := by
          refine setIntegral_mono_set R.integrable_inv_d ?_
            (Eventually.of_forall fun _ hx ↦ Set.iUnion₂_subset (fun k _ ↦ hsub k) hx)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact inv_nonneg.mpr (R.d_pos (lt_trans (half_pos R.xStar_pos) hx)).le
  rw [summable_pnat_iff_summable_nat, ← summable_nat_add_iff N₁]
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (inv_nonneg.mpr
    (mul_pos (R.lambdaRate_pos _ _) (R.piWeight_pos _ _)).le)
    (tsum_nonneg fun _ ↦ (R.piWeight_pos _ _).le)) (fun k ↦ ?_) (hsum_inv_mu.mul_left 2)
  let n₁ : ℕ+ := ⟨k + N₁ + 1, Nat.succ_pos _⟩
  let n₂ : ℕ+ := ⟨k + N₁ + 2, Nat.succ_pos _⟩
  have htb := htail_bound n₁ (by change N₁ ≤ k + N₁ + 1; omega)
  have hnext : n₁ + 1 = n₂ := Subtype.ext (by change (k + N₁ + 1) + 1 = k + N₁ + 2; omega)
  rw [hnext, div_eq_mul_inv] at htb
  exact htb

/-- Effective potential $V_n(K) = \lambda_n^{(K)} + \mu_n^{(K)} - \sqrt{\lambda_n^{(K)}
\mu_{n+1}^{(K)}} - \sqrt{\lambda_{n-1}^{(K)} \mu_n^{(K)}} \mathbf{1}_{\{n > 1\}}$. -/
def potentialV (K n : ℕ+) : ℝ :=
  R.lambdaRate K n + R.muRate K n - Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) -
    if 1 < n then Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) else 0

lemma potentialV_def (K n : ℕ+) :
    R.potentialV K n = R.lambdaRate K n + R.muRate K n -
      Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) -
      if 1 < n then Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) else 0 := by rfl

lemma potentialV_one (K : ℕ+) :
    R.potentialV K 1 = R.lambdaRate K 1 + R.muRate K 1 -
      Real.sqrt (R.lambdaRate K 1 * R.muRate K 2) := by
  have h12 : (1 + 1 : ℕ+) = 2 := rfl
  simp [potentialV, h12]

lemma potentialV_of_one_lt (K : ℕ+) {n : ℕ+} (hn : 1 < n) :
    R.potentialV K n = R.lambdaRate K n + R.muRate K n -
      Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) -
      Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) := by
  simp [potentialV, hn]

/-- Limiting harmonic oscillator spectrum $S_1 = (d'(x_*) - b'(x_*)) \mathbb{Z}_{\ge 0}$. -/
def setS1 : Set ℝ := Set.range fun k : ℕ ↦ (k : ℝ) * R.rate1

@[simp, grind =]
lemma mem_setS1 {x : ℝ} : x ∈ R.setS1 ↔ ∃ k : ℕ, (k : ℝ) * R.rate1 = x := by rfl

/-- Limiting binary branching spectrum $S_2 = (b'(0) - d'(0)) \mathbb{Z}_{> 0}$. -/
def setS2 : Set ℝ := Set.range fun k : ℕ+ ↦ (k : ℝ) * R.rate2

@[simp, grind =]
lemma mem_setS2 {x : ℝ} : x ∈ R.setS2 ↔ ∃ k : ℕ+, (k : ℝ) * R.rate2 = x := by rfl

lemma zero_mem_setS1 : (0 : ℝ) ∈ R.setS1 := ⟨0, by simp⟩

lemma zero_notMem_setS2 : (0 : ℝ) ∉ R.setS2 := by
  rintro ⟨k, hk⟩
  have hpos : 0 < (k : ℝ) * R.rate2 := mul_pos (Nat.cast_pos.mpr k.pos) R.rate2_pos
  linarith

lemma nonneg_of_mem_setS1 {x : ℝ} (hx : x ∈ R.setS1) : 0 ≤ x := by
  rcases hx with ⟨k, rfl⟩
  exact mul_nonneg (Nat.cast_nonneg k) R.rate1_pos.le

lemma pos_of_mem_setS2 {x : ℝ} (hx : x ∈ R.setS2) : 0 < x := by
  rcases hx with ⟨k, rfl⟩
  exact mul_pos (Nat.cast_pos.mpr k.pos) R.rate2_pos

lemma nonneg_of_mem_union {x : ℝ} (hx : x ∈ R.setS1 ∪ R.setS2) : 0 ≤ x := by
  rcases hx with hx | hx
  · exact R.nonneg_of_mem_setS1 hx
  · exact (R.pos_of_mem_setS2 hx).le

/-- Smallest element of $S_1 \cup S_2$ strictly exceeding $x \ge 0$. -/
def nextInUnion (x : ℝ) : ℝ :=
  min ((Nat.floor (x / R.rate1) + 1 : ℕ) * R.rate1)
    ((Nat.floor (x / R.rate2) + 1 : ℕ) * R.rate2)

lemma nextInUnion_def (x : ℝ) :
    R.nextInUnion x = min ((Nat.floor (x / R.rate1) + 1 : ℕ) * R.rate1)
      ((Nat.floor (x / R.rate2) + 1 : ℕ) * R.rate2) := by rfl

lemma lt_nextInUnion {x : ℝ} : x < R.nextInUnion x := by
  refine lt_min ?_ ?_
  · rw [← div_lt_iff₀ R.rate1_pos]
    exact_mod_cast Nat.lt_floor_add_one (x / R.rate1)
  · rw [← div_lt_iff₀ R.rate2_pos]
    exact_mod_cast Nat.lt_floor_add_one (x / R.rate2)

lemma nextInUnion_mem (x : ℝ) : R.nextInUnion x ∈ R.setS1 ∪ R.setS2 := by
  dsimp only [nextInUnion]
  rcases le_total ((Nat.floor (x / R.rate1) + 1 : ℕ) * R.rate1)
      ((Nat.floor (x / R.rate2) + 1 : ℕ) * R.rate2) with h | h
  · rw [min_eq_left h]
    exact Or.inl ⟨Nat.floor (x / R.rate1) + 1, by push_cast; rfl⟩
  · rw [min_eq_right h]
    exact Or.inr ⟨⟨Nat.floor (x / R.rate2) + 1, Nat.succ_pos _⟩, by simp⟩

lemma nextInUnion_le_of_lt {x y : ℝ} (hx : 0 ≤ x) (hy : y ∈ R.setS1 ∪ R.setS2) (hxy : x < y) :
    R.nextInUnion x ≤ y := by
  rcases hy with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine (min_le_left _ _).trans (mul_le_mul_of_nonneg_right ?_ R.rate1_pos.le)
    have hlt : x / R.rate1 < (k : ℝ) := (div_lt_iff₀ R.rate1_pos).mpr hxy
    have hfl : Nat.floor (x / R.rate1) < k := (Nat.floor_lt (div_nonneg hx R.rate1_pos.le)).mpr hlt
    exact_mod_cast Nat.succ_le_of_lt hfl
  · refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_right ?_ R.rate2_pos.le)
    have hlt : x / R.rate2 < (k : ℝ) := (div_lt_iff₀ R.rate2_pos).mpr hxy
    have hfl : Nat.floor (x / R.rate2) < (k : ℕ) :=
      (Nat.floor_lt (div_nonneg hx R.rate2_pos.le)).mpr hlt
    exact_mod_cast Nat.succ_le_of_lt hfl

/-- Ordered asymptotic eigenvalue sequence $(\eta_n)_{n \ge 0}$ counting multiplicities in
$S_1 \uplus S_2$. -/
def etaSeq (n : ℕ) : ℝ :=
  (Nat.rec (motive := fun _ ↦ ℝ × ℝ) (0, 0)
    (fun _ p ↦ by
      classical
      exact (p.2, if p.2 ∈ R.setS1 ∩ R.setS2 ∧ p.1 < p.2 then p.2 else R.nextInUnion p.2)) n).2

@[simp, grind =]
lemma etaSeq_zero : R.etaSeq 0 = 0 := by rfl

lemma etaSeq_succ (n : ℕ) :
    R.etaSeq (n + 1) =
      by
        classical
        exact if R.etaSeq n ∈ R.setS1 ∩ R.setS2 ∧
            (match n with | 0 => (0 : ℝ) | k + 1 => R.etaSeq k) < R.etaSeq n
          then R.etaSeq n
          else R.nextInUnion (R.etaSeq n) := by
  classical
  cases n with
  | zero =>
    change (if (0 : ℝ) ∈ R.setS1 ∩ R.setS2 ∧ (0 : ℝ) < 0 then (0 : ℝ) else R.nextInUnion 0) =
      if (0 : ℝ) ∈ R.setS1 ∩ R.setS2 ∧ (0 : ℝ) < 0 then (0 : ℝ) else R.nextInUnion 0
    rfl
  | succ k =>
    dsimp only [etaSeq]
    rfl

@[simp, grind =]
lemma etaSeq_one : R.etaSeq 1 = min R.rate1 R.rate2 := by
  classical
  have h0 := R.etaSeq_succ 0
  have hf : ¬ (R.etaSeq 0 ∈ R.setS1 ∩ R.setS2 ∧ (0 : ℝ) < R.etaSeq 0) := by
    simp [etaSeq_zero]
  change R.etaSeq (0 + 1) = min R.rate1 R.rate2
  rw [h0]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf, etaSeq_zero]
  simp [nextInUnion]

lemma etaSeq_monotone : Monotone R.etaSeq := by
  classical
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [etaSeq_succ]
  split_ifs
  · exact le_rfl
  · exact R.lt_nextInUnion.le

lemma etaSeq_nonneg (n : ℕ) : 0 ≤ R.etaSeq n :=
  R.etaSeq_zero ▸ R.etaSeq_monotone (Nat.zero_le n)

lemma etaSeq_mem (n : ℕ) : R.etaSeq n ∈ R.setS1 ∪ R.setS2 := by
  classical
  cases n with
  | zero => exact Or.inl R.zero_mem_setS1
  | succ k =>
    induction k with
    | zero =>
      rw [etaSeq_one]
      rcases le_total R.rate1 R.rate2 with h | h
      · rw [min_eq_left h]; exact Or.inl ⟨1, by simp⟩
      · rw [min_eq_right h]; exact Or.inr ⟨1, by simp⟩
    | succ k ih =>
      rw [etaSeq_succ]
      split_ifs
      · exact ih
      · exact R.nextInUnion_mem (R.etaSeq (k + 1))

/-- Stationary weight measure $\pi^{(K)}$ on $\mathbb{Z}_{>0}$. -/
def piMeasure (K : ℕ+) : Measure ℕ+ :=
  Measure.count.withDensity fun n ↦ ENNReal.ofReal (R.piWeight K n)

lemma piMeasure_def (K : ℕ+) :
    R.piMeasure K = Measure.count.withDensity fun n ↦ ENNReal.ofReal (R.piWeight K n) := by rfl

instance instIsFiniteMeasurePiMeasure (K : ℕ+) : IsFiniteMeasure (R.piMeasure K) := by
  refine ⟨?_⟩
  rw [R.piMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_count]
  exact lt_top_iff_ne_top.mpr (R.summable_piWeight K).tsum_ofReal_ne_top

end BirthDeathRates

end DiscreteRatesAndWeights

end Papers.arxiv_2204_10748

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Kunde, "There is no complete
   numerical invariant for smooth conjugacy of circle diffeomorphisms", arXiv:2209.02137v1,
   https://arxiv.org/abs/2209.02137v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2209_02137.Basic

import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Section 4.1 (Part I): Model Smooth Conjugation Map $\hat{h}_t$ and Inverse Faà di Bruno

Formalization of the base smooth conjugation map $\hat{h}_t$ on $[0, 1]$ and $\mathbb{R}$ from
Subsection 4.1 (`subsec:conj`, equations `eq:Slope` and `eq:SlopeInv`) together with higher
derivative and polynomial inverse Faà di Bruno bounds for Philipp Kunde's *There is no complete
numerical invariant for smooth conjugacy of circle diffeomorphisms* (`arXiv:2209.02137`):

- The smooth transition function `smoothBumpPsi` ($\psi = \mathrm{Real.smoothTransition}$),
  strictly increasing on $[0, 1]$, equal to $0$ on $(-\infty, 0]$ and $1$ on $[1, \infty)$, with
  global derivative bounds `abs_iteratedDeriv_smoothBumpPsi_le`.
- Both the literal 9-branch piecewise specification `hatHPiecewise` on $[0, 1]$ and the global
  $C^\infty$ 4-transition telescoping function `hatHBase` ($\hat{h}_t$), proved identical on
  $\mathbb{R}$ for all $t \in (0, 1/20]$ (`hatHBase_eq_hatHPiecewise`), along with a
  parameter-range sharpness counterexample at $t = 1/5 \in (0, 1/4)$
  (`not_wellOrdered_hatH_intervals_at_one_fifth`).
- Derivative positivity $\hat{h}_t'(x) \ge t > 0$, boundary fixing on $(-\infty, t]$ and
  $[1 - t, \infty)$, exact 5-branch affine values of $\hat{h}_t^{-1}$, slope $t^{-2}$ of
  $\hat{h}_t^2$ on $\hat{I}_t$ (`eq:Slope`) and of $\hat{h}_t^{-2}$ on $\hat{J}_t$ (`eq:SlopeInv`).
- Uniform higher-derivative estimate `abs_iteratedDeriv_hatHBase_le` and polynomial inverse
  Faà di Bruno estimate `abs_iteratedDeriv_inv_le_of_comp_id`.
-/

public section

namespace Papers.arxiv_2209_02137

open Filter Function Set
open scoped ContDiff Topology

section SmoothTransitionPsi

/-- Smooth transition function $\psi : \mathbb{R} \to [0, 1]$ used in Subsection 4.1, realized via
`Real.smoothTransition`. -/
@[expose] noncomputable def smoothBumpPsi : ℝ → ℝ :=
  Real.smoothTransition

/-- Definitional equality for `smoothBumpPsi`. -/
lemma smoothBumpPsi_def : smoothBumpPsi = Real.smoothTransition := rfl

/-- `smoothBumpPsi` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_smoothBumpPsi : ContDiff ℝ ∞ smoothBumpPsi :=
  Real.smoothTransition.contDiff

/-- `smoothBumpPsi x = 0` for `x ≤ 0`. -/
theorem smoothBumpPsi_of_nonpos {x : ℝ} (hx : x ≤ 0) : smoothBumpPsi x = 0 :=
  Real.smoothTransition.zero_of_nonpos hx

/-- `smoothBumpPsi x = 1` for `1 ≤ x`. -/
theorem smoothBumpPsi_of_one_le {x : ℝ} (hx : 1 ≤ x) : smoothBumpPsi x = 1 :=
  Real.smoothTransition.one_of_one_le hx

/-- `smoothBumpPsi x ∈ [0, 1]` for all `x : ℝ`. -/
theorem smoothBumpPsi_mem_Icc (x : ℝ) : smoothBumpPsi x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩

/-- `smoothBumpPsi` is monotone on $\mathbb{R}$. -/
theorem monotone_smoothBumpPsi : Monotone smoothBumpPsi :=
  Real.smoothTransition.monotone

/-- `smoothBumpPsi` is strictly increasing on $[0, 1]$ (§4.1, line 442). -/
theorem strictMonoOn_smoothBumpPsi : StrictMonoOn smoothBumpPsi (Icc 0 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [smoothBumpPsi_of_nonpos le_rfl]
    exact Real.smoothTransition.pos_of_pos hxy
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · rw [smoothBumpPsi_of_one_le le_rfl]
      exact Real.smoothTransition.lt_one_of_lt_one hxy
    · dsimp only [smoothBumpPsi, Real.smoothTransition]
      rw [div_lt_div_iff₀ (Real.smoothTransition.pos_denom x) (Real.smoothTransition.pos_denom y)]
      have h1 : expNegInvGlue x < expNegInvGlue y := by
        simp only [expNegInvGlue, not_le.mpr hx0, not_le.mpr (hx0.trans hxy), ↓reduceIte,
          Real.exp_lt_exp, neg_lt_neg_iff]
        exact inv_strictAnti₀ hx0 hxy
      have h2 : expNegInvGlue (1 - y) < expNegInvGlue (1 - x) := by
        have h1y : 0 < 1 - y := sub_pos.mpr hy1
        have h1x : 0 < 1 - x := sub_pos.mpr (hxy.trans hy1)
        simp only [expNegInvGlue, not_le.mpr h1y, not_le.mpr h1x, ↓reduceIte,
          Real.exp_lt_exp, neg_lt_neg_iff]
        exact inv_strictAnti₀ h1y (by linarith)
      have hp1 : 0 < expNegInvGlue x := expNegInvGlue.pos_of_pos hx0
      have hp2 : 0 < expNegInvGlue (1 - y) := expNegInvGlue.pos_of_pos (sub_pos.mpr hy1)
      nlinarith

/-- Nonnegativity of `deriv smoothBumpPsi` everywhere on $\mathbb{R}$. -/
theorem deriv_smoothBumpPsi_nonneg (x : ℝ) : 0 ≤ deriv smoothBumpPsi x :=
  monotone_smoothBumpPsi.deriv_nonneg

/-- Global upper bound constant for the $m$-th derivative of `smoothBumpPsi`. -/
noncomputable def psiDerivBound (m : ℕ) : ℝ :=
  max 1 (sSup ((fun x : ℝ ↦ |iteratedDeriv m smoothBumpPsi x|) '' Icc 0 1))

/-- `1 ≤ psiDerivBound m` for every `m : ℕ`. -/
theorem one_le_psiDerivBound (m : ℕ) : 1 ≤ psiDerivBound m := le_max_left _ _

private lemma abs_iteratedDeriv_const_le_one (m : ℕ) {c : ℝ} (hc : |c| ≤ 1) (x : ℝ) :
    |iteratedDeriv m (fun _ : ℝ ↦ c) x| ≤ 1 := by
  cases m with
  | zero => simpa using hc
  | succ k => simp [iteratedDeriv_const]

/-- Global bound `|iteratedDeriv m smoothBumpPsi x| ≤ psiDerivBound m` on all of $\mathbb{R}$. -/
theorem abs_iteratedDeriv_smoothBumpPsi_le (m : ℕ) (x : ℝ) :
    |iteratedDeriv m smoothBumpPsi x| ≤ psiDerivBound m := by
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hev : smoothBumpPsi =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hx0] with y hy using smoothBumpPsi_of_nonpos hy.le
    rw [Filter.EventuallyEq.iteratedDeriv_eq m hev]
    exact (abs_iteratedDeriv_const_le_one m (by norm_num) x).trans (one_le_psiDerivBound m)
  · rcases lt_or_ge 1 x with hx1 | hx1
    · have hev : smoothBumpPsi =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [lt_mem_nhds hx1] with y hy using smoothBumpPsi_of_one_le hy.le
      rw [Filter.EventuallyEq.iteratedDeriv_eq m hev]
      exact (abs_iteratedDeriv_const_le_one m (by norm_num) x).trans (one_le_psiDerivBound m)
    · refine le_trans ?_ (le_max_right _ _)
      refine le_csSup ?_ ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact (isCompact_Icc.image
        ((contDiff_smoothBumpPsi.continuous_iteratedDeriv m
          (WithTop.coe_le_coe.mpr le_top)).abs)).bddAbove

end SmoothTransitionPsi

section ModelMapHatH

/-- Literal 9-branch piecewise formula for $\hat{h}_t(x)$ on $[0, 1]$ from §4.1 (lines 444–456). -/
noncomputable def hatHPiecewise (t x : ℝ) : ℝ :=
  if x ≤ t then x
  else if x ≤ 2 * t then
    (1 - smoothBumpPsi (t⁻¹ * (x - t))) * x +
      smoothBumpPsi (t⁻¹ * (x - t)) * (t * (x - 1 / 4) + 3 * t)
  else if x ≤ (1 - t + 8 * t ^ 2) / 2 then
    t * (x - 1 / 4) + 3 * t
  else if x ≤ (1 - t + 10 * t ^ 2) / 2 then
    (1 - smoothBumpPsi ((t ^ 2)⁻¹ * (x - (1 - t + 8 * t ^ 2) / 2))) *
        (t * (x - 1 / 4) + 3 * t) +
      smoothBumpPsi ((t ^ 2)⁻¹ * (x - (1 - t + 8 * t ^ 2) / 2)) *
        (t⁻¹ * (x - 1 / 2) + 1 / 2)
  else if x ≤ (1 + t - 10 * t ^ 2) / 2 then
    t⁻¹ * (x - 1 / 2) + 1 / 2
  else if x ≤ (1 + t - 8 * t ^ 2) / 2 then
    (1 - smoothBumpPsi ((t ^ 2)⁻¹ * (x - (1 + t - 10 * t ^ 2) / 2))) *
        (t⁻¹ * (x - 1 / 2) + 1 / 2) +
      smoothBumpPsi ((t ^ 2)⁻¹ * (x - (1 + t - 10 * t ^ 2) / 2)) *
        (t * (x - 3 / 4) + 1 - 3 * t)
  else if x ≤ 1 - 2 * t then
    t * (x - 3 / 4) + 1 - 3 * t
  else if x ≤ 1 - t then
    (1 - smoothBumpPsi (t⁻¹ * (x - 1 + 2 * t))) * (t * (x - 3 / 4) + 1 - 3 * t) +
      smoothBumpPsi (t⁻¹ * (x - 1 + 2 * t)) * x
  else x

/-- Sharpness counterexample to the unguarded domain $t \in (0, 1/4)$ in §4.1 (line 442):
at $t = 1/5 \in (0, 1/4)$, the middle affine interval
$[\frac{1 - t + 10t^2}{2}, \frac{1 + t - 10t^2}{2}] = [3/5, 2/5]$ is inverted and
`hatHPiecewise (1 / 5)` fails to be monotone on $[0, 1]$ (`hatHPiecewise (1/5) (3/5) = 1` while
`hatHPiecewise (1/5) (4/5) = 4/5`). -/
theorem not_wellOrdered_hatH_intervals_at_one_fifth :
    let t : ℝ := 1 / 5
    t ∈ Ioo (0 : ℝ) (1 / 4) ∧
      (1 + t - 10 * t ^ 2) / 2 < (1 - t + 10 * t ^ 2) / 2 ∧
      ¬ MonotoneOn (hatHPiecewise t) (Icc 0 1) := by
  refine ⟨by norm_num, by norm_num, fun hmono ↦ ?_⟩
  have h1 : (3 / 5 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h2 : (4 / 5 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hle := hmono h1 h2 (by norm_num)
  have hv1 : hatHPiecewise (1 / 5) (3 / 5) = 1 := by
    unfold hatHPiecewise
    norm_num
    rw [smoothBumpPsi_of_one_le le_rfl]
    norm_num
  have hv2 : hatHPiecewise (1 / 5) (4 / 5) = 4 / 5 := by
    unfold hatHPiecewise
    norm_num
    rw [smoothBumpPsi_of_one_le le_rfl]
    norm_num
  linarith

private noncomputable def hatL0 (x : ℝ) : ℝ := x
private noncomputable def hatL1 (t x : ℝ) : ℝ := t * (x - 1 / 4) + 3 * t
private noncomputable def hatL2 (t x : ℝ) : ℝ := t⁻¹ * (x - 1 / 2) + 1 / 2
private noncomputable def hatL3 (t x : ℝ) : ℝ := t * (x - 3 / 4) + 1 - 3 * t

private noncomputable def hatEta1 (t x : ℝ) : ℝ := smoothBumpPsi (t⁻¹ * (x - t))
private noncomputable def hatEta2 (t x : ℝ) : ℝ :=
  smoothBumpPsi ((t ^ 2)⁻¹ * (x - (1 - t + 8 * t ^ 2) / 2))
private noncomputable def hatEta3 (t x : ℝ) : ℝ :=
  smoothBumpPsi ((t ^ 2)⁻¹ * (x - (1 + t - 10 * t ^ 2) / 2))
private noncomputable def hatEta4 (t x : ℝ) : ℝ := smoothBumpPsi (t⁻¹ * (x - 1 + 2 * t))

/-- Smooth compactly supported perturbation $\delta_t(x) = \hat{h}_t(x) - x$ on $\mathbb{R}$. -/
noncomputable def hatHDelta (t x : ℝ) : ℝ :=
  hatEta1 t x * (hatL1 t x - hatL0 x) +
    hatEta2 t x * (hatL2 t x - hatL1 t x) +
    hatEta3 t x * (hatL3 t x - hatL2 t x) +
    hatEta4 t x * (hatL0 x - hatL3 t x)

/-- Global $C^\infty$ model conjugation map $\hat{h}_t(x) = x + \delta_t(x)$ on $\mathbb{R}$. -/
@[expose] noncomputable def hatHBase (t x : ℝ) : ℝ :=
  x + hatHDelta t x

/-- Definitional equality for `hatHBase`. -/
lemma hatHBase_def (t x : ℝ) : hatHBase t x = x + hatHDelta t x := rfl

/-- `hatHDelta t` is $C^\infty$ on $\mathbb{R}$ for every `t : ℝ`. -/
theorem contDiff_hatHDelta (t : ℝ) : ContDiff ℝ ∞ (hatHDelta t) := by
  have hη1 : ContDiff ℝ ∞ (hatEta1 t) :=
    contDiff_smoothBumpPsi.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hη2 : ContDiff ℝ ∞ (hatEta2 t) :=
    contDiff_smoothBumpPsi.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hη3 : ContDiff ℝ ∞ (hatEta3 t) :=
    contDiff_smoothBumpPsi.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hη4 : ContDiff ℝ ∞ (hatEta4 t) :=
    contDiff_smoothBumpPsi.comp
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).add contDiff_const))
  have hL0 : ContDiff ℝ ∞ hatL0 := contDiff_id
  have hL1 : ContDiff ℝ ∞ (hatL1 t) :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const
  have hL2 : ContDiff ℝ ∞ (hatL2 t) :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const
  have hL3 : ContDiff ℝ ∞ (hatL3 t) :=
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const).sub contDiff_const
  exact (((hη1.mul (hL1.sub hL0)).add (hη2.mul (hL2.sub hL1))).add
    (hη3.mul (hL3.sub hL2))).add (hη4.mul (hL0.sub hL3))

/-- `hatHBase t` is $C^\infty$ on $\mathbb{R}$ for every `t : ℝ`. -/
theorem contDiff_hatHBase (t : ℝ) : ContDiff ℝ ∞ (hatHBase t) :=
  contDiff_id.add (contDiff_hatHDelta t)

private lemma hatH_breakpoints_lt {t : ℝ} (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) :
    t < 2 * t ∧
      2 * t < (1 - t + 8 * t ^ 2) / 2 ∧
      (1 - t + 8 * t ^ 2) / 2 < (1 - t + 10 * t ^ 2) / 2 ∧
      (1 - t + 10 * t ^ 2) / 2 < (1 + t - 10 * t ^ 2) / 2 ∧
      (1 + t - 10 * t ^ 2) / 2 < (1 + t - 8 * t ^ 2) / 2 ∧
      (1 + t - 8 * t ^ 2) / 2 < 1 - 2 * t ∧
      1 - 2 * t < 1 - t :=
  ⟨by linarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by linarith⟩

/-- `hatHDelta t x = 0` for all `x ≤ t` when `0 < t ≤ 1 / 20`. -/
theorem hatHDelta_eq_zero_of_le {t x : ℝ} (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) (hx : x ≤ t) :
    hatHDelta t x = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hatH_breakpoints_lt ht0 ht20
  have hη1 : hatEta1 t x = 0 :=
    smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht0.le) (by linarith))
  have hη2 : hatEta2 t x = 0 :=
    smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  have hη3 : hatEta3 t x = 0 :=
    smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  have hη4 : hatEta4 t x = 0 :=
    smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht0.le) (by linarith))
  simp [hatHDelta, hη1, hη2, hη3, hη4]

/-- `hatHDelta t x = 0` for all `1 - t ≤ x` when `0 < t ≤ 1 / 20`. -/
theorem hatHDelta_eq_zero_of_ge {t x : ℝ} (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) (hx : 1 - t ≤ x) :
    hatHDelta t x = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hatH_breakpoints_lt ht0 ht20
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht0
  have hη1 : hatEta1 t x = 1 := smoothBumpPsi_of_one_le <| by
    rw [inv_mul_eq_div, one_le_div ht0]; linarith
  have hη2 : hatEta2 t x = 1 := smoothBumpPsi_of_one_le <| by
    rw [inv_mul_eq_div, one_le_div ht2_pos]; linarith
  have hη3 : hatEta3 t x = 1 := smoothBumpPsi_of_one_le <| by
    rw [inv_mul_eq_div, one_le_div ht2_pos]; linarith
  have hη4 : hatEta4 t x = 1 := smoothBumpPsi_of_one_le <| by
    rw [inv_mul_eq_div, one_le_div ht0]; linarith
  unfold hatHDelta
  rw [hη1, hη2, hη3, hη4]
  ring

/-- `hatHBase t` agrees identically with Kunde's 9-branch formula `hatHPiecewise t` on $\mathbb{R}$
whenever $0 < t \le 1 / 20$. -/
theorem hatHBase_eq_hatHPiecewise {t : ℝ} (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) (x : ℝ) :
    hatHBase t x = hatHPiecewise t x := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hatH_breakpoints_lt ht0 ht20
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht0
  by_cases c1 : x ≤ t
  · rw [hatHBase_def, hatHDelta_eq_zero_of_le ht0 ht20 c1, add_zero]
    unfold hatHPiecewise; simp only [c1, ↓reduceIte]
  by_cases c2 : x ≤ 2 * t
  · have hη2 : hatEta2 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    have hη3 : hatEta3 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    have hη4 : hatEta4 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    unfold hatHPiecewise hatHBase hatHDelta hatEta1 hatL0 hatL1
    simp only [c1, c2, ↓reduceIte]; rw [hη2, hη3, hη4]; ring
  by_cases c3 : x ≤ (1 - t + 8 * t ^ 2) / 2
  · have hη1 : hatEta1 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht0]; linarith
    have hη2 : hatEta2 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    have hη3 : hatEta3 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    have hη4 : hatEta4 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    unfold hatHPiecewise hatHBase hatHDelta hatL0 hatL1
    simp only [c1, c2, c3, ↓reduceIte]; rw [hη1, hη2, hη3, hη4]; ring
  by_cases c4 : x ≤ (1 - t + 10 * t ^ 2) / 2
  · have hη1 : hatEta1 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht0]; linarith
    have hη3 : hatEta3 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    have hη4 : hatEta4 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    unfold hatHPiecewise hatHBase hatHDelta hatEta2 hatL0 hatL1 hatL2
    simp only [c1, c2, c3, c4, ↓reduceIte]; rw [hη1, hη3, hη4]; ring
  by_cases c5 : x ≤ (1 + t - 10 * t ^ 2) / 2
  · have hη1 : hatEta1 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht0]; linarith
    have hη2 : hatEta2 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht2_pos]; linarith
    have hη3 : hatEta3 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    have hη4 : hatEta4 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    unfold hatHPiecewise hatHBase hatHDelta hatL0 hatL1 hatL2
    simp only [c1, c2, c3, c4, c5, ↓reduceIte]; rw [hη1, hη2, hη3, hη4]; ring
  by_cases c6 : x ≤ (1 + t - 8 * t ^ 2) / 2
  · have hη1 : hatEta1 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht0]; linarith
    have hη2 : hatEta2 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht2_pos]; linarith
    have hη4 : hatEta4 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    unfold hatHPiecewise hatHBase hatHDelta hatEta3 hatL0 hatL1 hatL2 hatL3
    simp only [c1, c2, c3, c4, c5, c6, ↓reduceIte]; rw [hη1, hη2, hη4]; ring
  by_cases c7 : x ≤ 1 - 2 * t
  · have hη1 : hatEta1 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht0]; linarith
    have hη2 : hatEta2 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht2_pos]; linarith
    have hη3 : hatEta3 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht2_pos]; linarith
    have hη4 : hatEta4 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    unfold hatHPiecewise hatHBase hatHDelta hatL0 hatL1 hatL2 hatL3
    simp only [c1, c2, c3, c4, c5, c6, c7, ↓reduceIte]; rw [hη1, hη2, hη3, hη4]; ring
  by_cases c8 : x ≤ 1 - t
  · have hη1 : hatEta1 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht0]; linarith
    have hη2 : hatEta2 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht2_pos]; linarith
    have hη3 : hatEta3 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht2_pos]; linarith
    unfold hatHPiecewise hatHBase hatHDelta hatEta4 hatL0 hatL1 hatL2 hatL3
    simp only [c1, c2, c3, c4, c5, c6, c7, c8, ↓reduceIte]; rw [hη1, hη2, hη3]; ring
  · rw [hatHBase_def, hatHDelta_eq_zero_of_ge ht0 ht20 (le_of_not_ge c8), add_zero]
    unfold hatHPiecewise
    simp only [c1, c2, c3, c4, c5, c6, c7, c8, ↓reduceIte]

private lemma deriv_smoothBump_affine_mul_nonneg {c a : ℝ} (hc : 0 < c) {D : ℝ → ℝ}
    (hD : ∀ y ∈ Icc a (a + c⁻¹), 0 ≤ D y) (x : ℝ) :
    0 ≤ deriv (fun y ↦ smoothBumpPsi (c * (y - a))) x * D x := by
  have hd : HasDerivAt (fun y ↦ smoothBumpPsi (c * (y - a)))
      (deriv smoothBumpPsi (c * (x - a)) * c) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ c * (y - a)) c x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul c
    exact ((contDiff_smoothBumpPsi.differentiable
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) _).hasDerivAt).comp x h1
  rcases lt_or_ge x a with hxa | hxa
  · have hev : (fun y ↦ smoothBumpPsi (c * (y - a))) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hxa] with y hy
      exact smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith))
    rw [Filter.EventuallyEq.deriv_eq hev, deriv_const, zero_mul]
  · rcases lt_or_ge (a + c⁻¹) x with hxb | hxb
    · have hev : (fun y ↦ smoothBumpPsi (c * (y - a))) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [lt_mem_nhds hxb] with y hy
        refine smoothBumpPsi_of_one_le ?_
        have hsub : c⁻¹ < y - a := by linarith
        calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
          _ ≤ c * (y - a) := mul_le_mul_of_nonneg_left hsub.le hc.le
      rw [Filter.EventuallyEq.deriv_eq hev, deriv_const, zero_mul]
    · rw [hd.deriv]
      exact mul_nonneg (mul_nonneg (deriv_smoothBumpPsi_nonneg _) hc.le) (hD x ⟨hxa, hxb⟩)

private lemma hasDerivAt_affine_line (u v x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ u * y + v) u x := by
  have h := ((hasDerivAt_id' x).const_mul u).add_const v
  rwa [mul_one] at h

/-- Uniform derivative lower bound $\hat{h}_t'(x) \ge t > 0$ for all $x \in \mathbb{R}$ when
$0 < t \le 1 / 20$. -/
theorem deriv_hatHBase_ge {t : ℝ} (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) (x : ℝ) :
    t ≤ deriv (hatHBase t) x := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hatH_breakpoints_lt ht0 ht20
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht0
  have hd_psi := contDiff_smoothBumpPsi.differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  have hd_η1 : DifferentiableAt ℝ (hatEta1 t) x :=
    hd_psi.differentiableAt.comp x
      ((differentiableAt_const _).mul (differentiableAt_id.sub_const _))
  have hd_η2 : DifferentiableAt ℝ (hatEta2 t) x :=
    hd_psi.differentiableAt.comp x
      ((differentiableAt_const _).mul (differentiableAt_id.sub_const _))
  have hd_η3 : DifferentiableAt ℝ (hatEta3 t) x :=
    hd_psi.differentiableAt.comp x
      ((differentiableAt_const _).mul (differentiableAt_id.sub_const _))
  have hd_η4 : DifferentiableAt ℝ (hatEta4 t) x := by
    have hrew : hatEta4 t = fun y ↦ smoothBumpPsi (t⁻¹ * (y - (1 - 2 * t))) :=
      funext fun y ↦ by unfold hatEta4; ring_nf
    rw [hrew]
    exact hd_psi.differentiableAt.comp x
      ((differentiableAt_const _).mul (differentiableAt_id.sub_const _))
  have hd1 : HasDerivAt (fun y ↦ hatL1 t y - hatL0 y) (t - 1) x :=
    (hasDerivAt_affine_line (t - 1) ((11 / 4) * t) x).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by unfold hatL1 hatL0; ring)
  have hd2 : HasDerivAt (fun y ↦ hatL2 t y - hatL1 t y) (t⁻¹ - t) x :=
    (hasDerivAt_affine_line (t⁻¹ - t) (1 / 2 - (1 / 2) * t⁻¹ - (11 / 4) * t)
      x).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by unfold hatL2 hatL1; ring)
  have hd3 : HasDerivAt (fun y ↦ hatL3 t y - hatL2 t y) (t - t⁻¹) x :=
    (hasDerivAt_affine_line (t - t⁻¹) (1 / 2 + (1 / 2) * t⁻¹ - (15 / 4) * t)
      x).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by unfold hatL3 hatL2; ring)
  have hd4 : HasDerivAt (fun y ↦ hatL0 y - hatL3 t y) (1 - t) x :=
    (hasDerivAt_affine_line (1 - t) ((15 / 4) * t - 1) x).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by unfold hatL0 hatL3; ring)
  have hsum_d := (hasDerivAt_id' x).add
    ((((hd_η1.hasDerivAt.mul hd1).add (hd_η2.hasDerivAt.mul hd2)).add
      (hd_η3.hasDerivAt.mul hd3)).add (hd_η4.hasDerivAt.mul hd4))
  have htot : HasDerivAt (hatHBase t) _ x :=
    hsum_d.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      unfold hatHBase hatHDelta; simp only [Pi.add_apply, Pi.mul_apply])
  rw [htot.deriv]
  have hord12 : hatEta2 t x ≤ hatEta1 t x := by
    rcases le_or_gt x (2 * t) with h | h
    · rw [show hatEta2 t x = 0 from smoothBumpPsi_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))]
      exact (smoothBumpPsi_mem_Icc _).1
    · rw [show hatEta1 t x = 1 from smoothBumpPsi_of_one_le
        (by rw [inv_mul_eq_div, one_le_div ht0]; linarith)]
      exact (smoothBumpPsi_mem_Icc _).2
  have hord23 : hatEta3 t x ≤ hatEta2 t x := by
    rcases le_or_gt x ((1 - t + 10 * t ^ 2) / 2) with h | h
    · rw [show hatEta3 t x = 0 from smoothBumpPsi_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))]
      exact (smoothBumpPsi_mem_Icc _).1
    · rw [show hatEta2 t x = 1 from smoothBumpPsi_of_one_le
        (by rw [inv_mul_eq_div, one_le_div ht2_pos]; linarith)]
      exact (smoothBumpPsi_mem_Icc _).2
  have hord34 : hatEta4 t x ≤ hatEta3 t x := by
    rcases le_or_gt x ((1 + t - 8 * t ^ 2) / 2) with h | h
    · rw [show hatEta4 t x = 0 from smoothBumpPsi_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))]
      exact (smoothBumpPsi_mem_Icc _).1
    · rw [show hatEta3 t x = 1 from smoothBumpPsi_of_one_le
        (by rw [inv_mul_eq_div, one_le_div ht2_pos]; linarith)]
      exact (smoothBumpPsi_mem_Icc _).2
  have hη1_le : hatEta1 t x ≤ 1 := (smoothBumpPsi_mem_Icc _).2
  have hη4_nn : 0 ≤ hatEta4 t x := (smoothBumpPsi_mem_Icc _).1
  have ht1 : t ≤ 1 := by linarith
  have ht_inv_ge : t ≤ t⁻¹ := ht1.trans ((one_le_inv₀ ht0).mpr ht1)
  have hconv : t ≤ 1 + hatEta1 t x * (t - 1) + hatEta2 t x * (t⁻¹ - t) +
      hatEta3 t x * (t - t⁻¹) + hatEta4 t x * (1 - t) := by
    have hrew : 1 + hatEta1 t x * (t - 1) + hatEta2 t x * (t⁻¹ - t) +
        hatEta3 t x * (t - t⁻¹) + hatEta4 t x * (1 - t) =
        (1 - hatEta1 t x) * 1 + (hatEta1 t x - hatEta2 t x) * t +
          (hatEta2 t x - hatEta3 t x) * t⁻¹ + (hatEta3 t x - hatEta4 t x) * t +
          hatEta4 t x * 1 := by ring
    rw [hrew]; nlinarith
  have hp1 : 0 ≤ deriv (hatEta1 t) x * (hatL1 t x - hatL0 x) := by
    refine deriv_smoothBump_affine_mul_nonneg (a := t) (D := fun y ↦ hatL1 t y - hatL0 y)
      (inv_pos.mpr ht0) (fun y hy ↦ ?_) x
    rw [inv_inv] at hy; dsimp [hatL1, hatL0]; nlinarith [hy.1, hy.2]
  have hp2 : 0 ≤ deriv (hatEta2 t) x * (hatL2 t x - hatL1 t x) := by
    refine deriv_smoothBump_affine_mul_nonneg (a := (1 - t + 8 * t ^ 2) / 2)
      (D := fun y ↦ hatL2 t y - hatL1 t y) (inv_pos.mpr ht2_pos) (fun y hy ↦ ?_) x
    rw [inv_inv] at hy
    have hmul : 0 ≤ t * (hatL2 t y - hatL1 t y) := by
      have heq : t * (hatL2 t y - hatL1 t y) =
          (y - 1 / 2) + t / 2 - t ^ 2 * (y - 1 / 4) - 3 * t ^ 2 := by
        dsimp [hatL2, hatL1]; field_simp [ht0.ne']; ring
      rw [heq]; nlinarith [hy.1, hy.2, sq_nonneg t]
    exact nonneg_of_mul_nonneg_right hmul ht0
  have hp3 : 0 ≤ deriv (hatEta3 t) x * (hatL3 t x - hatL2 t x) := by
    refine deriv_smoothBump_affine_mul_nonneg (a := (1 + t - 10 * t ^ 2) / 2)
      (D := fun y ↦ hatL3 t y - hatL2 t y) (inv_pos.mpr ht2_pos) (fun y hy ↦ ?_) x
    rw [inv_inv] at hy
    have hmul : 0 ≤ t * (hatL3 t y - hatL2 t y) := by
      have heq : t * (hatL3 t y - hatL2 t y) =
          t ^ 2 * (y - 3 / 4) + t / 2 - 3 * t ^ 2 - (y - 1 / 2) := by
        dsimp [hatL3, hatL2]; field_simp [ht0.ne']; ring
      rw [heq]; nlinarith [hy.1, hy.2, sq_nonneg t]
    exact nonneg_of_mul_nonneg_right hmul ht0
  have hp4 : 0 ≤ deriv (hatEta4 t) x * (hatL0 x - hatL3 t x) := by
    have hrew : hatEta4 t = fun y ↦ smoothBumpPsi (t⁻¹ * (y - (1 - 2 * t))) :=
      funext fun y ↦ by unfold hatEta4; ring_nf
    rw [hrew]
    refine deriv_smoothBump_affine_mul_nonneg (a := 1 - 2 * t)
      (D := fun y ↦ hatL0 y - hatL3 t y) (inv_pos.mpr ht0) (fun y hy ↦ ?_) x
    rw [inv_inv] at hy; dsimp [hatL0, hatL3]; nlinarith [hy.1, hy.2]
  linarith

/-- `hatHBase t` is strictly increasing on $\mathbb{R}$ when $0 < t \le 1 / 20$. -/
theorem strictMono_hatHBase {t : ℝ} (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) :
    StrictMono (hatHBase t) :=
  strictMono_of_deriv_pos fun x ↦ ht0.trans_le (deriv_hatHBase_ge ht0 ht20 x)

/-- `hatHBase t` is surjective on $\mathbb{R}$ when $0 < t \le 1 / 20$. -/
theorem surjective_hatHBase {t : ℝ} (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) :
    Surjective (hatHBase t) := by
  intro y
  let a : ℝ := min 0 y
  let b : ℝ := max 1 y
  have ha : hatHBase t a ≤ y := by
    have h1 : a ≤ t := (min_le_left 0 y).trans ht0.le
    rw [hatHBase_def, hatHDelta_eq_zero_of_le ht0 ht20 h1, add_zero]
    exact min_le_right 0 y
  have hb : y ≤ hatHBase t b := by
    have h1 : 1 - t ≤ b := (by linarith : 1 - t ≤ 1).trans (le_max_left 1 y)
    rw [hatHBase_def, hatHDelta_eq_zero_of_ge ht0 ht20 h1, add_zero]
    exact le_max_right 1 y
  have hab : a ≤ b := (min_le_left 0 y).trans (zero_le_one.trans (le_max_left 1 y))
  obtain ⟨x, _, hx⟩ :=
    intermediate_value_Icc hab (contDiff_hatHBase t).continuous.continuousOn ⟨ha, hb⟩
  exact ⟨x, hx⟩

/-- Homeomorphism of $\mathbb{R}$ induced by `hatHBase t` for $0 < t \le 1 / 20$. -/
@[expose] noncomputable def hatHBaseHomeo (t : ℝ) (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) : ℝ ≃ₜ ℝ :=
  ((strictMono_hatHBase ht0 ht20).orderIsoOfSurjective (hatHBase t)
    (surjective_hatHBase ht0 ht20)).toHomeomorph

/-- Evaluation of `hatHBaseHomeo`. -/
@[simp] theorem hatHBaseHomeo_apply {t : ℝ} (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) (x : ℝ) :
    hatHBaseHomeo t ht0 ht20 x = hatHBase t x := by
  simp [hatHBaseHomeo]

/-- The interval $\hat{I}_t = [\frac{1}{2} - \frac{t^2}{4}, \frac{1}{2} + \frac{t^2}{4}]$ from
equation `eq:Slope` (§4.1, line 469). -/
noncomputable def hatSlopeI (t : ℝ) : Set ℝ :=
  Icc (1 / 2 - t ^ 2 / 4) (1 / 2 + t ^ 2 / 4)

/-- First component of $\hat{J}_t$ in equation `eq:SlopeInv` (§4.1, line 484). -/
noncomputable def hatSlopeJ1 (t : ℝ) : Set ℝ :=
  Icc (3 * t - t / 4 + 3 * t ^ 2 - t ^ 2 / 8) (3 * t - t / 4 + 3 * t ^ 2 + t ^ 2 / 8)

/-- Second component of $\hat{J}_t$ in equation `eq:SlopeInv` (§4.1, line 484). -/
noncomputable def hatSlopeJ2 (t : ℝ) : Set ℝ :=
  Icc (1 - 3 * t + t / 4 - 3 * t ^ 2 - t ^ 2 / 8) (1 - 3 * t + t / 4 - 3 * t ^ 2 + t ^ 2 / 8)

/-- Full union $\hat{J}_t = \hat{J}_{t,1} \cup \hat{J}_{t,2}$ in equation `eq:SlopeInv` (§4.1). -/
noncomputable def hatSlopeJ (t : ℝ) : Set ℝ :=
  hatSlopeJ1 t ∪ hatSlopeJ2 t

/-- Affine values of $\hat{h}_t(x)$ on its five linear pieces in $[0, 1]$. -/
theorem hatHBase_affine_pieces {t : ℝ} (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) :
    (∀ x ≤ t, hatHBase t x = x) ∧
      (∀ x ∈ Icc (2 * t) ((1 - t + 8 * t ^ 2) / 2),
        hatHBase t x = t * (x - 1 / 4) + 3 * t) ∧
      (∀ x ∈ Icc ((1 - t + 10 * t ^ 2) / 2) ((1 + t - 10 * t ^ 2) / 2),
        hatHBase t x = t⁻¹ * (x - 1 / 2) + 1 / 2) ∧
      (∀ x ∈ Icc ((1 + t - 8 * t ^ 2) / 2) (1 - 2 * t),
        hatHBase t x = t * (x - 3 / 4) + 1 - 3 * t) ∧
      (∀ x ≥ 1 - t, hatHBase t x = x) := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hatH_breakpoints_lt ht0 ht20
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht0
  refine ⟨fun x hx ↦ by rw [hatHBase_def, hatHDelta_eq_zero_of_le ht0 ht20 hx, add_zero],
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ by rw [hatHBase_def, hatHDelta_eq_zero_of_ge ht0 ht20 hx, add_zero]⟩
  · have hη1 : hatEta1 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht0]; linarith [hx.1]
    have hη2 : hatEta2 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hx.2]))
    have hη3 : hatEta3 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hx.2]))
    have hη4 : hatEta4 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hx.2]))
    unfold hatHBase hatHDelta hatL0 hatL1
    rw [hη1, hη2, hη3, hη4]; ring
  · have hη1 : hatEta1 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht0]; linarith [hx.1]
    have hη2 : hatEta2 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht2_pos]; linarith [hx.1]
    have hη3 : hatEta3 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hx.2]))
    have hη4 : hatEta4 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hx.2]))
    unfold hatHBase hatHDelta hatL0 hatL1 hatL2
    rw [hη1, hη2, hη3, hη4]; ring
  · have hη1 : hatEta1 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht0]; linarith [hx.1]
    have hη2 : hatEta2 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht2_pos]; linarith [hx.1]
    have hη3 : hatEta3 t x = 1 := smoothBumpPsi_of_one_le <| by
      rw [inv_mul_eq_div, one_le_div ht2_pos]; linarith [hx.1]
    have hη4 : hatEta4 t x = 0 :=
      smoothBumpPsi_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hx.2]))
    unfold hatHBase hatHDelta hatL0 hatL1 hatL2 hatL3
    rw [hη1, hη2, hη3, hη4]; ring

/-- Affine values of $\hat{h}_t^{-1}(y)$ on its five linear pieces in $[0, 1]$ (§4.1,
lines 474–480). -/
theorem hatHBaseHomeo_symm_affine_pieces {t : ℝ} (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) :
    let G := ⇑(hatHBaseHomeo t ht0 ht20).symm
    (∀ y ≤ t, G y = y) ∧
      (∀ y ∈ Icc (3 * t - (t - 8 * t ^ 2) / 4) (3 * t + (t - 2 * t ^ 2) / 4),
        G y = t⁻¹ * (y - 3 * t) + 1 / 4) ∧
      (∀ y ∈ Icc (5 * t) (1 - 5 * t),
        G y = t * (y - 1 / 2) + 1 / 2) ∧
      (∀ y ∈ Icc (1 - 3 * t - (t - 2 * t ^ 2) / 4) (1 - 3 * t + (t - 8 * t ^ 2) / 4),
        G y = t⁻¹ * (y - 1 + 3 * t) + 3 / 4) ∧
      (∀ y ≥ 1 - t, G y = y) := by
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hatHBase_affine_pieces ht0 ht20
  refine ⟨fun y hy ↦ (hatHBaseHomeo t ht0 ht20).symm_apply_eq.mpr (hp1 y hy).symm,
    fun y hy ↦ (hatHBaseHomeo t ht0 ht20).symm_apply_eq.mpr ?_,
    fun y hy ↦ (hatHBaseHomeo t ht0 ht20).symm_apply_eq.mpr ?_,
    fun y hy ↦ (hatHBaseHomeo t ht0 ht20).symm_apply_eq.mpr ?_,
    fun y hy ↦ (hatHBaseHomeo t ht0 ht20).symm_apply_eq.mpr (hp5 y hy).symm⟩
  · have hx : t⁻¹ * (y - 3 * t) + 1 / 4 ∈ Icc (2 * t) ((1 - t + 8 * t ^ 2) / 2) := by
      constructor
      · have hmul : 0 ≤ t * (t⁻¹ * (y - 3 * t) + 1 / 4 - 2 * t) := by
          have heq : t * (t⁻¹ * (y - 3 * t) + 1 / 4 - 2 * t) =
              y - (3 * t - (t - 8 * t ^ 2) / 4) := by field_simp [ht0.ne']; ring
          rw [heq]; linarith [hy.1]
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul ht0)
      · have hmul : 0 ≤ t * ((1 - t + 8 * t ^ 2) / 2 - (t⁻¹ * (y - 3 * t) + 1 / 4)) := by
          have heq : t * ((1 - t + 8 * t ^ 2) / 2 - (t⁻¹ * (y - 3 * t) + 1 / 4)) =
              (3 * t + (t - 2 * t ^ 2) / 4) - y + 4 * t ^ 3 := by field_simp [ht0.ne']; ring
          rw [heq]; have : 0 < t ^ 3 := pow_pos ht0 3; linarith [hy.2]
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul ht0)
    rw [hatHBaseHomeo_apply, hp2 _ hx]; field_simp [ht0.ne']; ring
  · have hx : t * (y - 1 / 2) + 1 / 2 ∈
        Icc ((1 - t + 10 * t ^ 2) / 2) ((1 + t - 10 * t ^ 2) / 2) :=
      ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
    rw [hatHBaseHomeo_apply, hp3 _ hx]; field_simp [ht0.ne']; ring
  · have hx : t⁻¹ * (y - 1 + 3 * t) + 3 / 4 ∈ Icc ((1 + t - 8 * t ^ 2) / 2) (1 - 2 * t) := by
      constructor
      · have hmul : 0 ≤ t * (t⁻¹ * (y - 1 + 3 * t) + 3 / 4 - (1 + t - 8 * t ^ 2) / 2) := by
          have heq : t * (t⁻¹ * (y - 1 + 3 * t) + 3 / 4 - (1 + t - 8 * t ^ 2) / 2) =
              y - (1 - 3 * t - (t - 2 * t ^ 2) / 4) + 4 * t ^ 3 := by field_simp [ht0.ne']; ring
          rw [heq]; have : 0 < t ^ 3 := pow_pos ht0 3; linarith [hy.1]
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul ht0)
      · have hmul : 0 ≤ t * ((1 - 2 * t) - (t⁻¹ * (y - 1 + 3 * t) + 3 / 4)) := by
          have heq : t * ((1 - 2 * t) - (t⁻¹ * (y - 1 + 3 * t) + 3 / 4)) =
              (1 - 3 * t + (t - 8 * t ^ 2) / 4) - y := by field_simp [ht0.ne']; ring
          rw [heq]; linarith [hy.2]
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul ht0)
    rw [hatHBaseHomeo_apply, hp4 _ hx]; field_simp [ht0.ne']; ring

/-- **Slope $t^{-2}$ of $\hat{h}_t^2$ on $\hat{I}_t$ (`eq:Slope`, §4.1)**: for $0 < t \le 1 / 20$
and $x \in \hat{I}_t$, $\hat{h}_t(\hat{h}_t(x)) = t^{-2}(x - 1/2) + 1/2$. -/
theorem hatHBase_sq_on_hatSlopeI {t : ℝ} (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) {x : ℝ}
    (hx : x ∈ hatSlopeI t) :
    hatHBase t (hatHBase t x) = (t ^ 2)⁻¹ * (x - 1 / 2) + 1 / 2 := by
  have hp3 := (hatHBase_affine_pieces ht0 ht20).2.2.1
  have hx_mid : x ∈ Icc ((1 - t + 10 * t ^ 2) / 2) ((1 + t - 10 * t ^ 2) / 2) :=
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  rw [hp3 x hx_mid]
  have hfx_mid : t⁻¹ * (x - 1 / 2) + 1 / 2 ∈
      Icc ((1 - t + 10 * t ^ 2) / 2) ((1 + t - 10 * t ^ 2) / 2) := by
    constructor
    · have hmul : 0 ≤ t * ((t⁻¹ * (x - 1 / 2) + 1 / 2) - (1 - t + 10 * t ^ 2) / 2) := by
        have heq : t * ((t⁻¹ * (x - 1 / 2) + 1 / 2) - (1 - t + 10 * t ^ 2) / 2) =
            (x - (1 / 2 - t ^ 2 / 4)) + t ^ 2 * (1 / 4 - 5 * t) := by
          field_simp [ht0.ne']; ring
        rw [heq]; nlinarith [hx.1, sq_nonneg t]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul ht0)
    · have hmul : 0 ≤ t * ((1 + t - 10 * t ^ 2) / 2 - (t⁻¹ * (x - 1 / 2) + 1 / 2)) := by
        have heq : t * ((1 + t - 10 * t ^ 2) / 2 - (t⁻¹ * (x - 1 / 2) + 1 / 2)) =
            ((1 / 2 + t ^ 2 / 4) - x) + t ^ 2 * (1 / 4 - 5 * t) := by
          field_simp [ht0.ne']; ring
        rw [heq]; nlinarith [hx.2, sq_nonneg t]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul ht0)
  rw [hp3 _ hfx_mid]; field_simp [ht0.ne']; ring

/-- **Slope $t^{-2}$ of $\hat{h}_t^{-2}$ on both components of $\hat{J}_t$ (`eq:SlopeInv`, §4.1)**:
for $0 < t \le 1 / 20$, $\hat{h}_t^{-2}(y) - \hat{h}_t^{-2}(x) = t^{-2}(y - x)$ for all
$x, y \in \hat{J}_{t,1}$ and for all $x, y \in \hat{J}_{t,2}$. -/
theorem hatHBaseHomeo_symm_sq_slope {t : ℝ} (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) :
    let G := ⇑(hatHBaseHomeo t ht0 ht20).symm
    (∀ x ∈ hatSlopeJ1 t, ∀ y ∈ hatSlopeJ1 t, G (G y) - G (G x) = (t ^ 2)⁻¹ * (y - x)) ∧
      (∀ x ∈ hatSlopeJ2 t, ∀ y ∈ hatSlopeJ2 t, G (G y) - G (G x) = (t ^ 2)⁻¹ * (y - x)) := by
  obtain ⟨_, hg2, _, hg4, _⟩ := hatHBaseHomeo_symm_affine_pieces ht0 ht20
  let G := ⇑(hatHBaseHomeo t ht0 ht20).symm
  have hg2G : ∀ y ∈ Icc (3 * t - (t - 8 * t ^ 2) / 4) (3 * t + (t - 2 * t ^ 2) / 4),
      G y = t⁻¹ * (y - 3 * t) + 1 / 4 := hg2
  have hg4G : ∀ y ∈ Icc (1 - 3 * t - (t - 2 * t ^ 2) / 4) (1 - 3 * t + (t - 8 * t ^ 2) / 4),
      G y = t⁻¹ * (y - 1 + 3 * t) + 3 / 4 := hg4
  change (∀ x ∈ hatSlopeJ1 t, ∀ y ∈ hatSlopeJ1 t, G (G y) - G (G x) = (t ^ 2)⁻¹ * (y - x)) ∧
    (∀ x ∈ hatSlopeJ2 t, ∀ y ∈ hatSlopeJ2 t, G (G y) - G (G x) = (t ^ 2)⁻¹ * (y - x))
  have hJ1 : ∀ u ∈ hatSlopeJ1 t,
      G (G u) = (t ^ 2)⁻¹ * (u - (3 * t - t / 4 + 3 * t ^ 2)) + 1 / 4 := fun u hu ↦ by
    have hu_in : u ∈ Icc (3 * t - (t - 8 * t ^ 2) / 4) (3 * t + (t - 2 * t ^ 2) / 4) :=
      ⟨by nlinarith [hu.1, sq_nonneg t], by nlinarith [hu.2, sq_nonneg t]⟩
    have h1 : G u = t⁻¹ * (u - 3 * t) + 1 / 4 := hg2G u hu_in
    have hgu_in : G u ∈ Icc (3 * t - (t - 8 * t ^ 2) / 4) (3 * t + (t - 2 * t ^ 2) / 4) := by
      rw [h1]; constructor
      · have hmul : 0 ≤ t * ((t⁻¹ * (u - 3 * t) + 1 / 4) - (3 * t - (t - 8 * t ^ 2) / 4)) := by
          have heq : t * ((t⁻¹ * (u - 3 * t) + 1 / 4) - (3 * t - (t - 8 * t ^ 2) / 4)) =
              (u - (3 * t - t / 4 + 3 * t ^ 2 - t ^ 2 / 8)) +
                t ^ 2 * (1 / 8 - 2 * t) := by field_simp [ht0.ne']; ring
          rw [heq]; nlinarith [hu.1, sq_nonneg t]
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul ht0)
      · have hmul : 0 ≤ t * ((3 * t + (t - 2 * t ^ 2) / 4) - (t⁻¹ * (u - 3 * t) + 1 / 4)) := by
          have heq : t * ((3 * t + (t - 2 * t ^ 2) / 4) - (t⁻¹ * (u - 3 * t) + 1 / 4)) =
              ((3 * t - t / 4 + 3 * t ^ 2 + t ^ 2 / 8) - u) +
                t ^ 2 * (1 / 8 - t / 2) := by field_simp [ht0.ne']; ring
          rw [heq]; nlinarith [hu.2, sq_nonneg t]
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul ht0)
    rw [hg2G (G u) hgu_in, h1]; field_simp [ht0.ne']; ring
  have hJ2 : ∀ u ∈ hatSlopeJ2 t,
      G (G u) = (t ^ 2)⁻¹ * (u - (1 - 3 * t + t / 4 - 3 * t ^ 2)) + 3 / 4 :=
    fun u hu ↦ by
      have hu_in : u ∈
          Icc (1 - 3 * t - (t - 2 * t ^ 2) / 4) (1 - 3 * t + (t - 8 * t ^ 2) / 4) :=
        ⟨by nlinarith [hu.1, sq_nonneg t], by nlinarith [hu.2, sq_nonneg t]⟩
      have h1 : G u = t⁻¹ * (u - 1 + 3 * t) + 3 / 4 := hg4G u hu_in
      have hgu_in : G u ∈
          Icc (1 - 3 * t - (t - 2 * t ^ 2) / 4) (1 - 3 * t + (t - 8 * t ^ 2) / 4) := by
        rw [h1]; constructor
        · have hmul : 0 ≤ t * ((t⁻¹ * (u - 1 + 3 * t) + 3 / 4) -
              (1 - 3 * t - (t - 2 * t ^ 2) / 4)) := by
            have heq : t * ((t⁻¹ * (u - 1 + 3 * t) + 3 / 4) -
                (1 - 3 * t - (t - 2 * t ^ 2) / 4)) =
                (u - (1 - 3 * t + t / 4 - 3 * t ^ 2 - t ^ 2 / 8)) +
                  t ^ 2 * (1 / 8 - t / 2) := by field_simp [ht0.ne']; ring
            rw [heq]; nlinarith [hu.1, sq_nonneg t]
          exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul ht0)
        · have hmul : 0 ≤ t * ((1 - 3 * t + (t - 8 * t ^ 2) / 4) -
              (t⁻¹ * (u - 1 + 3 * t) + 3 / 4)) := by
            have heq : t * ((1 - 3 * t + (t - 8 * t ^ 2) / 4) -
                (t⁻¹ * (u - 1 + 3 * t) + 3 / 4)) =
                ((1 - 3 * t + t / 4 - 3 * t ^ 2 + t ^ 2 / 8) - u) +
                  t ^ 2 * (1 / 8 - 2 * t) := by field_simp [ht0.ne']; ring
            rw [heq]; nlinarith [hu.2, sq_nonneg t]
          exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul ht0)
      rw [hg4G (G u) hgu_in, h1]; field_simp [ht0.ne']; ring
  exact ⟨fun x hx y hy ↦ by rw [hJ1 y hy, hJ1 x hx]; ring,
    fun x hx y hy ↦ by rw [hJ2 y hy, hJ2 x hx]; ring⟩

end ModelMapHatH

section HigherDerivativeBoundsAndInverseFaaDiBruno

/-- Iterated derivative of an affine composition `y ↦ f (c * (y - a))`. -/
theorem iteratedDeriv_comp_mul_sub {f : ℝ → ℝ} {k : ℕ} (hf : ContDiff ℝ k f) (c a x : ℝ) :
    iteratedDeriv k (fun y ↦ f (c * (y - a))) x = c ^ k * iteratedDeriv k f (c * (x - a)) := by
  let g : ℝ → ℝ := fun u ↦ f (c * u)
  have h1 : (fun y ↦ f (c * (y - a))) = fun y ↦ g (y - a) := rfl
  rw [h1, congrFun (iteratedDeriv_comp_sub_const k g a) x]
  exact congrFun (iteratedDeriv_comp_const_mul hf c) (x - a)

/-- Cumulative derivative bound $\sum_{k=0}^r \mathrm{psiDerivBound}(k) \ge 1$ for $\psi$. -/
noncomputable def psiMaxBound (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), psiDerivBound k

/-- `psiDerivBound k ≤ psiMaxBound r` whenever `k ≤ r`. -/
theorem psiDerivBound_le_psiMaxBound {k r : ℕ} (hkr : k ≤ r) :
    psiDerivBound k ≤ psiMaxBound r :=
  Finset.single_le_sum (fun i _ ↦ zero_le_one.trans (one_le_psiDerivBound i))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hkr))

/-- `1 ≤ psiMaxBound r` for all `r : ℕ`. -/
theorem one_le_psiMaxBound (r : ℕ) : 1 ≤ psiMaxBound r :=
  (one_le_psiDerivBound 0).trans (psiDerivBound_le_psiMaxBound (Nat.zero_le r))

private lemma abs_iteratedDeriv_smoothBump_affine_le {c a t : ℝ} (ht0 : 0 < t) (ht20 : t ≤ 1 / 20)
    (hc1 : 1 ≤ c) (hct : c ≤ (t⁻¹) ^ 2) {k r : ℕ} (hkr : k ≤ r) (x : ℝ) :
    |iteratedDeriv k (fun y ↦ smoothBumpPsi (c * (y - a))) x| ≤
      psiMaxBound r * (t⁻¹) ^ (2 * r) := by
  rw [iteratedDeriv_comp_mul_sub (contDiff_smoothBumpPsi.of_le (WithTop.coe_le_coe.mpr le_top))
      c a x,
    abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hc1) k)]
  have ht_inv1 : 1 ≤ t⁻¹ := by rw [one_le_inv₀ ht0]; linarith
  have hc_pow : c ^ k ≤ (t⁻¹) ^ (2 * r) := by
    calc c ^ k ≤ ((t⁻¹) ^ 2) ^ k := pow_le_pow_left₀ (zero_le_one.trans hc1) hct k
      _ = (t⁻¹) ^ (2 * k) := (pow_mul t⁻¹ 2 k).symm
      _ ≤ (t⁻¹) ^ (2 * r) := pow_le_pow_right₀ ht_inv1 (by omega)
  calc c ^ k * |iteratedDeriv k smoothBumpPsi (c * (x - a))|
      ≤ (t⁻¹) ^ (2 * r) * psiMaxBound r :=
        mul_le_mul hc_pow
          ((abs_iteratedDeriv_smoothBumpPsi_le k _).trans (psiDerivBound_le_psiMaxBound hkr))
          (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr ht0.le) _)
    _ = psiMaxBound r * (t⁻¹) ^ (2 * r) := mul_comm _ _

private lemma abs_iteratedDeriv_affine_le_on_unit (u v : ℝ) (m : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |iteratedDeriv m (fun y : ℝ ↦ u * y + v) x| ≤ |u| + |v| := by
  have hderiv : deriv (fun y : ℝ ↦ u * y + v) = fun _ ↦ u := funext fun y ↦
    (hasDerivAt_affine_line u v y).deriv
  cases m with
  | zero =>
    simp only [iteratedDeriv_zero]
    calc |u * x + v| ≤ |u * x| + |v| := abs_add_le _ _
      _ = |u| * |x| + |v| := by rw [abs_mul]
      _ ≤ |u| * 1 + |v| := by
          rw [abs_of_nonneg hx.1]
          have hux : |u| * x ≤ |u| * 1 := mul_le_mul_of_nonneg_left hx.2 (abs_nonneg u)
          linarith
      _ = |u| + |v| := by ring
  | succ k =>
    rw [iteratedDeriv_succ', hderiv]
    cases k with
    | zero => simp [abs_nonneg v]
    | succ j =>
      rw [iteratedDeriv_const]
      simp only [Nat.succ_ne_zero, ↓reduceIte, abs_zero]
      positivity

private lemma abs_iteratedDeriv_prod_term_le {c a u v t : ℝ} (ht0 : 0 < t) (ht20 : t ≤ 1 / 20)
    (hc1 : 1 ≤ c) (hct : c ≤ (t⁻¹) ^ 2) (huv : |u| + |v| ≤ 4 * t⁻¹) (r : ℕ) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    |iteratedDeriv r (fun y ↦ smoothBumpPsi (c * (y - a)) * (u * y + v)) x| ≤
      4 * (2 : ℝ) ^ r * psiMaxBound r * (t⁻¹) ^ (2 * r + 1) := by
  have hpm_nn : 0 ≤ psiMaxBound r := zero_le_one.trans (one_le_psiMaxBound r)
  have hf : ContDiffAt ℝ r (fun y ↦ smoothBumpPsi (c * (y - a))) x :=
    ((contDiff_smoothBumpPsi.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hg : ContDiffAt ℝ r (fun y ↦ u * y + v) x :=
    (((contDiff_const.mul contDiff_id).add contDiff_const).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  rw [iteratedDeriv_fun_mul hf hg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range (r + 1),
          |(r.choose i : ℝ) * iteratedDeriv i (fun y ↦ smoothBumpPsi (c * (y - a))) x *
            iteratedDeriv (r - i) (fun y ↦ u * y + v) x|
      ≤ ∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℝ) * (psiMaxBound r * (t⁻¹) ^ (2 * r) * (4 * t⁻¹)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
        have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (abs_iteratedDeriv_smoothBump_affine_le ht0 ht20 hc1 hct hir x)
            ((abs_iteratedDeriv_affine_le_on_unit u v (r - i) hx).trans huv)
            (abs_nonneg _) (mul_nonneg hpm_nn (pow_nonneg (inv_nonneg.mpr ht0.le) _)))
          (Nat.cast_nonneg _)
    _ = (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) *
          (psiMaxBound r * (t⁻¹) ^ (2 * r) * (4 * t⁻¹)) := (Finset.sum_mul _ _ _).symm
    _ = 4 * (2 : ℝ) ^ r * psiMaxBound r * (t⁻¹) ^ (2 * r + 1) := by
        have hsum : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by
          exact_mod_cast Nat.sum_range_choose r
        rw [hsum, pow_succ]; ring

/-- Explicit constant $B_r \ge 1$ bounding $|\hat{h}_t^{(r)}(x)| \le B_r (t^{-1})^{2r + 1}$. -/
noncomputable def hatHDerivConst (r : ℕ) : ℝ :=
  1 + 16 * (2 : ℝ) ^ r * psiMaxBound r

/-- `1 ≤ hatHDerivConst r` for all `r : ℕ`. -/
theorem one_le_hatHDerivConst (r : ℕ) : 1 ≤ hatHDerivConst r := by
  dsimp only [hatHDerivConst]
  have h1 : 0 ≤ psiMaxBound r := zero_le_one.trans (one_le_psiMaxBound r)
  have h2 : 0 ≤ 16 * (2 : ℝ) ^ r := by positivity
  linarith [mul_nonneg h2 h1]

/-- Monotonicity of `hatHDerivConst`. -/
theorem monotone_hatHDerivConst : Monotone hatHDerivConst := fun j r hjr ↦ by
  dsimp only [hatHDerivConst, psiMaxBound]
  have hp : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hjr
  have hs_le : ∑ k ∈ Finset.range (j + 1), psiDerivBound k ≤
      ∑ k ∈ Finset.range (r + 1), psiDerivBound k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun k _ _ ↦ zero_le_one.trans (one_le_psiDerivBound k)
  have hm := mul_le_mul hp hs_le (Finset.sum_nonneg fun k _ ↦
    zero_le_one.trans (one_le_psiDerivBound k)) (by positivity)
  linarith

/-- Uniform derivative bound $|\hat{h}_t^{(r)}(x)| \le B_r (t^{-1})^{2r+1}$ for $r \ge 1$ and
$0 < t \le 1 / 20$. -/
theorem abs_iteratedDeriv_hatHBase_le {t : ℝ} (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) {r : ℕ}
    (hr : 1 ≤ r) (x : ℝ) :
    |iteratedDeriv r (hatHBase t) x| ≤ hatHDerivConst r * (t⁻¹) ^ (2 * r + 1) := by
  have ht_inv20 : 20 ≤ t⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) ht0]; simpa using ht20
  have ht_inv1 : 1 ≤ t⁻¹ := by linarith
  have hhd_nn : 0 ≤ hatHDerivConst r := zero_le_one.trans (one_le_hatHDerivConst r)
  have h1_le_rhs : 1 ≤ hatHDerivConst r * (t⁻¹) ^ (2 * r + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_hatHDerivConst r) (one_le_pow₀ ht_inv1)
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hev : hatHBase t =ᶠ[𝓝 x] id := by
      filter_upwards [gt_mem_nhds (hx0.trans ht0)] with y hy
      rw [hatHBase_def, hatHDelta_eq_zero_of_le ht0 ht20 hy.le, add_zero]; rfl
    rw [Filter.EventuallyEq.iteratedDeriv_eq r hev, iteratedDeriv_id]
    have hr0 : r ≠ 0 := by omega
    simp only [hr0, ↓reduceIte]
    split_ifs
    · simpa using h1_le_rhs
    · rw [abs_zero]; exact zero_le_one.trans h1_le_rhs
  rcases lt_or_ge 1 x with hx1 | hx1
  · have h1t : 1 - t < x := by linarith
    have hev : hatHBase t =ᶠ[𝓝 x] id := by
      filter_upwards [lt_mem_nhds h1t] with y hy
      rw [hatHBase_def, hatHDelta_eq_zero_of_ge ht0 ht20 hy.le, add_zero]; rfl
    rw [Filter.EventuallyEq.iteratedDeriv_eq r hev, iteratedDeriv_id]
    have hr0 : r ≠ 0 := by omega
    simp only [hr0, ↓reduceIte]
    split_ifs
    · simpa using h1_le_rhs
    · rw [abs_zero]; exact zero_le_one.trans h1_le_rhs
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hrew : hatHBase t = fun y ↦ y +
      ((smoothBumpPsi (t⁻¹ * (y - t)) * ((t - 1) * y + (11 / 4) * t) +
        smoothBumpPsi ((t ^ 2)⁻¹ * (y - (1 - t + 8 * t ^ 2) / 2)) *
          ((t⁻¹ - t) * y + (1 / 2 - (1 / 2) * t⁻¹ - (11 / 4) * t))) +
      (smoothBumpPsi ((t ^ 2)⁻¹ * (y - (1 + t - 10 * t ^ 2) / 2)) *
          ((t - t⁻¹) * y + (1 / 2 + (1 / 2) * t⁻¹ - (15 / 4) * t)) +
        smoothBumpPsi (t⁻¹ * (y - (1 - 2 * t))) *
          ((1 - t) * y + ((15 / 4) * t - 1)))) :=
    funext fun y ↦ by
      unfold hatHBase hatHDelta hatEta1 hatEta2 hatEta3 hatEta4 hatL0 hatL1 hatL2 hatL3
      have h4 : y - 1 + 2 * t = y - (1 - 2 * t) := by ring
      rw [h4]; ring
  let g1 : ℝ → ℝ := fun y ↦ smoothBumpPsi (t⁻¹ * (y - t)) * ((t - 1) * y + (11 / 4) * t)
  let g2 : ℝ → ℝ := fun y ↦ smoothBumpPsi ((t ^ 2)⁻¹ * (y - (1 - t + 8 * t ^ 2) / 2)) *
    ((t⁻¹ - t) * y + (1 / 2 - (1 / 2) * t⁻¹ - (11 / 4) * t))
  let g3 : ℝ → ℝ := fun y ↦ smoothBumpPsi ((t ^ 2)⁻¹ * (y - (1 + t - 10 * t ^ 2) / 2)) *
    ((t - t⁻¹) * y + (1 / 2 + (1 / 2) * t⁻¹ - (15 / 4) * t))
  let g4 : ℝ → ℝ := fun y ↦ smoothBumpPsi (t⁻¹ * (y - (1 - 2 * t))) *
    ((1 - t) * y + ((15 / 4) * t - 1))
  have hcd_g1 : ContDiff ℝ r g1 :=
    ((contDiff_smoothBumpPsi.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
      ((contDiff_const.mul contDiff_id).add contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hcd_g2 : ContDiff ℝ r g2 :=
    ((contDiff_smoothBumpPsi.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
      ((contDiff_const.mul contDiff_id).add contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hcd_g3 : ContDiff ℝ r g3 :=
    ((contDiff_smoothBumpPsi.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
      ((contDiff_const.mul contDiff_id).add contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hcd_g4 : ContDiff ℝ r g4 :=
    ((contDiff_smoothBumpPsi.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
      ((contDiff_const.mul contDiff_id).add contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
  change |iteratedDeriv r (hatHBase t) x| ≤ _
  rw [hrew]
  change |iteratedDeriv r (fun y ↦ y + ((g1 y + g2 y) + (g3 y + g4 y))) x| ≤ _
  rw [iteratedDeriv_fun_add contDiff_fun_id.contDiffAt
        (((hcd_g1.add hcd_g2).add (hcd_g3.add hcd_g4)).contDiffAt),
      iteratedDeriv_fun_add (hcd_g1.add hcd_g2).contDiffAt (hcd_g3.add hcd_g4).contDiffAt,
      iteratedDeriv_fun_add hcd_g1.contDiffAt hcd_g2.contDiffAt,
      iteratedDeriv_fun_add hcd_g3.contDiffAt hcd_g4.contDiffAt]
  have hc_t : t⁻¹ ≤ (t⁻¹) ^ 2 := by nlinarith
  have hc_t2 : (t ^ 2)⁻¹ ≤ (t⁻¹) ^ 2 := by rw [← inv_pow]
  have hc_t2_1 : 1 ≤ (t ^ 2)⁻¹ := by rw [← inv_pow]; nlinarith
  have hb1 : |iteratedDeriv r g1 x| ≤ 4 * (2 : ℝ) ^ r * psiMaxBound r * (t⁻¹) ^ (2 * r + 1) :=
    abs_iteratedDeriv_prod_term_le ht0 ht20 ht_inv1 hc_t
      (by rw [abs_of_neg (by linarith), abs_of_pos (by positivity)]; linarith) r hx
  have hb2 : |iteratedDeriv r g2 x| ≤ 4 * (2 : ℝ) ^ r * psiMaxBound r * (t⁻¹) ^ (2 * r + 1) :=
    abs_iteratedDeriv_prod_term_le ht0 ht20 hc_t2_1 hc_t2
      (by rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith) r hx
  have hb3 : |iteratedDeriv r g3 x| ≤ 4 * (2 : ℝ) ^ r * psiMaxBound r * (t⁻¹) ^ (2 * r + 1) :=
    abs_iteratedDeriv_prod_term_le ht0 ht20 hc_t2_1 hc_t2
      (by rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith) r hx
  have hb4 : |iteratedDeriv r g4 x| ≤ 4 * (2 : ℝ) ^ r * psiMaxBound r * (t⁻¹) ^ (2 * r + 1) :=
    abs_iteratedDeriv_prod_term_le ht0 ht20 ht_inv1 hc_t
      (by rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith) r hx
  have hid : |iteratedDeriv r (fun y : ℝ ↦ y) x| ≤ (t⁻¹) ^ (2 * r + 1) := by
    have h1 : |iteratedDeriv r (fun y : ℝ ↦ y) x| ≤ 1 := by
      have hr0 : r ≠ 0 := by omega
      rw [iteratedDeriv_fun_id]
      simp only [hr0, ↓reduceIte]
      split_ifs <;> norm_num
    exact h1.trans (one_le_pow₀ ht_inv1)
  have htri : |iteratedDeriv r (fun y : ℝ ↦ y) x +
      ((iteratedDeriv r g1 x + iteratedDeriv r g2 x) +
        (iteratedDeriv r g3 x + iteratedDeriv r g4 x))| ≤
      |iteratedDeriv r (fun y : ℝ ↦ y) x| + |iteratedDeriv r g1 x| +
        |iteratedDeriv r g2 x| + |iteratedDeriv r g3 x| + |iteratedDeriv r g4 x| := by
    have t1 := abs_add_le (iteratedDeriv r (fun y : ℝ ↦ y) x)
      ((iteratedDeriv r g1 x + iteratedDeriv r g2 x) +
        (iteratedDeriv r g3 x + iteratedDeriv r g4 x))
    have t2 := abs_add_le (iteratedDeriv r g1 x + iteratedDeriv r g2 x)
      (iteratedDeriv r g3 x + iteratedDeriv r g4 x)
    have t3 := abs_add_le (iteratedDeriv r g1 x) (iteratedDeriv r g2 x)
    have t4 := abs_add_le (iteratedDeriv r g3 x) (iteratedDeriv r g4 x)
    linarith
  dsimp only [hatHDerivConst]
  linarith

private lemma strictMono_fin_eq_id {m : ℕ} {g : Fin m → Fin m} (hg : StrictMono g) :
    ∀ i : Fin m, g i = i := fun i ↦ by
  have hge : (i : ℕ) ≤ g i := hg.id_le i
  let g_rev : Fin m → Fin m := fun k ↦ Fin.rev (g (Fin.rev k))
  have hg_rev : StrictMono g_rev := fun a b hab ↦
    Fin.rev_lt_rev.mpr (hg (Fin.rev_lt_rev.mpr hab))
  have hrev_le : (i.rev : ℕ) ≤ g_rev i.rev := hg_rev.id_le i.rev
  dsimp only [g_rev] at hrev_le
  rw [Fin.rev_rev, Fin.val_rev, Fin.val_rev] at hrev_le
  have hi := i.isLt
  have hgi := (g i).isLt
  exact Fin.ext (by omega)

private lemma orderedFinpartition_eq_atomic_of_length_eq {m : ℕ} (c : OrderedFinpartition m)
    (hlen : c.length = m) : c = OrderedFinpartition.atomic m := by
  have hcard : ∑ i : Fin c.length, c.partSize i = m := by
    simpa [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr c.equivSigma
  have hsize1 : ∀ i : Fin c.length, c.partSize i = 1 := fun i ↦ by
    by_contra hne
    have hgt : 2 ≤ c.partSize i := by have := c.partSize_pos i; omega
    have hlt_sum : ∑ k : Fin c.length, 1 < ∑ k : Fin c.length, c.partSize k :=
      Finset.sum_lt_sum (fun k _ ↦ c.partSize_pos k) ⟨i, Finset.mem_univ i, hgt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hlen,
      hcard] at hlt_sum
    exact lt_irrefl m hlt_sum
  rcases c with ⟨len, psize, ppos, emb, esm, psm, disj, cov⟩
  dsimp only at hlen hcard hsize1
  subst hlen
  have hps : psize = fun _ ↦ 1 := funext hsize1
  subst hps
  have hemb_id : ∀ i : Fin len, emb i ⟨0, zero_lt_one⟩ = i :=
    strictMono_fin_eq_id psm
  have hemb : emb = fun i _ ↦ i := funext fun i ↦ funext fun j ↦ by
    have hj0 : j = ⟨0, zero_lt_one⟩ := Subsingleton.elim j ⟨0, zero_lt_one⟩
    rw [hj0, hemb_id i]
  subst hemb
  rfl

/-- Structural recursive combinatorial constant for the inverse Faà di Bruno derivative bound. -/
noncomputable def invFaaConst : ℕ → ℝ
  | 0 => 1
  | m + 1 => (1 + (Fintype.card (OrderedFinpartition (m + 1)) : ℝ)) * invFaaConst m

/-- `1 ≤ invFaaConst m` for all `m : ℕ`. -/
theorem one_le_invFaaConst (m : ℕ) : 1 ≤ invFaaConst m := by
  induction m with
  | zero => exact le_rfl
  | succ k ih =>
    dsimp only [invFaaConst]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) ih

/-- Monotonicity of `invFaaConst`. -/
theorem monotone_invFaaConst : Monotone invFaaConst :=
  monotone_nat_of_le_succ fun m ↦
    le_mul_of_one_le_left (zero_le_one.trans (one_le_invFaaConst m))
      (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- **Polynomial inverse Faà di Bruno derivative bound**: if $F, G : \mathbb{R} \to \mathbb{R}$ are
$C^\infty$ with $G \circ F = \mathrm{id}$, $F$ surjective, $F'(x) \ge \mu \in (0, 1]$, and
$|F^{(j)}(x)| \le M$ ($1 \le j \le r$, $M \ge 1$), then for every $1 \le m \le r$ and
$y \in \mathbb{R}$, $|G^{(m)}(y)| \le \mathrm{invFaaConst}(m) \cdot (M \mu^{-1})^{m^2}$. -/
theorem abs_iteratedDeriv_inv_le_of_comp_id {F G : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (hGF : ∀ x : ℝ, G (F x) = x) (hsurj : Surjective F)
    {μ M : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hM1 : 1 ≤ M)
    (hF_lo : ∀ x : ℝ, μ ≤ deriv F x)
    {r : ℕ} (hF_hi : ∀ j : ℕ, 1 ≤ j → j ≤ r → ∀ x : ℝ, |iteratedDeriv j F x| ≤ M)
    {m : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ r) (y : ℝ) :
    |iteratedDeriv m G y| ≤ invFaaConst m * (M * μ⁻¹) ^ (m ^ 2) := by
  have hμ_inv1 : 1 ≤ μ⁻¹ := (one_le_inv₀ hμ0).mpr hμ1
  have hK1 : 1 ≤ M * μ⁻¹ := one_le_mul_of_one_le_of_one_le hM1 hμ_inv1
  have hK_nn : 0 ≤ M * μ⁻¹ := zero_le_one.trans hK1
  induction m using Nat.strong_induction_on generalizing y with
  | ind m ih =>
    obtain ⟨x, rfl⟩ := hsurj y
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · have hd_comp : deriv (G ∘ F) x = 1 := by
        rw [show G ∘ F = id from funext hGF]; exact deriv_id x
      have hd_chain : deriv (G ∘ F) x = deriv G (F x) * deriv F x :=
        deriv_comp x (hG.differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (F x))
          (hF.differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x)
      have hfx_pos : 0 < deriv F x := hμ0.trans_le (hF_lo x)
      have hdg : deriv G (F x) = (deriv F x)⁻¹ :=
        eq_inv_of_mul_eq_one_left (hd_chain.symm.trans hd_comp)
      rw [iteratedDeriv_one, hdg, abs_of_pos (inv_pos.mpr hfx_pos)]
      have hinv_le : (deriv F x)⁻¹ ≤ μ⁻¹ := inv_anti₀ hμ0 (hF_lo x)
      norm_num
      calc (deriv F x)⁻¹ ≤ μ⁻¹ := hinv_le
        _ ≤ M * μ⁻¹ := le_mul_of_one_le_left (inv_nonneg.mpr hμ0.le) hM1
        _ ≤ invFaaConst 1 * (M * μ⁻¹) := le_mul_of_one_le_left hK_nn (one_le_invFaaConst 1)
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ m)
      have hid0 : iteratedDeriv (m' + 2) (G ∘ F) x = 0 := by
        rw [show G ∘ F = id from funext hGF, iteratedDeriv_id]
        simp
      have hfaa := iteratedDeriv_scomp_eq_sum_orderedFinpartition
        (x := x) (i := m' + 2) hG.contDiffAt hF.contDiffAt (WithTop.coe_le_coe.mpr le_top)
      rw [hid0] at hfaa
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun c : OrderedFinpartition (m' + 2) ↦
          (∏ j, iteratedDeriv (c.partSize j) F x) • iteratedDeriv c.length G (F x))
        (Finset.mem_univ (OrderedFinpartition.atomic (m' + 2)))
      rw [← hfaa] at hsplit
      have hatom : (∏ j : Fin (OrderedFinpartition.atomic (m' + 2)).length,
            iteratedDeriv ((OrderedFinpartition.atomic (m' + 2)).partSize j) F x) •
          iteratedDeriv (OrderedFinpartition.atomic (m' + 2)).length G (F x) =
          (deriv F x) ^ (m' + 2) * iteratedDeriv (m' + 2) G (F x) := by
        simp [OrderedFinpartition.atomic_length, OrderedFinpartition.atomic_partSize,
          iteratedDeriv_one, smul_eq_mul]
      rw [hatom] at hsplit
      have hfx_pos : 0 < deriv F x := hμ0.trans_le (hF_lo x)
      have hpow_pos : 0 < (deriv F x) ^ (m' + 2) := pow_pos hfx_pos _
      have heq_neg : (deriv F x) ^ (m' + 2) * iteratedDeriv (m' + 2) G (F x) =
          -∑ c ∈ Finset.univ.erase (OrderedFinpartition.atomic (m' + 2)),
            (∏ j, iteratedDeriv (c.partSize j) F x) * iteratedDeriv c.length G (F x) := by
        simp only [smul_eq_mul] at hsplit; linarith
      have habs_lhs : (deriv F x) ^ (m' + 2) * |iteratedDeriv (m' + 2) G (F x)| ≤
          ∑ c ∈ Finset.univ.erase (OrderedFinpartition.atomic (m' + 2)),
            |(∏ j, iteratedDeriv (c.partSize j) F x) * iteratedDeriv c.length G (F x)| := by
        have h1 := congrArg abs heq_neg
        rw [abs_mul, abs_of_pos hpow_pos, abs_neg] at h1
        exact h1.trans_le (Finset.abs_sum_le_sum_abs _ _)
      have hterm_bound : ∀ c ∈ Finset.univ.erase (OrderedFinpartition.atomic (m' + 2)),
          |(∏ j, iteratedDeriv (c.partSize j) F x) * iteratedDeriv c.length G (F x)| *
            (μ⁻¹) ^ (m' + 2) ≤
          invFaaConst (m' + 1) * (M * μ⁻¹) ^ ((m' + 2) ^ 2) := by
        intro c hc
        have hc_ne : c ≠ OrderedFinpartition.atomic (m' + 2) := (Finset.mem_erase.mp hc).1
        have hlen_pos : 1 ≤ c.length := c.length_pos (by omega)
        have hlen_lt : c.length < m' + 2 :=
          lt_of_le_of_ne c.length_le
            fun heq ↦ hc_ne (orderedFinpartition_eq_atomic_of_length_eq c heq)
        have hih := ih c.length hlen_lt hlen_pos (hlen_lt.le.trans hmr) (F x)
        have hprod_le : ∏ j : Fin c.length, |iteratedDeriv (c.partSize j) F x| ≤
            (M * μ⁻¹) ^ c.length := by
          calc ∏ j : Fin c.length, |iteratedDeriv (c.partSize j) F x|
              ≤ ∏ _j : Fin c.length, M :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
                  hF_hi (c.partSize j) (c.partSize_pos j) ((c.partSize_le j).trans hmr) x
            _ = M ^ c.length := by simp
            _ ≤ (M * μ⁻¹) ^ c.length :=
                pow_le_pow_left₀ (zero_le_one.trans hM1)
                  (le_mul_of_one_le_right (zero_le_one.trans hM1) hμ_inv1) _
        have hμ_pow : (μ⁻¹) ^ (m' + 2) ≤ (M * μ⁻¹) ^ (m' + 2) :=
          pow_le_pow_left₀ (inv_nonneg.mpr hμ0.le)
            (le_mul_of_one_le_left (inv_nonneg.mpr hμ0.le) hM1) _
        rw [abs_mul, Finset.abs_prod]
        calc (∏ j, |iteratedDeriv (c.partSize j) F x|) * |iteratedDeriv c.length G (F x)| *
                (μ⁻¹) ^ (m' + 2)
            ≤ (M * μ⁻¹) ^ c.length *
                (invFaaConst c.length * (M * μ⁻¹) ^ (c.length ^ 2)) *
                (M * μ⁻¹) ^ (m' + 2) :=
              mul_le_mul
                (mul_le_mul hprod_le hih (abs_nonneg _) (pow_nonneg hK_nn _))
                hμ_pow (pow_nonneg (inv_nonneg.mpr hμ0.le) _)
                (mul_nonneg (pow_nonneg hK_nn _)
                  (mul_nonneg (zero_le_one.trans (one_le_invFaaConst _)) (pow_nonneg hK_nn _)))
          _ = invFaaConst c.length *
                (M * μ⁻¹) ^ (c.length ^ 2 + c.length + (m' + 2)) := by
              rw [pow_add, pow_add]; ring
          _ ≤ invFaaConst (m' + 1) * (M * μ⁻¹) ^ ((m' + 2) ^ 2) := by
              have hle1 : c.length ≤ m' + 1 := by omega
              have hexp : c.length ^ 2 + c.length + (m' + 2) ≤ (m' + 2) ^ 2 := by nlinarith
              exact mul_le_mul (monotone_invFaaConst hle1) (pow_le_pow_right₀ hK1 hexp)
                (pow_nonneg hK_nn _) (zero_le_one.trans (one_le_invFaaConst _))
      have hdiv_le : |iteratedDeriv (m' + 2) G (F x)| ≤
          (∑ c ∈ Finset.univ.erase (OrderedFinpartition.atomic (m' + 2)),
            |(∏ j, iteratedDeriv (c.partSize j) F x) * iteratedDeriv c.length G (F x)|) *
          (μ⁻¹) ^ (m' + 2) := by
        have hinv_pow : ((deriv F x) ^ (m' + 2))⁻¹ ≤ (μ⁻¹) ^ (m' + 2) := by
          rw [← inv_pow]
          exact pow_le_pow_left₀ (inv_nonneg.mpr hfx_pos.le) (inv_anti₀ hμ0 (hF_lo x)) _
        calc |iteratedDeriv (m' + 2) G (F x)|
            = ((deriv F x) ^ (m' + 2) * |iteratedDeriv (m' + 2) G (F x)|) *
                ((deriv F x) ^ (m' + 2))⁻¹ := by field_simp [hpow_pos.ne']
          _ ≤ (∑ c ∈ Finset.univ.erase (OrderedFinpartition.atomic (m' + 2)),
                |(∏ j, iteratedDeriv (c.partSize j) F x) * iteratedDeriv c.length G (F x)|) *
                (μ⁻¹) ^ (m' + 2) :=
              mul_le_mul habs_lhs hinv_pow (inv_nonneg.mpr hpow_pos.le)
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      rw [Finset.sum_mul] at hdiv_le
      refine hdiv_le.trans ((Finset.sum_le_sum hterm_bound).trans ?_)
      have hsub_sum : ∑ _c ∈ Finset.univ.erase (OrderedFinpartition.atomic (m' + 2)),
            invFaaConst (m' + 1) ≤ invFaaConst (m' + 2) := by
        calc ∑ _c ∈ Finset.univ.erase (OrderedFinpartition.atomic (m' + 2)),
                invFaaConst (m' + 1)
            ≤ ∑ _c : OrderedFinpartition (m' + 2), invFaaConst (m' + 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun _ _ _ ↦ zero_le_one.trans (one_le_invFaaConst _)
          _ = (Fintype.card (OrderedFinpartition (m' + 2)) : ℝ) * invFaaConst (m' + 1) := by simp
          _ ≤ (1 + (Fintype.card (OrderedFinpartition (m' + 2)) : ℝ)) * invFaaConst (m' + 1) :=
              mul_le_mul_of_nonneg_right (by linarith)
                (zero_le_one.trans (one_le_invFaaConst _))
          _ = invFaaConst (m' + 2) := rfl
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hsub_sum (pow_nonneg hK_nn _)

end HigherDerivativeBoundsAndInverseFaaDiBruno

end Papers.arxiv_2209_02137

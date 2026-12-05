module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liudmyla Kryvonos, "Almost optimal
   polynomial approximation on convex sets in $\mathbb{C}$", arXiv:2210.09567 (v1),
   https://arxiv.org/abs/2210.09567. Original paper copyright (c) 2022 Liudmyla Kryvonos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2210_09567.DoubleSectorContour
public import Papers.arxiv_2210_09567.FastCauchyKernel

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piece Parameterizations and Uniform Boundary Kernel Estimates on Double-Sector Contours

Three-piece parameterization of `liftedSectorCurve α R η b`, normal-direction real-part bounds on
`doubleSectorSet α R`, chord-arc distance estimates, arctangent integral bounds, and the uniform
frontier piece integral estimate supporting `Papers.«arxiv-2210.09567».DoubleSectorPositive`.

## Main declarations

* `Papers.«arxiv-2210.09567».dsEtaBounds`.
* `Papers.«arxiv-2210.09567».dsPieceA`, `Papers.«arxiv-2210.09567».dsPieceB`,
  `Papers.«arxiv-2210.09567».dsPieceNormal`, `Papers.«arxiv-2210.09567».dsLiftedPieceDeriv`.
* `Papers.«arxiv-2210.09567».dsContourIntegralEqSumPieces`,
  `Papers.«arxiv-2210.09567».dsPieceNormal_re_bound`,
  `Papers.«arxiv-2210.09567».dsFrontierPieceIntegralBound`.

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`), proved under standard Lean
axioms:
* Section 4, lines 330--347: piecewise contour splitting and uniform boundary $O(1)$ integral
  estimates for the quadratic-pullback fast Cauchy kernel in Theorem 2 (`\label{AngleDom}`,
  case $\alpha \le 1 - \alpha$).

-/

public section

namespace Papers.arxiv_2210_09567

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped Interval Pointwise Real

/-! ### 1. Parameter Bounds and Three-Piece Contour Parameterization -/

/-- Positivity and upper bounds for the contour-shrinking parameter $\eta = 1 / (4 m)$ when
$m \ge 1$. -/
lemma dsEtaBounds {m : ℕ} (hm : 1 ≤ m) (R : ℝ) :
    (0 : ℝ) < m ∧ 0 < 1 / (4 * (m : ℝ)) ∧ 1 / (4 * (m : ℝ)) ≤ 1 / 4 ∧
      1 / (4 * (m : ℝ)) * R ^ 2 ≤ R ^ 2 / m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hη0 : 0 < 1 / (4 * (m : ℝ)) := by positivity
  have hη1 : 1 / (4 * (m : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [(Nat.one_le_cast.mpr hm : (1 : ℝ) ≤ m)]
  have hηR : 1 / (4 * (m : ℝ)) * R ^ 2 ≤ R ^ 2 / m := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hm_pos]
    nlinarith [sq_nonneg R]
  exact ⟨hm_pos, hη0, hη1, hηR⟩

/-- Left endpoint of piece `j ∈ {0, 1, 2}` of `scaledSectorCurve α R η`. -/
noncomputable def dsPieceA (R η : ℝ) : ℕ → ℝ
  | 0 => -((1 - η) * R ^ 2)
  | 1 => 0
  | _ => (1 - η) * R ^ 2

/-- Right endpoint of piece `j ∈ {0, 1, 2}` of `scaledSectorCurve α R η`. -/
noncomputable def dsPieceB (α R η : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (1 - η) * R ^ 2
  | _ => (1 - η) * R ^ 2 + 2 * α * Real.pi

private noncomputable def pieceDeriv (α R η : ℝ) : ℕ → ℝ → ℂ
  | 0 => fun _ ↦ -Complex.exp (((α * Real.pi : ℝ) : ℂ) * I)
  | 1 => fun _ ↦ Complex.exp (((-(α * Real.pi) : ℝ) : ℂ) * I)
  | _ => fun t ↦ (((1 - η) * R ^ 2 : ℝ) : ℂ) *
      Complex.exp (((-(α * Real.pi) + (t - (1 - η) * R ^ 2) : ℝ) : ℂ) * I) * I

/-- Unit outward-pointing normal rotation factor on piece `j ∈ {0, 1, 2}` of
`scaledSectorCurve α R η`. -/
noncomputable def dsPieceNormal (α R η : ℝ) : ℕ → ℝ → ℂ
  | 0 => fun _ ↦ -I * Complex.exp (((-(α * Real.pi) : ℝ) : ℂ) * I)
  | 1 => fun _ ↦ I * Complex.exp (((α * Real.pi : ℝ) : ℂ) * I)
  | _ => fun t ↦ Complex.exp (((-(-(α * Real.pi) + (t - (1 - η) * R ^ 2)) : ℝ) : ℂ) * I)

/-- Derivative of `liftedSectorCurve α R η b` on the interior of piece `j ∈ {0, 1, 2}`. -/
noncomputable def dsLiftedPieceDeriv (α R η : ℝ) (b : Bool) (j : ℕ) (t : ℝ) : ℂ :=
  signBool b * (2 * csqrtRight (scaledSectorCurve α R η t))⁻¹ * pieceDeriv α R η j t

/-- Endpoint ordering and inclusion of each piece interval into the full contour interval. -/
lemma dsPieceIntervalProps {α R η : ℝ} (hα₀ : 0 < α) (hR : 0 < R) (hη1 : η ≤ 1 / 4)
    {j : ℕ} (hj : j < 3) :
    dsPieceA R η j ≤ dsPieceB α R η j ∧
      uIcc (dsPieceA R η j) (dsPieceB α R η j) ⊆
        uIcc (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2 + 2 * α * Real.pi) := by
  have h1η : 0 < 1 - η := by linarith
  have hr : 0 < (1 - η) * R ^ 2 := by positivity
  have hαπ : 0 < 2 * α * Real.pi := by positivity
  have hle : dsPieceA R η j ≤ dsPieceB α R η j := by
    rcases j with _ | _ | _ <;> simp only [dsPieceA, dsPieceB] <;> linarith
  refine ⟨hle, ?_⟩
  rw [uIcc_of_le hle, uIcc_of_le (by linarith)]
  intro t ht; rcases j with _ | _ | _ <;> simp only [dsPieceA, dsPieceB] at ht <;>
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Uniform length upper bound $|b_j - a_j| \le R^2 + 2\alpha\pi$ for each piece $j < 3$. -/
lemma dsPieceLength_le {α R η : ℝ} (hα₀ : 0 < α) (hR : 0 < R) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    {j : ℕ} (hj : j < 3) :
    |dsPieceB α R η j - dsPieceA R η j| ≤ R ^ 2 + 2 * α * Real.pi := by
  have hle := (dsPieceIntervalProps hα₀ hR hη1 hj).1
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have : 0 < 1 - η := by linarith
  rcases j with _ | _ | _ <;> simp only [dsPieceA, dsPieceB] <;>
    nlinarith [sq_pos_of_pos hR, mul_pos hα₀ Real.pi_pos]

/-- `dsPieceNormal α R η j t` has unit modulus. -/
lemma norm_dsPieceNormal (α R η : ℝ) (j : ℕ) (t : ℝ) : ‖dsPieceNormal α R η j t‖ = 1 := by
  rcases j with _ | _ | _ <;>
    simp only [dsPieceNormal, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_exp_ofReal_mul_I]

private lemma norm_pieceDeriv_le {α R η : ℝ} (hR : 0 < R) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (j : ℕ) (t : ℝ) : ‖pieceDeriv α R η j t‖ ≤ max 1 (R ^ 2) := by
  have h1η : 0 < 1 - η := by linarith
  rcases j with _ | _ | _
  · simp only [pieceDeriv, norm_neg, Complex.norm_exp_ofReal_mul_I, le_max_left]
  · simp only [pieceDeriv, Complex.norm_exp_ofReal_mul_I, le_max_left]
  · simp only [pieceDeriv, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (1 - η) * R ^ 2)]
    exact le_max_of_le_right (by nlinarith [sq_pos_of_pos hR])

/-- Continuity of `dsPieceNormal α R η j` on $\mathbb{R}$. -/
lemma continuous_dsPieceNormal (α R η : ℝ) (j : ℕ) : Continuous (dsPieceNormal α R η j) := by
  rcases j with _ | _ | _ <;> simp only [dsPieceNormal] <;> fun_prop

private lemma continuous_pieceDeriv (α R η : ℝ) (j : ℕ) : Continuous (pieceDeriv α R η j) := by
  rcases j with _ | _ | _ <;> simp only [pieceDeriv] <;> fun_prop

/-- Pointwise norm upper bound on `dsLiftedPieceDeriv` at $\eta = 1 / (4 m)$. -/
lemma norm_dsLiftedPieceDeriv_le {α R : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α) (hR : 0 < R)
    {m : ℕ} (hm : 1 ≤ m) (b : Bool) {j : ℕ} (hj : j < 3) {t : ℝ}
    (ht : t ∈ uIcc (dsPieceA R (1 / (4 * (m : ℝ))) j) (dsPieceB α R (1 / (4 * (m : ℝ))) j)) :
    ‖dsLiftedPieceDeriv α R (1 / (4 * (m : ℝ))) b j t‖ ≤
      max 1 (R ^ 2) * ((2 / R) * Real.sqrt (m : ℝ)) := by
  set η : ℝ := 1 / (4 * (m : ℝ))
  obtain ⟨hm_pos, hη0, hη1, _⟩ := dsEtaBounds hm R
  have hsub := (dsPieceIntervalProps hα₀ hR hη1 hj).2 ht
  set ω : ℂ := scaledSectorCurve α R η t
  have hω_pr := scaledSectorCurve_props hα₀ hα_le hR hη0 hη1 hsub
  have hω_re : 0 < ω.re := lt_of_lt_of_le (by positivity) hω_pr.1
  have hω0 : ω ≠ 0 := fun h0 ↦ by simp [h0] at hω_re
  simp only [dsLiftedPieceDeriv, norm_mul, norm_signBool, one_mul, norm_inv, Complex.norm_ofNat]
  rw [show scaledSectorCurve α R η t = ω from rfl, norm_csqrtRight hω0, mul_comm]
  have hω_lb : R ^ 2 / (8 * (m : ℝ)) ≤ ‖ω‖ := by
    have hre_lb := hω_pr.1
    have : η * R ^ 2 / 2 = R ^ 2 / (8 * (m : ℝ)) := by dsimp [η]; ring
    exact (this ▸ hre_lb).trans (Complex.re_le_norm ω)
  have hsq_lb : R / (4 * Real.sqrt (m : ℝ)) ≤ Real.sqrt ‖ω‖ := by
    have hs := Real.sqrt_le_sqrt hω_lb
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hR.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)] at hs
    refine le_trans ?_ hs
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 : Real.sqrt 8 ≤ 4 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_nonneg 8]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg _)) hR.le
  have hinv_le : (2 * Real.sqrt ‖ω‖)⁻¹ ≤ (2 / R) * Real.sqrt (m : ℝ) := by
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hsq_lb
      (by positivity : 0 ≤ (2 / R) * Real.sqrt (m : ℝ) * 2)
    calc (1 : ℝ) = (2 / R) * Real.sqrt (m : ℝ) * 2 * (R / (4 * Real.sqrt (m : ℝ))) := by
          field_simp [hR.ne', (Real.sqrt_pos.mpr hm_pos).ne']; ring
      _ ≤ (2 / R) * Real.sqrt (m : ℝ) * 2 * Real.sqrt ‖ω‖ := hmul
      _ = (2 / R) * Real.sqrt (m : ℝ) * (2 * Real.sqrt ‖ω‖) := by ring
  exact mul_le_mul (norm_pieceDeriv_le hR hη0 hη1 j t) hinv_le (by positivity) (by positivity)

private lemma deriv_liftedSectorCurve_on_Ioo {α R η : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α)
    (hR : 0 < R) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (b : Bool) {j : ℕ} (hj : j < 3) {t : ℝ}
    (ht : t ∈ Ioo (dsPieceA R η j) (dsPieceB α R η j)) :
    deriv (liftedSectorCurve α R η b) t = dsLiftedPieceDeriv α R η b j t := by
  have hsub := (dsPieceIntervalProps hα₀ hR hη1 hj).2
  have ht_u : t ∈ uIcc (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2 + 2 * α * Real.pi) :=
    hsub ((uIcc_of_le (dsPieceIntervalProps hα₀ hR hη1 hj).1) ▸ ⟨ht.1.le, ht.2.le⟩)
  have hw_re : 0 < (scaledSectorCurve α R η t).re :=
    lt_of_lt_of_le (by positivity) (scaledSectorCurve_props hα₀ hα_le hR hη0 hη1 ht_u).1
  have hΓ_d : HasDerivAt (scaledSectorCurve α R η) (pieceDeriv α R η j t) t := by
    rcases j with _ | _ | j'
    · have hev : scaledSectorCurve α R η =ᶠ[𝓝 t] fun s ↦
          (η : ℂ) * wCenter R - (s : ℂ) * Complex.exp (((α * Real.pi : ℝ) : ℂ) * I) := by
        filter_upwards [Iio_mem_nhds ht.2] with s hs; exact scaledSectorCurve_piece0 hR hη1 hs.le
      have hd := (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const
        (Complex.exp (((α * Real.pi : ℝ) : ℂ) * I))).const_sub ((η : ℂ) * wCenter R))
      exact (hd.congr_of_eventuallyEq hev).congr_deriv (by simp [pieceDeriv])
    · have hev : scaledSectorCurve α R η =ᶠ[𝓝 t] fun s ↦
          (η : ℂ) * wCenter R + (s : ℂ) * Complex.exp (((-(α * Real.pi) : ℝ) : ℂ) * I) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact scaledSectorCurve_piece1 hs.1.le hs.2.le
      have hd := (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const
        (Complex.exp (((-(α * Real.pi) : ℝ) : ℂ) * I))).const_add ((η : ℂ) * wCenter R))
      exact (hd.congr_of_eventuallyEq hev).congr_deriv (by simp [pieceDeriv])
    · have hj2 : j' = 0 := by omega
      subst hj2
      set r : ℝ := (1 - η) * R ^ 2
      have hev : scaledSectorCurve α R η =ᶠ[𝓝 t] fun s ↦
          circleMap ((η : ℂ) * wCenter R) r (-(α * Real.pi) + (s - r)) := by
        filter_upwards [Ioi_mem_nhds ht.1] with s hs; exact scaledSectorCurve_piece2 hR hη1 hs.le
      have h1 : HasDerivAt (fun s : ℝ ↦ -(α * Real.pi) + (s - r)) 1 t := by
        simpa using ((hasDerivAt_id t).sub_const r).const_add (-(α * Real.pi))
      have hc1 := HasDerivAt.scomp t
        (hasDerivAt_circleMap ((η : ℂ) * wCenter R) r (-(α * Real.pi) + (t - r))) h1
      exact (hc1.congr_of_eventuallyEq hev).congr_deriv (by simp [pieceDeriv, circleMap, r])
  have hcomp := ((hasDerivAt_csqrtRight hw_re).scomp t hΓ_d).const_mul (signBool b)
  have hfun : (fun y ↦ signBool b * (csqrtRight ∘ scaledSectorCurve α R η) y) =
      liftedSectorCurve α R η b := funext fun s ↦ (liftedSectorCurve_apply α R η b s).symm
  rw [hfun] at hcomp
  exact (hcomp.congr_deriv (by dsimp [dsLiftedPieceDeriv]; ring)).deriv

private lemma integral_congr_Ioo_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {f₁ f₂ : ℝ → E} (h : ∀ t ∈ Ioo a b, f₁ t = f₂ t) :
    ∫ t in a..b, f₁ t = ∫ t in a..b, f₂ t := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hab]
  filter_upwards [ae_iff.mpr (show volume {x : ℝ | ¬ x ≠ b} = 0 by simp)] with t htb ht
  exact h t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩

/-- Splits a contour integral along `liftedSectorCurve α R η b` into the sum of its three piece
integrals whenever the pulled-back integrand is continuous on the parameter interval. -/
lemma dsContourIntegralEqSumPieces {α R η : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α)
    (hR : 0 < R) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (b : Bool) {H : ℂ → ℂ}
    (hHc : ContinuousOn (fun t ↦ H (liftedSectorCurve α R η b t))
      (uIcc (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2 + 2 * α * Real.pi))) :
    ∫ t in (-((1 - η) * R ^ 2))..((1 - η) * R ^ 2 + 2 * α * Real.pi),
        deriv (liftedSectorCurve α R η b) t • H (liftedSectorCurve α R η b t) =
      ∑ j ∈ Finset.range 3, ∫ t in dsPieceA R η j..dsPieceB α R η j,
        dsLiftedPieceDeriv α R η b j t * H (liftedSectorCurve α R η b t) := by
  have h1η : 0 < 1 - η := by linarith
  set r : ℝ := (1 - η) * R ^ 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hαπ : 0 < 2 * α * Real.pi := by positivity
  let γ := liftedSectorCurve α R η b
  have hpw := isPiecewiseC1On_liftedSectorCurve hα₀ hα_le hR hη0 hη1 b
  have hint_sub : ∀ c d : ℝ, uIcc c d ⊆ uIcc (-r) (r + 2 * α * Real.pi) →
      IntervalIntegrable (fun t ↦ deriv γ t • H (γ t)) volume c d := fun c d hcd ↦ by
    simpa only [smul_eq_mul] using (hpw.mono hcd).intervalIntegrable_deriv.mul_continuousOn
      (hHc.mono hcd)
  have hsub01 : uIcc (-r) r ⊆ uIcc (-r) (r + 2 * α * Real.pi) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact fun _ ht ↦ ⟨ht.1, by linarith [ht.2]⟩
  have h0 := (dsPieceIntervalProps hα₀ hR hη1 (j := 0) (by omega))
  have h1 := (dsPieceIntervalProps hα₀ hR hη1 (j := 1) (by omega))
  have h2 := (dsPieceIntervalProps hα₀ hR hη1 (j := 2) (by omega))
  have h0_sub : uIcc (-r) 0 ⊆ uIcc (-r) (r + 2 * α * Real.pi) := h0.2
  have h1_sub : uIcc 0 r ⊆ uIcc (-r) (r + 2 * α * Real.pi) := h1.2
  have h2_sub : uIcc r (r + 2 * α * Real.pi) ⊆ uIcc (-r) (r + 2 * α * Real.pi) := h2.2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sub (-r) r hsub01)
      (hint_sub _ _ h2_sub),
    ← intervalIntegral.integral_add_adjacent_intervals (hint_sub _ _ h0_sub) (hint_sub _ _ h1_sub),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  congr 1
  · congr 1
    · exact integral_congr_Ioo_of_le h0.1 fun t ht ↦ by
        rw [smul_eq_mul, deriv_liftedSectorCurve_on_Ioo hα₀ hα_le hR hη0 hη1 b (by omega) ht]
    · exact integral_congr_Ioo_of_le h1.1 fun t ht ↦ by
        rw [smul_eq_mul, deriv_liftedSectorCurve_on_Ioo hα₀ hα_le hR hη0 hη1 b (by omega) ht]
  · exact integral_congr_Ioo_of_le h2.1 fun t ht ↦ by
      rw [smul_eq_mul, deriv_liftedSectorCurve_on_Ioo hα₀ hα_le hR hη0 hη1 b (by omega) ht]

/-- Continuity of `dsLiftedPieceDeriv α R η b j` on piece interval `j < 3`. -/
lemma continuousOn_dsLiftedPieceDeriv {α R η : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α)
    (hR : 0 < R) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (b : Bool) {j : ℕ} (hj : j < 3) :
    ContinuousOn (dsLiftedPieceDeriv α R η b j) (uIcc (dsPieceA R η j) (dsPieceB α R η j)) := by
  have hsub := (dsPieceIntervalProps hα₀ hR hη1 hj).2
  have hΓ_cont := (continuousOn_scaledSectorCurve (α := α) hR hη1).mono hsub
  have hcs_cont : ContinuousOn (fun t ↦ csqrtRight (scaledSectorCurve α R η t))
      (uIcc (dsPieceA R η j) (dsPieceB α R η j)) :=
    contDiffOn_csqrtRight.continuousOn.comp hΓ_cont fun t ht ↦
      lt_of_lt_of_le (by positivity) (scaledSectorCurve_props hα₀ hα_le hR hη0 hη1 (hsub ht)).1
  exact (continuousOn_const.mul ((continuousOn_const.mul hcs_cont).inv₀ fun t _ ↦
    mul_ne_zero two_ne_zero (csqrtRight_ne_zero _))).mul
    (continuous_pieceDeriv α R η j).continuousOn

/-! ### 2. Normal Real-Part, Chord-Arc, and Boundary Integral Bounds -/

/-- Upper bound on the outward normal projection
$\mathrm{Re}(u_j(t)(z^2 - \Gamma_\eta(t)))$ along each piece $j < 3$. -/
lemma dsPieceNormal_re_bound {α R η : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α) (hR : 0 < R)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) {j : ℕ} (hj : j < 3) {t : ℝ}
    (ht : t ∈ uIcc (dsPieceA R η j) (dsPieceB α R η j)) (z : ℂ) :
    (dsPieceNormal α R η j t * (z ^ 2 - scaledSectorCurve α R η t)).re ≤
      max (Real.cos (α * Real.pi) * |(z ^ 2).im| - Real.sin (α * Real.pi) * (z ^ 2).re)
        (‖z ^ 2‖ - R ^ 2) + η * R ^ 2 := by
  obtain ⟨hα_half, _, hsin, hcos, _, _⟩ := dsAlphaBounds hα₀ hα_le
  have hle := (dsPieceIntervalProps hα₀ hR hη1 hj).1
  rw [uIcc_of_le hle] at ht
  have hsin_le : Real.sin (α * Real.pi) ≤ 1 := Real.sin_le_one _
  rcases j with _ | _ | j'
  · rw [scaledSectorCurve_piece0 hR hη1 ht.2]
    have hre : (dsPieceNormal α R η 0 t * (z ^ 2 -
        ((η : ℂ) * wCenter R - (t : ℂ) * Complex.exp (((α * Real.pi : ℝ) : ℂ) * I)))).re =
        Real.cos (α * Real.pi) * (z ^ 2).im - Real.sin (α * Real.pi) * (z ^ 2).re +
          η * (R ^ 2 / 2) * Real.sin (α * Real.pi) := by
      simp only [dsPieceNormal, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_neg, Real.sin_neg, wCenter_re, wCenter_im]; ring
    rw [hre]
    have h1a : Real.cos (α * Real.pi) * (z ^ 2).im - Real.sin (α * Real.pi) * (z ^ 2).re ≤
        Real.cos (α * Real.pi) * |(z ^ 2).im| - Real.sin (α * Real.pi) * (z ^ 2).re := by
      nlinarith only [hcos, le_abs_self (z ^ 2).im]
    have h1 := h1a.trans (le_max_left _ (‖z ^ 2‖ - R ^ 2))
    have h2 : η * (R ^ 2 / 2) * Real.sin (α * Real.pi) ≤ η * R ^ 2 := by
      have hp : 0 < η * (R ^ 2 / 2) := by positivity
      nlinarith only [hp, hsin_le]
    linarith only [h1, h2]
  · rw [scaledSectorCurve_piece1 ht.1 ht.2]
    have hre : (dsPieceNormal α R η 1 t * (z ^ 2 -
        ((η : ℂ) * wCenter R + (t : ℂ) * Complex.exp (((-(α * Real.pi) : ℝ) : ℂ) * I)))).re =
        -(Real.cos (α * Real.pi) * (z ^ 2).im) - Real.sin (α * Real.pi) * (z ^ 2).re +
          η * (R ^ 2 / 2) * Real.sin (α * Real.pi) := by
      simp only [dsPieceNormal, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_neg, Real.sin_neg, wCenter_re, wCenter_im]; ring
    rw [hre]
    have h1a : -(Real.cos (α * Real.pi) * (z ^ 2).im) - Real.sin (α * Real.pi) * (z ^ 2).re ≤
        Real.cos (α * Real.pi) * |(z ^ 2).im| - Real.sin (α * Real.pi) * (z ^ 2).re := by
      nlinarith only [hcos, neg_le_abs (z ^ 2).im]
    have h1 := h1a.trans (le_max_left _ (‖z ^ 2‖ - R ^ 2))
    have h2 : η * (R ^ 2 / 2) * Real.sin (α * Real.pi) ≤ η * R ^ 2 := by
      have hp : 0 < η * (R ^ 2 / 2) := by positivity
      nlinarith only [hp, hsin_le]
    linarith only [h1, h2]
  · have hj2 : j' = 0 := by omega
    subst hj2
    rw [scaledSectorCurve_piece2 hR hη1 ht.1]
    set r : ℝ := (1 - η) * R ^ 2
    set φ : ℝ := -(α * Real.pi) + (t - r)
    have hφ_b : -(Real.pi / 2) ≤ φ ∧ φ ≤ Real.pi / 2 := by
      simp only [dsPieceA, dsPieceB] at ht; dsimp [φ, r] at ht ⊢
      constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]
    have hcos_φ : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc hφ_b
    have hre : (dsPieceNormal α R η 2 t * (z ^ 2 - circleMap ((η : ℂ) * wCenter R) r φ)).re =
        (dsPieceNormal α R η 2 t * z ^ 2).re - η * (R ^ 2 / 2) * Real.cos φ - r := by
      have hexp : Complex.exp (((-φ : ℝ) : ℂ) * I) * Complex.exp ((φ : ℂ) * I) = 1 := by
        rw [← Complex.exp_add, show ((-φ : ℝ) : ℂ) * I + (φ : ℂ) * I = 0 by push_cast; ring,
          Complex.exp_zero]
      have hsplit : dsPieceNormal α R η 2 t * (z ^ 2 - circleMap ((η : ℂ) * wCenter R) r φ) =
          dsPieceNormal α R η 2 t * z ^ 2 -
            ((η * (R ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (((-φ : ℝ) : ℂ) * I) - (r : ℂ) := by
        simp only [dsPieceNormal, circleMap, wCenter_def]
        calc Complex.exp (((-φ : ℝ) : ℂ) * I) *
              (z ^ 2 - ((η : ℂ) * ((R ^ 2 / 2 : ℝ) : ℂ) + (r : ℂ) * Complex.exp ((φ : ℂ) * I)))
            = Complex.exp (((-φ : ℝ) : ℂ) * I) * z ^ 2 -
                ((η * (R ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (((-φ : ℝ) : ℂ) * I) -
                (r : ℂ) * (Complex.exp (((-φ : ℝ) : ℂ) * I) * Complex.exp ((φ : ℂ) * I)) := by
              push_cast; ring
          _ = _ := by rw [hexp, mul_one]
      rw [hsplit, Complex.sub_re, Complex.sub_re, dsPolarRe, Real.cos_neg, Complex.ofReal_re]
    have hnorm_re : (dsPieceNormal α R η 2 t * z ^ 2).re ≤ ‖z ^ 2‖ :=
      (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_dsPieceNormal, one_mul])
    have h2 : ‖z ^ 2‖ - R ^ 2 ≤ max (Real.cos (α * Real.pi) * |(z ^ 2).im| -
        Real.sin (α * Real.pi) * (z ^ 2).re) (‖z ^ 2‖ - R ^ 2) := le_max_right _ _
    rw [hre]; dsimp only [r]
    linarith [mul_nonneg (by positivity : 0 ≤ η * (R ^ 2 / 2)) hcos_φ]

private lemma mem_fattened_piece {α R : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α) (hR : 0 < R)
    {m : ℕ} (hm : 1 ≤ m) {j : ℕ} (hj : j < 3) {t : ℝ}
    (ht : t ∈ uIcc (dsPieceA R (1 / (4 * (m : ℝ))) j) (dsPieceB α R (1 / (4 * (m : ℝ))) j))
    {z : ℂ} (hz : z ∈ doubleSectorSet α R) :
    dsPieceNormal α R (1 / (4 * (m : ℝ))) j t *
      (z ^ 2 - scaledSectorCurve α R (1 / (4 * (m : ℝ))) t) ∈
        shirokovFattenedSquare (2 * R ^ 2) (R ^ 2 / m) := by
  set η : ℝ := 1 / (4 * (m : ℝ))
  obtain ⟨hm_pos, hη0, hη1, hηR⟩ := dsEtaBounds hm R
  have hsub := (dsPieceIntervalProps hα₀ hR hη1 hj).2 ht
  have hΓ_norm : ‖scaledSectorCurve α R η t‖ ≤ R ^ 2 :=
    (scaledSectorCurve_props hα₀ hα_le hR hη0 hη1 hsub).2.1.trans
      (by nlinarith [sq_pos_of_pos hR])
  have hz_q := mem_quadSector_iff.mp ((sq_mem_quadSector_iff hα₀ hα_le hR.le z).mp hz)
  set y : ℂ := dsPieceNormal α R η j t * (z ^ 2 - scaledSectorCurve α R η t)
  have hy_norm : ‖y‖ ≤ 2 * R ^ 2 := by
    dsimp only [y]; rw [norm_mul, norm_dsPieceNormal, one_mul]
    exact (norm_sub_le _ _).trans (by linarith [hz_q.1])
  have hre := dsPieceNormal_re_bound hα₀ hα_le hR hη0 hη1 hj ht z
  have hmax_np : max (Real.cos (α * Real.pi) * |(z ^ 2).im| - Real.sin (α * Real.pi) * (z ^ 2).re)
      (‖z ^ 2‖ - R ^ 2) ≤ 0 := max_le (by linarith [hz_q.2]) (by linarith [hz_q.1])
  have hδ_nn : 0 ≤ R ^ 2 / (m : ℝ) := by positivity
  rw [mem_shirokovFattenedSquare_iff]
  refine ⟨?_, by dsimp [y] at hre ⊢; linarith, ?_⟩
  · have := (abs_le.mp ((Complex.abs_re_le_norm y).trans hy_norm)).1; linarith
  · exact ((Complex.abs_im_le_norm y).trans hy_norm).trans (by linarith)

private lemma frontier_quad_dist_ge {α R η : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α) (hR : 0 < R)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) {t : ℝ}
    (ht : t ∈ uIcc (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2 + 2 * α * Real.pi))
    {z : ℂ} (hz : z ∈ frontier (doubleSectorSet α R)) :
    η * (R ^ 2 / 2) * Real.sin (α * Real.pi) ≤ ‖z ^ 2 - scaledSectorCurve α R η t‖ := by
  obtain ⟨_, hα₁, hsin, _, _, _⟩ := dsAlphaBounds hα₀ hα_le
  have h1η : 0 < 1 - η := by linarith
  have hzK : z ∈ doubleSectorSet α R :=
    (isClosed_doubleSectorSet hα₀ hα₁ R).closure_eq ▸ hz.1
  have hzq := mem_quadSector_iff.mp ((sq_mem_quadSector_iff hα₀ hα_le hR.le z).mp hzK)
  have hznot : z ^ 2 ∉ quadSectorInt α R := fun h ↦
    hz.2 ((sq_mem_quadSectorInt_iff hα₀ hα_le hR z).mpr h)
  simp only [mem_quadSectorInt_iff, not_and_or, not_lt] at hznot
  rcases hznot with hnorm_ge | hcone_ge
  · have hnorm_eq : ‖z ^ 2‖ = R ^ 2 := le_antisymm hzq.1 hnorm_ge
    have hΓ := (scaledSectorCurve_props hα₀ hα_le hR hη0 hη1 ht).2.1
    have hdiff : η * (R ^ 2 / 2) ≤ ‖z ^ 2 - scaledSectorCurve α R η t‖ := by
      have := norm_sub_norm_le (z ^ 2) (scaledSectorCurve α R η t)
      linarith
    exact (mul_le_of_le_one_right (by positivity) (Real.sin_le_one _)).trans hdiff
  · have hcone_eq : Real.cos (α * Real.pi) * |(z ^ 2).im| = Real.sin (α * Real.pi) * (z ^ 2).re :=
      le_antisymm hzq.2 hcone_ge
    obtain ⟨w, hw_mem, _, heq⟩ := scaledSectorCurve_eq_combo hα₀ hα_le hR hη1 ht
    have hw2 := (mem_quadSector_iff.mp hw_mem).2
    let σ : ℝ := if 0 ≤ (z ^ 2).im then 1 else -1
    have hσ_abs : σ * (z ^ 2).im = |(z ^ 2).im| := by
      dsimp [σ]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hσ_le : ∀ y : ℝ, σ * y ≤ |y| := fun y ↦ by
      dsimp [σ]; split_ifs <;> [simpa using le_abs_self y; simpa using neg_le_abs y]
    let Λ : ℂ → ℝ := fun y ↦ Real.sin (α * Real.pi) * y.re - σ * Real.cos (α * Real.pi) * y.im
    have hΛ_le : ∀ y : ℂ, Λ y ≤ ‖y‖ := fun y ↦ by
      rcases le_or_gt (Λ y) 0 with hnp | hpos
      · exact hnp.trans (norm_nonneg y)
      · have hsq : (Λ y) ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have hsc := Real.sin_sq_add_cos_sq (α * Real.pi)
          dsimp only [Λ]
          have hid : (Real.sin (α * Real.pi) * y.re - σ * Real.cos (α * Real.pi) * y.im) ^ 2 +
              (Real.cos (α * Real.pi) * y.re + σ * Real.sin (α * Real.pi) * y.im) ^ 2 =
              y.re * y.re + y.im * y.im := by
            linear_combination y.re ^ 2 * hsc + σ ^ 2 * y.im ^ 2 * hsc + y.im ^ 2 * hσ_sq
          linarith only [hid,
            sq_nonneg (Real.cos (α * Real.pi) * y.re + σ * Real.sin (α * Real.pi) * y.im)]
        nlinarith [norm_nonneg y]
    have hΛ_z : Λ (z ^ 2) = 0 := by
      dsimp [Λ]; rw [← hσ_abs] at hcone_eq; linarith
    have hΛ_w : 0 ≤ Λ w := by
      dsimp [Λ]
      have := mul_le_mul_of_nonneg_left (hσ_le w.im) (dsAlphaBounds hα₀ hα_le).2.2.2.1
      linarith
    have hΛ_diff : Λ (scaledSectorCurve α R η t - z ^ 2) =
        η * (R ^ 2 / 2) * Real.sin (α * Real.pi) + (1 - η) * Λ w := by
      rw [heq]; dsimp only [Λ]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, wCenter_re, wCenter_im,
        mul_zero, zero_mul, sub_zero, add_zero]
      linear_combination -hΛ_z
    calc η * (R ^ 2 / 2) * Real.sin (α * Real.pi)
        ≤ Λ (scaledSectorCurve α R η t - z ^ 2) := by linarith [mul_nonneg h1η.le hΛ_w]
      _ ≤ ‖scaledSectorCurve α R η t - z ^ 2‖ := hΛ_le _
      _ = ‖z ^ 2 - scaledSectorCurve α R η t‖ := norm_sub_rev _ _

private lemma one_sub_cos_ge_sq {ψ : ℝ} (hψ : |ψ| ≤ 3 * Real.pi / 2) :
    4 / (9 * Real.pi ^ 2) * ψ ^ 2 ≤ 1 - Real.cos ψ := by
  have hπ : 0 < Real.pi := Real.pi_pos
  rw [← Real.cos_abs ψ, ← sq_abs ψ]
  rcases le_or_gt |ψ| Real.pi with hle | hgt
  · have hx0 : 0 ≤ |ψ| / Real.pi := div_nonneg (abs_nonneg ψ) hπ.le
    have hx1 : |ψ| / Real.pi ≤ 1 := (div_le_one hπ).mpr hle
    have hsin := Real.le_sin_mul hx0 hx1
    have harg : Real.pi / 2 * (|ψ| / Real.pi) = |ψ| / 2 := by field_simp [hπ.ne']
    rw [harg] at hsin
    have hcos : 1 - Real.cos |ψ| = 2 * Real.sin (|ψ| / 2) ^ 2 := by
      have hc := Real.cos_two_mul (|ψ| / 2)
      have hs := Real.sin_sq_add_cos_sq (|ψ| / 2)
      rw [show 2 * (|ψ| / 2) = |ψ| by ring] at hc; linarith
    have hsq : (|ψ| / Real.pi) ^ 2 ≤ Real.sin (|ψ| / 2) ^ 2 :=
      pow_le_pow_left₀ hx0 hsin 2
    rw [div_pow] at hsq
    have hcmp : 4 / (9 * Real.pi ^ 2) * |ψ| ^ 2 ≤ 2 * (|ψ| ^ 2 / Real.pi ^ 2) := by
      rw [show 4 / (9 * Real.pi ^ 2) * |ψ| ^ 2 = (4 / 9) * (|ψ| ^ 2 / Real.pi ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  · have hcos_np : Real.cos |ψ| ≤ 0 := by
      rw [show |ψ| = (|ψ| - Real.pi / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := |ψ| - Real.pi / 2)
        (by linarith) (by linarith)
      linarith
    have hsq_le : |ψ| ^ 2 ≤ (3 * Real.pi / 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg ψ) hψ 2
    have hid : 4 / (9 * Real.pi ^ 2) * (3 * Real.pi / 2) ^ 2 = 1 := by field_simp [hπ.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ 4 / (9 * Real.pi ^ 2))]

private lemma chord_dist_ge_piece {α R η : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α) (hR : 0 < R)
    (hη1 : η ≤ 1 / 4) (w₀ : ℂ) {j : ℕ} (hj : j < 3) :
    ∃ t_star : ℝ, ∀ t ∈ uIcc (dsPieceA R η j) (dsPieceB α R η j),
      min 1 (R ^ 2 / (4 * Real.pi)) * |t - t_star| ≤ ‖w₀ - scaledSectorCurve α R η t‖ := by
  obtain ⟨hα_half, _, _, _, _, _⟩ := dsAlphaBounds hα₀ hα_le
  have h1η : 3 / 4 ≤ 1 - η := by linarith
  have hle := (dsPieceIntervalProps hα₀ hR hη1 hj).1
  set c_ch : ℝ := min 1 (R ^ 2 / (4 * Real.pi))
  have hc1 : c_ch ≤ 1 := min_le_left _ _
  have hray_proj : ∀ (u e : ℂ), u * e = 1 → ‖e‖ = 1 → ∀ (s : ℝ),
      |s - ((w₀ - (η : ℂ) * wCenter R) * e).re| ≤ ‖w₀ - ((η : ℂ) * wCenter R + (s : ℂ) * u)‖ := by
    intro u e hue he s
    have hre : ((w₀ - ((η : ℂ) * wCenter R + (s : ℂ) * u)) * e).re =
        ((w₀ - (η : ℂ) * wCenter R) * e).re - s := by
      rw [show (w₀ - ((η : ℂ) * wCenter R + (s : ℂ) * u)) * e =
        (w₀ - (η : ℂ) * wCenter R) * e - (s : ℂ) * (u * e) by ring,
        hue, mul_one, Complex.sub_re, Complex.ofReal_re]
    rw [abs_sub_comm, ← hre]
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, he, mul_one])
  rcases j with _ | _ | j'
  · refine ⟨-((w₀ - (η : ℂ) * wCenter R) * Complex.exp (((-(α * Real.pi) : ℝ) : ℂ) * I)).re,
      fun t ht ↦ ?_⟩
    rw [uIcc_of_le hle] at ht; rw [scaledSectorCurve_piece0 hR hη1 ht.2]
    have hue : Complex.exp (((α * Real.pi : ℝ) : ℂ) * I) *
        Complex.exp (((-(α * Real.pi) : ℝ) : ℂ) * I) = 1 := by
      rw [← Complex.exp_add, show ((α * Real.pi : ℝ) : ℂ) * I +
        ((-(α * Real.pi) : ℝ) : ℂ) * I = 0 by push_cast; ring, Complex.exp_zero]
    have hproj := hray_proj _ _ hue (Complex.norm_exp_ofReal_mul_I _) (-t)
    rw [show -t - ((w₀ - (η : ℂ) * wCenter R) * Complex.exp (((-(α * Real.pi) : ℝ) : ℂ) * I)).re =
      -(t - -((w₀ - (η : ℂ) * wCenter R) * Complex.exp (((-(α * Real.pi) : ℝ) : ℂ) * I)).re)
      by ring, abs_neg, Complex.ofReal_neg t, neg_mul, ← sub_eq_add_neg] at hproj
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans hproj
  · refine ⟨((w₀ - (η : ℂ) * wCenter R) * Complex.exp (((α * Real.pi : ℝ) : ℂ) * I)).re,
      fun t ht ↦ ?_⟩
    rw [uIcc_of_le hle] at ht; rw [scaledSectorCurve_piece1 ht.1 ht.2]
    have hue : Complex.exp (((-(α * Real.pi) : ℝ) : ℂ) * I) *
        Complex.exp (((α * Real.pi : ℝ) : ℂ) * I) = 1 := by
      rw [← Complex.exp_add, show ((-(α * Real.pi) : ℝ) : ℂ) * I +
        ((α * Real.pi : ℝ) : ℂ) * I = 0 by push_cast; ring, Complex.exp_zero]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans
      (hray_proj _ _ hue (Complex.norm_exp_ofReal_mul_I _) t)
  · have hj2 : j' = 0 := by omega
    subst hj2
    set r : ℝ := (1 - η) * R ^ 2
    have hr_ge : 3 / 4 * R ^ 2 ≤ r := by dsimp [r]; nlinarith [sq_pos_of_pos hR]
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_ge
    let a : ℂ := w₀ - (η : ℂ) * wCenter R
    let θ₀ : ℝ := if a = 0 then 0 else a.arg
    have hθ₀ : |θ₀| ≤ Real.pi := by
      dsimp [θ₀]; split_ifs <;> [simpa using Real.pi_pos.le; exact Complex.abs_arg_le_pi a]
    refine ⟨r + α * Real.pi + θ₀, fun t ht ↦ ?_⟩
    rw [uIcc_of_le hle] at ht
    rw [scaledSectorCurve_piece2 hR hη1 ht.1]
    set φ : ℝ := -(α * Real.pi) + (t - r)
    have hφ_abs : |φ| ≤ Real.pi / 2 := by
      rw [abs_le]; simp only [dsPieceA, dsPieceB] at ht; dsimp [φ, r] at ht ⊢
      constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]
    have hts_eq : t - (r + α * Real.pi + θ₀) = φ - θ₀ := by dsimp [φ]; ring
    rw [hts_eq]
    have hψ_b : |φ - θ₀| ≤ 3 * Real.pi / 2 :=
      (abs_sub _ _).trans (by linarith [hφ_abs, hθ₀])
    have hsub_cm : w₀ - circleMap ((η : ℂ) * wCenter R) r φ =
        a - (r : ℂ) * Complex.exp ((φ : ℂ) * I) := by simp [circleMap, a]; ring
    rw [hsub_cm]
    have hc_le_r : c_ch ≤ r / (3 * Real.pi) :=
      (min_le_right _ _).trans (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos])
    rcases lt_or_ge ‖a‖ (r / 2) with ha_small | ha_large
    · have h1 : r / 2 ≤ ‖a - (r : ℂ) * Complex.exp ((φ : ℂ) * I)‖ := by
        have htri := norm_sub_norm_le ((r : ℂ) * Complex.exp ((φ : ℂ) * I)) a
        rw [dsPolarNorm hr_pos.le] at htri
        rw [norm_sub_rev]; linarith
      have h2 : r / (3 * Real.pi) * |φ - θ₀| ≤ r / 2 := by
        have := mul_le_mul_of_nonneg_left hψ_b (by positivity : 0 ≤ r / (3 * Real.pi))
        exact this.trans_eq (by field_simp [Real.pi_pos.ne'])
      exact (mul_le_mul_of_nonneg_right hc_le_r (abs_nonneg _)).trans (h2.trans h1)
    · have ha0 : a ≠ 0 := fun h0 ↦ by simp [h0] at ha_large; linarith
      have hθ_eq : θ₀ = a.arg := by simp [θ₀, ha0]
      have ha_pol : a = (‖a‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * I) := by
        rw [hθ_eq]; exact (Complex.norm_mul_exp_arg_mul_I a).symm
      have hrot : ‖a - (r : ℂ) * Complex.exp ((φ : ℂ) * I)‖ =
          ‖(‖a‖ : ℂ) - (r : ℂ) * Complex.exp (((φ - θ₀ : ℝ) : ℂ) * I)‖ := by
        have hfac : a - (r : ℂ) * Complex.exp ((φ : ℂ) * I) =
            ((‖a‖ : ℂ) - (r : ℂ) * Complex.exp (((φ - θ₀ : ℝ) : ℂ) * I)) *
              Complex.exp ((θ₀ : ℂ) * I) := by
          conv_lhs => rw [ha_pol]
          rw [sub_mul, mul_assoc, ← Complex.exp_add]
          congr 3; push_cast; ring
        rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hsq_id : ‖(‖a‖ : ℂ) - (r : ℂ) * Complex.exp (((φ - θ₀ : ℝ) : ℂ) * I)‖ ^ 2 =
          (‖a‖ - r) ^ 2 + 2 * ‖a‖ * r * (1 - Real.cos (φ - θ₀)) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          dsPolarRe, dsPolarIm, zero_sub]
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - θ₀)
      have hcos_lb := one_sub_cos_ge_sq hψ_b
      have hsq_ge : (r / (3 * Real.pi) * |φ - θ₀|) ^ 2 ≤
          ‖a - (r : ℂ) * Complex.exp ((φ : ℂ) * I)‖ ^ 2 := by
        rw [hrot, hsq_id]
        have hprod : 2 * (r / 2) * r * (4 / (9 * Real.pi ^ 2) * (φ - θ₀) ^ 2) ≤
            2 * ‖a‖ * r * (1 - Real.cos (φ - θ₀)) :=
          mul_le_mul (by nlinarith only [ha_large, hr_pos]) hcos_lb (by positivity) (by positivity)
        have hlhs : (r / (3 * Real.pi) * |φ - θ₀|) ^ 2 ≤
            2 * (r / 2) * r * (4 / (9 * Real.pi ^ 2) * (φ - θ₀) ^ 2) := by
          rw [mul_pow, sq_abs]
          have h1 : (r / (3 * Real.pi)) ^ 2 * (φ - θ₀) ^ 2 =
              r ^ 2 * (1 / (9 * Real.pi ^ 2)) * (φ - θ₀) ^ 2 := by ring
          have h2 : 2 * (r / 2) * r * (4 / (9 * Real.pi ^ 2) * (φ - θ₀) ^ 2) =
              4 * (r ^ 2 * (1 / (9 * Real.pi ^ 2)) * (φ - θ₀) ^ 2) := by ring
          have hnn : 0 ≤ r ^ 2 * (1 / (9 * Real.pi ^ 2)) * (φ - θ₀) ^ 2 := by positivity
          linarith only [h1, h2, hnn]
        linarith only [hprod, hlhs, sq_nonneg (‖a‖ - r)]
      have hge : r / (3 * Real.pi) * |φ - θ₀| ≤ ‖a - (r : ℂ) * Complex.exp ((φ : ℂ) * I)‖ := by
        nlinarith only [hsq_ge, norm_nonneg (a - (r : ℂ) * Complex.exp ((φ : ℂ) * I)),
          (by positivity : 0 ≤ r / (3 * Real.pi) * |φ - θ₀|)]
      exact (mul_le_mul_of_nonneg_right hc_le_r (abs_nonneg _)).trans hge

private lemma quad_kernel_denom_split {ω ζ z : ℂ} (hω0 : ω ≠ 0) (hsq : ζ ^ 2 = ω)
    (hD : 0 < ‖z ^ 2 - ω‖) :
    (2 * Real.sqrt ‖ω‖ * ‖ζ - z‖)⁻¹ ≤
      (2 * ‖z ^ 2 - ω‖)⁻¹ + ‖z‖ / (2 * Real.sqrt ‖ω‖ * ‖z ^ 2 - ω‖) := by
  have hζ_norm : ‖ζ‖ = Real.sqrt ‖ω‖ := by
    rw [← hsq, Complex.norm_pow, Real.sqrt_sq (norm_nonneg ζ)]
  have hsqrt_pos : 0 < Real.sqrt ‖ω‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hω0)
  have hne : ζ ≠ z := fun h ↦ hD.ne' (by rw [← h, hsq, sub_self, norm_zero])
  have hsub_pos : 0 < ‖ζ - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hD_le : ‖z ^ 2 - ω‖ ≤ ‖ζ - z‖ * (Real.sqrt ‖ω‖ + ‖z‖) := by
    rw [← hζ_norm, ← hsq, show z ^ 2 - ζ ^ 2 = -(ζ - z) * (ζ + z) by ring, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left (norm_add_le ζ z) hsub_pos.le
  have hsum_eq : (2 * ‖z ^ 2 - ω‖)⁻¹ + ‖z‖ / (2 * Real.sqrt ‖ω‖ * ‖z ^ 2 - ω‖) =
      (Real.sqrt ‖ω‖ + ‖z‖) / (2 * Real.sqrt ‖ω‖ * ‖z ^ 2 - ω‖) := by
    field_simp [hsqrt_pos.ne', hD.ne']
  rw [hsum_eq, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hD_le (by positivity : 0 ≤ 2 * Real.sqrt ‖ω‖)
  linarith [show 2 * Real.sqrt ‖ω‖ * (‖ζ - z‖ * (Real.sqrt ‖ω‖ + ‖z‖)) =
    (Real.sqrt ‖ω‖ + ‖z‖) * (2 * Real.sqrt ‖ω‖ * ‖ζ - z‖) by ring]

private lemma integral_arctan_spike_le {a b κ m ts : ℝ} (hκ : 0 < κ) :
    ∫ t in a..b, m / (1 + (κ * m * (t - ts)) ^ 2) ≤ Real.pi / κ := by
  let F : ℝ → ℝ := fun t ↦ κ⁻¹ * Real.arctan (κ * m * (t - ts))
  have hd : ∀ t ∈ uIcc a b, HasDerivAt F (m / (1 + (κ * m * (t - ts)) ^ 2)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ κ * m * (s - ts)) (κ * m) t := by
      simpa using ((hasDerivAt_id t).sub_const ts).const_mul (κ * m)
    refine (((Real.hasDerivAt_arctan _).comp t h1).const_mul κ⁻¹).congr_deriv ?_
    field_simp [hκ.ne']
  have hint : IntervalIntegrable (fun t ↦ m / (1 + (κ * m * (t - ts)) ^ 2)) volume a b :=
    (continuous_const.div (by fun_prop) fun _ ↦ by positivity).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hhi := Real.arctan_lt_pi_div_two (κ * m * (b - ts))
  have hlo := Real.neg_pi_div_two_lt_arctan (κ * m * (a - ts))
  have hdiff : Real.arctan (κ * m * (b - ts)) - Real.arctan (κ * m * (a - ts)) ≤ Real.pi := by
    linarith
  rw [show F b - F a = κ⁻¹ * (Real.arctan (κ * m * (b - ts)) - Real.arctan (κ * m * (a - ts))) by
    dsimp [F]; ring, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hκ.le)

private lemma integral_arctan_sqrt_pos_le {r δ ρ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∫ t in (0 : ℝ)..r, ρ / ((ρ ^ 2 + (δ + t)) * Real.sqrt (δ + t)) ≤ 2 * Real.pi := by
  let F : ℝ → ℝ := fun t ↦ 2 * Real.arctan (Real.sqrt (δ + t) / ρ)
  have hpos : ∀ t ∈ uIcc (0 : ℝ) r, 0 < δ + t := fun t ht ↦ by
    rw [uIcc_of_le hr] at ht; linarith [ht.1]
  have hd : ∀ t ∈ uIcc (0 : ℝ) r,
      HasDerivAt F (ρ / ((ρ ^ 2 + (δ + t)) * Real.sqrt (δ + t))) t := fun t ht ↦ by
    have hdt := hpos t ht
    have hs_pos : 0 < Real.sqrt (δ + t) := Real.sqrt_pos.mpr hdt
    have hin : HasDerivAt (fun s ↦ Real.sqrt (δ + s) / ρ)
        ((1 / (2 * Real.sqrt (δ + t))) / ρ) t := by
      simpa using (((hasDerivAt_id t).const_add δ).sqrt hdt.ne').div_const ρ
    refine (((Real.hasDerivAt_arctan _).comp t hin).const_mul 2).congr_deriv ?_
    set sqt : ℝ := Real.sqrt (δ + t)
    have hsq : sqt ^ 2 = δ + t := Real.sq_sqrt hdt.le
    rw [← hsq]; field_simp [hρ.ne', hs_pos.ne']
  have hcont : ContinuousOn (fun t ↦ ρ / ((ρ ^ 2 + (δ + t)) * Real.sqrt (δ + t)))
      (uIcc (0 : ℝ) r) :=
    continuousOn_const.div (((continuousOn_const.add (continuousOn_const.add continuousOn_id)).mul
      ((continuousOn_const.add continuousOn_id).sqrt))) fun t ht ↦ by
      have := hpos t ht; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  have hhi := Real.arctan_lt_pi_div_two (Real.sqrt (δ + r) / ρ)
  have hlo := Real.neg_pi_div_two_lt_arctan (Real.sqrt (δ + 0) / ρ)
  dsimp only [F]; linarith

private lemma integral_arctan_sqrt_neg_le {r δ ρ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∫ t in (-r)..(0 : ℝ), ρ / ((ρ ^ 2 + (δ - t)) * Real.sqrt (δ - t)) ≤ 2 * Real.pi := by
  have h := intervalIntegral.integral_comp_neg
    (f := fun s ↦ ρ / ((ρ ^ 2 + (δ + s)) * Real.sqrt (δ + s))) (a := -r) (b := 0)
  simp only [neg_zero, neg_neg, ← sub_eq_add_neg] at h
  exact h.le.trans (integral_arctan_sqrt_pos_le hr hδ hρ)

private lemma ray_curve_norm_ge {α R η t : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α) (hR : 0 < R)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (htr : t ∈ uIcc (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2)) :
    (η * (R ^ 2 / 2) + |t|) / 4 ≤ ‖scaledSectorCurve α R η t‖ := by
  have h1η : 0 < 1 - η := by linarith
  have hr : 0 < (1 - η) * R ^ 2 := by positivity
  have hsub : t ∈ uIcc (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2 + 2 * α * Real.pi) := by
    rw [uIcc_of_le (by linarith)] at htr
    rw [uIcc_of_le (by linarith [mul_pos hα₀ Real.pi_pos])]
    exact ⟨htr.1, by linarith [htr.2, mul_pos hα₀ Real.pi_pos]⟩
  have hδ_le : η * (R ^ 2 / 2) ≤ ‖scaledSectorCurve α R η t‖ :=
    (by linarith [(scaledSectorCurve_props hα₀ hα_le hR hη0 hη1 hsub).1] :
      η * (R ^ 2 / 2) ≤ (scaledSectorCurve α R η t).re).trans (Complex.re_le_norm _)
  rw [uIcc_of_le (by linarith)] at htr
  have habs_t : |t| = ‖scaledSectorCurve α R η t - (η : ℂ) * wCenter R‖ := by
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [abs_of_nonpos ht0, scaledSectorCurve_piece0 hR hη1 ht0,
        show (η : ℂ) * wCenter R - (t : ℂ) * Complex.exp (((α * Real.pi : ℝ) : ℂ) * I) -
          (η : ℂ) * wCenter R = ((-t : ℝ) : ℂ) * Complex.exp (((α * Real.pi : ℝ) : ℂ) * I) by
          push_cast; ring,
        dsPolarNorm (by linarith)]
    · rw [abs_of_pos ht0, scaledSectorCurve_piece1 ht0.le htr.2, add_sub_cancel_left,
        dsPolarNorm ht0.le]
  have ht_le : |t| ≤ ‖scaledSectorCurve α R η t‖ + η * (R ^ 2 / 2) := by
    rw [habs_t]; refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη0.le, wCenter_def, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  linarith [norm_nonneg (scaledSectorCurve α R η t)]

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma ray_aux_core_le {ω z : ℂ} {u m l : ℝ} (hz_pos : 0 < ‖z‖) (hu_pos : 0 < u)
    (hu_lt : u < ‖z‖ ^ 2) (hray : u / 4 ≤ ‖ω‖) (hD_z : ‖z‖ ^ 2 / 2 ≤ ‖z ^ 2 - ω‖)
    (hden_ge1 : 1 ≤ (1 + m * (‖z ^ 2 - ω‖ / l)) ^ 2) :
    (‖z‖ / (2 * Real.sqrt ‖ω‖ * ‖z ^ 2 - ω‖)) / (1 + m * (‖z ^ 2 - ω‖ / l)) ^ 2 ≤
      4 * (‖z‖ / ((‖z‖ ^ 2 + u) * Real.sqrt u)) := by
  have hsq_lb : Real.sqrt u / 2 ≤ Real.sqrt ‖ω‖ := by
    have hs := Real.sqrt_le_sqrt hray; rwa [Real.sqrt_div hu_pos.le, sqrt_four] at hs
  refine (div_le_self (by positivity) hden_ge1).trans ?_
  have hstep1 : ‖z‖ / (2 * Real.sqrt ‖ω‖ * ‖z ^ 2 - ω‖) ≤ 2 / (‖z‖ * Real.sqrt u) := by
    have hden_lb : Real.sqrt u * (‖z‖ ^ 2 / 2) ≤ 2 * Real.sqrt ‖ω‖ * ‖z ^ 2 - ω‖ := by
      have hmul := mul_le_mul hsq_lb hD_z (by positivity) (by positivity); linarith only [hmul]
    exact (div_le_div_of_nonneg_left (norm_nonneg z) (by positivity) hden_lb).trans_eq
      (by field_simp [hz_pos.ne', (Real.sqrt_pos.mpr hu_pos).ne'])
  refine hstep1.trans ?_
  rw [show 4 * (‖z‖ / ((‖z‖ ^ 2 + u) * Real.sqrt u)) =
      (4 * ‖z‖) / ((‖z‖ ^ 2 + u) * Real.sqrt u) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hle2 : 2 * ((‖z‖ ^ 2 + u) * Real.sqrt u) ≤ 2 * ((2 * ‖z‖ ^ 2) * Real.sqrt u) := by
    gcongr; linarith only [hu_lt]
  have hid : 2 * ((2 * ‖z‖ ^ 2) * Real.sqrt u) = 4 * ‖z‖ * (‖z‖ * Real.sqrt u) := by ring
  linarith only [hle2, hid]

/-- Uniform $O(M)$ boundary integral bound along each contour piece $j < 3$ of
`liftedSectorCurve α R (1 / (4 * m)) b` for the squared fast Cauchy kernel. -/
lemma dsFrontierPieceIntegralBound {α R : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α) (hR : 0 < R) :
    ∃ C_pc > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∀ b : Bool, ∀ j < 3,
      ∀ g : ℂ → ℂ, ContinuousOn g (doubleSectorSet α R) →
        ∀ M : ℝ, 0 ≤ M → (∀ ζ ∈ doubleSectorSet α R, ‖g ζ‖ ≤ M) →
          ∀ z ∈ frontier (doubleSectorSet α R),
            ‖∫ t in dsPieceA R (1 / (4 * (m : ℝ))) j..dsPieceB α R (1 / (4 * (m : ℝ))) j,
              dsLiftedPieceDeriv α R (1 / (4 * (m : ℝ))) b j t *
                g (liftedSectorCurve α R (1 / (4 * (m : ℝ))) b t) *
                (((fastKernelPoly (2 * R ^ 2) m).eval
                  (dsPieceNormal α R (1 / (4 * (m : ℝ))) j t *
                    (z ^ 2 - scaledSectorCurve α R (1 / (4 * (m : ℝ))) t))) ^ 2 /
                  (liftedSectorCurve α R (1 / (4 * (m : ℝ))) b t - z))‖ ≤ C_pc * M := by
  obtain ⟨_, hα₁, hsin, _, _, _⟩ := dsAlphaBounds hα₀ hα_le
  set l : ℝ := 2 * R ^ 2; have hl : 0 < l := by dsimp [l]; positivity
  obtain ⟨C_fk, hC_fk_pos, hC_fk⟩ :=
    exists_norm_eval_fastKernelPoly_fattened_le hl (B := R ^ 2) (by positivity)
  set δ₀ : ℝ := R ^ 2 / 2 * Real.sin (α * Real.pi)
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  set c_ch : ℝ := min 1 (R ^ 2 / (4 * Real.pi))
  have hc_ch_pos : 0 < c_ch := lt_min zero_lt_one (by positivity)
  set κ : ℝ := c_ch / l; have hκ_pos : 0 < κ := div_pos hc_ch_pos hl
  let K_const : ℝ := max 1 (R ^ 2) * C_fk ^ 2 * (6 * (Real.pi / (δ₀ * κ)) + 8 * Real.pi + 1)
  refine ⟨K_const, by dsimp [K_const]; positivity, fun m hm b j hj g _ M hM hgM z hz ↦ ?_⟩
  set η : ℝ := 1 / (4 * (m : ℝ))
  obtain ⟨hm_pos, hη0, hη1, _⟩ := dsEtaBounds hm R
  have h1η : 0 < 1 - η := by linarith
  set δ_η : ℝ := η * (R ^ 2 / 2); have hδ_η_pos : 0 < δ_η := by dsimp [δ_η]; positivity
  let G_aux : ℝ → ℝ :=
    if 0 < ‖z‖ then
      match j with
      | 0 => fun t ↦ 4 * (‖z‖ / ((‖z‖ ^ 2 + (δ_η - t)) * Real.sqrt (δ_η - t)))
      | 1 => fun t ↦ 4 * (‖z‖ / ((‖z‖ ^ 2 + (δ_η + t)) * Real.sqrt (δ_η + t)))
      | _ => fun _ ↦ 0
    else fun _ ↦ 0
  obtain ⟨hle, hsub_all⟩ := dsPieceIntervalProps hα₀ hR hη1 hj
  obtain ⟨ts, hts⟩ := chord_dist_ge_piece hα₀ hα_le hR hη1 (z ^ 2) hj
  have hzK : z ∈ doubleSectorSet α R := (isClosed_doubleSectorSet hα₀ hα₁ R).closure_eq ▸ hz.1
  have hz_norm : ‖z‖ ≤ R := ((mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R z).mp hzK).1
  let G_spk : ℝ → ℝ := fun t ↦ (6 / δ₀) * ((m : ℝ) / (1 + (κ * (m : ℝ) * (t - ts)) ^ 2))
  let Pref : ℝ := M * max 1 (R ^ 2) * C_fk ^ 2
  have hPref_nn : 0 ≤ Pref := by dsimp [Pref]; positivity
  have hG_spk_int : IntervalIntegrable G_spk volume (dsPieceA R η j) (dsPieceB α R η j) :=
    (continuous_const.mul (continuous_const.div (by fun_prop)
      fun _ ↦ by positivity)).intervalIntegrable _ _
  have hG_aux_int : IntervalIntegrable G_aux volume (dsPieceA R η j) (dsPieceB α R η j) := by
    dsimp only [G_aux]; split_ifs with hz0
    · rcases j with _ | _ | _
      · refine (continuousOn_const.mul (continuousOn_const.div
          (((continuousOn_const.add (continuousOn_const.sub continuousOn_id)).mul
            ((continuousOn_const.sub continuousOn_id).sqrt))) fun t ht ↦ ?_)).intervalIntegrable
        rw [uIcc_of_le hle] at ht; simp only [dsPieceB] at ht
        have hpos : 0 < δ_η - t := by linarith only [hδ_η_pos, ht.2]
        exact (mul_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hpos) (Real.sqrt_pos.mpr hpos)).ne'
      · refine (continuousOn_const.mul (continuousOn_const.div
          (((continuousOn_const.add (continuousOn_const.add continuousOn_id)).mul
            ((continuousOn_const.add continuousOn_id).sqrt))) fun t ht ↦ ?_)).intervalIntegrable
        rw [uIcc_of_le hle] at ht; simp only [dsPieceA] at ht
        have hpos : 0 < δ_η + t := by linarith only [hδ_η_pos, ht.1]
        exact (mul_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hpos) (Real.sqrt_pos.mpr hpos)).ne'
      · exact intervalIntegrable_const
    · exact intervalIntegrable_const
  have hmaj_int : IntervalIntegrable (fun t ↦ Pref * (G_spk t + G_aux t)) volume
      (dsPieceA R η j) (dsPieceB α R η j) := (hG_spk_int.add hG_aux_int).const_mul Pref
  refine (intervalIntegral.norm_integral_le_of_norm_le hle ?_ hmaj_int).trans ?_
  · refine Filter.Eventually.of_forall fun t ht_ioc ↦ ?_
    have ht : t ∈ uIcc (dsPieceA R η j) (dsPieceB α R η j) :=
      (uIcc_of_le hle) ▸ ⟨ht_ioc.1.le, ht_ioc.2⟩
    have ht_all := hsub_all ht
    set ω : ℂ := scaledSectorCurve α R η t
    set ζ : ℂ := liftedSectorCurve α R η b t
    have hω_pr := scaledSectorCurve_props hα₀ hα_le hR hη0 hη1 ht_all
    have hω_re : 0 < ω.re := lt_of_lt_of_le (by positivity) hω_pr.1
    have hω0 : ω ≠ 0 := fun h0 ↦ by simp [h0] at hω_re
    have hζ_sq : ζ ^ 2 = ω := liftedSectorCurve_sq hα₀ hα_le hR hη0 hη1 b ht_all
    have hζ_mem : ζ ∈ doubleSectorSet α R :=
      interior_subset (lobeInt_subset_interior hα₀ hα₁ hR b
        (liftedSectorCurve_mem_lobeInt hα₀ hα_le hR hη0 hη1 b ht_all))
    have hD_lb : η * δ₀ ≤ ‖z ^ 2 - ω‖ := by
      dsimp only [δ₀]; rw [← mul_assoc]
      exact frontier_quad_dist_ge hα₀ hα_le hR hη0 hη1 ht_all hz
    have hD_pos : 0 < ‖z ^ 2 - ω‖ := lt_of_lt_of_le (by positivity) hD_lb
    have hD_ch : c_ch * |t - ts| ≤ ‖z ^ 2 - ω‖ := hts t ht
    have hfk_b : ‖(fastKernelPoly l m).eval (dsPieceNormal α R η j t * (z ^ 2 - ω))‖ ≤
        C_fk / (1 + (m : ℝ) * (‖z ^ 2 - ω‖ / l)) := by
      have hb1 := hC_fk m hm _ (mem_fattened_piece hα₀ hα_le hR hm hj ht hzK)
      rwa [norm_mul, norm_dsPieceNormal, one_mul] at hb1
    have hfk_sq : ‖((fastKernelPoly l m).eval (dsPieceNormal α R η j t * (z ^ 2 - ω))) ^ 2‖ ≤
        C_fk ^ 2 / (1 + (m : ℝ) * (‖z ^ 2 - ω‖ / l)) ^ 2 := by
      rw [Complex.norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hfk_b 2).trans_eq (div_pow _ _ 2)
    have hlpd : ‖dsLiftedPieceDeriv α R η b j t‖ / ‖ζ - z‖ ≤
        max 1 (R ^ 2) * ((2 * ‖z ^ 2 - ω‖)⁻¹ + ‖z‖ / (2 * Real.sqrt ‖ω‖ * ‖z ^ 2 - ω‖)) := by
      have hnorm_lpd : ‖dsLiftedPieceDeriv α R η b j t‖ =
          ‖pieceDeriv α R η j t‖ / (2 * Real.sqrt ‖ω‖) := by
        simp only [dsLiftedPieceDeriv, norm_mul, norm_signBool, one_mul, norm_inv,
          Complex.norm_ofNat]
        rw [show scaledSectorCurve α R η t = ω from rfl, norm_csqrtRight hω0]; ring
      rw [hnorm_lpd, div_div, mul_comm (2 * Real.sqrt ‖ω‖) ‖ζ - z‖,
        show ‖pieceDeriv α R η j t‖ / (‖ζ - z‖ * (2 * Real.sqrt ‖ω‖)) =
          ‖pieceDeriv α R η j t‖ * (2 * Real.sqrt ‖ω‖ * ‖ζ - z‖)⁻¹ by ring]
      exact mul_le_mul (norm_pieceDeriv_le hR hη0 hη1 j t)
        (quad_kernel_denom_split hω0 hζ_sq hD_pos) (by positivity) (by positivity)
    have hden_sq_ge : 1 + (κ * (m : ℝ) * (t - ts)) ^ 2 ≤
        (1 + (m : ℝ) * (‖z ^ 2 - ω‖ / l)) ^ 2 := by
      have h1 : κ * (m : ℝ) * |t - ts| ≤ (m : ℝ) * (‖z ^ 2 - ω‖ / l) := by
        dsimp [κ]
        have := div_le_div_of_nonneg_right hD_ch hl.le
        calc c_ch / l * (m : ℝ) * |t - ts| = (m : ℝ) * (c_ch * |t - ts| / l) := by ring
          _ ≤ (m : ℝ) * (‖z ^ 2 - ω‖ / l) := mul_le_mul_of_nonneg_left this hm_pos.le
      have h2 : (κ * (m : ℝ) * (t - ts)) ^ 2 ≤ ((m : ℝ) * (‖z ^ 2 - ω‖ / l)) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h1 2
        rwa [mul_pow, sq_abs, ← mul_pow] at this
      have hnn : 0 ≤ (m : ℝ) * (‖z ^ 2 - ω‖ / l) := by positivity
      nlinarith only [h2, hnn]
    have hinv_D : ‖z ^ 2 - ω‖⁻¹ ≤ 4 * (m : ℝ) / δ₀ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hD_pos hδ₀_pos]
      have hid : η * δ₀ * (4 * (m : ℝ)) = δ₀ := by dsimp [η]; field_simp [hm_pos.ne']
      have hmul := mul_le_mul_of_nonneg_right hD_lb (by positivity : 0 ≤ 4 * (m : ℝ))
      linarith only [hid, hmul]
    have hterm1 : (2 * ‖z ^ 2 - ω‖)⁻¹ / (1 + (m : ℝ) * (‖z ^ 2 - ω‖ / l)) ^ 2 ≤
        (2 / δ₀) * ((m : ℝ) / (1 + (κ * (m : ℝ) * (t - ts)) ^ 2)) := by
      have ha : (2 * ‖z ^ 2 - ω‖)⁻¹ ≤ 2 * (m : ℝ) / δ₀ := by
        rw [mul_inv]
        exact (mul_le_mul_of_nonneg_left hinv_D (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans_eq (by ring)
      exact (div_le_div₀ (by positivity) ha (by positivity) hden_sq_ge).trans_eq (by ring)
    have hcore : ((2 * ‖z ^ 2 - ω‖)⁻¹ + ‖z‖ / (2 * Real.sqrt ‖ω‖ * ‖z ^ 2 - ω‖)) /
        (1 + (m : ℝ) * (‖z ^ 2 - ω‖ / l)) ^ 2 ≤ G_spk t + G_aux t := by
      rw [add_div]
      have hG_aux_nn : 0 ≤ G_aux t := by
        dsimp only [G_aux]; split_ifs with hz0
        · rcases j with _ | _ | _
          · have hle0 : t ≤ 0 := by
              have h0 := (uIcc_of_le hle ▸ ht).2; simpa [dsPieceB] using h0
            have hden0 : 0 ≤ ‖z‖ ^ 2 + (δ_η - t) := by linarith only [sq_nonneg ‖z‖, hδ_η_pos, hle0]
            exact mul_nonneg (by norm_num) (div_nonneg (norm_nonneg _)
              (mul_nonneg hden0 (Real.sqrt_nonneg _)))
          · have hge0 : 0 ≤ t := by
              have h0 := (uIcc_of_le hle ▸ ht).1; simpa [dsPieceA] using h0
            have hden1 : 0 ≤ ‖z‖ ^ 2 + (δ_η + t) := by linarith only [sq_nonneg ‖z‖, hδ_η_pos, hge0]
            exact mul_nonneg (by norm_num) (div_nonneg (norm_nonneg _)
              (mul_nonneg hden1 (Real.sqrt_nonneg _)))
          · exact le_rfl
        · exact le_rfl
      rcases le_or_gt (‖z‖ ^ 2 / 4) ‖ω‖ with hbig | hsmall
      · have hratio : ‖z‖ / (2 * Real.sqrt ‖ω‖) ≤ 1 := by
          rw [div_le_one (by positivity : 0 < 2 * Real.sqrt ‖ω‖)]
          have hs := Real.sqrt_le_sqrt hbig
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg z), sqrt_four] at hs
          linarith only [hs]
        have ht2 : (‖z‖ / (2 * Real.sqrt ‖ω‖ * ‖z ^ 2 - ω‖)) /
            (1 + (m : ℝ) * (‖z ^ 2 - ω‖ / l)) ^ 2 ≤
            (4 / δ₀) * ((m : ℝ) / (1 + (κ * (m : ℝ) * (t - ts)) ^ 2)) := by
          have hle1 : ‖z‖ / (2 * Real.sqrt ‖ω‖ * ‖z ^ 2 - ω‖) ≤ ‖z ^ 2 - ω‖⁻¹ := by
            rw [show ‖z‖ / (2 * Real.sqrt ‖ω‖ * ‖z ^ 2 - ω‖) =
              (‖z‖ / (2 * Real.sqrt ‖ω‖)) * ‖z ^ 2 - ω‖⁻¹ by ring]
            exact mul_le_of_le_one_left (inv_nonneg.mpr hD_pos.le) hratio
          exact (div_le_div₀ (by positivity) (hle1.trans hinv_D) (by positivity)
            hden_sq_ge).trans_eq (by ring)
        have hsum : (2 / δ₀) * ((m : ℝ) / (1 + (κ * (m : ℝ) * (t - ts)) ^ 2)) +
            (4 / δ₀) * ((m : ℝ) / (1 + (κ * (m : ℝ) * (t - ts)) ^ 2)) = G_spk t := by
          dsimp [G_spk]; ring
        linarith only [hterm1, ht2, hsum, hG_aux_nn]
      · have hz_pos : 0 < ‖z‖ := by
          by_contra! hnp; have hz0 : ‖z‖ = 0 := le_antisymm hnp (norm_nonneg z)
          rw [hz0] at hsmall; norm_num at hsmall; linarith only [hsmall, norm_nonneg ω]
        have hD_z : ‖z‖ ^ 2 / 2 ≤ ‖z ^ 2 - ω‖ := by
          have htri := norm_sub_norm_le (z ^ 2) ω
          rw [Complex.norm_pow] at htri; linarith only [htri, hsmall, sq_nonneg ‖z‖]
        have hden_ge1 : (1 : ℝ) ≤ (1 + (m : ℝ) * (‖z ^ 2 - ω‖ / l)) ^ 2 := by
          have hnn : 0 ≤ (m : ℝ) * (‖z ^ 2 - ω‖ / l) := by positivity
          nlinarith only [hnn]
        have hspk_ge : (2 / δ₀) * ((m : ℝ) / (1 + (κ * (m : ℝ) * (t - ts)) ^ 2)) ≤ G_spk t := by
          dsimp only [G_spk]
          have h26 : 2 / δ₀ ≤ 6 / δ₀ := div_le_div_of_nonneg_right (by norm_num) hδ₀_pos.le
          exact mul_le_mul_of_nonneg_right h26 (by positivity)
        have hr_nn : 0 ≤ (1 - η) * R ^ 2 := by positivity
        have hray_le : -((1 - η) * R ^ 2) ≤ (1 - η) * R ^ 2 := by linarith only [hr_nn]
        rcases j with _ | _ | j'
        · rw [uIcc_of_le hle] at ht; simp only [dsPieceA, dsPieceB] at ht
          have hray := ray_curve_norm_ge hα₀ hα_le hR hη0 hη1
            (by rw [uIcc_of_le hray_le]; exact ⟨ht.1, ht.2.trans hr_nn⟩)
          rw [abs_of_nonpos ht.2, ← sub_eq_add_neg] at hray
          have ht2 : (‖z‖ / (2 * Real.sqrt ‖ω‖ * ‖z ^ 2 - ω‖)) /
              (1 + (m : ℝ) * (‖z ^ 2 - ω‖ / l)) ^ 2 ≤ G_aux t := by
            dsimp only [G_aux]; simp only [hz_pos, ↓reduceIte]
            exact ray_aux_core_le hz_pos (by linarith only [hδ_η_pos, ht.2])
              (by dsimp only [δ_η]; linarith only [hray, hsmall]) hray hD_z hden_ge1
          linarith only [hterm1, ht2, hspk_ge]
        · rw [uIcc_of_le hle] at ht; simp only [dsPieceA, dsPieceB] at ht
          have hray := ray_curve_norm_ge hα₀ hα_le hR hη0 hη1
            (by rw [uIcc_of_le hray_le]; exact ⟨(neg_nonpos.mpr hr_nn).trans ht.1, ht.2⟩)
          rw [abs_of_nonneg ht.1] at hray
          have ht2 : (‖z‖ / (2 * Real.sqrt ‖ω‖ * ‖z ^ 2 - ω‖)) /
              (1 + (m : ℝ) * (‖z ^ 2 - ω‖ / l)) ^ 2 ≤ G_aux t := by
            dsimp only [G_aux]; simp only [hz_pos, ↓reduceIte]
            exact ray_aux_core_le hz_pos (by linarith only [hδ_η_pos, ht.1])
              (by dsimp only [δ_η]; linarith only [hray, hsmall]) hray hD_z hden_ge1
          linarith only [hterm1, ht2, hspk_ge]
        · exfalso; obtain rfl : j' = 0 := by omega
          rw [uIcc_of_le hle] at ht; simp only [dsPieceA] at ht
          have hω_arc : (1 - 3 * η / 2) * R ^ 2 ≤ ‖ω‖ := by
            dsimp [ω]; rw [scaledSectorCurve_piece2 (α := α) hR hη1 ht.1, circleMap, add_comm]
            have htri := norm_sub_norm_le ((((1 - η) * R ^ 2 : ℝ) : ℂ) *
                Complex.exp (((-(α * Real.pi) + (t - (1 - η) * R ^ 2) : ℝ) : ℂ) * I))
              (-((η : ℂ) * wCenter R))
            rw [sub_neg_eq_add, dsPolarNorm (by positivity), norm_neg, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg hη0.le, wCenter_def, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)] at htri
            dsimp only [η] at htri ⊢; rw [wCenter_def]; linarith only [htri]
          nlinarith only [hω_arc, hsmall, pow_le_pow_left₀ (norm_nonneg z) hz_norm 2, hη1,
            sq_pos_of_pos hR]
    calc ‖dsLiftedPieceDeriv α R η b j t * g ζ *
          (((fastKernelPoly l m).eval (dsPieceNormal α R η j t * (z ^ 2 - ω))) ^ 2 / (ζ - z))‖
        = (‖dsLiftedPieceDeriv α R η b j t‖ / ‖ζ - z‖) * ‖g ζ‖ *
            ‖((fastKernelPoly l m).eval (dsPieceNormal α R η j t * (z ^ 2 - ω))) ^ 2‖ := by
          rw [norm_mul, norm_mul, norm_div]; ring
      _ ≤ (max 1 (R ^ 2) * ((2 * ‖z ^ 2 - ω‖)⁻¹ + ‖z‖ / (2 * Real.sqrt ‖ω‖ * ‖z ^ 2 - ω‖))) *
            M * (C_fk ^ 2 / (1 + (m : ℝ) * (‖z ^ 2 - ω‖ / l)) ^ 2) :=
          mul_le_mul (mul_le_mul hlpd (hgM ζ hζ_mem) (norm_nonneg _) (by positivity))
            hfk_sq (norm_nonneg _) (by positivity)
      _ = Pref * (((2 * ‖z ^ 2 - ω‖)⁻¹ + ‖z‖ / (2 * Real.sqrt ‖ω‖ * ‖z ^ 2 - ω‖)) /
            (1 + (m : ℝ) * (‖z ^ 2 - ω‖ / l)) ^ 2) := by dsimp [Pref]; ring
      _ ≤ Pref * (G_spk t + G_aux t) := mul_le_mul_of_nonneg_left hcore hPref_nn
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hG_spk_int hG_aux_int]
    have hI_spk : ∫ t in dsPieceA R η j..dsPieceB α R η j, G_spk t ≤ 6 * (Real.pi / (δ₀ * κ)) := by
      dsimp only [G_spk]; rw [intervalIntegral.integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (integral_arctan_spike_le hκ_pos)
        (by positivity)).trans_eq (by ring)
    have hI_aux : ∫ t in dsPieceA R η j..dsPieceB α R η j, G_aux t ≤ 8 * Real.pi := by
      dsimp only [G_aux]; split_ifs with hz0
      · rcases j with _ | _ | _
        · simp only [dsPieceA, dsPieceB, intervalIntegral.integral_const_mul]
          exact (mul_le_mul_of_nonneg_left
            (integral_arctan_sqrt_neg_le (by positivity) hδ_η_pos hz0) (by norm_num)).trans_eq
            (by ring)
        · simp only [dsPieceA, dsPieceB, intervalIntegral.integral_const_mul]
          exact (mul_le_mul_of_nonneg_left
            (integral_arctan_sqrt_pos_le (by positivity) hδ_η_pos hz0) (by norm_num)).trans_eq
            (by ring)
        · simp only [intervalIntegral.integral_zero]; positivity
      · simp only [intervalIntegral.integral_zero]; positivity
    calc Pref * ((∫ t in dsPieceA R η j..dsPieceB α R η j, G_spk t) +
          ∫ t in dsPieceA R η j..dsPieceB α R η j, G_aux t)
        ≤ Pref * (6 * (Real.pi / (δ₀ * κ)) + 8 * Real.pi) :=
          mul_le_mul_of_nonneg_left (add_le_add hI_spk hI_aux) hPref_nn
      _ ≤ K_const * M := by
          dsimp [Pref, K_const]
          nlinarith only [mul_nonneg hM (mul_nonneg (le_max_left 1 (R ^ 2) |> zero_le_one.trans)
            (sq_nonneg C_fk))]

end Papers.arxiv_2210_09567

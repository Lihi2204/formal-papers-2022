module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2206_08314.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hardy–Littlewood Regularity and Boundary Singular Integrals

This module establishes the Hardy–Littlewood lemma, continuous-derivative `C¹` extension to closed
disks, and boundary singular integral tools used in Section 3 of Yifei Pan's paper *On local
existence of solutions for nonlinear systems of Cauchy-Riemann operator of any order in the plane*
(`arXiv:2206.08314v1`), proved entirely under standard Lean axioms:

- The Hardy–Littlewood lemma on the open unit disk `ball (0 : ℂ) 1` (and rescaled to `ball 0 R`)
  plus continuous-derivative extension of `C¹` regularity from `ball 0 R` to `closedBall 0 R`.
- The unit-circle singular integral estimate
  `∫_0^{2π} ‖e^{iθ} - w‖^{α-2} dθ ≤ C_α (1 - ‖w‖)^{α-1}`,
  the holomorphic derivative formula for `S_b`, and the contour orthogonality identities for `S_b`.

## Main declarations

- `hardyLittlewood_ball_one`, `hardyLittlewood_ball`
- `holderOnWith_closedBall_of_ball_of_continuousOn`
- `contDiffOn_closedBall_of_contDiffOn_ball_of_continuousOn_fderiv`
- `integral_circleMap_sub_rpow_le`
- `differentiableOn_conjCauchyBoundaryOp`, `iteratedDeriv_conjCauchyBoundaryOp`
- `integral_conj_deriv_circleMap_conj_sub_pow_div_sub_pow_eq_zero`,
  `conjCauchyBoundaryOp_const_eq_zero`

## Source correspondence

- `main.tex` (`arXiv:2206.08314v1`), Section 3:
  Lemma 3.3 and Lemma 3.12 ingredients (lines 472–484).
-/

public section

namespace Papers.arxiv_2206_08314

open MeasureTheory Complex Set Metric Filter
open scoped NNReal Real Topology ComplexConjugate RealInnerProductSpace Pointwise

/-! ### 1. Hardy–Littlewood Lemma and `C¹` Extension to Closed Disks -/

section HardyLittlewood

private theorem norm_sub_radial_le_of_norm_deriv_le
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {M : ℝ} (hM : 0 ≤ M) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv h w‖ ≤ M * (1 - ‖w‖) ^ ((α : ℝ) - 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖h w - h ((s : ℂ) * w)‖ ≤ (M / (α : ℝ)) * (1 - s) ^ (α : ℝ) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hw_lt : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
  have hmem : ∀ t ∈ uIcc s 1, (t : ℂ) * w ∈ ball (0 : ℂ) 1 := by
    intro t ht; rw [uIcc_of_le hs1] at ht
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hs0.trans ht.1)]
    nlinarith [ht.2, hs0.trans ht.1, norm_nonneg w]
  have hderiv : ∀ t ∈ uIcc s 1,
      HasDerivAt (fun r : ℝ ↦ h ((r : ℂ) * w)) (w * deriv h ((t : ℂ) * w)) t := fun t ht ↦ by
    have hdiff := hh.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))
    have hline : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    simpa [Function.comp_def, smul_eq_mul] using hdiff.hasDerivAt.scomp t hline
  have hcont : ContinuousOn (fun t : ℝ ↦ w * deriv h ((t : ℂ) * w)) (uIcc s 1) :=
    continuousOn_const.mul ((hh.deriv isOpen_ball).continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn fun t ht ↦ hmem t ht)
  have hftc : ∫ t in s..1, w * deriv h ((t : ℂ) * w) = h w - h ((s : ℂ) * w) := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ M * (1 - t) ^ ((α : ℝ) - 1)) volume s 1 := by
    have h1 := (intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := 1 - s) (r := (α : ℝ) - 1) (by linarith)).comp_sub_left 1
    simpa using h1.symm.const_mul M
  have hae : ∀ᵐ t ∂volume, t ∈ Ioc s 1 →
      ‖w * deriv h ((t : ℂ) * w)‖ ≤ M * (1 - t) ^ ((α : ℝ) - 1) := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht1 ht
    have ht0 : 0 ≤ t := hs0.trans ht.1.le
    have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
    have hle : 1 - t ≤ 1 - ‖(t : ℂ) * w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      nlinarith [norm_nonneg w]
    calc ‖w * deriv h ((t : ℂ) * w)‖
        = ‖w‖ * ‖deriv h ((t : ℂ) * w)‖ := norm_mul _ _
      _ ≤ 1 * (M * (1 - ‖(t : ℂ) * w‖) ^ ((α : ℝ) - 1)) :=
          mul_le_mul hw_lt.le
            (hbound _ (hmem t (uIoc_subset_uIcc (by rwa [uIoc_of_le hs1]))))
            (norm_nonneg _) zero_le_one
      _ = M * (1 - ‖(t : ℂ) * w‖) ^ ((α : ℝ) - 1) := one_mul _
      _ ≤ M * (1 - t) ^ ((α : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h1t hle (by linarith)) hM
  rw [← hftc]
  calc ‖∫ t in s..1, w * deriv h ((t : ℂ) * w)‖
      ≤ ∫ t in s..1, M * (1 - t) ^ ((α : ℝ) - 1) :=
        intervalIntegral.norm_integral_le_of_norm_le hs1 hae hint_rhs
    _ = M * ∫ u in (0 : ℝ)..(1 - s), u ^ ((α : ℝ) - 1) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        simpa using intervalIntegral.integral_comp_sub_left
          (fun u : ℝ ↦ u ^ ((α : ℝ) - 1)) (1 : ℝ) (a := s) (b := 1)
    _ = (M / (α : ℝ)) * (1 - s) ^ (α : ℝ) := by
        rw [integral_rpow (Or.inl (by linarith))]
        have hsum : ((α : ℝ) - 1) + 1 = (α : ℝ) := by ring
        rw [hsum, Real.zero_rpow hα_pos.ne', sub_zero]; ring

/-- **Hardy–Littlewood lemma on the open unit disk**: a holomorphic function `h` on `ball 0 1`
satisfying `‖deriv h w‖ ≤ M (1 - ‖w‖)^{α - 1}` is `α`-Hölder on `ball 0 1` with constant
`(4 / α + 1) * M`. -/
theorem hardyLittlewood_ball_one
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {M : ℝ} (hM : 0 ≤ M) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv h w‖ ≤ M * (1 - ‖w‖) ^ ((α : ℝ) - 1))
    {z z' : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz' : z' ∈ ball (0 : ℂ) 1) :
    ‖h z' - h z‖ ≤ (4 / (α : ℝ) + 1) * M * ‖z' - z‖ ^ (α : ℝ) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα1
  set d := ‖z' - z‖ with hd_def
  by_cases hd0 : d = 0
  · rw [show z' = z from sub_eq_zero.mp (norm_eq_zero.mp hd0), sub_self, norm_zero]
    positivity
  · have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    by_cases hd_half : (1 / 2 : ℝ) ≤ d
    · have hz0 := norm_sub_radial_le_of_norm_deriv_le hα hα1 hM hh hbound hz le_rfl zero_le_one
      have hz'0 := norm_sub_radial_le_of_norm_deriv_le hα hα1 hM hh hbound hz' le_rfl zero_le_one
      simp only [Complex.ofReal_zero, zero_mul, sub_zero, Real.one_rpow, mul_one] at hz0 hz'0
      have hhalf_le : (1 / 2 : ℝ) ≤ d ^ (α : ℝ) := by
        have h1 : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (α : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα_lt.le
        simpa using h1.trans (Real.rpow_le_rpow (by norm_num) hd_half hα_pos.le)
      have htri : ‖h z' - h z‖ ≤ ‖h z' - h 0‖ + ‖h z - h 0‖ := by
        simpa [sub_eq_add_neg] using norm_sub_le (h z' - h 0) (h z - h 0)
      have hnonneg : 0 ≤ M * d ^ (α : ℝ) := by positivity
      have halg : 2 * (M / (α : ℝ)) = (4 / (α : ℝ)) * M * (1 / 2 : ℝ) := by ring
      calc ‖h z' - h z‖ ≤ (4 / (α : ℝ)) * M * (1 / 2 : ℝ) := by linarith
        _ ≤ (4 / (α : ℝ)) * M * d ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left hhalf_le (by positivity)
        _ ≤ (4 / (α : ℝ) + 1) * M * d ^ (α : ℝ) := by nlinarith
    · push Not at hd_half
      set s : ℝ := 1 - d
      have hs0 : 0 < s := by linarith
      have hs1 : s ≤ 1 := by linarith
      have hrad_z : ‖h z - h ((s : ℂ) * z)‖ ≤ (M / (α : ℝ)) * d ^ (α : ℝ) := by
        simpa [s] using norm_sub_radial_le_of_norm_deriv_le hα hα1 hM hh hbound hz hs0.le hs1
      have hrad_z' : ‖h z' - h ((s : ℂ) * z')‖ ≤ (M / (α : ℝ)) * d ^ (α : ℝ) := by
        simpa [s] using norm_sub_radial_le_of_norm_deriv_le hα hα1 hM hh hbound hz' hs0.le hs1
      have hsz : (s : ℂ) * z ∈ ball (0 : ℂ) s := by
        rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        have : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
        nlinarith
      have hsz' : (s : ℂ) * z' ∈ ball (0 : ℂ) s := by
        rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        have : ‖z'‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz'
        nlinarith
      have hmid : ‖h ((s : ℂ) * z') - h ((s : ℂ) * z)‖ ≤ M * d ^ (α : ℝ) := by
        have hmvt := (convex_ball (0 : ℂ) s).norm_image_sub_le_of_norm_deriv_le
          (fun w hw ↦ hh.differentiableAt (isOpen_ball.mem_nhds (Metric.ball_subset_ball hs1 hw)))
          (fun w hw ↦ by
            have hw_lt : ‖w‖ < s := by simpa [mem_ball, dist_zero_right] using hw
            exact (hbound w (Metric.ball_subset_ball hs1 hw)).trans
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hd_pos (by linarith) (by linarith)) hM))
          hsz hsz'
        have hdist : ‖(s : ℂ) * z' - (s : ℂ) * z‖ = s * d := by
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, hd_def]
        calc ‖h ((s : ℂ) * z') - h ((s : ℂ) * z)‖
            ≤ M * d ^ ((α : ℝ) - 1) * (s * d) := by rwa [hdist] at hmvt
          _ ≤ M * d ^ ((α : ℝ) - 1) * (1 * d) := by gcongr
          _ = M * (d ^ ((α : ℝ) - 1) * d ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = M * d ^ (α : ℝ) := by rw [← Real.rpow_add hd_pos]; ring_nf
      have hsplit : h z' - h z =
          (h z' - h ((s : ℂ) * z')) + (h ((s : ℂ) * z') - h ((s : ℂ) * z)) -
            (h z - h ((s : ℂ) * z)) := by ring
      have htri : ‖h z' - h z‖ ≤ ‖h z' - h ((s : ℂ) * z')‖ +
          ‖h ((s : ℂ) * z') - h ((s : ℂ) * z)‖ + ‖h z - h ((s : ℂ) * z)‖ := by
        rw [hsplit]
        linarith [norm_sub_le
          ((h z' - h ((s : ℂ) * z')) + (h ((s : ℂ) * z') - h ((s : ℂ) * z)))
          (h z - h ((s : ℂ) * z)),
          norm_add_le (h z' - h ((s : ℂ) * z')) (h ((s : ℂ) * z') - h ((s : ℂ) * z))]
      have hpos : 0 ≤ (M / (α : ℝ)) * d ^ (α : ℝ) := by positivity
      have halg1 : (M / (α : ℝ)) * d ^ (α : ℝ) + M * d ^ (α : ℝ) + (M / (α : ℝ)) * d ^ (α : ℝ) =
          (2 / (α : ℝ) + 1) * M * d ^ (α : ℝ) := by ring
      have halg2 : (4 / (α : ℝ) + 1) * M * d ^ (α : ℝ) - (2 / (α : ℝ) + 1) * M * d ^ (α : ℝ) =
          2 * ((M / (α : ℝ)) * d ^ (α : ℝ)) := by ring
      linarith

/-- Rescaled **Hardy–Littlewood lemma on `ball (0 : ℂ) R`**: if `h` is holomorphic on `ball 0 R`
with `‖deriv h w‖ ≤ M (R - ‖w‖)^{α - 1}`, then for all `z, z' ∈ ball 0 R`,
`‖h z' - h z‖ ≤ (4 / α + 1) * M * ‖z' - z‖^α`. -/
theorem hardyLittlewood_ball
    {R : ℝ} (hR : 0 < R) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {M : ℝ} (hM : 0 ≤ M)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) R))
    (hbound : ∀ w ∈ ball (0 : ℂ) R, ‖deriv h w‖ ≤ M * (R - ‖w‖) ^ ((α : ℝ) - 1))
    {z z' : ℂ} (hz : z ∈ ball (0 : ℂ) R) (hz' : z' ∈ ball (0 : ℂ) R) :
    ‖h z' - h z‖ ≤ (4 / (α : ℝ) + 1) * M * ‖z' - z‖ ^ (α : ℝ) := by
  have hmaps : MapsTo (fun u : ℂ ↦ (R : ℂ) * u) (ball (0 : ℂ) 1) (ball (0 : ℂ) R) := by
    intro u hu; rw [mem_ball, dist_zero_right] at hu ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]; nlinarith
  have hg : DifferentiableOn ℂ (fun u ↦ h ((R : ℂ) * u)) (ball (0 : ℂ) 1) :=
    hh.comp (differentiableOn_const (R : ℂ) |>.mul differentiableOn_id) hmaps
  have hg_bd : ∀ u ∈ ball (0 : ℂ) 1,
      ‖deriv (fun v ↦ h ((R : ℂ) * v)) u‖ ≤ (M * R ^ (α : ℝ)) * (1 - ‖u‖) ^ ((α : ℝ) - 1) := by
    intro u hu
    have hRu := hmaps hu
    have hdg : HasDerivAt (fun v ↦ h ((R : ℂ) * v)) (deriv h ((R : ℂ) * u) * (R : ℂ)) u := by
      simpa [Function.comp_def] using
        (hh.differentiableAt (isOpen_ball.mem_nhds hRu)).hasDerivAt.comp u
          ((hasDerivAt_id u).const_mul (R : ℂ))
    rw [hdg.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have h1u : 0 ≤ 1 - ‖u‖ := by
      have : ‖u‖ < 1 := by simpa [mem_ball, dist_zero_right] using hu
      linarith
    have hRsub : R - ‖(R : ℂ) * u‖ = R * (1 - ‖u‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]; ring
    calc ‖deriv h ((R : ℂ) * u)‖ * R
        ≤ (M * (R * (1 - ‖u‖)) ^ ((α : ℝ) - 1)) * R := by
          rw [← hRsub]; exact mul_le_mul_of_nonneg_right (hbound _ hRu) hR.le
      _ = M * ((R ^ ((α : ℝ) - 1) * R ^ (1 : ℝ)) * (1 - ‖u‖) ^ ((α : ℝ) - 1)) := by
          rw [Real.mul_rpow hR.le h1u, Real.rpow_one]; ring
      _ = (M * R ^ (α : ℝ)) * (1 - ‖u‖) ^ ((α : ℝ) - 1) := by
          rw [← Real.rpow_add hR]; ring_nf
  have hinv_mem : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) R → (R : ℂ)⁻¹ * w ∈ ball (0 : ℂ) 1 := by
    intro w hw; rw [mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact (inv_mul_lt_iff₀ hR).mpr (by linarith)
  have hmain := hardyLittlewood_ball_one hα hα1 (by positivity) hg hg_bd
    (hinv_mem hz) (hinv_mem hz')
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [mul_inv_cancel_left₀ hR_ne, mul_inv_cancel_left₀ hR_ne, ← mul_sub, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hR.le,
    Real.mul_rpow (inv_nonneg.mpr hR.le) (norm_nonneg _), Real.inv_rpow hR.le] at hmain
  have hRα_ne : R ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  calc ‖h z' - h z‖
      ≤ (4 / (α : ℝ) + 1) * (M * R ^ (α : ℝ)) * ((R ^ (α : ℝ))⁻¹ * ‖z' - z‖ ^ (α : ℝ)) := hmain
    _ = (4 / (α : ℝ) + 1) * M * ((R ^ (α : ℝ) * (R ^ (α : ℝ))⁻¹) * ‖z' - z‖ ^ (α : ℝ)) := by ring
    _ = (4 / (α : ℝ) + 1) * M * ‖z' - z‖ ^ (α : ℝ) := by rw [mul_inv_cancel₀ hRα_ne, one_mul]

private theorem tendsto_smul_closedBall {R : ℝ} (hR : 0 < R) {x : ℂ}
    (hx : x ∈ closedBall (0 : ℂ) R) :
    Tendsto (fun t : ℝ ↦ t • x) (𝓝[<] (1 : ℝ)) (𝓝[closedBall (0 : ℂ) R] x) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : Continuous (fun t : ℝ ↦ t • x) := continuous_id.smul continuous_const
    simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]; nlinarith [ht.1, ht.2, norm_nonneg x]

/-- A function continuous on `closedBall 0 R` that is `HolderOnWith C α` on `ball 0 R` is
`HolderOnWith C α` on all of `closedBall 0 R`. -/
theorem holderOnWith_closedBall_of_ball_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] {R : ℝ} (hR : 0 < R) {C α : ℝ≥0} {f : ℂ → E}
    (hf_cont : ContinuousOn f (closedBall (0 : ℂ) R))
    (hf_ball : HolderOnWith C α f (ball (0 : ℂ) R)) :
    HolderOnWith C α f (closedBall (0 : ℂ) R) := by
  apply HolderOnWith.of_dist_le
  intro z hz w hw
  have h1 := ((hf_cont z hz).tendsto.comp (tendsto_smul_closedBall hR hz)).dist
    ((hf_cont w hw).tendsto.comp (tendsto_smul_closedBall hR hw))
  have hdist : Tendsto (fun t : ℝ ↦ dist (t • z) (t • w)) (𝓝[<] (1 : ℝ)) (𝓝 (dist z w)) :=
    ((tendsto_smul_closedBall hR hz).mono_right nhdsWithin_le_nhds).dist
      ((tendsto_smul_closedBall hR hw).mono_right nhdsWithin_le_nhds)
  have h2 := (tendsto_const_nhds (x := (C : ℝ))).mul
    ((Real.continuous_rpow_const α.coe_nonneg).continuousAt.tendsto.comp hdist)
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
  have hwR : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hw
  refine hf_ball.dist_le ?_ ?_
  · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
    nlinarith [ht.1, ht.2, norm_nonneg z]
  · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
    nlinarith [ht.1, ht.2, norm_nonneg w]

/-- If `g : ℂ → E` is continuous on `closedBall 0 R` (`0 < R`), has Fréchet derivative `G z` at
every interior point `z ∈ ball 0 R`, and `G` is continuous on `closedBall 0 R`, then `g` has
within-disk Fréchet derivative `G z` at every `z ∈ closedBall 0 R` and `ContDiffOn ℝ 1 g` holds
on `closedBall 0 R`. -/
theorem contDiffOn_closedBall_of_contDiffOn_ball_of_continuousOn_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ} (hR : 0 < R)
    {g : ℂ → E} {G : ℂ → (ℂ →L[ℝ] E)}
    (hg_cont : ContinuousOn g (closedBall (0 : ℂ) R))
    (hG_cont : ContinuousOn G (closedBall (0 : ℂ) R))
    (hG_deriv : ∀ z ∈ ball (0 : ℂ) R, HasFDerivAt g (G z) z) :
    (∀ z ∈ closedBall (0 : ℂ) R, HasFDerivWithinAt g (G z) (closedBall (0 : ℂ) R) z) ∧
      ContDiffOn ℝ 1 g (closedBall (0 : ℂ) R) ∧
      ∀ z ∈ closedBall (0 : ℂ) R, fderivWithin ℝ g (closedBall (0 : ℂ) R) z = G z := by
  have hhas : ∀ z ∈ closedBall (0 : ℂ) R, HasFDerivWithinAt g (G z) (closedBall (0 : ℂ) R) z := by
    intro z hz
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hG_close⟩ := Metric.continuousOn_iff.mp hG_cont z hz ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun w hwd hw ↦ ?_⟩
    have hwd_lt : ‖w - z‖ < δ := by simpa [dist_eq_norm] using hwd
    have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
    have hwR : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hw
    set t₀ : ℝ := max 0 (1 - (δ - ‖w - z‖) / (2 * R))
    have ht₀_lt : t₀ < 1 := max_lt_iff.mpr ⟨zero_lt_one, by
      have : 0 < (δ - ‖w - z‖) / (2 * R) := div_pos (sub_pos.mpr hwd_lt) (by linarith)
      linarith⟩
    have h1 : Tendsto (fun t : ℝ ↦ ‖g (t • w) - g (t • z) - G z (t • w - t • z)‖)
        (𝓝[<] (1 : ℝ)) (𝓝 ‖g w - g z - G z (w - z)‖) := by
      have hsub := ((tendsto_smul_closedBall hR hw).mono_right nhdsWithin_le_nhds).sub
        ((tendsto_smul_closedBall hR hz).mono_right nhdsWithin_le_nhds)
      exact ((((hg_cont w hw).tendsto.comp (tendsto_smul_closedBall hR hw)).sub
        ((hg_cont z hz).tendsto.comp (tendsto_smul_closedBall hR hz))).sub
        ((G z).continuous.continuousAt.tendsto.comp hsub)).norm
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht.1
    have hmem_b : ∀ {x : ℂ}, ‖x‖ ≤ R → t • x ∈ ball (0 : ℂ) R := fun {x} hx ↦ by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht0.le]
      nlinarith [ht0, ht.2, norm_nonneg x]
    have hseg_ball : segment ℝ (t • z) (t • w) ⊆ ball (0 : ℂ) R :=
      (convex_ball (0 : ℂ) R).segment_subset (hmem_b hzR) (hmem_b hwR)
    have hseg_bd : ∀ u ∈ segment ℝ (t • z) (t • w), ‖G u - G z‖ ≤ ε := by
      rintro u ⟨a, b, ha, hb, hab, rfl⟩
      have hu_close : dist (a • (t • z) + b • (t • w)) z < δ := by
        rw [dist_eq_norm]
        have heq : a • (t • z) + b • (t • w) - z = (b * t) • (w - z) - (1 - t) • z := by
          have : a = 1 - b := by linarith
          subst this; simp only [smul_sub, sub_smul, one_smul, mul_smul]; abel
        have h1t : (1 - t) * R < δ - ‖w - z‖ := by
          have hdiv : 1 - t < (δ - ‖w - z‖) / (2 * R) := by
            linarith [lt_of_le_of_lt (le_max_right _ _) ht.1]
          linarith [(lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * R)).mp hdiv]
        rw [heq]
        have hbt : b * t ≤ 1 := by nlinarith [ht.2]
        have h1t0 : 0 ≤ 1 - t := by linarith [ht.2]
        calc ‖(b * t) • (w - z) - (1 - t) • z‖
            ≤ ‖(b * t) • (w - z)‖ + ‖(1 - t) • z‖ := norm_sub_le _ _
          _ = (b * t) * ‖w - z‖ + (1 - t) * ‖z‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hb ht0.le),
                Real.norm_of_nonneg h1t0]
          _ ≤ 1 * ‖w - z‖ + (1 - t) * R := by gcongr
          _ < δ := by linarith
      rw [← dist_eq_norm]
      exact (hG_close _ (ball_subset_closedBall (hseg_ball ⟨a, b, ha, hb, hab, rfl⟩)) hu_close).le
    have hmvt := (convex_segment (t • z) (t • w)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun u hu ↦ (hG_deriv u (hseg_ball hu)).hasFDerivWithinAt) hseg_bd
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    have hnorm_tw : ‖t • w - t • z‖ = t * ‖w - z‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht0.le]
    calc ‖g (t • w) - g (t • z) - G z (t • w - t • z)‖
        ≤ ε * (t * ‖w - z‖) := by rwa [hnorm_tw] at hmvt
      _ ≤ ε * (1 * ‖w - z‖) := by gcongr; exact ht.2.le
      _ = ε * ‖w - z‖ := by ring
  have hfd : ∀ z ∈ closedBall (0 : ℂ) R, fderivWithin ℝ g (closedBall (0 : ℂ) R) z = G z :=
    fun z hz ↦ (hhas z hz).fderivWithin (uniqueDiffOn_closedBall_zero hR z hz)
  have hcd : ContDiffOn ℝ 1 g (closedBall (0 : ℂ) R) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_closedBall_zero hR)]
    refine ⟨fun z hz ↦ (hhas z hz).differentiableWithinAt, by simp, ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]; exact hG_cont.congr fun z hz ↦ hfd z hz
  exact ⟨hhas, hcd, hfd⟩

end HardyLittlewood

/-! ### 2. Unit-Circle Singular Integral Bound and `S_b` Derivative / Orthogonality -/

section BoundaryIntegrals

/-- Unit-circle singular integral bound: for `0 < α < 1` and `w ∈ ball 0 1`,
`∫ θ in 0..2π, ‖circleMap 0 1 θ - w‖^{α - 2} ≤ (8 π² / (1 - α)) * (1 - ‖w‖)^{α - 1}`. -/
theorem integral_circleMap_sub_rpow_le
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖circleMap (0 : ℂ) 1 θ - w‖ ^ ((α : ℝ) - 2) ≤
      (8 * Real.pi ^ 2 / (1 - (α : ℝ))) * (1 - ‖w‖) ^ ((α : ℝ) - 1) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hw_lt : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
  have h1w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
  have h1α_pos : 0 < 1 - (α : ℝ) := sub_pos.mpr hα_lt
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hdist_ge : ∀ θ : ℝ, 1 - ‖w‖ ≤ ‖circleMap (0 : ℂ) 1 θ - w‖ := fun θ ↦ by
    have : ‖circleMap (0 : ℂ) 1 θ‖ = 1 := by simp [circleMap]
    linarith [norm_sub_norm_le (circleMap (0 : ℂ) 1 θ) w]
  have hcont_w : Continuous (fun θ : ℝ ↦ ‖circleMap (0 : ℂ) 1 θ - w‖ ^ ((α : ℝ) - 2)) :=
    ((continuous_circleMap (0 : ℂ) 1).sub continuous_const).norm.rpow continuous_const
      (fun θ ↦ Or.inl (h1w_pos.trans_le (hdist_ge θ)).ne')
  by_cases hw_half : ‖w‖ ≤ 1 / 2
  · have hbound : ∀ θ : ℝ, ‖circleMap (0 : ℂ) 1 θ - w‖ ^ ((α : ℝ) - 2) ≤ 4 := fun θ ↦ by
      calc ‖circleMap (0 : ℂ) 1 θ - w‖ ^ ((α : ℝ) - 2)
          ≤ (1 / 2 : ℝ) ^ ((α : ℝ) - 2) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hdist_ge θ]) (by linarith)
        _ = (2 : ℝ) ^ (2 - (α : ℝ)) := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
            congr 1; ring
        _ ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by norm_num
    have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖circleMap (0 : ℂ) 1 θ - w‖ ^ ((α : ℝ) - 2) ≤
        8 * Real.pi := by
      calc _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (4 : ℝ) :=
            intervalIntegral.integral_mono_on (by positivity) (hcont_w.intervalIntegrable _ _)
              intervalIntegrable_const (fun θ _ ↦ hbound θ)
        _ = 8 * Real.pi := by simp [intervalIntegral.integral_const]; ring
    have h1w_pow : (1 : ℝ) ≤ (1 - ‖w‖) ^ ((α : ℝ) - 1) := by
      have h1 : (1 : ℝ) ^ ((α : ℝ) - 1) ≤ (1 - ‖w‖) ^ ((α : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos h1w_pos (by linarith [norm_nonneg w]) (by linarith)
      simpa using h1
    have hc_le : 8 * Real.pi ≤ 8 * Real.pi ^ 2 / (1 - (α : ℝ)) :=
      (le_div_iff₀ h1α_pos).mpr (by nlinarith)
    exact hint_le.trans (hc_le.trans (le_mul_of_one_le_right (by positivity) h1w_pow))
  · push Not at hw_half
    set r : ℝ := ‖w‖
    set δ : ℝ := 1 - r
    set φ : ℝ := Complex.arg w
    have hδ_pos : 0 < δ := h1w_pos
    have hδ_lt_pi : δ < Real.pi := by linarith
    have hrot : ∀ θ : ℝ, ‖circleMap (0 : ℂ) 1 (θ + φ) - w‖ =
        ‖circleMap (0 : ℂ) 1 θ - (r : ℂ)‖ := fun θ ↦ by
      have hw_eq : (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = w :=
        Complex.norm_mul_exp_arg_mul_I w
      have hfac : circleMap (0 : ℂ) 1 (θ + φ) - w =
          (circleMap (0 : ℂ) 1 θ - (r : ℂ)) * Complex.exp ((φ : ℂ) * Complex.I) := by
        rw [← hw_eq]
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_add, add_mul,
          Complex.exp_add]
        ring
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖circleMap (0 : ℂ) 1 θ - w‖ ^ ((α : ℝ) - 2) =
        ∫ θ in (-Real.pi)..Real.pi, ‖circleMap (0 : ℂ) 1 θ - (r : ℂ)‖ ^ ((α : ℝ) - 2) := by
      have hper : Function.Periodic
          (fun θ : ℝ ↦ ‖circleMap (0 : ℂ) 1 θ - w‖ ^ ((α : ℝ) - 2)) (2 * Real.pi) :=
        fun θ ↦ by simp only [periodic_circleMap (0 : ℂ) 1 θ]
      have h1 := hper.intervalIntegral_add_eq (0 : ℝ) (-Real.pi + φ)
      simp only [zero_add] at h1
      rw [h1, show -Real.pi + φ + 2 * Real.pi = Real.pi + φ by ring,
        ← intervalIntegral.integral_comp_add_right _ φ]
      exact intervalIntegral.integral_congr fun θ _ ↦ by rw [hrot θ]
    have hdist_r : ∀ θ : ℝ, δ ≤ ‖circleMap (0 : ℂ) 1 θ - (r : ℂ)‖ := fun θ ↦ by
      rw [← hrot θ]; exact hdist_ge (θ + φ)
    have hcont_r : Continuous (fun θ : ℝ ↦ ‖circleMap (0 : ℂ) 1 θ - (r : ℂ)‖ ^ ((α : ℝ) - 2)) :=
      ((continuous_circleMap (0 : ℂ) 1).sub continuous_const).norm.rpow continuous_const
        (fun θ ↦ Or.inl (hδ_pos.trans_le (hdist_r θ)).ne')
    have hlower : ∀ θ ∈ Icc (0 : ℝ) Real.pi, θ / Real.pi ≤ ‖circleMap (0 : ℂ) 1 θ - (r : ℂ)‖ := by
      intro θ hθ
      have hsin_le : θ / Real.pi ≤ Real.sin (θ / 2) := by
        have h := Real.mul_le_sin (x := θ / 2) (by linarith [hθ.1]) (by linarith [hθ.2])
        have heq : 2 / Real.pi * (θ / 2) = θ / Real.pi := by ring
        linarith
      have hnorm_sq : ‖circleMap (0 : ℂ) 1 θ - (r : ℂ)‖ ^ 2 =
          (Real.cos θ - r) ^ 2 + (Real.sin θ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [circleMap, Complex.exp_mul_I, sq, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
        have h := Real.cos_two_mul' (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h
        nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
      have hsq : (Real.sin (θ / 2)) ^ 2 ≤ ‖circleMap (0 : ℂ) 1 θ - (r : ℂ)‖ ^ 2 := by
        rw [hnorm_sq]
        nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (1 - r), sq_nonneg (Real.sin (θ / 2))]
      have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
        (div_nonneg hθ.1 Real.pi_pos.le).trans hsin_le
      exact hsin_le.trans (by nlinarith [norm_nonneg (circleMap (0 : ℂ) 1 θ - (r : ℂ))])
    have hsplit : ∫ θ in (-Real.pi)..Real.pi, ‖circleMap (0 : ℂ) 1 θ - (r : ℂ)‖ ^ ((α : ℝ) - 2) =
        (∫ θ in (-Real.pi)..(-δ), ‖circleMap (0 : ℂ) 1 θ - (r : ℂ)‖ ^ ((α : ℝ) - 2)) +
          (∫ θ in (-δ)..δ, ‖circleMap (0 : ℂ) 1 θ - (r : ℂ)‖ ^ ((α : ℝ) - 2)) +
          (∫ θ in δ..Real.pi, ‖circleMap (0 : ℂ) 1 θ - (r : ℂ)‖ ^ ((α : ℝ) - 2)) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_r.intervalIntegrable (μ := volume) (-Real.pi) (-δ))
        (hcont_r.intervalIntegrable (μ := volume) (-δ) δ)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_r.intervalIntegrable (μ := volume) (-Real.pi) δ)
        (hcont_r.intervalIntegrable (μ := volume) δ Real.pi)
      linarith
    have hmid_le : ∫ θ in (-δ)..δ, ‖circleMap (0 : ℂ) 1 θ - (r : ℂ)‖ ^ ((α : ℝ) - 2) ≤
        2 * δ ^ ((α : ℝ) - 1) := by
      calc _ ≤ ∫ _ in (-δ)..δ, δ ^ ((α : ℝ) - 2) :=
            intervalIntegral.integral_mono_on (by linarith) (hcont_r.intervalIntegrable _ _)
              intervalIntegrable_const (fun θ _ ↦
                Real.rpow_le_rpow_of_nonpos hδ_pos (hdist_r θ) (by linarith))
        _ = 2 * (δ ^ (1 : ℝ) * δ ^ ((α : ℝ) - 2)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, Real.rpow_one]; ring
        _ = 2 * δ ^ ((α : ℝ) - 1) := by rw [← Real.rpow_add hδ_pos]; ring_nf
    have hright_le : ∫ θ in δ..Real.pi, ‖circleMap (0 : ℂ) 1 θ - (r : ℂ)‖ ^ ((α : ℝ) - 2) ≤
        (Real.pi ^ 2 / (1 - (α : ℝ))) * δ ^ ((α : ℝ) - 1) := by
      have h0not : (0 : ℝ) ∉ uIcc δ Real.pi := by
        rw [uIcc_of_le hδ_lt_pi.le]; intro h0; linarith [h0.1]
      have hmono : ∫ θ in δ..Real.pi, ‖circleMap (0 : ℂ) 1 θ - (r : ℂ)‖ ^ ((α : ℝ) - 2) ≤
          ∫ θ in δ..Real.pi, Real.pi ^ (2 - (α : ℝ)) * θ ^ ((α : ℝ) - 2) := by
        refine intervalIntegral.integral_mono_on hδ_lt_pi.le (hcont_r.intervalIntegrable _ _)
          ((intervalIntegral.intervalIntegrable_rpow (Or.inr h0not)).const_mul _) fun θ hθ ↦ ?_
        have hθ_pos : 0 < θ := lt_of_lt_of_le hδ_pos hθ.1
        calc ‖circleMap (0 : ℂ) 1 θ - (r : ℂ)‖ ^ ((α : ℝ) - 2)
            ≤ (θ / Real.pi) ^ ((α : ℝ) - 2) :=
              Real.rpow_le_rpow_of_nonpos (div_pos hθ_pos Real.pi_pos)
                (hlower θ ⟨hθ_pos.le, hθ.2⟩) (by linarith)
          _ = Real.pi ^ (2 - (α : ℝ)) * θ ^ ((α : ℝ) - 2) := by
              rw [Real.div_rpow hθ_pos.le Real.pi_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg Real.pi_pos.le, mul_comm]; congr 2; ring
      have heval : ∫ θ in δ..Real.pi, θ ^ ((α : ℝ) - 2) =
          (δ ^ ((α : ℝ) - 1) - Real.pi ^ ((α : ℝ) - 1)) / (1 - (α : ℝ)) := by
        rw [integral_rpow (Or.inr ⟨by linarith, h0not⟩),
          show ((α : ℝ) - 2) + 1 = (α : ℝ) - 1 by ring]
        field_simp [(by linarith : (α : ℝ) - 1 ≠ 0), h1α_pos.ne']; ring
      have hpi_pow : Real.pi ^ (2 - (α : ℝ)) ≤ Real.pi ^ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Real.pi)
          (by linarith : 2 - (α : ℝ) ≤ (2 : ℝ))
      calc _ ≤ Real.pi ^ (2 - (α : ℝ)) *
              ((δ ^ ((α : ℝ) - 1) - Real.pi ^ ((α : ℝ) - 1)) / (1 - (α : ℝ))) := by
            simpa [intervalIntegral.integral_const_mul, heval] using hmono
        _ ≤ Real.pi ^ (2 - (α : ℝ)) * (δ ^ ((α : ℝ) - 1) / (1 - (α : ℝ))) := by
            gcongr; linarith [Real.rpow_nonneg Real.pi_pos.le ((α : ℝ) - 1)]
        _ ≤ Real.pi ^ 2 * (δ ^ ((α : ℝ) - 1) / (1 - (α : ℝ))) := by gcongr
        _ = (Real.pi ^ 2 / (1 - (α : ℝ))) * δ ^ ((α : ℝ) - 1) := by ring
    have hleft_eq : ∫ θ in (-Real.pi)..(-δ), ‖circleMap (0 : ℂ) 1 θ - (r : ℂ)‖ ^ ((α : ℝ) - 2) =
        ∫ θ in δ..Real.pi, ‖circleMap (0 : ℂ) 1 θ - (r : ℂ)‖ ^ ((α : ℝ) - 2) := by
      rw [← intervalIntegral.integral_comp_neg _ (a := δ) (b := Real.pi)]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      congr 1
      have hconj : conj (circleMap (0 : ℂ) 1 (-θ) - (r : ℂ)) =
          circleMap (0 : ℂ) 1 θ - (r : ℂ) := by simp [circleMap, ← Complex.exp_conj]
      rw [← Complex.norm_conj, hconj]
    rw [hshift, hsplit, hleft_eq]
    have hcoeff : 2 * Real.pi ^ 2 / (1 - (α : ℝ)) + 2 ≤ 8 * Real.pi ^ 2 / (1 - (α : ℝ)) := by
      have h1 : (2 : ℝ) ≤ 6 * Real.pi ^ 2 / (1 - (α : ℝ)) :=
        (le_div_iff₀ h1α_pos).mpr (by nlinarith)
      have h2 : 2 * Real.pi ^ 2 / (1 - (α : ℝ)) + 6 * Real.pi ^ 2 / (1 - (α : ℝ)) =
          8 * Real.pi ^ 2 / (1 - (α : ℝ)) := by ring
      linarith
    have hsum_eq : (Real.pi ^ 2 / (1 - (α : ℝ))) * δ ^ ((α : ℝ) - 1) + 2 * δ ^ ((α : ℝ) - 1) +
        (Real.pi ^ 2 / (1 - (α : ℝ))) * δ ^ ((α : ℝ) - 1) =
        (2 * Real.pi ^ 2 / (1 - (α : ℝ)) + 2) * δ ^ ((α : ℝ) - 1) := by ring
    calc _ ≤ (2 * Real.pi ^ 2 / (1 - (α : ℝ)) + 2) * δ ^ ((α : ℝ) - 1) := by linarith
      _ ≤ (8 * Real.pi ^ 2 / (1 - (α : ℝ))) * δ ^ ((α : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hδ_pos.le _)

/-- Continuity of `θ ↦ conj (deriv (circleMap 0 R) θ)` on `ℝ`. -/
theorem continuous_conj_deriv_circleMap (R : ℝ) :
    Continuous (fun θ : ℝ ↦ conj (deriv (circleMap (0 : ℂ) R) θ)) := by
  have heq : (fun θ : ℝ ↦ conj (deriv (circleMap (0 : ℂ) R) θ)) =
      fun θ : ℝ ↦ conj (circleMap (0 : ℂ) R θ * Complex.I) := by
    funext θ; rw [deriv_circleMap]
  rw [heq]
  exact Complex.continuous_conj.comp ((continuous_circleMap (0 : ℂ) R).mul continuous_const)

private theorem hasDerivAt_integral_div_circleMap_sub_pow
    {R : ℝ} (hR : 0 < R) {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 (2 * Real.pi)))
    (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    HasDerivAt
      (fun w : ℂ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ / (circleMap (0 : ℂ) R θ - w) ^ (k + 1))
      (((k + 1 : ℕ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ / (circleMap (0 : ℂ) R θ - z) ^ (k + 2)) z := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hz_lt : ‖z‖ < R := by simpa [mem_ball, dist_zero_right] using hz
  set δ : ℝ := (R - ‖z‖) / 2 with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  have hdist_ge : ∀ w ∈ ball z δ, ∀ θ : ℝ, δ ≤ ‖circleMap (0 : ℂ) R θ - w‖ := fun w hw θ ↦ by
    have hnorm_c : ‖circleMap (0 : ℂ) R θ‖ = R := by
      simp [circleMap, Real.norm_of_nonneg hR.le]
    have h1 : ‖w - z‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw
    have h2 : 2 * δ = R - ‖z‖ := by rw [hδ_def]; ring
    linarith [norm_sub_norm_le w z, norm_sub_norm_le (circleMap (0 : ℂ) R θ) w]
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hg.norm).bddAbove
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_lt_top⟩
  have hcont_div : ∀ (m : ℕ) {w : ℂ}, w ∈ ball z δ →
      ContinuousOn (fun θ : ℝ ↦ g θ / (circleMap (0 : ℂ) R θ - w) ^ m) (Icc 0 (2 * Real.pi)) :=
    fun m {w} hw ↦ hg.div
      (((continuous_circleMap (0 : ℂ) R).sub continuous_const).pow m).continuousOn
      fun θ _ ↦ pow_ne_zero _ (norm_ne_zero_iff.mp (hδ.trans_le (hdist_ge w hw θ)).ne')
  have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable
      (fun θ : ℝ ↦ g θ / (circleMap (0 : ℂ) R θ - w) ^ (k + 1)) μ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with w hw
    exact ((hcont_div (k + 1) hw).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (fun θ : ℝ ↦ g θ / (circleMap (0 : ℂ) R θ - z) ^ (k + 1)) μ :=
    ((hcont_div (k + 1) (mem_ball_self hδ)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hF'_meas : AEStronglyMeasurable
      (fun θ : ℝ ↦ ((k + 1 : ℕ) : ℂ) * g θ / (circleMap (0 : ℂ) R θ - z) ^ (k + 2)) μ := by
    have h := (continuousOn_const.mul
      ((hcont_div (k + 2) (mem_ball_self hδ)).mono Ioc_subset_Icc_self) :
      ContinuousOn (fun θ : ℝ ↦ ((k + 1 : ℕ) : ℂ) * (g θ / (circleMap (0 : ℂ) R θ - z) ^ (k + 2)))
        (Ioc 0 (2 * Real.pi)))
    exact (h.aestronglyMeasurable measurableSet_Ioc).congr
      (Filter.Eventually.of_forall fun θ ↦ (mul_div_assoc _ _ _).symm)
  have hbound : ∀ᵐ θ ∂μ, ∀ w ∈ ball z δ,
      ‖((k + 1 : ℕ) : ℂ) * g θ / (circleMap (0 : ℂ) R θ - w) ^ (k + 2)‖ ≤
        ((k + 1 : ℕ) : ℝ) * max M 0 / δ ^ (k + 2) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun θ hθ w hw ↦ ?_
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    have hge : δ ^ (k + 2) ≤ ‖circleMap (0 : ℂ) R θ - w‖ ^ (k + 2) :=
      pow_le_pow_left₀ hδ.le (hdist_ge w hw θ) _
    have hMg : ‖g θ‖ ≤ max M 0 :=
      (hM ⟨θ, Ioc_subset_Icc_self hθ, rfl⟩).trans (le_max_left _ _)
    have hδp : 0 < δ ^ (k + 2) := pow_pos hδ _
    gcongr
  have hderiv_pt : ∀ᵐ θ ∂μ, ∀ w ∈ ball z δ,
      HasDerivAt (fun u : ℂ ↦ g θ / (circleMap (0 : ℂ) R θ - u) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * g θ / (circleMap (0 : ℂ) R θ - w) ^ (k + 2)) w := by
    refine Filter.Eventually.of_forall fun θ w hw ↦ ?_
    have hne : circleMap (0 : ℂ) R θ - w ≠ 0 :=
      norm_ne_zero_iff.mp (hδ.trans_le (hdist_ge w hw θ)).ne'
    have hpow :=
      ((hasDerivAt_const w (circleMap (0 : ℂ) R θ)).sub (hasDerivAt_id w)).pow (k + 1)
    refine ((hasDerivAt_const w (g θ)).div hpow (pow_ne_zero _ hne)).congr_deriv ?_
    change (0 * (circleMap (0 : ℂ) R θ - w) ^ (k + 1) -
        g θ * (↑(k + 1) * (circleMap (0 : ℂ) R θ - w) ^ k * (0 - 1))) /
        ((circleMap (0 : ℂ) R θ - w) ^ (k + 1)) ^ 2 =
      ↑(k + 1) * g θ / (circleMap (0 : ℂ) R θ - w) ^ (k + 2)
    have hpow_ne : (circleMap (0 : ℂ) R θ - w) ^ (k + 1) ≠ 0 := pow_ne_zero _ hne
    field_simp [hne, hpow_ne]; ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_ball.mem_nhds (mem_ball_self hδ)) hF_meas hF_int hF'_meas hbound
    (integrable_const _) hderiv_pt).2
  have heq_fun : (fun w : ℂ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      g θ / (circleMap (0 : ℂ) R θ - w) ^ (k + 1)) =
      fun w : ℂ ↦ ∫ θ, g θ / (circleMap (0 : ℂ) R θ - w) ^ (k + 1) ∂μ := by
    ext w; exact intervalIntegral.integral_of_le h2pi
  rw [heq_fun]
  refine hmain.congr_deriv ?_
  rw [intervalIntegral.integral_of_le h2pi, ← integral_const_mul]
  congr 1; funext θ; ring

private theorem iteratedDeriv_integral_div_circleMap_sub
    {R : ℝ} (hR : 0 < R) {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 (2 * Real.pi)))
    (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    iteratedDeriv k
        (fun w : ℂ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ / (circleMap (0 : ℂ) R θ - w)) z =
      (Nat.factorial k : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ / (circleMap (0 : ℂ) R θ - z) ^ (k + 1) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k
        (fun w : ℂ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ / (circleMap (0 : ℂ) R θ - w)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (Nat.factorial k : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ / (circleMap (0 : ℂ) R θ - w) ^ (k + 1) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact ih hw
    rw [hev.deriv_eq,
      ((hasDerivAt_integral_div_circleMap_sub_pow hR hg k hz).const_mul _).deriv,
      Nat.factorial_succ, Nat.cast_mul]; ring

/-- For `0 < R` and `ContinuousOn f (sphere 0 R)`, the conjugate boundary integral `S_b f` is
holomorphic on the open disk `ball 0 R`. -/
theorem differentiableOn_conjCauchyBoundaryOp
    {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ} (hf : ContinuousOn f (sphere (0 : ℂ) R)) :
    DifferentiableOn ℂ (conjCauchyBoundaryOp R f) (ball (0 : ℂ) R) := by
  intro z hz
  have hg : ContinuousOn
      (fun θ ↦ conj (deriv (circleMap (0 : ℂ) R) θ) * f (circleMap (0 : ℂ) R θ))
      (Icc 0 (2 * Real.pi)) :=
    (continuous_conj_deriv_circleMap R).continuousOn.mul
      (hf.comp (continuous_circleMap (0 : ℂ) R).continuousOn
        fun θ _ ↦ circleMap_mem_sphere (0 : ℂ) hR.le θ)
  have hfun : conjCauchyBoundaryOp R f = fun w : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (conj (deriv (circleMap (0 : ℂ) R) θ) * f (circleMap (0 : ℂ) R θ)) /
          (circleMap (0 : ℂ) R θ - w) ^ 1 := by
    funext w; rw [conjCauchyBoundaryOp_apply]; congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [pow_one, div_eq_mul_inv]; ring
  rw [hfun]
  exact ((hasDerivAt_integral_div_circleMap_sub_pow hR hg 0 hz).const_mul _).differentiableAt
    |>.differentiableWithinAt

/-- Holomorphic `k`-th derivative formula for `S_b f` (`main.tex:472`). -/
theorem iteratedDeriv_conjCauchyBoundaryOp
    {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ} (hf : ContinuousOn f (sphere (0 : ℂ) R))
    (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    iteratedDeriv k (conjCauchyBoundaryOp R f) z =
      ((Nat.factorial k : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          conj (deriv (circleMap (0 : ℂ) R) θ) * f (circleMap (0 : ℂ) R θ) /
            (circleMap (0 : ℂ) R θ - z) ^ (k + 1) := by
  have hg : ContinuousOn
      (fun θ ↦ conj (deriv (circleMap (0 : ℂ) R) θ) * f (circleMap (0 : ℂ) R θ))
      (Icc 0 (2 * Real.pi)) :=
    (continuous_conj_deriv_circleMap R).continuousOn.mul
      (hf.comp (continuous_circleMap (0 : ℂ) R).continuousOn
        fun θ _ ↦ circleMap_mem_sphere (0 : ℂ) hR.le θ)
  have hfun : conjCauchyBoundaryOp R f = fun w : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (conj (deriv (circleMap (0 : ℂ) R) θ) * f (circleMap (0 : ℂ) R θ)) /
          (circleMap (0 : ℂ) R θ - w) := by
    funext w; rw [conjCauchyBoundaryOp_apply]; congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [div_eq_mul_inv]; ring
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_integral_div_circleMap_sub hR hg k hz]
  ring

private theorem integral_conj_deriv_circleMap_conj_pow_div_sub_eq_zero
    {R : ℝ} (hR : 0 < R) (n : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      conj (deriv (circleMap (0 : ℂ) R) θ) * (conj (circleMap (0 : ℂ) R θ)) ^ n /
        (circleMap (0 : ℂ) R θ - w) = 0 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hw_lt : ‖w‖ < R := by simpa [mem_ball, dist_zero_right] using hw
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let F : ℕ → ℝ → ℂ := fun j θ ↦
    (-Complex.I * (R : ℂ) ^ n * (w / (R : ℂ)) ^ j) *
      Complex.exp (-(((n + 2 + j : ℕ) : ℂ) * (θ : ℂ) * Complex.I))
  have hsum_pt : ∀ θ : ℝ,
      conj (deriv (circleMap (0 : ℂ) R) θ) * (conj (circleMap (0 : ℂ) R θ)) ^ n /
          (circleMap (0 : ℂ) R θ - w) = ∑' j : ℕ, F j θ := by
    intro θ
    set e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have he_ne : e ≠ 0 := Complex.exp_ne_zero _
    have hconj_e : conj e = e⁻¹ := by
      simp only [e, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_neg, mul_neg]
    have hnorm_q : ‖w / ((R : ℂ) * e)‖ < 1 := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (div_lt_one hR).mpr hw_lt
    have hc_eq : circleMap (0 : ℂ) R θ = (R : ℂ) * e := by simp [circleMap, e]
    have hd_eq : conj (deriv (circleMap (0 : ℂ) R) θ) = -Complex.I * (R : ℂ) * e⁻¹ := by
      rw [deriv_circleMap, hc_eq, map_mul, map_mul, Complex.conj_ofReal, hconj_e, Complex.conj_I]
      ring
    have hcc_eq : conj (circleMap (0 : ℂ) R θ) = (R : ℂ) * e⁻¹ := by
      rw [hc_eq, map_mul, Complex.conj_ofReal, hconj_e]
    have hden : (circleMap (0 : ℂ) R θ - w)⁻¹ =
        ((R : ℂ) * e)⁻¹ * ∑' j : ℕ, (w / ((R : ℂ) * e)) ^ j := by
      have hfac : circleMap (0 : ℂ) R θ - w = ((R : ℂ) * e) * (1 - w / ((R : ℂ) * e)) := by
        rw [hc_eq]; field_simp [hR_ne, he_ne]
      rw [hfac, mul_inv, (hasSum_geometric_of_norm_lt_one hnorm_q).tsum_eq]
    rw [div_eq_mul_inv, hd_eq, hcc_eq, hden, ← mul_assoc, ← tsum_mul_left]
    congr 1; funext j; simp only [F]
    have hexp : Complex.exp (-(((n + 2 + j : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) =
        (e ^ (n + 2 + j))⁻¹ := by
      rw [Complex.exp_neg, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
    have hpow_split : (e ^ (n + 2 + j))⁻¹ = e⁻¹ * (e ^ n)⁻¹ * e⁻¹ * (e ^ j)⁻¹ := by
      rw [pow_add, pow_add, pow_two]; field_simp [he_ne]
    rw [hexp, hpow_split, mul_pow, div_pow, mul_pow, div_pow, inv_pow, mul_inv]
    field_simp [hR_ne, he_ne]
  have hF_cont : ∀ j : ℕ, Continuous (F j) := fun j ↦
    continuous_const.mul (Complex.continuous_exp.comp
      (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg))
  have hF_int : ∀ j : ℕ, Integrable (F j) μ := fun j ↦ (hF_cont j).integrableOn_Ioc
  have hF_sum : Summable (fun j : ℕ ↦ ∫ θ, ‖F j θ‖ ∂μ) := by
    have hnorm : ∀ j : ℕ, (∫ θ, ‖F j θ‖ ∂μ) = (2 * Real.pi * R ^ n) * (‖w‖ / R) ^ j := by
      intro j
      have hpt : ∀ θ : ℝ, ‖F j θ‖ = R ^ n * (‖w‖ / R) ^ j := fun θ ↦ by
        simp only [F, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow, norm_div,
          Complex.norm_real, Real.norm_of_nonneg hR.le]
        have : -(((n + 2 + j : ℕ) : ℂ) * (θ : ℂ) * Complex.I) =
            ((-(↑(n + 2 + j) * θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
      simp_rw [hpt]
      rw [integral_const, smul_eq_mul]
      simp only [μ, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal h2pi]; ring
    simp_rw [hnorm]
    exact (summable_geometric_of_lt_one (div_nonneg (norm_nonneg w) hR.le)
      ((div_lt_one hR).mpr hw_lt)).mul_left _
  have hterm_zero : ∀ j : ℕ, ∫ θ, F j θ ∂μ = 0 := by
    intro j
    rw [← intervalIntegral.integral_of_le h2pi]
    simp only [F, intervalIntegral.integral_const_mul]
    set m : ℕ := n + 2 + j
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)) /
            (-((m : ℂ) * Complex.I)))
          (Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))) θ := fun θ _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ -((m : ℂ) * (t : ℂ) * Complex.I))
          (-((m : ℂ) * Complex.I)) θ := by
        have h1 := ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (m : ℂ)).mul_const Complex.I
        simpa [mul_assoc] using h1.fun_neg
      exact ((Complex.hasDerivAt_exp _).comp θ hlin).div_const _ |>.congr_deriv
        (by field_simp [hm_ne, Complex.I_ne_zero])
    have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I))) :=
      Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have h2pi_exp : Complex.exp (-((m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [show -((m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [h2pi_exp]
    simp
  rw [intervalIntegral.integral_of_le h2pi]
  calc _ = ∫ θ, ∑' j : ℕ, F j θ ∂μ := by congr 1; funext θ; exact hsum_pt θ
    _ = ∑' j : ℕ, ∫ θ, F j θ ∂μ := (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
    _ = 0 := by simp [hterm_zero]

/-- General contour orthogonality for `S_b`: for `0 < R`, `w ∈ ball 0 R`, and any `n, p : ℕ`,
`∫ θ in 0..2π, conj (deriv (circleMap 0 R) θ) * (conj (circleMap 0 R θ - w))^n /
(circleMap 0 R θ - w)^(p + 1) = 0`. -/
theorem integral_conj_deriv_circleMap_conj_sub_pow_div_sub_pow_eq_zero'
    {R : ℝ} (hR : 0 < R) (n p : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      conj (deriv (circleMap (0 : ℂ) R) θ) * (conj (circleMap (0 : ℂ) R θ - w)) ^ n /
        (circleMap (0 : ℂ) R θ - w) ^ (p + 1) = 0 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hmonom : ∀ j : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      conj (deriv (circleMap (0 : ℂ) R) θ) * (conj (circleMap (0 : ℂ) R θ)) ^ j /
        (circleMap (0 : ℂ) R θ - w) ^ (p + 1) = 0 := by
    intro j
    have hg : ContinuousOn (fun θ ↦ conj (deriv (circleMap (0 : ℂ) R) θ) *
        (conj (circleMap (0 : ℂ) R θ)) ^ j) (Icc 0 (2 * Real.pi)) :=
      ((continuous_conj_deriv_circleMap R).mul
        ((Complex.continuous_conj.comp (continuous_circleMap (0 : ℂ) R)).pow j)).continuousOn
    have hzero : (fun u : ℂ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (conj (deriv (circleMap (0 : ℂ) R) θ) * (conj (circleMap (0 : ℂ) R θ)) ^ j) /
          (circleMap (0 : ℂ) R θ - u)) =ᶠ[𝓝 w] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      exact integral_conj_deriv_circleMap_conj_pow_div_sub_eq_zero hR j hu
    have hiter := iteratedDeriv_integral_div_circleMap_sub hR hg p hw
    have hiter0 : ∀ q : ℕ, iteratedDeriv q (0 : ℂ → ℂ) = 0 := fun q ↦ by
      induction q with
      | zero => rfl
      | succ q ih => ext u; rw [iteratedDeriv_succ, ih]; simp
    rw [hzero.iteratedDeriv_eq p, hiter0 p] at hiter
    exact (mul_eq_zero.mp hiter.symm).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))
  have hexpand : ∀ θ : ℝ,
      conj (deriv (circleMap (0 : ℂ) R) θ) * (conj (circleMap (0 : ℂ) R θ - w)) ^ n /
          (circleMap (0 : ℂ) R θ - w) ^ (p + 1) =
        ∑ j ∈ Finset.range (n + 1), ((-conj w) ^ (n - j) * (Nat.choose n j : ℂ)) *
          (conj (deriv (circleMap (0 : ℂ) R) θ) * (conj (circleMap (0 : ℂ) R θ)) ^ j /
            (circleMap (0 : ℂ) R θ - w) ^ (p + 1)) := fun θ ↦ by
    rw [map_sub, sub_eq_add_neg, add_pow, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ j ∈ Finset.range (n + 1), IntegrableOn
      (fun θ : ℝ ↦ ((-conj w) ^ (n - j) * (Nat.choose n j : ℂ)) *
        (conj (deriv (circleMap (0 : ℂ) R) θ) * (conj (circleMap (0 : ℂ) R θ)) ^ j /
          (circleMap (0 : ℂ) R θ - w) ^ (p + 1))) (Ioc 0 (2 * Real.pi)) := fun j _ ↦ by
    have hne : ∀ θ : ℝ, (circleMap (0 : ℂ) R θ - w) ^ (p + 1) ≠ 0 := fun θ ↦
      pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ by
        have h1 : ‖circleMap (0 : ℂ) R θ‖ = R := by simp [circleMap, Real.norm_of_nonneg hR.le]
        have h2 : ‖w‖ < R := by simpa [mem_ball, dist_zero_right] using hw
        rw [h] at h1; linarith)
    exact (continuous_const.mul (((continuous_conj_deriv_circleMap R).mul
      ((Complex.continuous_conj.comp (continuous_circleMap (0 : ℂ) R)).pow j)).div
      (((continuous_circleMap (0 : ℂ) R).sub continuous_const).pow _) hne)).integrableOn_Ioc
  rw [intervalIntegral.integral_of_le h2pi]
  simp_rw [hexpand]
  rw [integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← intervalIntegral.integral_of_le h2pi, intervalIntegral.integral_const_mul, hmonom j,
    mul_zero]

/-- Contour orthogonality for `S_b` (`main.tex:479`). -/
theorem integral_conj_deriv_circleMap_conj_sub_pow_div_sub_pow_eq_zero
    {R : ℝ} (hR : 0 < R) (m n : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      conj (deriv (circleMap (0 : ℂ) R) θ) * (conj (circleMap (0 : ℂ) R θ - w)) ^ n /
        (circleMap (0 : ℂ) R θ - w) ^ (m + 2) = 0 :=
  integral_conj_deriv_circleMap_conj_sub_pow_div_sub_pow_eq_zero' hR n (m + 1) hw

/-- The boundary operator `S_b` annihilates constants on `ball 0 R`. -/
theorem conjCauchyBoundaryOp_const_eq_zero
    {R : ℝ} (hR : 0 < R) (c : ℂ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    conjCauchyBoundaryOp R (fun _ ↦ c) w = 0 := by
  rw [conjCauchyBoundaryOp_apply]
  have h := integral_conj_deriv_circleMap_conj_sub_pow_div_sub_pow_eq_zero' hR 0 0 hw
  simp only [pow_zero, mul_one, zero_add, pow_one, div_eq_mul_inv] at h
  have heq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      conj (deriv (circleMap (0 : ℂ) R) θ) * ((circleMap (0 : ℂ) R θ - w)⁻¹ * c)) =
      c * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        conj (deriv (circleMap (0 : ℂ) R) θ) * (circleMap (0 : ℂ) R θ - w)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [heq, h, mul_zero, mul_zero]

end BoundaryIntegrals

end Papers.arxiv_2206_08314

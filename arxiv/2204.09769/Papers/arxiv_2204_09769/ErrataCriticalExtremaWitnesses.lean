module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongyang Deng, Tsung-wei Hu, Ming-Jun Lai,
   "The Harmonic GBC Function Map is a Bijection if the Target Domain is Convex",
   arXiv:2204.09769, https://arxiv.org/abs/2204.09769. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2204_09769.BoundaryAndSurjectivity
public import Papers.arxiv_2204_09769.CriticalPoints
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexamples for Critical Sets and Boundary Extrema (`arXiv:2204.09769`)

Genuine-carrier counterexamples satisfying every standing hypothesis of the literal un-repaired
critical-set and boundary-extremum claims in `DHLpaper.tex`:

1. **Literal `Lemma \ref{isozero}` (`lines 448-451`)**: `isoZeroCounterexample` (`Re((1 - z)^2
   cos(log(1 - z)))`) is harmonic on `ball (0 : ℂ) 1`, continuous on `closedBall (0 : ℂ) 1`, and
   non-constant, yet has infinitely many critical points accumulating at `1`
   (`infinite_criticalSet_isoZeroCounterexample`).
2. **Literal `Theorem \ref{cu}` (`lines 514-517`)**: fails without non-constancy (`u = 0` on
   `ball (0 : ℂ) 1`), fails on a bounded convex Jordan domain without boundary continuity
   (`cayleyHarmonic` on `ball (0 : ℂ) 1`), and fails even with `ContDiffOn ℝ ⊤` on `closure Ω`
   without boundedness of `Ω` (`uhpHarmonic` on `uhpDom = {z | 0 < z.im}`).

## Source correspondence

* `DHLpaper.tex` (`arXiv:2204.09769`):
  - Literal `Lemma \ref{isozero}` (`lines 448-451`): `isoZeroCounterexample`,
    `harmonicOnNhd_isoZeroCounterexample`, `continuousOn_isoZeroCounterexample`,
    `nonconstant_isoZeroCounterexample`, `infinite_criticalSet_isoZeroCounterexample`.
  - Literal `Theorem \ref{cu}` (`lines 514-517`): `cu_const_counterexample`,
    `uhpDom`, `uhpHarmonic`, `boundaryLocalMaxSet_uhpHarmonic`,
    `boundaryLocalMinSet_uhpHarmonic`, `mem_criticalSet_uhpHarmonic`,
    `cayleyHarmonic`, `boundaryLocalMaxSet_cayleyHarmonic`,
    `boundaryLocalMinSet_cayleyHarmonic`, `mem_criticalSet_cayleyHarmonic`.
-/

public section

namespace Papers.arxiv_2204_09769

open Complex Filter InnerProductSpace Metric Real Set TauCeti Topology
open scoped ContDiff

private lemma fderiv_re_eq_zero_of_hasDerivAt_zero {g : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ}
    (hg : HasDerivAt g 0 z) (hre : (fun w ↦ (g w).re) =ᶠ[𝓝 z] u) :
    fderiv ℝ u z = 0 := by
  have hdf : fderiv ℝ u z = fderiv ℝ (Complex.reCLM ∘ g) z :=
    Filter.EventuallyEq.fderiv_eq hre.symm
  rw [hdf, (Complex.reCLM.hasFDerivAt.comp z (hg.hasFDerivAt.restrictScalars ℝ)).fderiv]
  simp

section IsoZeroCounterexample

/-- Counterexample to literal `Lemma \ref{isozero}`: `u(z) = Re((1 - z)^2 cos(log(1 - z)))`
on the unit disk `ball (0 : ℂ) 1`. -/
noncomputable def isoZeroCounterexample (z : ℂ) : ℝ :=
  ((1 - z) ^ 2 * Complex.cos (Complex.log (1 - z))).re

/-- Definitional unfolding of `isoZeroCounterexample`. -/
theorem isoZeroCounterexample_def (z : ℂ) :
    isoZeroCounterexample z =
      ((1 - z) ^ 2 * Complex.cos (Complex.log (1 - z))).re := by rfl

private lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : z.re < 1 := (Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  simp [hre]

private lemma one_sub_mem_slitPlane_of_mem_closedBall_ne {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hne : z ≠ 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    have hnorm : |z.re| ≤ 1 := by
      simpa [Complex.norm_real] using
        (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.mp hz)
    have hne_re : z.re ≠ 1 := fun h ↦ hne (Complex.ext h him)
    have hlt : z.re < 1 := lt_of_le_of_ne (le_trans (le_abs_self _) hnorm) hne_re
    simp [hlt]
  · right; simp [him]

/-- `isoZeroCounterexample` is harmonic on `ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_isoZeroCounterexample :
    HarmonicOnNhd isoZeroCounterexample (ball (0 : ℂ) 1) := by
  intro z hz
  have h1z : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w) z := analyticAt_const.sub analyticAt_id
  have hlog : AnalyticAt ℂ (fun w : ℂ ↦ Complex.log (1 - w)) z :=
    h1z.clog (one_sub_mem_slitPlane_of_mem_ball hz)
  have hcos : AnalyticAt ℂ (fun w : ℂ ↦ Complex.cos (Complex.log (1 - w))) z :=
    (Complex.differentiable_cos.analyticAt (Complex.log (1 - z))).comp
      (f := fun w : ℂ ↦ Complex.log (1 - w)) hlog
  have hg : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w) ^ 2 * Complex.cos (Complex.log (1 - w))) z :=
    (h1z.pow 2).mul hcos
  exact hg.harmonicAt_re

/-- `isoZeroCounterexample` is continuous on the closed unit disk `closedBall (0 : ℂ) 1`. -/
theorem continuousOn_isoZeroCounterexample :
    ContinuousOn isoZeroCounterexample (closedBall (0 : ℂ) 1) := by
  intro z hz
  by_cases hz1 : z = 1
  · subst hz1
    have hval : isoZeroCounterexample 1 = 0 := by simp [isoZeroCounterexample_def]
    rw [ContinuousWithinAt, hval]
    have hbound : ∀ w : ℂ, |isoZeroCounterexample w| ≤ ‖1 - w‖ ^ 2 * Real.exp Real.pi := by
      intro w
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have harg_le : |(Complex.log (1 - w)).im| ≤ Real.pi := by
        rw [Complex.log_im]
        exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
      have hexp1 : ‖Complex.exp (Complex.log (1 - w) * I)‖ ≤ Real.exp Real.pi := by
        rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
          zero_sub]
        exact Real.exp_le_exp.mpr (neg_le.mp ((abs_le.mp harg_le).1))
      have hexp2 : ‖Complex.exp (-Complex.log (1 - w) * I)‖ ≤ Real.exp Real.pi := by
        rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
          Complex.I_im, mul_zero, mul_one, zero_sub, neg_neg]
        exact Real.exp_le_exp.mpr ((abs_le.mp harg_le).2)
      rw [Complex.cos]
      calc ‖(Complex.exp (Complex.log (1 - w) * I) +
              Complex.exp (-Complex.log (1 - w) * I)) / 2‖
          ≤ (‖Complex.exp (Complex.log (1 - w) * I)‖ +
              ‖Complex.exp (-Complex.log (1 - w) * I)‖) / 2 := by
            rw [norm_div, Complex.norm_ofNat]
            exact div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
        _ ≤ (Real.exp Real.pi + Real.exp Real.pi) / 2 := by linarith
        _ = Real.exp Real.pi := by ring
    have h0 : Tendsto (fun w : ℂ ↦ ‖1 - w‖ ^ 2 * Real.exp Real.pi) (𝓝[closedBall 0 1] 1)
        (𝓝 0) := by
      have hcont : Continuous (fun w : ℂ ↦ ‖1 - w‖ ^ 2 * Real.exp Real.pi) :=
        ((continuous_const.sub continuous_id).norm.pow 2).mul continuous_const
      have ht := (hcont.continuousAt (x := (1 : ℂ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := closedBall (0 : ℂ) 1))
      simpa using ht
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun w ↦ norm_nonneg _) hbound h0)
  · have hcont : ContinuousAt isoZeroCounterexample z := by
      refine Complex.continuous_re.continuousAt.comp ?_
      refine ((continuous_const.sub continuous_id).pow 2).continuousAt.mul ?_
      refine Complex.continuous_cos.continuousAt.comp ?_
      exact ((continuous_const.sub continuous_id).continuousAt.clog
        (one_sub_mem_slitPlane_of_mem_closedBall_ne hz hz1))
    exact hcont.continuousWithinAt

/-- `isoZeroCounterexample` is non-constant on `ball (0 : ℂ) 1`. -/
theorem nonconstant_isoZeroCounterexample :
    ∃ z ∈ ball (0 : ℂ) 1, ∃ w ∈ ball (0 : ℂ) 1,
      isoZeroCounterexample z ≠ isoZeroCounterexample w := by
  let w : ℝ := 1 - Real.exp (-Real.pi)
  have hexp_pos : 0 < Real.exp (-Real.pi) := Real.exp_pos _
  have hexp_lt : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
  have hw0 : 0 < w := by dsimp [w]; linarith
  have hw1 : w < 1 := by dsimp [w]; linarith
  refine ⟨0, mem_ball_self one_pos, (w : ℂ), ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hw0.le]; exact hw1
  · have h0 : isoZeroCounterexample 0 = 1 := by simp [isoZeroCounterexample_def]
    have h1w : (1 - (w : ℂ)) = (Real.exp (-Real.pi) : ℂ) := by
      dsimp [w]; push_cast; ring
    have hw_val : isoZeroCounterexample (w : ℂ) = -(Real.exp (-Real.pi)) ^ 2 := by
      rw [isoZeroCounterexample_def, h1w, ← Complex.ofReal_log hexp_pos.le,
        Real.log_exp, ← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [h0, hw_val]
    linarith [sq_pos_of_pos hexp_pos]

/-- **Counterexample to literal `Lemma \ref{isozero}`**: `criticalSet isoZeroCounterexample
(ball (0 : ℂ) 1)` is infinite (contains a strictly increasing sequence in `(0, 1)` accumulating
at `1`). -/
theorem infinite_criticalSet_isoZeroCounterexample :
    (criticalSet isoZeroCounterexample (ball (0 : ℂ) 1)).Infinite := by
  let g : ℂ → ℂ := fun z ↦ (1 - z) ^ 2 * Complex.cos (Complex.log (1 - z))
  let h : ℝ → ℝ := fun t ↦ 2 * Real.cos (Real.log (1 - t)) - Real.sin (Real.log (1 - t))
  let a : ℕ → ℝ := fun k ↦ 1 - Real.exp (-((2 * (k : ℝ) + 2) * Real.pi))
  let b : ℕ → ℝ := fun k ↦ 1 - Real.exp (-((2 * (k : ℝ) + 1) * Real.pi))
  have hb_lt_a (k : ℕ) : b k < a k := by
    dsimp [a, b]
    have hlt : -((2 * (k : ℝ) + 2) * Real.pi) < -((2 * (k : ℝ) + 1) * Real.pi) := by
      linarith [Real.pi_pos]
    exact sub_lt_sub_left (Real.exp_lt_exp.mpr hlt) 1
  have ha_lt_b_succ (k : ℕ) : a k < b (k + 1) := by
    dsimp [a, b]
    have hlt : -((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi) < -((2 * (k : ℝ) + 2) * Real.pi) := by
      push_cast; linarith [Real.pi_pos]
    exact sub_lt_sub_left (Real.exp_lt_exp.mpr hlt) 1
  have hb_pos (k : ℕ) : 0 < b k := by
    dsimp [b]
    have hpos : 0 < (2 * (k : ℝ) + 1) * Real.pi := mul_pos (by positivity) Real.pi_pos
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos))
  have ha_lt_one (k : ℕ) : a k < 1 := by
    dsimp [a]; exact sub_lt_self 1 (Real.exp_pos _)
  have hroot (k : ℕ) : ∃ t ∈ Ioo (b k) (a k), h t = 0 := by
    have hcont : ContinuousOn h (Icc (b k) (a k)) := by
      refine ContinuousOn.sub ?_ ?_
      · refine continuousOn_const.mul (Real.continuous_cos.comp_continuousOn ?_)
        refine Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn ?_
        intro t ht; simp only [mem_compl_iff, mem_singleton_iff]
        linarith [ht.2, ha_lt_one k]
      · refine Real.continuous_sin.comp_continuousOn ?_
        refine Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn ?_
        intro t ht; simp only [mem_compl_iff, mem_singleton_iff]
        linarith [ht.2, ha_lt_one k]
    have h_ak : h (a k) = 2 := by
      dsimp [h, a]
      rw [show 1 - (1 - Real.exp (-((2 * (k : ℝ) + 2) * Real.pi))) =
        Real.exp (-((2 * (k : ℝ) + 2) * Real.pi)) by ring, Real.log_exp, Real.cos_neg,
        Real.sin_neg]
      have harg : (2 * (k : ℝ) + 2) * Real.pi = 0 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_zero,
        Real.sin_zero]
      norm_num
    have h_bk : h (b k) = -2 := by
      dsimp [h, b]
      rw [show 1 - (1 - Real.exp (-((2 * (k : ℝ) + 1) * Real.pi))) =
        Real.exp (-((2 * (k : ℝ) + 1) * Real.pi)) by ring, Real.log_exp, Real.cos_neg,
        Real.sin_neg]
      have harg : (2 * (k : ℝ) + 1) * Real.pi = Real.pi + (k : ℝ) * (2 * Real.pi) := by ring
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_pi,
        Real.sin_pi]
      norm_num
    have hmem : (0 : ℝ) ∈ Icc (h (b k)) (h (a k)) := by rw [h_ak, h_bk]; norm_num
    obtain ⟨t, ht_icc, ht0⟩ := intermediate_value_Icc (hb_lt_a k).le hcont hmem
    have hne_b : t ≠ b k := fun h_eq ↦ by rw [h_eq, h_bk] at ht0; norm_num at ht0
    have hne_a : t ≠ a k := fun h_eq ↦ by rw [h_eq, h_ak] at ht0; norm_num at ht0
    exact ⟨t, ⟨lt_of_le_of_ne ht_icc.1 (Ne.symm hne_b), lt_of_le_of_ne ht_icc.2 hne_a⟩, ht0⟩
  choose seq hseq_mem hseq_root using hroot
  have hseq_strict : StrictMono seq := strictMono_nat_of_lt_succ fun k ↦
    (hseq_mem k).2.trans ((ha_lt_b_succ k).trans (hseq_mem (k + 1)).1)
  have hseq_inj : Function.Injective (fun k : ℕ ↦ (seq k : ℂ)) := fun k₁ k₂ heq ↦
    hseq_strict.injective (Complex.ofReal_injective heq)
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hseq_inj)
  rintro _ ⟨k, rfl⟩
  have h0_lt : 0 < seq k := (hb_pos k).trans (hseq_mem k).1
  have h_lt1 : seq k < 1 := (hseq_mem k).2.trans (ha_lt_one k)
  have hball : (seq k : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h0_lt.le]; exact h_lt1
  have h1z : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) (seq k : ℂ) := by
    have h := (hasDerivAt_const (seq k : ℂ) (1 : ℂ)).sub (hasDerivAt_id (seq k : ℂ))
    simpa [Pi.sub_def] using h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hlog : HasDerivAt (fun z : ℂ ↦ Complex.log (1 - z)) (-(1 - (seq k : ℂ))⁻¹)
      (seq k : ℂ) := by
    convert h1z.clog (one_sub_mem_slitPlane_of_mem_ball hball) using 1
    ring
  have hpow : HasDerivAt (fun z : ℂ ↦ (1 - z) ^ 2) (-2 * (1 - (seq k : ℂ))) (seq k : ℂ) := by
    have hd := h1z.pow 2
    convert hd using 1
    ring
  have hcos : HasDerivAt (fun z : ℂ ↦ Complex.cos (Complex.log (1 - z)))
      (-Complex.sin (Complex.log (1 - (seq k : ℂ))) * (-(1 - (seq k : ℂ))⁻¹)) (seq k : ℂ) :=
    (Complex.hasDerivAt_cos _).comp (seq k : ℂ) hlog
  have hg_deriv : HasDerivAt g
      ((-2 * (1 - (seq k : ℂ))) * Complex.cos (Complex.log (1 - (seq k : ℂ))) +
        (1 - (seq k : ℂ)) ^ 2 *
          (-Complex.sin (Complex.log (1 - (seq k : ℂ))) * (-(1 - (seq k : ℂ))⁻¹)))
      (seq k : ℂ) :=
    hpow.mul hcos
  have h1s_ne : (1 - (seq k : ℂ)) ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hball)
  have hg_val : (-2 * (1 - (seq k : ℂ))) * Complex.cos (Complex.log (1 - (seq k : ℂ))) +
      (1 - (seq k : ℂ)) ^ 2 *
        (-Complex.sin (Complex.log (1 - (seq k : ℂ))) * (-(1 - (seq k : ℂ))⁻¹)) = 0 := by
    have hlog_eq : Complex.log (1 - (seq k : ℂ)) = (Real.log (1 - seq k) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log (by linarith)]
    rw [hlog_eq, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hmul : (1 - (seq k : ℂ)) ^ 2 *
        (-(Real.sin (Real.log (1 - seq k)) : ℂ) * (-(1 - (seq k : ℂ))⁻¹)) =
        (1 - (seq k : ℂ)) * (Real.sin (Real.log (1 - seq k)) : ℂ) := by
      field_simp [h1s_ne]
    rw [hmul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    have hzero : -(1 - seq k) * h (seq k) = 0 := by rw [hseq_root k, mul_zero]
    have hcast : ((-(1 - seq k) * h (seq k) : ℝ) : ℂ) = 0 := by rw [hzero, Complex.ofReal_zero]
    dsimp only [h] at hcast
    push_cast at hcast ⊢
    linear_combination hcast
  rw [mem_criticalSet_iff]
  exact ⟨hball, fderiv_re_eq_zero_of_hasDerivAt_zero (hg_val ▸ hg_deriv) (EventuallyEq.of_eq rfl)⟩

end IsoZeroCounterexample

section CuCounterexamples

/-- For the constant function `0` on `ball (0 : ℂ) 1`, every boundary point is a local max on
`closedBall (0 : ℂ) 1`. -/
theorem boundaryLocalMaxSet_const_ball :
    boundaryLocalMaxSet (fun _ : ℂ ↦ (0 : ℝ)) (ball (0 : ℂ) 1) = sphere (0 : ℂ) 1 := by
  ext z
  simp only [mem_boundaryLocalMaxSet_iff, frontier_ball (0 : ℂ) one_ne_zero,
    closure_ball (0 : ℂ) one_ne_zero]
  refine ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, ?_⟩⟩
  rw [IsLocalMaxOn, IsMaxFilter]
  exact Eventually.of_forall fun _ ↦ le_rfl

/-- For the constant function `0` on `ball (0 : ℂ) 1`, every boundary point is a local min on
`closedBall (0 : ℂ) 1`. -/
theorem boundaryLocalMinSet_const_ball :
    boundaryLocalMinSet (fun _ : ℂ ↦ (0 : ℝ)) (ball (0 : ℂ) 1) = sphere (0 : ℂ) 1 := by
  ext z
  simp only [mem_boundaryLocalMinSet_iff, frontier_ball (0 : ℂ) one_ne_zero,
    closure_ball (0 : ℂ) one_ne_zero]
  refine ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, ?_⟩⟩
  rw [IsLocalMinOn, IsMinFilter]
  exact Eventually.of_forall fun _ ↦ le_rfl

/-- **Counterexample (a) to literal `Theorem \ref{cu}` (missing non-constancy)**: `u = 0` on
`ball (0 : ℂ) 1` satisfies `IsJordanDomain`, `HarmonicOnNhd`, `ContDiff ℝ ⊤`, and connectedness
of both `boundaryLocalMaxSet` and `boundaryLocalMinSet`, yet `0 ∈ criticalSet u (ball 0 1)`. -/
theorem cu_const_counterexample :
    IsJordanDomain (ball (0 : ℂ) 1) ∧
    HarmonicOnNhd (fun _ : ℂ ↦ (0 : ℝ)) (ball (0 : ℂ) 1) ∧
    ContDiff ℝ ⊤ (fun _ : ℂ ↦ (0 : ℝ)) ∧
    IsConnected (boundaryLocalMaxSet (fun _ : ℂ ↦ (0 : ℝ)) (ball (0 : ℂ) 1)) ∧
    IsConnected (boundaryLocalMinSet (fun _ : ℂ ↦ (0 : ℝ)) (ball (0 : ℂ) 1)) ∧
    (0 : ℂ) ∈ criticalSet (fun _ : ℂ ↦ (0 : ℝ)) (ball (0 : ℂ) 1) := by
  have hsph : IsConnected (sphere (0 : ℂ) 1) :=
    isConnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) zero_le_one
  refine ⟨isJordanDomain_ball 0 one_pos, harmonicOnNhd_const 0, contDiff_const, ?_, ?_, ?_⟩
  · rw [boundaryLocalMaxSet_const_ball]; exact hsph
  · rw [boundaryLocalMinSet_const_ball]; exact hsph
  · simp [criticalSet_def]

/-- The open upper half-plane `{z : ℂ | 0 < z.im}`, a convex (hence simply connected) unbounded
domain. -/
def uhpDom : Set ℂ := {z : ℂ | 0 < z.im}

/-- Definitional unfolding of `uhpDom`. -/
theorem uhpDom_def : uhpDom = {z : ℂ | 0 < z.im} := by rfl

/-- Membership criterion for `uhpDom`. -/
@[simp]
theorem mem_uhpDom_iff {z : ℂ} : z ∈ uhpDom ↔ 0 < z.im := Iff.rfl

/-- Counterexample function on `uhpDom`: `u(z) = Re(-1 / (z + i) + z / 4)`. -/
noncomputable def uhpHarmonic (z : ℂ) : ℝ :=
  (-1 / (z + Complex.I) + z / 4).re

/-- Definitional unfolding of `uhpHarmonic`. -/
theorem uhpHarmonic_def (z : ℂ) :
    uhpHarmonic z = (-1 / (z + Complex.I) + z / 4).re := by rfl

theorem isOpen_uhpDom : IsOpen uhpDom :=
  isOpen_lt continuous_const Complex.continuous_im

theorem convex_uhpDom : Convex ℝ uhpDom :=
  convex_halfSpace_gt Complex.imLm.isLinear 0

theorem isConnected_uhpDom : IsConnected uhpDom :=
  ⟨⟨Complex.I, by simp⟩, convex_uhpDom.isPreconnected⟩

private lemma closure_uhpDom : closure uhpDom = {z : ℂ | 0 ≤ z.im} := by
  refine Subset.antisymm
    ((IsClosed.closure_subset_iff (isClosed_le continuous_const Complex.continuous_im)).mpr
      fun _ hz ↦ hz.le) ?_
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨z + ((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · simp only [mem_uhpDom_iff, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    exact add_pos_of_nonneg_of_pos hz (half_pos hε)
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hε).le, Complex.norm_I, mul_one]
    exact half_lt_self hε

private lemma frontier_uhpDom : frontier uhpDom = {z : ℂ | z.im = 0} := by
  rw [isOpen_uhpDom.frontier_eq, closure_uhpDom]
  ext z
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.mp h2) h1, fun h ↦ ⟨h.ge, not_lt.mpr h.le⟩⟩

private lemma add_I_ne_zero_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : z + Complex.I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  linarith

/-- `uhpHarmonic` is harmonic on `uhpDom`. -/
theorem harmonicOnNhd_uhpHarmonic : HarmonicOnNhd uhpHarmonic uhpDom := by
  intro z hz
  have hne : z + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg hz.le
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ -1 / (w + Complex.I)) z :=
    analyticAt_const.div (analyticAt_id.add analyticAt_const) hne
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ w / 4) z :=
    analyticAt_id.div analyticAt_const (by norm_num : (4 : ℂ) ≠ 0)
  exact (h1.add h2).harmonicAt_re

/-- `uhpHarmonic` is `C^∞` on `closure uhpDom`. -/
theorem contDiffOn_uhpHarmonic : ContDiffOn ℝ ⊤ uhpHarmonic (closure uhpDom) := by
  intro z hz
  rw [closure_uhpDom] at hz
  have hne : z + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg hz
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ -1 / (w + Complex.I)) z :=
    analyticAt_const.div (analyticAt_id.add analyticAt_const) hne
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ w / 4) z :=
    analyticAt_id.div analyticAt_const (by norm_num : (4 : ℂ) ≠ 0)
  exact (Complex.reCLM.contDiff.contDiffAt.comp z
    ((h1.add h2).contDiffAt.restrict_scalars ℝ)).contDiffWithinAt

private lemma uhpHarmonic_formula {z : ℂ} (hz : z + Complex.I ≠ 0) :
    uhpHarmonic z = z.re * (1 / 4 - 1 / (z.re ^ 2 + (z.im + 1) ^ 2)) := by
  have hpos : z.re ^ 2 + (z.im + 1) ^ 2 ≠ 0 := by
    intro h0
    have hre : z.re = 0 := by nlinarith
    have him : z.im + 1 = 0 := by nlinarith
    exact hz (Complex.ext (by simp [hre]) (by simp [him]))
  rw [uhpHarmonic_def, Complex.add_re, neg_div, Complex.neg_re, Complex.div_re, Complex.one_re,
    Complex.one_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
    Complex.normSq_apply]
  have hd : z.re / 4 = ((z / 4 : ℂ).re) := by simp
  rw [← hd]
  have hns : (z + Complex.I).re * (z + Complex.I).re +
      (z + Complex.I).im * (z + Complex.I).im = z.re ^ 2 + (z.im + 1) ^ 2 := by
    simp [Complex.add_re, Complex.add_im]; ring
  rw [hns]
  field_simp [hpos]
  ring

/-- `uhpHarmonic` is non-constant on `uhpDom`. -/
theorem nonconstant_uhpHarmonic :
    ∃ z ∈ uhpDom, ∃ w ∈ uhpDom, uhpHarmonic z ≠ uhpHarmonic w := by
  refine ⟨Complex.I, by simp, 1 + Complex.I, by simp, ?_⟩
  rw [uhpHarmonic_formula (add_I_ne_zero_of_im_nonneg (by simp)),
    uhpHarmonic_formula (add_I_ne_zero_of_im_nonneg (by simp))]
  norm_num

/-- `I` is an interior critical point of `uhpHarmonic` on `uhpDom`. -/
theorem mem_criticalSet_uhpHarmonic : Complex.I ∈ criticalSet uhpHarmonic uhpDom := by
  rw [mem_criticalSet_iff]
  refine ⟨by simp, ?_⟩
  have hd1 : HasDerivAt (fun w : ℂ ↦ -1 / (w + Complex.I)) (1 / (Complex.I + Complex.I) ^ 2)
      Complex.I := by
    have h := ((hasDerivAt_id Complex.I).add_const Complex.I).inv
      (add_I_ne_zero_of_im_nonneg (by simp))
    convert h.neg using 1
    · ext w; simp [neg_div]
    · simp [neg_div]
  have hd2 : HasDerivAt (fun w : ℂ ↦ w / 4) (1 / 4) Complex.I := by
    simpa using (hasDerivAt_id Complex.I).div_const (4 : ℂ)
  have hd : HasDerivAt (fun w : ℂ ↦ -1 / (w + Complex.I) + w / 4) 0 Complex.I := by
    convert hd1.add hd2 using 1
    have hsq : (Complex.I + Complex.I) ^ 2 = -4 := by ring_nf; simp [Complex.I_sq]
    rw [hsq]; norm_num
  exact fderiv_re_eq_zero_of_hasDerivAt_zero hd (EventuallyEq.of_eq rfl)

/-- Positive boundary extremum coordinate `√(2√3 - 3)` for `uhpHarmonic`. -/
noncomputable def uhpCritX : ℝ := Real.sqrt (2 * Real.sqrt 3 - 3)

/-- Definitional unfolding of `uhpCritX`. -/
theorem uhpCritX_def : uhpCritX = Real.sqrt (2 * Real.sqrt 3 - 3) := by rfl

private lemma uhpCritX_pos : 0 < uhpCritX := by
  refine Real.sqrt_pos.mpr ?_
  have h3 : (3 : ℝ) < 2 * Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  linarith

private lemma uhpCritX_sq : uhpCritX ^ 2 = 2 * Real.sqrt 3 - 3 :=
  Real.sq_sqrt (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3])

private lemma uhpCritPoly_sign (x : ℝ) :
    x ^ 4 + 6 * x ^ 2 - 3 = (x ^ 2 - uhpCritX ^ 2) * (x ^ 2 + 3 + 2 * Real.sqrt 3) := by
  rw [uhpCritX_sq]
  have hsq : (2 * Real.sqrt 3) ^ 2 = 12 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  nlinarith

private lemma uhpLine_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * (1 / 4 - 1 / (t ^ 2 + 1)))
      ((x ^ 4 + 6 * x ^ 2 - 3) / (4 * (x ^ 2 + 1) ^ 2)) x := by
  have hpos : x ^ 2 + 1 ≠ 0 := by positivity
  have hden : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1)⁻¹) (-(2 * x) / (x ^ 2 + 1) ^ 2) x := by
    convert ((hasDerivAt_pow 2 x).add_const 1).inv hpos using 1; ring
  have hd : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) / 4 - 1 / (t ^ 2 + 1))
      (2 * x / (x ^ 2 + 1) ^ 2) x := by
    convert (hasDerivAt_const x ((1 : ℝ) / 4)).sub hden using 1
    · ext t; simp [one_div]
    · ring
  convert (hasDerivAt_id x).mul hd using 1
  · ext t; rfl
  · simp only [id_eq]; field_simp [hpos]; ring

/-- `boundaryLocalMaxSet uhpHarmonic uhpDom` is a single point `{-uhpCritX}` (connected). -/
theorem boundaryLocalMaxSet_uhpHarmonic :
    boundaryLocalMaxSet uhpHarmonic uhpDom = {(-uhpCritX : ℂ)} := by
  let φ : ℝ → ℝ := fun t ↦ t * (1 / 4 - 1 / (t ^ 2 + 1))
  have hmax_le (x : ℝ) (hx : x ≤ 0) : φ x ≤ φ (-uhpCritX) := by
    have h_inc : MonotoneOn φ (Iic (-uhpCritX)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic _)
        (fun t _ ↦ (uhpLine_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (uhpLine_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [(uhpLine_deriv t).deriv, uhpCritPoly_sign]
      rw [interior_Iic] at ht
      have hneg : uhpCritX < -t := by linarith [show t < -uhpCritX from ht]
      have hsq : uhpCritX ^ 2 < t ^ 2 := by nlinarith [uhpCritX_pos]
      have hpos3 : 0 < t ^ 2 + 3 + 2 * Real.sqrt 3 := by positivity [Real.sqrt_nonneg 3]
      exact div_nonneg (mul_nonneg (by linarith) hpos3.le) (by positivity)
    have h_dec : AntitoneOn φ (Icc (-uhpCritX) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t _ ↦ (uhpLine_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (uhpLine_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [(uhpLine_deriv t).deriv, uhpCritPoly_sign]
      rw [interior_Icc] at ht
      have hsq : t ^ 2 < uhpCritX ^ 2 := by nlinarith [ht.1, ht.2, uhpCritX_pos]
      have hpos3 : 0 < t ^ 2 + 3 + 2 * Real.sqrt 3 := by positivity [Real.sqrt_nonneg 3]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos3.le)
        (by positivity)
    by_cases hle : x ≤ -uhpCritX
    · exact h_inc hle (le_refl _) hle
    · have hx_ge : -uhpCritX ≤ x := (not_le.mp hle).le
      exact h_dec ⟨le_rfl, neg_nonpos.mpr uhpCritX_pos.le⟩ ⟨hx_ge, hx⟩ hx_ge
  ext z
  simp only [mem_boundaryLocalMaxSet_iff, frontier_uhpDom, closure_uhpDom, Set.mem_ofPred_eq,
    mem_singleton_iff]
  constructor
  · rintro ⟨hz_im, hz_max⟩
    have hline : IsLocalMax (fun t : ℝ ↦ uhpHarmonic (t : ℂ)) z.re := by
      have hz_eq : (z.re : ℂ) = z := Complex.ext rfl hz_im.symm
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        at hz_max
      obtain ⟨δ, hδ, hball⟩ := hz_max
      rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff]
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      have hball' : (t : ℂ) ∈ ball z δ := by
        rw [mem_ball, dist_eq_norm, ← hz_eq, ← Complex.ofReal_sub, Complex.norm_real]
        exact ht
      simpa [hz_eq] using hball hball' (by simp)
    have heq_φ : (fun t : ℝ ↦ uhpHarmonic (t : ℂ)) = φ := by
      ext t
      rw [uhpHarmonic_formula (add_I_ne_zero_of_im_nonneg (by simp))]
      simp [φ]
    have hd0 : (z.re ^ 4 + 6 * z.re ^ 2 - 3) / (4 * (z.re ^ 2 + 1) ^ 2) = 0 := by
      rw [← (uhpLine_deriv z.re).deriv]
      exact (heq_φ ▸ hline).deriv_eq_zero
    have hpoly0 : z.re ^ 4 + 6 * z.re ^ 2 - 3 = 0 :=
      (div_eq_zero_iff.mp hd0).resolve_right (by positivity)
    rw [uhpCritPoly_sign] at hpoly0
    have hpos3 : z.re ^ 2 + 3 + 2 * Real.sqrt 3 ≠ 0 := by positivity [Real.sqrt_nonneg 3]
    have hsq : z.re ^ 2 = uhpCritX ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hpoly0).resolve_right hpos3)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos_x | hneg_x
    · exfalso
      have hz_eq : z = (uhpCritX : ℂ) := Complex.ext hpos_x hz_im
      rw [hz_eq, IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        at hz_max
      obtain ⟨δ, hδ, hball⟩ := hz_max
      let y : ℝ := min (δ / 2) 1
      have hy_pos : 0 < y := lt_min (half_pos hδ) one_pos
      have hy_ball : (uhpCritX : ℂ) + (y : ℂ) * Complex.I ∈ ball (uhpCritX : ℂ) δ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hy_pos.le, Complex.norm_I, mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hy_cl : 0 ≤ ((uhpCritX : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy_pos.le]
      have hle := hball hy_ball hy_cl
      rw [uhpHarmonic_formula (add_I_ne_zero_of_im_nonneg hy_cl),
        uhpHarmonic_formula (add_I_ne_zero_of_im_nonneg (by simp : (0 : ℝ) ≤ (uhpCritX : ℂ).im))]
        at hle
      have hre_pt : ((uhpCritX : ℂ) + (y : ℂ) * Complex.I).re = uhpCritX := by simp
      have him_pt : ((uhpCritX : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      have hre_0 : (uhpCritX : ℂ).re = uhpCritX := rfl
      have him_0 : (uhpCritX : ℂ).im = 0 := rfl
      rw [hre_pt, him_pt, hre_0, him_0, zero_add, one_pow] at hle
      have hden_lt : uhpCritX ^ 2 + 1 < uhpCritX ^ 2 + (y + 1) ^ 2 := by nlinarith
      have hdiv_lt : 1 / (uhpCritX ^ 2 + (y + 1) ^ 2) < 1 / (uhpCritX ^ 2 + 1) :=
        one_div_lt_one_div_of_lt (by positivity) hden_lt
      nlinarith [uhpCritX_pos]
    · exact Complex.ext hneg_x (by simpa using hz_im)
  · rintro rfl
    refine ⟨by simp, ?_⟩
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨uhpCritX, uhpCritX_pos, fun w hw_ball hw_im ↦ ?_⟩
    have hw_neg : w.re < 0 := by
      have hnorm : ‖w - (-uhpCritX : ℂ)‖ < uhpCritX := by simpa [dist_eq_norm] using hw_ball
      have hre : |w.re - (-uhpCritX)| < uhpCritX :=
        (Complex.abs_re_le_norm (w - (-uhpCritX : ℂ))).trans_lt hnorm
      linarith [(abs_lt.mp hre).2]
    have hw_im0 : 0 ≤ w.im := hw_im
    rw [uhpHarmonic_formula (add_I_ne_zero_of_im_nonneg hw_im0),
      uhpHarmonic_formula (add_I_ne_zero_of_im_nonneg (by simp : (0 : ℝ) ≤ (-uhpCritX : ℂ).im))]
    have hden_le : w.re ^ 2 + 1 ≤ w.re ^ 2 + (w.im + 1) ^ 2 := by nlinarith [hw_im0]
    have hdiv_le : 1 / (w.re ^ 2 + (w.im + 1) ^ 2) ≤ 1 / (w.re ^ 2 + 1) :=
      one_div_le_one_div_of_le (by positivity) hden_le
    have h1 : w.re * (1 / 4 - 1 / (w.re ^ 2 + (w.im + 1) ^ 2)) ≤ φ w.re := by
      dsimp only [φ]; nlinarith [hw_neg]
    have h2 : φ w.re ≤ φ (-uhpCritX) := hmax_le w.re hw_neg.le
    simpa [φ] using h1.trans h2

private lemma uhpHarmonic_neg_re_eq (z : ℂ) (hz : z + Complex.I ≠ 0) :
    uhpHarmonic (-z.re + z.im * Complex.I) = -uhpHarmonic z := by
  have hne' : (-z.re + z.im * Complex.I) + Complex.I ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, mul_zero, Complex.I_im, sub_zero, add_zero,
      Complex.zero_re, Complex.add_im, Complex.neg_im, Complex.mul_im,
      mul_one, Complex.zero_im] at hre him
    have hz_re : z.re = 0 := by linarith
    have hz_im : z.im + 1 = 0 := by linarith
    exact hz (Complex.ext (by simp [hz_re]) (by simp; linarith))
  rw [uhpHarmonic_formula hne', uhpHarmonic_formula hz]
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, mul_zero, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.neg_im,
    Complex.mul_im, mul_one]
  ring

/-- `boundaryLocalMinSet uhpHarmonic uhpDom` is a single point `{uhpCritX}` (connected). -/
theorem boundaryLocalMinSet_uhpHarmonic :
    boundaryLocalMinSet uhpHarmonic uhpDom = {(uhpCritX : ℂ)} := by
  let σ : ℂ → ℂ := fun z ↦ -(z.re : ℂ) + (z.im : ℂ) * Complex.I
  have hσ_cont : Continuous σ :=
    (Complex.continuous_ofReal.comp Complex.continuous_re).neg.add
      ((Complex.continuous_ofReal.comp Complex.continuous_im).mul continuous_const)
  have hσ_invol (z : ℂ) : σ (σ z) = z := by
    apply Complex.ext <;> simp [σ]
  have hσ_mem (z : ℂ) : z ∈ closure uhpDom ↔ σ z ∈ closure uhpDom := by
    simp [closure_uhpDom, σ]
  have hσ_fr (z : ℂ) : z ∈ frontier uhpDom ↔ σ z ∈ frontier uhpDom := by
    simp [frontier_uhpDom, σ]
  have hσ_val (z : ℂ) (hz : z ∈ closure uhpDom) : uhpHarmonic (σ z) = -uhpHarmonic z := by
    have hz_im : 0 ≤ z.im := by rw [closure_uhpDom] at hz; exact hz
    exact uhpHarmonic_neg_re_eq z (add_I_ne_zero_of_im_nonneg hz_im)
  have hσ_loc (z : ℂ) (hz : z ∈ frontier uhpDom) :
      IsLocalMinOn uhpHarmonic (closure uhpDom) z ↔
        IsLocalMaxOn uhpHarmonic (closure uhpDom) (σ z) := by
    have hcl : z ∈ closure uhpDom := frontier_subset_closure hz
    constructor
    · intro hmin
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
      have h_ev : ∀ᶠ u in 𝓝 z, u ∈ closure uhpDom → uhpHarmonic z ≤ uhpHarmonic u :=
        eventually_nhdsWithin_iff.mp hmin
      have hpull : ∀ᶠ w in 𝓝 (σ z), σ w ∈ closure uhpDom → uhpHarmonic z ≤ uhpHarmonic (σ w) :=
        (hσ_cont.continuousAt (x := σ z)).tendsto.eventually
          (by simpa only [hσ_invol] using h_ev)
      filter_upwards [hpull] with w hw hw_cl
      have hle := hw ((hσ_mem w).mp hw_cl)
      have h1 := hσ_val w hw_cl
      have h2 := hσ_val z hcl
      linarith
    · intro hmax
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
      have h_ev : ∀ᶠ u in 𝓝 (σ z), u ∈ closure uhpDom → uhpHarmonic u ≤ uhpHarmonic (σ z) :=
        eventually_nhdsWithin_iff.mp hmax
      have hpull : ∀ᶠ w in 𝓝 z, σ w ∈ closure uhpDom → uhpHarmonic (σ w) ≤ uhpHarmonic (σ z) :=
        (hσ_cont.continuousAt (x := z)).tendsto.eventually h_ev
      filter_upwards [hpull] with w hw hw_cl
      have hle := hw ((hσ_mem w).mp hw_cl)
      have h1 := hσ_val w hw_cl
      have h2 := hσ_val z hcl
      linarith
  ext z
  simp only [mem_boundaryLocalMinSet_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hz_fr, hz_min⟩
    have hmax : σ z ∈ boundaryLocalMaxSet uhpHarmonic uhpDom :=
      mem_boundaryLocalMaxSet_iff.mpr ⟨(hσ_fr z).mp hz_fr, (hσ_loc z hz_fr).mp hz_min⟩
    rw [boundaryLocalMaxSet_uhpHarmonic, mem_singleton_iff] at hmax
    calc z = σ (σ z) := (hσ_invol z).symm
      _ = σ (-uhpCritX : ℂ) := by rw [hmax]
      _ = (uhpCritX : ℂ) := by apply Complex.ext <;> simp [σ]
  · rintro rfl
    have hfr : (uhpCritX : ℂ) ∈ frontier uhpDom := by simp [frontier_uhpDom]
    have hσ_eq : σ (uhpCritX : ℂ) = (-uhpCritX : ℂ) := by apply Complex.ext <;> simp [σ]
    have hmax : σ (uhpCritX : ℂ) ∈ boundaryLocalMaxSet uhpHarmonic uhpDom := by
      rw [hσ_eq, boundaryLocalMaxSet_uhpHarmonic]
      rfl
    exact ⟨hfr, (hσ_loc _ hfr).mpr (mem_boundaryLocalMaxSet_iff.mp hmax).2⟩

/-- **Counterexample (b) to literal `Theorem \ref{cu}` (missing continuity on `closure Ω`)**:
Cayley pullback of `uhpHarmonic` to the bounded convex Jordan domain `ball (0 : ℂ) 1`. -/
noncomputable def cayleyHarmonic (w : ℂ) : ℝ :=
  if w = 1 then 0 else (Complex.I * (1 - w) / 2 + Complex.I * (1 + w) / (4 * (1 - w))).re

/-- Definitional unfolding of `cayleyHarmonic`. -/
theorem cayleyHarmonic_def (w : ℂ) :
    cayleyHarmonic w =
      if w = 1 then 0
      else (Complex.I * (1 - w) / 2 + Complex.I * (1 + w) / (4 * (1 - w))).re := by rfl

private noncomputable def cayleyMap (w : ℂ) : ℂ := Complex.I * (1 + w) / (1 - w)

/-- Inverse Cayley transform `z ↦ (z - i) / (z + i)` from the upper half-plane to the disk. -/
noncomputable def cayleyInv (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)

/-- Definitional unfolding of `cayleyInv`. -/
theorem cayleyInv_def (z : ℂ) : cayleyInv z = (z - Complex.I) / (z + Complex.I) := by rfl

private lemma cayleyMap_im_eq {w : ℂ} (hw : w ≠ 1) :
    (cayleyMap w).im = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  have hnw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hn1w : ‖1 - w‖ ^ 2 = (1 - w.re) ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [cayleyMap, Complex.div_im, hnw, hn1w, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im,
    zero_mul, one_mul, zero_add]
  have hd : (1 - w.re) * (1 - w.re) + -w.im * -w.im ≠ 0 := by
    intro h0
    have hr : 1 - w.re = 0 := by nlinarith
    have hi : -w.im = 0 := by nlinarith
    exact hw (Complex.ext (by simp; linarith) (by simp; linarith))
  field_simp [hd]
  ring

private lemma cayleyHarmonic_eq_uhp {w : ℂ} (hw : w ≠ 1) :
    cayleyHarmonic w = uhpHarmonic (cayleyMap w) := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hadd : cayleyMap w + Complex.I = 2 * Complex.I / (1 - w) := by
    dsimp [cayleyMap]; field_simp [h1w]; ring
  have hval : -1 / (cayleyMap w + Complex.I) + cayleyMap w / 4 =
      Complex.I * (1 - w) / 2 + Complex.I * (1 + w) / (4 * (1 - w)) := by
    rw [hadd]
    dsimp [cayleyMap]
    field_simp [h1w, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  rw [cayleyHarmonic_def, ite_eq_right hw, uhpHarmonic_def, hval]

/-- `cayleyHarmonic` is harmonic on the open unit disk `ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_cayleyHarmonic :
    HarmonicOnNhd cayleyHarmonic (ball (0 : ℂ) 1) := by
  intro w hw
  have hne : w ≠ 1 := by
    intro h1; subst h1; simpa using mem_ball_zero_iff.mp hw
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hne.symm
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  have hana : AnalyticAt ℂ (fun u : ℂ ↦
      Complex.I * (1 - u) / 2 + Complex.I * (1 + u) / (4 * (1 - u))) w :=
    ((analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).div
      analyticAt_const two_ne_zero).add
      ((analyticAt_const.mul (analyticAt_const.add analyticAt_id)).div
        (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)) (mul_ne_zero h4 h1w))
  have hev : (fun u : ℂ ↦ (Complex.I * (1 - u) / 2 +
      Complex.I * (1 + u) / (4 * (1 - u))).re) =ᶠ[𝓝 w] cayleyHarmonic := by
    filter_upwards [isOpen_ball.mem_nhds hw] with u hu
    have hu1 : u ≠ 1 := fun h1 ↦ by subst h1; simpa using mem_ball_zero_iff.mp hu
    rw [cayleyHarmonic_def, ite_eq_right hu1]
  exact (harmonicAt_congr_nhds hev).mp hana.harmonicAt_re

/-- `cayleyHarmonic` is smooth on `closedBall (0 : ℂ) 1 \ {1}`. -/
theorem contDiffOn_cayleyHarmonic_sdiff_one :
    ContDiffOn ℝ ⊤ cayleyHarmonic (closedBall (0 : ℂ) 1 \ {1}) := by
  intro w hw
  have hne : w ≠ 1 := hw.2
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hne.symm
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  have hana : AnalyticAt ℂ (fun u : ℂ ↦
      Complex.I * (1 - u) / 2 + Complex.I * (1 + u) / (4 * (1 - u))) w :=
    ((analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).div
      analyticAt_const two_ne_zero).add
      ((analyticAt_const.mul (analyticAt_const.add analyticAt_id)).div
        (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)) (mul_ne_zero h4 h1w))
  have hev : (fun u : ℂ ↦ (Complex.I * (1 - u) / 2 +
      Complex.I * (1 + u) / (4 * (1 - u))).re) =ᶠ[𝓝 w] cayleyHarmonic := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hne] with u hu
    have hu' : u ≠ 1 := hu
    rw [cayleyHarmonic_def, ite_eq_right hu']
  have hcd : ContDiffAt ℝ ⊤ (fun u : ℂ ↦
      (Complex.I * (1 - u) / 2 + Complex.I * (1 + u) / (4 * (1 - u))).re) w :=
    Complex.reCLM.contDiff.contDiffAt.comp w (hana.contDiffAt.restrict_scalars ℝ)
  exact (hcd.congr_of_eventuallyEq hev.symm).contDiffWithinAt

/-- `cayleyHarmonic` is non-constant on `ball (0 : ℂ) 1`. -/
theorem nonconstant_cayleyHarmonic :
    ∃ z ∈ ball (0 : ℂ) 1, ∃ w ∈ ball (0 : ℂ) 1,
      cayleyHarmonic z ≠ cayleyHarmonic w := by
  refine ⟨0, mem_ball_self one_pos, Complex.I / 2, by norm_num [Complex.norm_I], ?_⟩
  rw [cayleyHarmonic_def, ite_eq_right zero_ne_one]
  have h0 : (Complex.I * (1 - 0) / 2 + Complex.I * (1 + 0) / (4 * (1 - 0))).re = 0 := by simp
  have hne : (Complex.I / 2 : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hmap : cayleyMap (Complex.I / 2) = (-4 / 5 : ℝ) + (3 / 5 : ℝ) * Complex.I := by
    have h1w : 1 - (Complex.I / 2 : ℂ) ≠ 0 := sub_ne_zero.mpr hne.symm
    dsimp [cayleyMap]
    rw [div_eq_iff h1w]
    apply Complex.ext <;> simp <;> norm_num
  have hne_I : cayleyMap (Complex.I / 2) + Complex.I ≠ 0 := by
    rw [hmap]
    apply add_I_ne_zero_of_im_nonneg
    simp; norm_num
  rw [h0, cayleyHarmonic_eq_uhp hne, uhpHarmonic_formula hne_I, hmap]
  simp
  norm_num

/-- `0` is an interior critical point of `cayleyHarmonic` on `ball (0 : ℂ) 1`. -/
theorem mem_criticalSet_cayleyHarmonic : (0 : ℂ) ∈ criticalSet cayleyHarmonic (ball (0 : ℂ) 1) := by
  rw [mem_criticalSet_iff]
  refine ⟨mem_ball_self one_pos, ?_⟩
  have h1sub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) 0 := by
    have h := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (0 : ℂ))
    simpa [Pi.sub_def] using h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd1 : HasDerivAt (fun w : ℂ ↦ Complex.I * (1 - w) / 2) (-Complex.I / 2) 0 := by
    convert (h1sub.const_mul Complex.I).div_const (2 : ℂ) using 1
    ring
  have hd2 : HasDerivAt (fun w : ℂ ↦ Complex.I * (1 + w) / (4 * (1 - w))) (Complex.I / 2) 0 := by
    have hnum : HasDerivAt (fun w : ℂ ↦ Complex.I * (1 + w)) Complex.I 0 := by
      have h1 := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).add (hasDerivAt_id (0 : ℂ))
      convert h1.const_mul Complex.I using 1 <;> simp
    have hden : HasDerivAt (fun w : ℂ ↦ 4 * (1 - w)) (-4) 0 := by
      convert h1sub.const_mul (4 : ℂ) using 1
      ring
    convert hnum.div hden (by norm_num) using 1
    simp; ring
  have hd : HasDerivAt (fun w : ℂ ↦
      Complex.I * (1 - w) / 2 + Complex.I * (1 + w) / (4 * (1 - w))) 0 0 := by
    convert hd1.add hd2 using 1; ring
  have hev : (fun u : ℂ ↦ (Complex.I * (1 - u) / 2 +
      Complex.I * (1 + u) / (4 * (1 - u))).re) =ᶠ[𝓝 0] cayleyHarmonic := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with u hu
    have hu1 : u ≠ 1 := fun h1 ↦ by subst h1; simpa using mem_ball_zero_iff.mp hu
    rw [cayleyHarmonic_def, ite_eq_right hu1]
  exact fderiv_re_eq_zero_of_hasDerivAt_zero hd hev

private lemma one_not_localMax_cayley :
    ¬ IsLocalMaxOn cayleyHarmonic (closedBall (0 : ℂ) 1) 1 := by
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  rintro ⟨δ, hδ, hball⟩
  let ε : ℝ := min (δ / 4) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  let w : ℂ := ((1 - ε : ℝ) : ℂ) - (ε : ℂ) * Complex.I
  have hw_ball : w ∈ ball (1 : ℂ) δ := by
    rw [mem_ball, dist_eq_norm]
    have hw_sub : w - 1 = ((-ε : ℝ) : ℂ) - (ε : ℂ) * Complex.I := by dsimp [w]; push_cast; ring
    rw [hw_sub]
    calc ‖((-ε : ℝ) : ℂ) - (ε : ℂ) * Complex.I‖
        ≤ ‖((-ε : ℝ) : ℂ)‖ + ‖(ε : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ = 2 * ε := by
        rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg hε_pos.le, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg hε_pos.le]; ring
      _ ≤ 2 * (δ / 4) := by linarith [min_le_left (δ / 4) (1 / 4)]
      _ < δ := by linarith
  have hw_cb : w ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg w), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    refine Real.sqrt_le_one.mpr ?_
    have hw_re : w.re = 1 - ε := by simp [w]
    have hw_im : w.im = -ε := by simp [w]
    rw [hw_re, hw_im]
    have hε_lt : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    nlinarith
  have hw_ne : w ≠ 1 := by
    intro h1
    have him := congrArg Complex.im h1
    dsimp [w] at him; simp at him; linarith
  have hle := hball hw_ball hw_cb
  have h1eq : cayleyHarmonic 1 = 0 := by rw [cayleyHarmonic_def, ite_eq_left rfl]
  rw [h1eq, cayleyHarmonic_eq_uhp hw_ne] at hle
  have hcm : cayleyMap w = ((1 / ε : ℝ) : ℂ) + ((1 / ε - 1 : ℝ) : ℂ) * Complex.I := by
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne.symm
    dsimp [cayleyMap]
    rw [div_eq_iff h1w]
    dsimp [w]
    apply Complex.ext <;> simp <;> field_simp [hε_pos.ne']; ring
  have hne_I : cayleyMap w + Complex.I ≠ 0 := by
    rw [hcm]; apply add_I_ne_zero_of_im_nonneg
    have hε_le : ε ≤ 1 / 4 := min_le_right _ _
    have h1e : 1 ≤ 1 / ε := (one_le_div hε_pos).mpr (by linarith)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    linarith
  rw [uhpHarmonic_formula hne_I, hcm] at hle
  have hre : (((1 / ε : ℝ) : ℂ) + ((1 / ε - 1 : ℝ) : ℂ) * Complex.I).re = 1 / ε := by simp
  have him : (((1 / ε : ℝ) : ℂ) + ((1 / ε - 1 : ℝ) : ℂ) * Complex.I).im = 1 / ε - 1 := by simp
  rw [hre, him] at hle
  have h_eq : (1 / ε) * (1 / 4 - 1 / ((1 / ε) ^ 2 + (1 / ε - 1 + 1) ^ 2)) =
      (1 - 2 * ε ^ 2) / (4 * ε) := by
    field_simp [hε_pos.ne']; ring
  rw [h_eq] at hle
  have hε_le : ε ≤ 1 / 4 := min_le_right _ _
  have hpos : 0 < 1 - 2 * ε ^ 2 := by nlinarith
  have hfrac : 0 < (1 - 2 * ε ^ 2) / (4 * ε) := div_pos hpos (by positivity)
  linarith

private lemma one_not_localMin_cayley :
    ¬ IsLocalMinOn cayleyHarmonic (closedBall (0 : ℂ) 1) 1 := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  rintro ⟨δ, hδ, hball⟩
  let ε : ℝ := min (δ / 4) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  let w : ℂ := ((1 - ε : ℝ) : ℂ) + (ε : ℂ) * Complex.I
  have hw_ball : w ∈ ball (1 : ℂ) δ := by
    rw [mem_ball, dist_eq_norm]
    have hw_sub : w - 1 = ((-ε : ℝ) : ℂ) + (ε : ℂ) * Complex.I := by dsimp [w]; push_cast; ring
    rw [hw_sub]
    calc ‖((-ε : ℝ) : ℂ) + (ε : ℂ) * Complex.I‖
        ≤ ‖((-ε : ℝ) : ℂ)‖ + ‖(ε : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 2 * ε := by
        rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg hε_pos.le, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg hε_pos.le]; ring
      _ ≤ 2 * (δ / 4) := by linarith [min_le_left (δ / 4) (1 / 4)]
      _ < δ := by linarith
  have hw_cb : w ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg w), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    refine Real.sqrt_le_one.mpr ?_
    have hw_re : w.re = 1 - ε := by simp [w]
    have hw_im : w.im = ε := by simp [w]
    rw [hw_re, hw_im]
    have hε_lt : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    nlinarith
  have hw_ne : w ≠ 1 := by
    intro h1
    have him := congrArg Complex.im h1
    dsimp [w] at him; simp at him; linarith
  have hge := hball hw_ball hw_cb
  have h1eq : cayleyHarmonic 1 = 0 := by rw [cayleyHarmonic_def, ite_eq_left rfl]
  rw [h1eq, cayleyHarmonic_eq_uhp hw_ne] at hge
  have hcm : cayleyMap w = ((-1 / ε : ℝ) : ℂ) + ((1 / ε - 1 : ℝ) : ℂ) * Complex.I := by
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne.symm
    dsimp [cayleyMap]
    rw [div_eq_iff h1w]
    dsimp [w]
    apply Complex.ext <;> simp <;> field_simp [hε_pos.ne']; ring
  have hne_I : cayleyMap w + Complex.I ≠ 0 := by
    rw [hcm]; apply add_I_ne_zero_of_im_nonneg
    have hε_le : ε ≤ 1 / 4 := min_le_right _ _
    have h1e : 1 ≤ 1 / ε := (one_le_div hε_pos).mpr (by linarith)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    linarith
  rw [uhpHarmonic_formula hne_I, hcm] at hge
  have hre : (((-1 / ε : ℝ) : ℂ) + ((1 / ε - 1 : ℝ) : ℂ) * Complex.I).re = -1 / ε := by simp
  have him : (((-1 / ε : ℝ) : ℂ) + ((1 / ε - 1 : ℝ) : ℂ) * Complex.I).im = 1 / ε - 1 := by simp
  rw [hre, him] at hge
  have h_eq : (-1 / ε) * (1 / 4 - 1 / ((-1 / ε) ^ 2 + (1 / ε - 1 + 1) ^ 2)) =
      -(1 - 2 * ε ^ 2) / (4 * ε) := by
    field_simp [hε_pos.ne']; ring
  rw [h_eq, neg_div] at hge
  have hε_le : ε ≤ 1 / 4 := min_le_right _ _
  have hpos : 0 < 1 - 2 * ε ^ 2 := by nlinarith
  have hfrac : 0 < (1 - 2 * ε ^ 2) / (4 * ε) := div_pos hpos (by positivity)
  linarith

private lemma cayley_transfer_extr {w : ℂ} (hw_sph : w ∈ sphere (0 : ℂ) 1) (hw_ne : w ≠ 1) :
    (IsLocalMaxOn cayleyHarmonic (closedBall (0 : ℂ) 1) w ↔
      IsLocalMaxOn uhpHarmonic (closure uhpDom) (cayleyMap w)) ∧
    (IsLocalMinOn cayleyHarmonic (closedBall (0 : ℂ) 1) w ↔
      IsLocalMinOn uhpHarmonic (closure uhpDom) (cayleyMap w)) := by
  have hmap_cl : ∀ u ∈ closedBall (0 : ℂ) 1 \ {1}, cayleyMap u ∈ closure uhpDom := fun u hu ↦ by
    rw [closure_uhpDom, Set.mem_ofPred_eq, cayleyMap_im_eq hu.2]
    exact div_nonneg (sub_nonneg.mpr (sq_le_one_iff₀ (norm_nonneg u) |>.mpr
      (mem_closedBall_zero_iff.mp hu.1))) (sq_nonneg _)
  have hinv_ne : ∀ z ∈ closure uhpDom, z + Complex.I ≠ 0 := fun z hz ↦ by
    have him : 0 ≤ z.im := by rw [closure_uhpDom] at hz; exact hz
    exact add_I_ne_zero_of_im_nonneg him
  have hinv_cb : ∀ z ∈ closure uhpDom, cayleyInv z ∈ closedBall (0 : ℂ) 1 \ {1} := fun z hz ↦ by
    have hne : z + Complex.I ≠ 0 := hinv_ne z hz
    have him : 0 ≤ z.im := by rw [closure_uhpDom] at hz; exact hz
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, cayleyInv, norm_div]
      refine div_le_one_of_le₀ ?_ (norm_nonneg _)
      rw [← Real.sqrt_sq (norm_nonneg (z - Complex.I)),
        ← Real.sqrt_sq (norm_nonneg (z + Complex.I)),
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      refine Real.sqrt_le_sqrt ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im, sub_zero, add_zero]
      nlinarith
    · intro h1
      rw [mem_singleton_iff, cayleyInv, div_eq_one_iff_eq hne] at h1
      have him2 := congrArg Complex.im h1
      simp at him2
      linarith
  have hleft : ∀ u ≠ 1, cayleyInv (cayleyMap u) = u := fun u hu ↦ by
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
    have hadd : cayleyMap u + Complex.I = 2 * Complex.I / (1 - u) := by
      dsimp [cayleyMap]; field_simp [h1u]; ring
    dsimp [cayleyInv]; rw [hadd]; dsimp [cayleyMap]
    field_simp [h1u, Complex.I_ne_zero]; ring
  have hright : ∀ z ∈ closure uhpDom, cayleyMap (cayleyInv z) = z := fun z hz ↦ by
    have hne : z + Complex.I ≠ 0 := hinv_ne z hz
    dsimp [cayleyMap, cayleyInv]
    field_simp [hne, Complex.I_ne_zero]; ring
  have hmap_cont : ContinuousOn cayleyMap (compl {1}) :=
    (continuous_const.mul (continuous_const.add continuous_id)).continuousOn.div
      (continuous_const.sub continuous_id).continuousOn fun _ hu ↦ sub_ne_zero.mpr (Ne.symm hu)
  have hinv_cont : ContinuousOn cayleyInv (closure uhpDom) :=
    (continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.add continuous_const).continuousOn hinv_ne
  have hmap_at : ContinuousAt cayleyMap w :=
    hmap_cont.continuousAt (isOpen_compl_singleton.mem_nhds hw_ne)
  have hinv_at : ContinuousWithinAt cayleyInv (closure uhpDom) (cayleyMap w) :=
    hinv_cont _ (hmap_cl w ⟨sphere_subset_closedBall hw_sph, hw_ne⟩)
  constructor
  · constructor
    · intro hmax
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax ⊢
      have hlim : Tendsto cayleyInv (𝓝[closure uhpDom] cayleyMap w) (𝓝 w) := by
        simpa [hleft w hw_ne] using hinv_at.tendsto
      have hpull : ∀ᶠ z in 𝓝[closure uhpDom] cayleyMap w,
          cayleyInv z ∈ closedBall (0 : ℂ) 1 → cayleyHarmonic (cayleyInv z) ≤ cayleyHarmonic w :=
        hlim.eventually hmax
      rw [eventually_nhdsWithin_iff] at hpull
      filter_upwards [hpull] with z hz hzc
      have hcb := hinv_cb z hzc
      have hle := hz hzc hcb.1
      rwa [cayleyHarmonic_eq_uhp hcb.2, hright z hzc, cayleyHarmonic_eq_uhp hw_ne] at hle
    · intro hmax
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax ⊢
      have h_u1 : ∀ᶠ u in 𝓝 w, u ≠ 1 := isOpen_compl_singleton.mem_nhds hw_ne
      have h_map : ∀ᶠ u in 𝓝 w, cayleyMap u ∈ closure uhpDom →
          uhpHarmonic (cayleyMap u) ≤ uhpHarmonic (cayleyMap w) :=
        hmap_at.tendsto.eventually hmax
      filter_upwards [h_u1, h_map] with u hu1 hu hucb
      have hle := hu (hmap_cl u ⟨hucb, hu1⟩)
      rwa [← cayleyHarmonic_eq_uhp hu1, ← cayleyHarmonic_eq_uhp hw_ne] at hle
  · constructor
    · intro hmin
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
      have hlim : Tendsto cayleyInv (𝓝[closure uhpDom] cayleyMap w) (𝓝 w) := by
        simpa [hleft w hw_ne] using hinv_at.tendsto
      have hpull : ∀ᶠ z in 𝓝[closure uhpDom] cayleyMap w,
          cayleyInv z ∈ closedBall (0 : ℂ) 1 → cayleyHarmonic w ≤ cayleyHarmonic (cayleyInv z) :=
        hlim.eventually hmin
      rw [eventually_nhdsWithin_iff] at hpull
      filter_upwards [hpull] with z hz hzc
      have hcb := hinv_cb z hzc
      have hle := hz hzc hcb.1
      rwa [cayleyHarmonic_eq_uhp hcb.2, hright z hzc, cayleyHarmonic_eq_uhp hw_ne] at hle
    · intro hmin
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
      have h_u1 : ∀ᶠ u in 𝓝 w, u ≠ 1 := isOpen_compl_singleton.mem_nhds hw_ne
      have h_map : ∀ᶠ u in 𝓝 w, cayleyMap u ∈ closure uhpDom →
          uhpHarmonic (cayleyMap w) ≤ uhpHarmonic (cayleyMap u) :=
        hmap_at.tendsto.eventually hmin
      filter_upwards [h_u1, h_map] with u hu1 hu hucb
      have hle := hu (hmap_cl u ⟨hucb, hu1⟩)
      rwa [← cayleyHarmonic_eq_uhp hu1, ← cayleyHarmonic_eq_uhp hw_ne] at hle

/-- `boundaryLocalMaxSet cayleyHarmonic (ball (0 : ℂ) 1)` is a singleton (hence connected). -/
theorem boundaryLocalMaxSet_cayleyHarmonic :
    boundaryLocalMaxSet cayleyHarmonic (ball (0 : ℂ) 1) = {cayleyInv (-uhpCritX : ℂ)} := by
  ext w
  simp only [mem_boundaryLocalMaxSet_iff, frontier_ball (0 : ℂ) one_ne_zero,
    closure_ball (0 : ℂ) one_ne_zero, mem_singleton_iff]
  constructor
  · rintro ⟨hw_sph, hw_max⟩
    have hw_ne : w ≠ 1 := fun h1 ↦ one_not_localMax_cayley (h1 ▸ hw_max)
    have hmem : cayleyMap w ∈ boundaryLocalMaxSet uhpHarmonic uhpDom :=
      mem_boundaryLocalMaxSet_iff.mpr ⟨frontier_uhpDom ▸ (Set.mem_ofPred.mpr (by
        rw [cayleyMap_im_eq hw_ne, mem_sphere_zero_iff_norm.mp hw_sph]; norm_num)),
        (cayley_transfer_extr hw_sph hw_ne).1.mp hw_max⟩
    rw [boundaryLocalMaxSet_uhpHarmonic, mem_singleton_iff] at hmem
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne.symm
    have hadd : cayleyMap w + Complex.I = 2 * Complex.I / (1 - w) := by
      dsimp [cayleyMap]; field_simp [h1w]; ring
    rw [← hmem]
    dsimp [cayleyInv]; rw [hadd]; dsimp [cayleyMap]; field_simp [h1w, Complex.I_ne_zero]; ring
  · rintro rfl
    have hne_I : (-uhpCritX : ℂ) + Complex.I ≠ 0 :=
      add_I_ne_zero_of_im_nonneg (by simp)
    have hw_sph : cayleyInv (-uhpCritX : ℂ) ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, cayleyInv, norm_div]
      have hnorm : ‖(-uhpCritX : ℂ) - Complex.I‖ = ‖(-uhpCritX : ℂ) + Complex.I‖ := by
        rw [← Real.sqrt_sq (norm_nonneg ((-uhpCritX : ℂ) - Complex.I)),
          ← Real.sqrt_sq (norm_nonneg ((-uhpCritX : ℂ) + Complex.I)),
          ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
        simp
      rw [hnorm, div_self (norm_ne_zero_iff.mpr hne_I)]
    have hw_ne : cayleyInv (-uhpCritX : ℂ) ≠ 1 := by
      intro h1
      rw [cayleyInv, div_eq_one_iff_eq hne_I] at h1
      have him := congrArg Complex.im h1
      simp at him
      linarith
    have hmap_eq : cayleyMap (cayleyInv (-uhpCritX : ℂ)) = (-uhpCritX : ℂ) := by
      dsimp [cayleyMap, cayleyInv]; field_simp [hne_I, Complex.I_ne_zero]; ring
    refine ⟨hw_sph, (cayley_transfer_extr hw_sph hw_ne).1.mpr ?_⟩
    rw [hmap_eq]
    have hmem : (-uhpCritX : ℂ) ∈ boundaryLocalMaxSet uhpHarmonic uhpDom := by
      rw [boundaryLocalMaxSet_uhpHarmonic]
      rfl
    exact (mem_boundaryLocalMaxSet_iff.mp hmem).2

/-- `boundaryLocalMinSet cayleyHarmonic (ball (0 : ℂ) 1)` is a singleton (hence connected). -/
theorem boundaryLocalMinSet_cayleyHarmonic :
    boundaryLocalMinSet cayleyHarmonic (ball (0 : ℂ) 1) = {cayleyInv (uhpCritX : ℂ)} := by
  ext w
  simp only [mem_boundaryLocalMinSet_iff, frontier_ball (0 : ℂ) one_ne_zero,
    closure_ball (0 : ℂ) one_ne_zero, mem_singleton_iff]
  constructor
  · rintro ⟨hw_sph, hw_min⟩
    have hw_ne : w ≠ 1 := fun h1 ↦ one_not_localMin_cayley (h1 ▸ hw_min)
    have hmem : cayleyMap w ∈ boundaryLocalMinSet uhpHarmonic uhpDom :=
      mem_boundaryLocalMinSet_iff.mpr ⟨frontier_uhpDom ▸ (Set.mem_ofPred.mpr (by
        rw [cayleyMap_im_eq hw_ne, mem_sphere_zero_iff_norm.mp hw_sph]; norm_num)),
        (cayley_transfer_extr hw_sph hw_ne).2.mp hw_min⟩
    rw [boundaryLocalMinSet_uhpHarmonic, mem_singleton_iff] at hmem
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne.symm
    have hadd : cayleyMap w + Complex.I = 2 * Complex.I / (1 - w) := by
      dsimp [cayleyMap]; field_simp [h1w]; ring
    rw [← hmem]
    dsimp [cayleyInv]; rw [hadd]; dsimp [cayleyMap]; field_simp [h1w, Complex.I_ne_zero]; ring
  · rintro rfl
    have hne_I : (uhpCritX : ℂ) + Complex.I ≠ 0 :=
      add_I_ne_zero_of_im_nonneg (by simp)
    have hw_sph : cayleyInv (uhpCritX : ℂ) ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, cayleyInv, norm_div]
      have hnorm : ‖(uhpCritX : ℂ) - Complex.I‖ = ‖(uhpCritX : ℂ) + Complex.I‖ := by
        rw [← Real.sqrt_sq (norm_nonneg ((uhpCritX : ℂ) - Complex.I)),
          ← Real.sqrt_sq (norm_nonneg ((uhpCritX : ℂ) + Complex.I)),
          ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
        simp
      rw [hnorm, div_self (norm_ne_zero_iff.mpr hne_I)]
    have hw_ne : cayleyInv (uhpCritX : ℂ) ≠ 1 := by
      intro h1
      rw [cayleyInv, div_eq_one_iff_eq hne_I] at h1
      have him := congrArg Complex.im h1
      simp at him
      linarith
    have hmap_eq : cayleyMap (cayleyInv (uhpCritX : ℂ)) = (uhpCritX : ℂ) := by
      dsimp [cayleyMap, cayleyInv]; field_simp [hne_I, Complex.I_ne_zero]; ring
    refine ⟨hw_sph, (cayley_transfer_extr hw_sph hw_ne).2.mpr ?_⟩
    rw [hmap_eq]
    have hmem : (uhpCritX : ℂ) ∈ boundaryLocalMinSet uhpHarmonic uhpDom := by
      rw [boundaryLocalMinSet_uhpHarmonic]
      rfl
    exact (mem_boundaryLocalMinSet_iff.mp hmem).2

end CuCounterexamples

end Papers.arxiv_2204_09769

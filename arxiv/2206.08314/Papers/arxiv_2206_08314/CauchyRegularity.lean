module

public import Papers.arxiv_2206_08314.HardyLittlewood

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.Complex.Pompeiu.Disc.Basic
import TauCeti.Analysis.Complex.Pompeiu.Holder.Gain
import TauCeti.Analysis.Complex.Wirtinger.Holder
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.Topology.MetricSpace.Holder

/-!
# Cauchy–Green Regularity and Lemma 3.3 (`k = 0` Base Case)

This module establishes continuity, differentiability, and Hölder regularity for the Cauchy–Green
operator `T` and the singular Cauchy operator `^2 T` on disks `closedBall 0 R`, proving Lemma 3.3
of Yifei Pan's paper *On local existence of solutions for nonlinear systems of Cauchy-Riemann
operator of any order in the plane* (`arXiv:2206.08314v1`) under standard Lean axioms.

## Main declarations

- `continuousOn_cauchyGreenOp_closedBall`, `continuousOn_highOrderCauchyOp_zero_closedBall`
- `holderSeminorm_highOrderCauchyOp_zero_le`
- `cauchyGreenOp_isDiskC1Alpha`

## Source correspondence

- `main.tex` (`arXiv:2206.08314v1`), Section 3:
  Lemma 3.3 (lines 281–285).
-/

public section

namespace Papers.arxiv_2206_08314

open MeasureTheory Complex Set Metric Filter
open scoped NNReal Real Topology ComplexConjugate RealInnerProductSpace Pointwise

/-! ### 3. Lemma 3.3 (`k = 0` Base Case): Regularity and Hölder Estimate for `T` and `^2 T` -/

section Lemma33

private theorem integral_ball_norm_sub_rpow_sub_two
    {α : ℝ≥0} (hα : 0 < α) {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    ∫ ζ in ball z r, ‖ζ - z‖ ^ ((α : ℝ) - 2) = (2 * Real.pi / (α : ℝ)) * r ^ (α : ℝ) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hfin : (Module.finrank ℝ ℂ : ℝ) = 2 := by rw [Complex.finrank_real_complex]; norm_num
  have h := TauCeti.integral_norm_sub_rpow_ball (mu := (volume : Measure ℂ))
    (s := (α : ℝ) - 2) (by rw [hfin]; linarith) hr z
  have hrev : (∫ ζ in ball z r, ‖ζ - z‖ ^ ((α : ℝ) - 2)) =
      ∫ ζ in ball z r, ‖z - ζ‖ ^ ((α : ℝ) - 2) :=
    setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ by rw [norm_sub_rev]
  have hvol : volume.real (ball (0 : ℂ) 1) = Real.pi := by
    simp [Measure.real_def, Complex.volume_ball]
  rw [hrev, h, hfin, hvol, show (2 : ℝ) + ((α : ℝ) - 2) = (α : ℝ) by ring]; ring

private theorem integral_annulus_norm_sub_rpow_sub_three_le
    {α : ℝ≥0} (hα1 : α < 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (z : ℂ) :
    ∫ ζ in {ζ : ℂ | a ≤ ‖ζ - z‖ ∧ ‖ζ - z‖ ≤ b}, ‖ζ - z‖ ^ ((α : ℝ) - 3) ≤
      (2 * Real.pi / (1 - (α : ℝ))) * a ^ ((α : ℝ) - 1) := by
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα1
  have h1α : 0 < 1 - (α : ℝ) := sub_pos.mpr hα_lt
  let S : Set ℂ := {ζ : ℂ | a ≤ ‖ζ - z‖ ∧ ‖ζ - z‖ ≤ b}
  have hcont : ContinuousOn (fun ζ : ℂ ↦ ‖ζ - z‖ ^ ((α : ℝ) - 3)) S :=
    (continuous_id.sub continuous_const).norm.continuousOn.rpow continuousOn_const
      fun ζ hζ ↦ Or.inl (ha.trans_le hζ.1).ne'
  rw [TauCeti.integral_annulus_eq_integral_circleMap ha.le hab hcont]
  have hinner : ∀ r ∈ uIcc a b,
      r • (∫ θ in (-Real.pi)..Real.pi, ‖circleMap z r θ - z‖ ^ ((α : ℝ) - 3)) =
        (2 * Real.pi) * r ^ ((α : ℝ) - 2) := fun r hr ↦ by
    rw [uIcc_of_le hab] at hr
    have hr_pos : 0 < r := ha.trans_le hr.1
    have hnorm : ∀ θ : ℝ, ‖circleMap z r θ - z‖ = r := fun θ ↦ by
      simp [circleMap, Real.norm_of_nonneg hr_pos.le]
    simp_rw [hnorm]
    rw [intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    calc r * ((Real.pi - -Real.pi) * r ^ ((α : ℝ) - 3))
        = (2 * Real.pi) * (r ^ (1 : ℝ) * r ^ ((α : ℝ) - 3)) := by rw [Real.rpow_one]; ring
      _ = (2 * Real.pi) * r ^ ((α : ℝ) - 2) := by rw [← Real.rpow_add hr_pos]; ring_nf
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul]
  have h0not : (0 : ℝ) ∉ uIcc a b := by rw [uIcc_of_le hab]; intro h0; linarith [h0.1]
  rw [integral_rpow (Or.inr ⟨by linarith, h0not⟩),
    show ((α : ℝ) - 2) + 1 = (α : ℝ) - 1 by ring]
  have heq : (b ^ ((α : ℝ) - 1) - a ^ ((α : ℝ) - 1)) / ((α : ℝ) - 1) =
      (a ^ ((α : ℝ) - 1) - b ^ ((α : ℝ) - 1)) / (1 - (α : ℝ)) := by
    field_simp [(by linarith : (α : ℝ) - 1 ≠ 0), h1α.ne']; ring
  rw [heq]
  have hb_nonneg : 0 ≤ b ^ ((α : ℝ) - 1) := Real.rpow_nonneg (ha.le.trans hab) _
  calc 2 * Real.pi * ((a ^ ((α : ℝ) - 1) - b ^ ((α : ℝ) - 1)) / (1 - (α : ℝ)))
      ≤ 2 * Real.pi * (a ^ ((α : ℝ) - 1) / (1 - (α : ℝ))) := by gcongr; linarith
    _ = (2 * Real.pi / (1 - (α : ℝ))) * a ^ ((α : ℝ) - 1) := by ring

/-- Local integrability of `ζ ↦ (u - ζ)⁻¹` on any open disk `ball 0 r`. -/
theorem integrableOn_sub_inv_ball_zero (u : ℂ) {r : ℝ} :
    IntegrableOn (fun ζ : ℂ ↦ (u - ζ)⁻¹) (ball (0 : ℂ) r) :=
  ((Complex.locallyIntegrable_sub_inv u).integrableOn_isCompact
    (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall

private theorem integrableOn_sub_inv_mul_bounded_closedBall {R : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall (0 : ℂ) R)) {B : ℝ}
    (hB : ∀ ζ ∈ closedBall (0 : ℂ) R, ‖f ζ‖ ≤ B) (u : ℂ) :
    IntegrableOn (fun ζ : ℂ ↦ (u - ζ)⁻¹ * f ζ) (closedBall (0 : ℂ) R) := by
  have h1 := (Complex.locallyIntegrable_sub_inv u).integrableOn_isCompact
    (isCompact_closedBall 0 R)
  refine (h1.norm.const_mul (max B 0)).mono'
    ((continuous_const.sub continuous_id).aestronglyMeasurable.inv₀.mul
      (hf.aestronglyMeasurable measurableSet_closedBall)) ?_
  rw [ae_restrict_iff' measurableSet_closedBall]
  exact Filter.Eventually.of_forall fun ζ hζ ↦ by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB ζ hζ).trans (le_max_left _ _)) (norm_nonneg _)

/-- For `0 < R` and continuous `f` on `closedBall 0 R`, `cauchyGreenOp R f` is continuous on
`closedBall 0 R`. -/
theorem continuousOn_cauchyGreenOp_closedBall
    {R : ℝ} {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall (0 : ℂ) R)) :
    ContinuousOn (cauchyGreenOp R f) (closedBall (0 : ℂ) R) := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) R).image_of_continuousOn hf.norm).bddAbove
  set B : ℝ := max M 0
  have hf_bd : ∀ ζ ∈ closedBall (0 : ℂ) R, ‖f ζ‖ ≤ B := fun ζ hζ ↦
    (hM ⟨ζ, hζ, rfl⟩).trans (le_max_left _ _)
  have hint := fun u ↦ integrableOn_sub_inv_mul_bounded_closedBall hf hf_bd u
  intro z hz
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim := TauCeti.tendsto_integral_norm_sub_inv_sub_sub_inv_closedBall
    (l := 𝓝[closedBall (0 : ℂ) R] z) (wn := id) (tendsto_id.mono_left nhdsWithin_le_nhds) 0 R
  refine squeeze_zero_norm' (Filter.Eventually.of_forall fun w ↦ ?_)
    (by simpa using (hlim.const_mul B).const_mul Real.pi⁻¹)
  rw [cauchyGreenOp_eq_setIntegral_closedBall, cauchyGreenOp_eq_setIntegral_closedBall,
    ← mul_sub, ← integral_sub (hint w) (hint z), norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (norm_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
  have hnorm_eq : ∀ ζ : ℂ, ‖(w - ζ)⁻¹ - (z - ζ)⁻¹‖ = ‖(ζ - w)⁻¹ - (ζ - z)⁻¹‖ := fun ζ ↦ by
    rw [← neg_sub ζ w, ← neg_sub ζ z, inv_neg, inv_neg, neg_sub_neg, norm_sub_rev]
  have hsub_int : IntegrableOn (fun ζ : ℂ ↦ B * ‖(ζ - w)⁻¹ - (ζ - z)⁻¹‖)
      (closedBall (0 : ℂ) R) :=
    ((((Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact
      (isCompact_closedBall 0 R)).sub
      ((Complex.locallyIntegrable_sub_inv z).integrableOn_isCompact
        (isCompact_closedBall 0 R))).norm.const_mul B).congr
      (Filter.Eventually.of_forall fun ζ ↦ by simp only [Pi.sub_apply, hnorm_eq])
  calc ‖∫ ζ in closedBall (0 : ℂ) R, ((w - ζ)⁻¹ * f ζ - (z - ζ)⁻¹ * f ζ)‖
      ≤ ∫ ζ in closedBall (0 : ℂ) R, ‖(w - ζ)⁻¹ * f ζ - (z - ζ)⁻¹ * f ζ‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ζ in closedBall (0 : ℂ) R, B * ‖(ζ - w)⁻¹ - (ζ - z)⁻¹‖ := by
        refine setIntegral_mono_on (((hint w).sub (hint z)).norm) hsub_int
          measurableSet_closedBall fun ζ hζ ↦ ?_
        rw [← sub_mul, norm_mul, mul_comm, hnorm_eq]
        exact mul_le_mul_of_nonneg_right (hf_bd ζ hζ) (norm_nonneg _)
    _ = B * ∫ ζ in closedBall (0 : ℂ) R, ‖(ζ - w)⁻¹ - (ζ - z)⁻¹‖ := integral_const_mul _ _

private theorem integrableOn_highOrderZero_integrand
    {α : ℝ≥0} (hα : 0 < α) {R : ℝ} (_hR : 0 < R) {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha 0 α R f) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) R) :
    IntegrableOn (fun ζ : ℂ ↦ (f ζ - f w) / (ζ - w) ^ 2) (ball (0 : ℂ) R) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  rw [isDiskCkAlpha_iff] at hf
  have hmh : MemHolder α ((closedBall (0 : ℂ) R).domRestrict f) := by simpa using hf.2 0 0 rfl
  have hf_cont : ContinuousOn f (closedBall (0 : ℂ) R) := by
    have := hf.1; rwa [Nat.cast_zero, contDiffOn_zero] at this
  have hsub : ball (0 : ℂ) R ⊆ ball w (2 * R) := fun ζ hζ ↦ by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖ζ‖ < R := by simpa [mem_ball, dist_zero_right] using hζ
    have h2 : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hw
    linarith [norm_sub_le ζ w]
  have hfin : (Module.finrank ℝ ℂ : ℝ) = 2 := by rw [Complex.finrank_real_complex]; norm_num
  have hdom : IntegrableOn (fun ζ : ℂ ↦ holderSeminorm α R f * ‖ζ - w‖ ^ ((α : ℝ) - 2))
      (ball (0 : ℂ) R) := by
    have h1 := (TauCeti.integrableOn_norm_sub_rpow_ball (mu := (volume : Measure ℂ))
      (s := (α : ℝ) - 2) (by rw [hfin]; linarith) w (R := 2 * R)).mono_set hsub
    exact (h1.congr (Filter.Eventually.of_forall fun ζ ↦ by rw [norm_sub_rev])).const_mul _
  refine hdom.mono' ?_ ?_
  · exact (((hf_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball).sub
      aestronglyMeasurable_const).div₀
      (((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable)
  · rw [ae_restrict_iff' measurableSet_ball]
    refine Filter.Eventually.of_forall fun ζ hζ ↦ ?_
    by_cases hζw : ζ = w
    · subst hζw
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero, norm_zero]
      exact mul_nonneg (holderSeminorm_nonneg α R f) (Real.rpow_nonneg (le_refl (0 : ℝ)) _)
    · have hp : 0 < ‖ζ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζw)
      rw [norm_div, norm_pow]
      calc ‖f ζ - f w‖ / ‖ζ - w‖ ^ 2
          ≤ (holderSeminorm α R f * ‖ζ - w‖ ^ (α : ℝ)) / ‖ζ - w‖ ^ 2 := by
            gcongr; exact norm_sub_le_holderSeminorm hmh (ball_subset_closedBall hζ) hw
        _ = holderSeminorm α R f * ‖ζ - w‖ ^ ((α : ℝ) - 2) := by
            rw [show (α : ℝ) - 2 = (α : ℝ) + (-2 : ℝ) by ring, Real.rpow_add hp,
              Real.rpow_neg hp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring

private theorem norm_integral_highOrderZero_subset_ball_le
    {α : ℝ≥0} (hα : 0 < α) {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha 0 α R f) {S : Set ℂ} (hS_meas : MeasurableSet S)
    (hS_subR : S ⊆ ball (0 : ℂ) R) {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) R)
    {r : ℝ} (hr : 0 ≤ r) (hS_subr : S ⊆ ball u r) {M : ℝ} (hM : holderSeminorm α R f ≤ M) :
    ‖∫ ζ in S, (f ζ - f u) / (ζ - u) ^ 2‖ ≤ M * (2 * Real.pi / (α : ℝ)) * r ^ (α : ℝ) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hM0 : 0 ≤ M := (holderSeminorm_nonneg α R f).trans hM
  have hmh : MemHolder α ((closedBall (0 : ℂ) R).domRestrict f) := by
    simpa using (isDiskCkAlpha_iff.mp hf).2 0 0 rfl
  have hfin : (Module.finrank ℝ ℂ : ℝ) = 2 := by rw [Complex.finrank_real_complex]; norm_num
  have hint_r : IntegrableOn (fun ζ : ℂ ↦ M * ‖ζ - u‖ ^ ((α : ℝ) - 2)) (ball u r) :=
    ((TauCeti.integrableOn_norm_sub_rpow_ball (mu := (volume : Measure ℂ)) (s := (α : ℝ) - 2)
      (by rw [hfin]; linarith) u (R := r)).congr
      (Filter.Eventually.of_forall fun ζ ↦ by rw [norm_sub_rev])).const_mul _
  calc ‖∫ ζ in S, (f ζ - f u) / (ζ - u) ^ 2‖
      ≤ ∫ ζ in S, ‖(f ζ - f u) / (ζ - u) ^ 2‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ζ in S, M * ‖ζ - u‖ ^ ((α : ℝ) - 2) := by
        refine setIntegral_mono_on
          (((integrableOn_highOrderZero_integrand hα hR hf hu).mono_set hS_subR).norm)
          (hint_r.mono_set hS_subr) hS_meas fun ζ hζ ↦ ?_
        by_cases hζu : ζ = u
        · subst hζu
          simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            div_zero, norm_zero]
          positivity
        · have hp : 0 < ‖ζ - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζu)
          rw [norm_div, norm_pow]
          calc ‖f ζ - f u‖ / ‖ζ - u‖ ^ 2
              ≤ (M * ‖ζ - u‖ ^ (α : ℝ)) / ‖ζ - u‖ ^ 2 := by
                gcongr
                exact (norm_sub_le_holderSeminorm hmh
                  (ball_subset_closedBall (hS_subR hζ)) hu).trans
                  (mul_le_mul_of_nonneg_right hM (by positivity))
            _ = M * ‖ζ - u‖ ^ ((α : ℝ) - 2) := by
                rw [show (α : ℝ) - 2 = (α : ℝ) + (-2 : ℝ) by ring, Real.rpow_add hp,
                  Real.rpow_neg hp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast]
                ring
    _ ≤ ∫ ζ in ball u r, M * ‖ζ - u‖ ^ ((α : ℝ) - 2) :=
        setIntegral_mono_set hint_r (Filter.Eventually.of_forall fun _ ↦ by positivity)
          hS_subr.eventuallySubset
    _ = M * (2 * Real.pi / (α : ℝ)) * r ^ (α : ℝ) := by
        rw [integral_const_mul, integral_ball_norm_sub_rpow_sub_two hα hr u]; ring

/-- For `0 < α`, `0 < R`, and `f ∈ C^α(D_R)`, `highOrderCauchyOp 0 R f` is continuous on
`closedBall 0 R`. -/
theorem continuousOn_highOrderCauchyOp_zero_closedBall
    {α : ℝ≥0} (hα : 0 < α) {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha 0 α R f) :
    ContinuousOn (highOrderCauchyOp 0 R f) (closedBall (0 : ℂ) R) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hfr := isDiskCkAlpha_iff.mp hf
  have hmh : MemHolder α ((closedBall (0 : ℂ) R).domRestrict f) := by simpa using hfr.2 0 0 rfl
  have hf_cont : ContinuousOn f (closedBall (0 : ℂ) R) := by
    have := hfr.1; rwa [Nat.cast_zero, contDiffOn_zero] at this
  set H : ℝ := holderSeminorm α R f
  have hH : 0 ≤ H := holderSeminorm_nonneg α R f
  intro z hz
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  set K : ℝ := (H + 1) * (2 / (α : ℝ)) * (2 ^ (α : ℝ) + 3 ^ (α : ℝ))
  have hK_pos : 0 < K := by positivity
  set δ : ℝ := (ε / (4 * K)) ^ ((α : ℝ)⁻¹)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδα : K * δ ^ (α : ℝ) = ε / 4 := by
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
    field_simp [hK_pos.ne']
  let A : Set ℂ := ball (0 : ℂ) R ∩ ball z (2 * δ)
  let B : Set ℂ := ball (0 : ℂ) R \ ball z (2 * δ)
  have hAB_union : ball (0 : ℂ) R = A ∪ B := (Set.inter_union_sdiff _ _).symm
  have hAB_disj : Disjoint A B := disjoint_sdiff_self_right.mono_left Set.inter_subset_right
  have hB_meas : MeasurableSet B := measurableSet_ball.diff measurableSet_ball
  have hA_meas : MeasurableSet A := measurableSet_ball.inter measurableSet_ball
  have hB_lim : Tendsto (fun w : ℂ ↦ ∫ ζ in B, (f ζ - f w) / (ζ - w) ^ 2)
      (𝓝[closedBall (0 : ℂ) R] z) (𝓝 (∫ ζ in B, (f ζ - f z) / (ζ - z) ^ 2)) := by
    have hB_fin : volume B ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (H + 1) * (2 * R) ^ (α : ℝ) / δ ^ 2) ?_ ?_ (integrableOn_const hB_fin) ?_
    · filter_upwards [eventually_nhdsWithin_of_forall fun _ h ↦ h] with w hw
      exact ((integrableOn_highOrderZero_integrand hα hR hf hw).mono_set
        sdiff_subset).aestronglyMeasurable
    · filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ_pos)),
        self_mem_nhdsWithin] with w hw_b hw_cl
      rw [ae_restrict_iff' hB_meas]
      refine Filter.Eventually.of_forall fun ζ hζ ↦ ?_
      have hζw_ge : δ ≤ ‖ζ - w‖ := by
        have h1 : 2 * δ ≤ ‖ζ - z‖ := by simpa [B, mem_ball, dist_eq_norm] using hζ.2
        have h2 : ‖w - z‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw_b
        have htri := norm_add_le (ζ - w) (w - z)
        rw [show (ζ - w) + (w - z) = ζ - z by ring] at htri
        linarith
      have hζw_le : ‖ζ - w‖ ≤ 2 * R := by
        have h1 : ‖ζ‖ < R := by simpa [B, mem_ball, dist_zero_right] using hζ.1
        have h2 : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hw_cl
        linarith [norm_sub_le ζ w]
      rw [norm_div, norm_pow]
      calc ‖f ζ - f w‖ / ‖ζ - w‖ ^ 2
          ≤ (H * ‖ζ - w‖ ^ (α : ℝ)) / ‖ζ - w‖ ^ 2 := by
            gcongr; exact norm_sub_le_holderSeminorm hmh (ball_subset_closedBall hζ.1) hw_cl
        _ ≤ ((H + 1) * (2 * R) ^ (α : ℝ)) / δ ^ 2 := by gcongr; linarith
    · rw [ae_restrict_iff' hB_meas]
      refine Filter.Eventually.of_forall fun ζ hζ ↦ ?_
      have hζz_ne : ζ - z ≠ 0 := norm_ne_zero_iff.mp (by
        have h1 : 2 * δ ≤ ‖ζ - z‖ := by simpa [B, mem_ball, dist_eq_norm] using hζ.2
        linarith)
      exact (tendsto_const_nhds.sub (hf_cont z hz).tendsto).div
        ((tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).pow 2)
        (pow_ne_zero 2 hζz_ne)
  have hB_ev := (Metric.tendsto_nhds.mp hB_lim) (Real.pi * (ε / 2)) (by positivity)
  filter_upwards [hB_ev, nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ_pos)),
    self_mem_nhdsWithin] with w hBw hw_b hw_cl
  rw [dist_eq_norm, highOrderCauchyOp_zero_apply, highOrderCauchyOp_zero_apply, ← mul_sub,
    norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hsplit : ∀ {u : ℂ}, u ∈ closedBall (0 : ℂ) R →
      ∫ ζ in ball (0 : ℂ) R, (f ζ - f u) / (ζ - u) ^ 2 =
        (∫ ζ in A, (f ζ - f u) / (ζ - u) ^ 2) + ∫ ζ in B, (f ζ - f u) / (ζ - u) ^ 2 :=
    fun hu ↦ by
      have hi := integrableOn_highOrderZero_integrand hα hR hf hu
      rw [hAB_union, setIntegral_union hAB_disj hB_meas
        (hi.mono_set inter_subset_left) (hi.mono_set sdiff_subset)]
  have hA_sub_w : A ⊆ ball w (3 * δ) := fun ζ hζ ↦ by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖ζ - z‖ < 2 * δ := by simpa [A, mem_ball, dist_eq_norm] using hζ.2
    have h2 : ‖w - z‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw_b
    have htri := norm_add_le (ζ - z) (z - w)
    rw [show (ζ - z) + (z - w) = ζ - w by ring, norm_sub_rev z w] at htri
    linarith
  have hAw := norm_integral_highOrderZero_subset_ball_le hα hR hf hA_meas inter_subset_left
    hw_cl (by positivity) hA_sub_w (by linarith : H ≤ H + 1)
  have hAz := norm_integral_highOrderZero_subset_ball_le hα hR hf hA_meas inter_subset_left
    hz (by positivity) inter_subset_right (by linarith : H ≤ H + 1)
  have hdiff_tri : ‖(∫ ζ in ball (0 : ℂ) R, (f ζ - f w) / (ζ - w) ^ 2) -
      ∫ ζ in ball (0 : ℂ) R, (f ζ - f z) / (ζ - z) ^ 2‖ ≤
      ‖∫ ζ in A, (f ζ - f w) / (ζ - w) ^ 2‖ + ‖∫ ζ in A, (f ζ - f z) / (ζ - z) ^ 2‖ +
        ‖(∫ ζ in B, (f ζ - f w) / (ζ - w) ^ 2) - ∫ ζ in B, (f ζ - f z) / (ζ - z) ^ 2‖ := by
    rw [hsplit hw_cl, hsplit hz,
      show (∫ ζ in A, (f ζ - f w) / (ζ - w) ^ 2) + (∫ ζ in B, (f ζ - f w) / (ζ - w) ^ 2) -
        ((∫ ζ in A, (f ζ - f z) / (ζ - z) ^ 2) + ∫ ζ in B, (f ζ - f z) / (ζ - z) ^ 2) =
        ((∫ ζ in A, (f ζ - f w) / (ζ - w) ^ 2) - ∫ ζ in A, (f ζ - f z) / (ζ - z) ^ 2) +
          ((∫ ζ in B, (f ζ - f w) / (ζ - w) ^ 2) - ∫ ζ in B, (f ζ - f z) / (ζ - z) ^ 2) by ring]
    linarith [norm_add_le
      ((∫ ζ in A, (f ζ - f w) / (ζ - w) ^ 2) - ∫ ζ in A, (f ζ - f z) / (ζ - z) ^ 2)
      ((∫ ζ in B, (f ζ - f w) / (ζ - w) ^ 2) - ∫ ζ in B, (f ζ - f z) / (ζ - z) ^ 2),
      norm_sub_le (∫ ζ in A, (f ζ - f w) / (ζ - w) ^ 2) (∫ ζ in A, (f ζ - f z) / (ζ - z) ^ 2)]
  have hA_sum : Real.pi⁻¹ * (‖∫ ζ in A, (f ζ - f w) / (ζ - w) ^ 2‖ +
      ‖∫ ζ in A, (f ζ - f z) / (ζ - z) ^ 2‖) ≤ ε / 4 := by
    have halg : Real.pi⁻¹ * ((H + 1) * (2 * Real.pi / (α : ℝ)) * (3 * δ) ^ (α : ℝ) +
        (H + 1) * (2 * Real.pi / (α : ℝ)) * (2 * δ) ^ (α : ℝ)) = K * δ ^ (α : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hδ_pos.le, Real.mul_rpow (by norm_num) hδ_pos.le]
      simp only [K]; field_simp [Real.pi_ne_zero, hα_pos.ne']; ring
    calc _ ≤ Real.pi⁻¹ * ((H + 1) * (2 * Real.pi / (α : ℝ)) * (3 * δ) ^ (α : ℝ) +
            (H + 1) * (2 * Real.pi / (α : ℝ)) * (2 * δ) ^ (α : ℝ)) := by gcongr
      _ = ε / 4 := by rw [halg, hδα]
  have hB_lt : Real.pi⁻¹ * ‖(∫ ζ in B, (f ζ - f w) / (ζ - w) ^ 2) -
      ∫ ζ in B, (f ζ - f z) / (ζ - z) ^ 2‖ < ε / 2 := by
    rw [dist_eq_norm] at hBw
    calc _ < Real.pi⁻¹ * (Real.pi * (ε / 2)) :=
          mul_lt_mul_of_pos_left hBw (inv_pos.mpr Real.pi_pos)
      _ = ε / 2 := by field_simp [Real.pi_ne_zero]
  have hle := mul_le_mul_of_nonneg_left hdiff_tri (inv_nonneg.mpr Real.pi_pos.le)
  rw [mul_add] at hle
  linarith

private noncomputable def wirtingerCLM (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.lsmul ℝ ℂ a +
    (ContinuousLinearMap.lsmul ℝ ℂ b).comp Complex.conjCLE.toContinuousLinearMap

private theorem wirtingerCLM_apply (a b v : ℂ) : wirtingerCLM a b v = a * v + b * conj v := rfl

private theorem hasFDerivAt_cauchyGreenOp_ball_one
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {f : ℂ → ℂ} (hf_orig : IsDiskCkAlpha 0 α 1 f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasFDerivAt (cauchyGreenOp 1 f) (wirtingerCLM (highOrderCauchyOp 0 1 f z) (f z)) z := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hf := isDiskCkAlpha_iff.mp hf_orig
  have hmh : MemHolder α ((closedBall (0 : ℂ) 1).domRestrict f) := by simpa using hf.2 0 0 rfl
  have hf_cont : ContinuousOn f (closedBall (0 : ℂ) 1) := by
    have := hf.1; rwa [Nat.cast_zero, contDiffOn_zero] at this
  set H : ℝ := holderSeminorm α 1 f
  have hH : 0 ≤ H := holderSeminorm_nonneg α 1 f
  set C : ℝ := H * 2 ^ (α : ℝ) * (10 + 2 / (α : ℝ) + 2 / (1 - (α : ℝ)))
  have hbound : ∀ w ∈ ball (0 : ℂ) 1,
      ‖cauchyGreenOp 1 f w - cauchyGreenOp 1 f z -
          wirtingerCLM (highOrderCauchyOp 0 1 f z) (f z) (w - z)‖ ≤
        C * ‖w - z‖ ^ (1 + (α : ℝ)) := by
    intro w hw
    set ρ : ℝ := ‖w - z‖
    by_cases hρ0 : ρ = 0
    · have hwz : w = z := sub_eq_zero.mp (norm_eq_zero.mp hρ0)
      subst hwz
      simp only [cauchyGreenOp_apply, sub_self, highOrderCauchyOp_apply, zero_add,
        Nat.factorial_one, Nat.cast_one, one_div, wirtingerTaylor_zero, neg_mul, map_zero,
        norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) (1 + (α : ℝ)))
    have hρ : 0 < ρ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hρ0)
    have hconst_int : ∀ u ∈ ball (0 : ℂ) 1,
        (Real.pi : ℂ)⁻¹ * ∫ ζ in ball (0 : ℂ) 1, (u - ζ)⁻¹ * f z = f z * conj u := fun u hu ↦ by
      rw [integral_mul_const, ← mul_assoc,
        TauCeti.pi_inv_mul_integral_sub_inv_ball_zero zero_le_one]
      have hu1 : ‖u‖ ≤ 1 := (by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < 1).le
      simp [hu1, mul_comm]
    have hint_diff : ∀ u : ℂ, IntegrableOn (fun ζ : ℂ ↦ (u - ζ)⁻¹ * (f ζ - f z))
        (ball (0 : ℂ) 1) := fun u ↦ by
      obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
        (hf_cont.sub continuousOn_const).norm).bddAbove
      exact (integrableOn_sub_inv_mul_bounded_closedBall (hf_cont.sub continuousOn_const)
        (fun ζ hζ ↦ hM ⟨ζ, hζ, rfl⟩) u).mono_set ball_subset_closedBall
    have hint_sq : IntegrableOn (fun ζ : ℂ ↦ ((w - z) / (ζ - z) ^ 2) * (f ζ - f z))
        (ball (0 : ℂ) 1) := by
      have h1 := (integrableOn_highOrderZero_integrand hα zero_lt_one hf_orig
        (ball_subset_closedBall hz)).const_mul (w - z)
      exact h1.congr (Filter.Eventually.of_forall fun ζ ↦ by ring)
    have hsub_eq : ∀ u ∈ ball (0 : ℂ) 1, cauchyGreenOp 1 f u - f z * conj u =
        (Real.pi : ℂ)⁻¹ * ∫ ζ in ball (0 : ℂ) 1, (u - ζ)⁻¹ * (f ζ - f z) := fun u hu ↦ by
      rw [cauchyGreenOp_apply, ← hconst_int u hu, ← mul_sub, ← integral_sub]
      · congr 1; exact setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ by ring
      · exact ((hint_diff u).add ((integrableOn_sub_inv_ball_zero u).mul_const (f z))).congr
          (Filter.Eventually.of_forall fun ζ ↦ by dsimp; ring)
      · exact (integrableOn_sub_inv_ball_zero u).mul_const (f z)
    have hrem : cauchyGreenOp 1 f w - cauchyGreenOp 1 f z -
        wirtingerCLM (highOrderCauchyOp 0 1 f z) (f z) (w - z) =
        (Real.pi : ℂ)⁻¹ * ∫ ζ in ball (0 : ℂ) 1,
          ((w - ζ)⁻¹ * (f ζ - f z) - (z - ζ)⁻¹ * (f ζ - f z) +
            ((w - z) / (ζ - z) ^ 2) * (f ζ - f z)) := by
      have hsq_eq : -(highOrderCauchyOp 0 1 f z * (w - z)) =
          (Real.pi : ℂ)⁻¹ * ∫ ζ in ball (0 : ℂ) 1, ((w - z) / (ζ - z) ^ 2) * (f ζ - f z) := by
        rw [highOrderCauchyOp_zero_apply, neg_mul, neg_mul, neg_neg, mul_comm _ (w - z),
          mul_left_comm, ← integral_const_mul]
        congr 1; exact setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ by ring
      rw [wirtingerCLM_apply, map_sub]
      calc cauchyGreenOp 1 f w - cauchyGreenOp 1 f z -
            (highOrderCauchyOp 0 1 f z * (w - z) + f z * (conj w - conj z))
          = (cauchyGreenOp 1 f w - f z * conj w) - (cauchyGreenOp 1 f z - f z * conj z) +
              (-(highOrderCauchyOp 0 1 f z * (w - z))) := by ring
        _ = (Real.pi : ℂ)⁻¹ * ((∫ ζ in ball (0 : ℂ) 1, (w - ζ)⁻¹ * (f ζ - f z)) -
              (∫ ζ in ball (0 : ℂ) 1, (z - ζ)⁻¹ * (f ζ - f z)) +
              ∫ ζ in ball (0 : ℂ) 1, ((w - z) / (ζ - z) ^ 2) * (f ζ - f z)) := by
            rw [hsub_eq w hw, hsub_eq z hz, hsq_eq]; ring
        _ = _ := by
            congr 1
            have hd := (integral_sub (hint_diff w) (hint_diff z)).symm
            have ha := (integral_add ((hint_diff w).sub (hint_diff z)) hint_sq).symm
            exact (congrArg (· + ∫ ζ in ball (0 : ℂ) 1, ((w - z) / (ζ - z) ^ 2) * (f ζ - f z))
              hd).trans ha
    let S₁ : Set ℂ := ball (0 : ℂ) 1 ∩ ball z (2 * ρ)
    let S₂ : Set ℂ := ball (0 : ℂ) 1 \ ball z (2 * ρ)
    have hS_union : ball (0 : ℂ) 1 = S₁ ∪ S₂ := (Set.inter_union_sdiff _ _).symm
    have hS_disj : Disjoint S₁ S₂ := disjoint_sdiff_self_right.mono_left Set.inter_subset_right
    have hS₁_meas : MeasurableSet S₁ := measurableSet_ball.inter measurableSet_ball
    have hS₂_meas : MeasurableSet S₂ := measurableSet_ball.diff measurableSet_ball
    have hS₁_bound : ‖∫ ζ in S₁, ((w - ζ)⁻¹ * (f ζ - f z) - (z - ζ)⁻¹ * (f ζ - f z) +
        ((w - z) / (ζ - z) ^ 2) * (f ζ - f z))‖ ≤
        Real.pi * (H * 2 ^ (α : ℝ) * (10 + 2 / (α : ℝ))) * ρ ^ (1 + (α : ℝ)) := by
      have hint_S₁ : (∫ ζ in S₁, ((w - ζ)⁻¹ * (f ζ - f z) - (z - ζ)⁻¹ * (f ζ - f z) +
          ((w - z) / (ζ - z) ^ 2) * (f ζ - f z))) =
          (∫ ζ in S₁, (w - ζ)⁻¹ * (f ζ - f z)) - (∫ ζ in S₁, (z - ζ)⁻¹ * (f ζ - f z)) +
            ∫ ζ in S₁, ((w - z) / (ζ - z) ^ 2) * (f ζ - f z) := by
        have hsub : S₁ ⊆ ball (0 : ℂ) 1 := Set.inter_subset_left
        have hd : ∫ ζ in S₁, ((w - ζ)⁻¹ * (f ζ - f z) - (z - ζ)⁻¹ * (f ζ - f z)) =
            (∫ ζ in S₁, (w - ζ)⁻¹ * (f ζ - f z)) - ∫ ζ in S₁, (z - ζ)⁻¹ * (f ζ - f z) :=
          integral_sub ((hint_diff w).mono_set hsub) ((hint_diff z).mono_set hsub)
        have ha : ∫ ζ in S₁, ((w - ζ)⁻¹ * (f ζ - f z) - (z - ζ)⁻¹ * (f ζ - f z) +
            ((w - z) / (ζ - z) ^ 2) * (f ζ - f z)) =
            (∫ ζ in S₁, ((w - ζ)⁻¹ * (f ζ - f z) - (z - ζ)⁻¹ * (f ζ - f z))) +
              ∫ ζ in S₁, ((w - z) / (ζ - z) ^ 2) * (f ζ - f z) :=
          integral_add (((hint_diff w).mono_set hsub).sub ((hint_diff z).mono_set hsub))
            (hint_sq.mono_set hsub)
        rw [ha, hd]
      rw [hint_S₁]
      have h_ball_int : ∀ {u : ℂ} {r : ℝ}, 0 ≤ r → S₁ ⊆ closedBall u r →
          ‖∫ ζ in S₁, (u - ζ)⁻¹ * (f ζ - f z)‖ ≤
            H * (2 * ρ) ^ (α : ℝ) * (2 * Real.pi * r) := fun {u r} hr hsub ↦ by
        have hint_b : IntegrableOn (fun ζ : ℂ ↦ (H * (2 * ρ) ^ (α : ℝ)) * ‖ζ - u‖⁻¹)
            (closedBall u r) :=
          ((((Complex.locallyIntegrable_sub_inv u).integrableOn_isCompact
            (isCompact_closedBall u r)).norm).congr
            (Filter.Eventually.of_forall fun ζ ↦ by
              simp only [norm_sub_rev u ζ, norm_inv])).const_mul _
        calc ‖∫ ζ in S₁, (u - ζ)⁻¹ * (f ζ - f z)‖
            ≤ ∫ ζ in S₁, ‖(u - ζ)⁻¹ * (f ζ - f z)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ ζ in S₁, (H * (2 * ρ) ^ (α : ℝ)) * ‖ζ - u‖⁻¹ := by
              refine setIntegral_mono_on (((hint_diff u).mono_set inter_subset_left).norm)
                (hint_b.mono_set hsub) hS₁_meas fun ζ hζ ↦ ?_
              rw [norm_mul, norm_inv, norm_sub_rev u ζ, mul_comm]
              refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (norm_nonneg _))
              have hlt : ‖ζ - z‖ ≤ 2 * ρ := (by simpa [S₁, mem_ball, dist_eq_norm] using hζ.2 :
                ‖ζ - z‖ < 2 * ρ).le
              exact (norm_sub_le_holderSeminorm hmh (ball_subset_closedBall hζ.1)
                (ball_subset_closedBall hz)).trans (by gcongr)
          _ ≤ ∫ ζ in closedBall u r, (H * (2 * ρ) ^ (α : ℝ)) * ‖ζ - u‖⁻¹ :=
              setIntegral_mono_set hint_b (Filter.Eventually.of_forall fun _ ↦ by positivity)
                hsub.eventuallySubset
          _ = H * (2 * ρ) ^ (α : ℝ) * (2 * Real.pi * r) := by
              rw [integral_const_mul, TauCeti.integral_norm_sub_inv_closedBall hr]
      have h1 := h_ball_int (by positivity : 0 ≤ 3 * ρ) fun ζ hζ ↦ by
        rw [mem_closedBall, dist_eq_norm]
        have : ‖ζ - z‖ < 2 * ρ := by simpa [S₁, mem_ball, dist_eq_norm] using hζ.2
        have htri := norm_add_le (ζ - z) (z - w)
        rw [show (ζ - z) + (z - w) = ζ - w by ring, norm_sub_rev z w] at htri
        linarith
      have h2 := h_ball_int (by positivity : 0 ≤ 2 * ρ)
        (inter_subset_right.trans ball_subset_closedBall)
      have h3_int := norm_integral_highOrderZero_subset_ball_le hα zero_lt_one hf_orig
        hS₁_meas inter_subset_left (ball_subset_closedBall hz) (by positivity : 0 ≤ 2 * ρ)
        inter_subset_right le_rfl
      have h3 : ‖∫ ζ in S₁, ((w - z) / (ζ - z) ^ 2) * (f ζ - f z)‖ ≤
          ρ * (H * (2 * Real.pi / (α : ℝ)) * (2 * ρ) ^ (α : ℝ)) := by
        have heq : (∫ ζ in S₁, ((w - z) / (ζ - z) ^ 2) * (f ζ - f z)) =
            (w - z) * ∫ ζ in S₁, (f ζ - f z) / (ζ - z) ^ 2 := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun hS₁_meas fun ζ _ ↦ by ring
        rw [heq, norm_mul]
        exact mul_le_mul_of_nonneg_left h3_int (norm_nonneg _)
      have hpow : (2 * ρ) ^ (α : ℝ) * ρ = 2 ^ (α : ℝ) * ρ ^ (1 + (α : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hρ.le, Real.rpow_add hρ, Real.rpow_one]; ring
      let I₁ := ∫ ζ in S₁, (w - ζ)⁻¹ * (f ζ - f z)
      let I₂ := ∫ ζ in S₁, (z - ζ)⁻¹ * (f ζ - f z)
      let I₃ := ∫ ζ in S₁, ((w - z) / (ζ - z) ^ 2) * (f ζ - f z)
      have ht1 : ‖I₁ - I₂ + I₃‖ ≤ ‖I₁ - I₂‖ + ‖I₃‖ := norm_add_le _ _
      have ht2 : ‖I₁ - I₂‖ ≤ ‖I₁‖ + ‖I₂‖ := norm_sub_le _ _
      calc ‖I₁ - I₂ + I₃‖
          ≤ ‖I₁‖ + ‖I₂‖ + ‖I₃‖ := by linarith
        _ ≤ H * (2 * ρ) ^ (α : ℝ) * (2 * Real.pi * (3 * ρ)) +
              H * (2 * ρ) ^ (α : ℝ) * (2 * Real.pi * (2 * ρ)) +
              ρ * (H * (2 * Real.pi / (α : ℝ)) * (2 * ρ) ^ (α : ℝ)) := by linarith
        _ = Real.pi * (H * (10 + 2 / (α : ℝ))) * ((2 * ρ) ^ (α : ℝ) * ρ) := by ring
        _ = Real.pi * (H * 2 ^ (α : ℝ) * (10 + 2 / (α : ℝ))) * ρ ^ (1 + (α : ℝ)) := by
            rw [hpow]; ring
    have hS₂_bound : ‖∫ ζ in S₂, ((w - ζ)⁻¹ * (f ζ - f z) - (z - ζ)⁻¹ * (f ζ - f z) +
        ((w - z) / (ζ - z) ^ 2) * (f ζ - f z))‖ ≤
        Real.pi * (H * 2 ^ (α : ℝ) * (2 / (1 - (α : ℝ)))) * ρ ^ (1 + (α : ℝ)) := by
      by_cases hρ_big : 1 ≤ ρ
      · have hemp : S₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ζ hζ ↦ by
          have h1 : ‖ζ‖ < 1 := by simpa [S₂, mem_ball, dist_zero_right] using hζ.1
          have h2 : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
          have h3 : 2 * ρ ≤ ‖ζ - z‖ := by simpa [S₂, mem_ball, dist_eq_norm] using hζ.2
          linarith [norm_sub_le ζ z]
        rw [hemp, setIntegral_empty, norm_zero]; positivity
      · push Not at hρ_big
        let Ann : Set ℂ := {ζ : ℂ | 2 * ρ ≤ ‖ζ - z‖ ∧ ‖ζ - z‖ ≤ 2}
        have hS₂_sub : S₂ ⊆ Ann := fun ζ hζ ↦ by
          have h1 : ‖ζ‖ < 1 := by simpa [S₂, mem_ball, dist_zero_right] using hζ.1
          have h2 : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
          exact ⟨by simpa [S₂, mem_ball, dist_eq_norm] using hζ.2, by linarith [norm_sub_le ζ z]⟩
        have hcont_ann : ContinuousOn (fun ζ : ℂ ↦ (2 * H * ρ ^ 2) * ‖ζ - z‖ ^ ((α : ℝ) - 3))
            Ann :=
          continuousOn_const.mul ((continuous_id.sub continuous_const).norm.continuousOn.rpow
            continuousOn_const fun ζ hζ ↦ Or.inl (by change ‖ζ - z‖ ≠ 0; linarith [hζ.1]))
        have hcomp_ann : IsCompact Ann :=
          (isCompact_closedBall z 2).of_isClosed_subset
            ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
              (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
            fun ζ hζ ↦ by simpa [mem_closedBall, dist_eq_norm] using hζ.2
        have hint_ann : IntegrableOn (fun ζ : ℂ ↦ (2 * H * ρ ^ 2) * ‖ζ - z‖ ^ ((α : ℝ) - 3))
            Ann :=
          hcont_ann.integrableOn_compact hcomp_ann
        calc ‖∫ ζ in S₂, ((w - ζ)⁻¹ * (f ζ - f z) - (z - ζ)⁻¹ * (f ζ - f z) +
              ((w - z) / (ζ - z) ^ 2) * (f ζ - f z))‖
            ≤ ∫ ζ in S₂, ‖(w - ζ)⁻¹ * (f ζ - f z) - (z - ζ)⁻¹ * (f ζ - f z) +
                ((w - z) / (ζ - z) ^ 2) * (f ζ - f z)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ ζ in S₂, (2 * H * ρ ^ 2) * ‖ζ - z‖ ^ ((α : ℝ) - 3) := by
              refine setIntegral_mono_on
                ((((hint_diff w).sub (hint_diff z)).add hint_sq).mono_set sdiff_subset).norm
                (hint_ann.mono_set hS₂_sub) hS₂_meas fun ζ hζ ↦ ?_
              have hζz_ge : 2 * ρ ≤ ‖ζ - z‖ := by simpa [S₂, mem_ball, dist_eq_norm] using hζ.2
              have hζz_pos : 0 < ‖ζ - z‖ := by linarith
              have hζw_ge : ‖ζ - z‖ / 2 ≤ ‖w - ζ‖ := by
                rw [norm_sub_rev w ζ]
                have htri := norm_add_le (ζ - w) (w - z)
                rw [show (ζ - w) + (w - z) = ζ - z by ring] at htri
                linarith
              have hζz_ne : ζ - z ≠ 0 := norm_ne_zero_iff.mp hζz_pos.ne'
              have hzζ_ne : z - ζ ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hζz_ne).symm
              have hwζ_ne : w - ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
              have hid : (w - ζ)⁻¹ * (f ζ - f z) - (z - ζ)⁻¹ * (f ζ - f z) +
                  ((w - z) / (ζ - z) ^ 2) * (f ζ - f z) =
                  ((w - z) ^ 2 / ((w - ζ) * (ζ - z) ^ 2)) * (f ζ - f z) := by
                have hsq : (ζ - z) ^ 2 = (z - ζ) ^ 2 := by ring
                field_simp [hwζ_ne, hzζ_ne, hζz_ne]; rw [hsq]; ring
              rw [hid, norm_mul, norm_div, norm_pow, norm_mul, norm_pow]
              calc ρ ^ 2 / (‖w - ζ‖ * ‖ζ - z‖ ^ 2) * ‖f ζ - f z‖
                  ≤ ρ ^ 2 / ((‖ζ - z‖ / 2) * ‖ζ - z‖ ^ 2) * (H * ‖ζ - z‖ ^ (α : ℝ)) := by
                    gcongr
                    exact norm_sub_le_holderSeminorm hmh (ball_subset_closedBall hζ.1)
                      (ball_subset_closedBall hz)
                _ = (2 * H * ρ ^ 2) * ‖ζ - z‖ ^ ((α : ℝ) - 3) := by
                    rw [show ((α : ℝ) - 3) = (α : ℝ) + (-3 : ℝ) by ring, Real.rpow_add hζz_pos,
                      Real.rpow_neg hζz_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
                      Real.rpow_natCast]; ring
          _ ≤ ∫ ζ in Ann, (2 * H * ρ ^ 2) * ‖ζ - z‖ ^ ((α : ℝ) - 3) :=
              setIntegral_mono_set hint_ann (Filter.Eventually.of_forall fun _ ↦ by positivity)
                (Filter.Eventually.of_forall hS₂_sub)
          _ ≤ (2 * H * ρ ^ 2) * ((2 * Real.pi / (1 - (α : ℝ))) * (2 * ρ) ^ ((α : ℝ) - 1)) := by
              rw [integral_const_mul]
              exact mul_le_mul_of_nonneg_left
                (integral_annulus_norm_sub_rpow_sub_three_le hα1 (by positivity) (by linarith) z)
                (by positivity)
          _ = Real.pi * (H * 2 ^ (α : ℝ) * (2 / (1 - (α : ℝ)))) * ρ ^ (1 + (α : ℝ)) := by
              have h2p : (2 * ρ) ^ ((α : ℝ) - 1) = (2 ^ (α : ℝ) / 2) * (ρ ^ (α : ℝ) / ρ) := by
                rw [Real.mul_rpow (by norm_num) hρ.le,
                  Real.rpow_sub two_pos, Real.rpow_sub hρ, Real.rpow_one, Real.rpow_one]
              have h1α : (1 - (α : ℝ)) ≠ 0 := (sub_pos.mpr hα_lt).ne'
              rw [h2p, Real.rpow_add hρ, Real.rpow_one]; field_simp [hρ.ne', h1α]
    have hint_all : IntegrableOn (fun ζ : ℂ ↦ (w - ζ)⁻¹ * (f ζ - f z) -
        (z - ζ)⁻¹ * (f ζ - f z) + ((w - z) / (ζ - z) ^ 2) * (f ζ - f z)) (ball (0 : ℂ) 1) :=
      ((hint_diff w).sub (hint_diff z)).add hint_sq
    rw [hrem, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      hS_union, setIntegral_union hS_disj hS₂_meas
        (hint_all.mono_set inter_subset_left) (hint_all.mono_set sdiff_subset)]
    have htri := norm_add_le
      (∫ ζ in S₁, ((w - ζ)⁻¹ * (f ζ - f z) - (z - ζ)⁻¹ * (f ζ - f z) +
        ((w - z) / (ζ - z) ^ 2) * (f ζ - f z)))
      (∫ ζ in S₂, ((w - ζ)⁻¹ * (f ζ - f z) - (z - ζ)⁻¹ * (f ζ - f z) +
        ((w - z) / (ζ - z) ^ 2) * (f ζ - f z)))
    calc _ ≤ Real.pi⁻¹ * (Real.pi * (H * 2 ^ (α : ℝ) * (10 + 2 / (α : ℝ))) * ρ ^ (1 + (α : ℝ)) +
          Real.pi * (H * 2 ^ (α : ℝ) * (2 / (1 - (α : ℝ)))) * ρ ^ (1 + (α : ℝ))) :=
          mul_le_mul_of_nonneg_left (htri.trans (add_le_add hS₁_bound hS₂_bound))
            (inv_nonneg.mpr Real.pi_pos.le)
      _ = C * ρ ^ (1 + (α : ℝ)) := by
          have h1α : (1 - (α : ℝ)) ≠ 0 := (sub_pos.mpr hα_lt).ne'
          simp only [C]
          field_simp [Real.pi_ne_zero, hα_pos.ne', h1α]
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hlim : Tendsto (fun w : ℂ ↦ C * ‖w - z‖ ^ (α : ℝ)) (𝓝 z) (𝓝 0) := by
    have h1 : Tendsto (fun w : ℂ ↦ ‖w - z‖) (𝓝 z) (𝓝 0) := by
      simpa using (continuous_id.sub (continuous_const : Continuous fun _ : ℂ ↦ z)).norm.tendsto z
    simpa [Real.zero_rpow hα_pos.ne'] using
      ((Real.continuous_rpow_const hα_pos.le).continuousAt.tendsto.comp h1).const_mul C
  filter_upwards [isOpen_ball.mem_nhds hz, (Metric.tendsto_nhds.mp hlim) ε hε] with w hw hCε
  have hC_le : C * ‖w - z‖ ^ (α : ℝ) ≤ ε := by
    have hnn : 0 ≤ C * ‖w - z‖ ^ (α : ℝ) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hCε
    exact hCε.le
  calc ‖cauchyGreenOp 1 f w - cauchyGreenOp 1 f z -
        wirtingerCLM (highOrderCauchyOp 0 1 f z) (f z) (w - z)‖
      ≤ C * ‖w - z‖ ^ (1 + (α : ℝ)) := hbound w hw
    _ = (C * ‖w - z‖ ^ (α : ℝ)) * ‖w - z‖ := by
        by_cases h0 : w = z
        · subst h0; simp [Real.zero_rpow (by linarith : 1 + (α : ℝ) ≠ 0)]
        · rw [Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr h0)), Real.rpow_one]; ring
    _ ≤ ε * ‖w - z‖ := mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)

private noncomputable def unitDiskProj (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then z else (‖z‖⁻¹ : ℝ) • z

private theorem unitDiskProj_mem (z : ℂ) : unitDiskProj z ∈ closedBall (0 : ℂ) 1 := by
  simp only [unitDiskProj, mem_closedBall, dist_zero_right]
  split_ifs with h
  · exact h
  · push Not at h
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ (by linarith)]

private theorem lipschitzWith_unitDiskProj : LipschitzWith 1 unitDiskProj := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  suffices hsq : ‖unitDiskProj z - unitDiskProj w‖ ^ 2 ≤ ‖z - w‖ ^ 2 by
    nlinarith [norm_nonneg (unitDiskProj z - unitDiskProj w), norm_nonneg (z - w)]
  have hcase : ∀ a b : ℂ, 1 < ‖a‖ → ‖b‖ ≤ 1 → ‖(‖a‖⁻¹ : ℝ) • a - b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
    intro a b ha hb
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg a)), inv_mul_cancel₀ (by linarith),
      real_inner_smul_left]
    have hinner : inner ℝ a b ≤ ‖a‖ :=
      (real_inner_le_norm a b).trans (mul_le_of_le_one_right (norm_nonneg a) hb)
    have hcoeff : 0 ≤ 1 - ‖a‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ha.le)
    have h1 : (1 - ‖a‖⁻¹) * inner ℝ a b ≤ (1 - ‖a‖⁻¹) * ‖a‖ :=
      mul_le_mul_of_nonneg_left hinner hcoeff
    have h2 : (1 - ‖a‖⁻¹) * ‖a‖ = ‖a‖ - 1 := by field_simp [(by linarith : ‖a‖ ≠ 0)]
    nlinarith
  simp only [unitDiskProj]
  split_ifs with hz hw hw
  · exact le_rfl
  · push Not at hw; rw [norm_sub_rev, norm_sub_rev z]; exact hcase w z hw hz
  · push Not at hz; exact hcase z w hz hw
  · push Not at hz hw
    have ha : ‖z‖ ≠ 0 := by linarith
    have hb : ‖w‖ ≠ 0 := by linarith
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, real_inner_smul_left, real_inner_smul_right]
    have hlhs_nn : 0 ≤ 1 ^ 2 - 2 * (‖z‖⁻¹ * (‖w‖⁻¹ * inner ℝ z w)) + 1 ^ 2 := by
      have : ‖z‖⁻¹ * (‖w‖⁻¹ * inner ℝ z w) ≤ 1 := by
        calc ‖z‖⁻¹ * (‖w‖⁻¹ * inner ℝ z w) ≤ ‖z‖⁻¹ * (‖w‖⁻¹ * (‖z‖ * ‖w‖)) := by
              gcongr; exact real_inner_le_norm z w
          _ = 1 := by field_simp [ha, hb]
      linarith
    have hprod : 1 ≤ ‖z‖ * ‖w‖ := by nlinarith
    have hscale : (‖z‖ * ‖w‖) * (1 ^ 2 - 2 * (‖z‖⁻¹ * (‖w‖⁻¹ * inner ℝ z w)) + 1 ^ 2) =
        2 * ‖z‖ * ‖w‖ - 2 * inner ℝ z w := by field_simp [ha, hb]; ring
    nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

private theorem hasDerivAt_annulus_setIntegral_sub_inv_pow
    {G : ℂ → ℂ} (hG : ContinuousOn G (closedBall (0 : ℂ) 2)) (k : ℕ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt
      (fun w : ℂ ↦ ∫ ζ in ball (0 : ℂ) 2 \ ball (0 : ℂ) 1, ((w - ζ) ^ (k + 1))⁻¹ * G ζ)
      (-((k + 1 : ℕ) : ℂ) *
        ∫ ζ in ball (0 : ℂ) 2 \ ball (0 : ℂ) 1, ((z - ζ) ^ (k + 2))⁻¹ * G ζ) z := by
  let A : Set ℂ := ball (0 : ℂ) 2 \ ball (0 : ℂ) 1
  have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hA_sub : A ⊆ closedBall (0 : ℂ) 2 := sdiff_subset.trans ball_subset_closedBall
  have hz_lt : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
  set δ : ℝ := (1 - ‖z‖) / 2 with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  have hdist : ∀ w ∈ ball z δ, ∀ ζ ∈ A, δ ≤ ‖w - ζ‖ := fun w hw ζ hζ ↦ by
    have h1 : 1 ≤ ‖ζ‖ := by simpa [A, mem_ball, dist_zero_right] using hζ.2
    have h2 : ‖w - z‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw
    have h3 : 2 * δ = 1 - ‖z‖ := by rw [hδ_def]; ring
    rw [norm_sub_rev w ζ]; linarith [norm_sub_norm_le w z, norm_sub_norm_le ζ w]
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) 2).image_of_continuousOn hG.norm).bddAbove
  let μ : Measure ℂ := volume.restrict A
  have hA_fin : volume A < ⊤ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hA_fin⟩
  have hcont : ∀ (m : ℕ) {w : ℂ}, w ∈ ball z δ →
      ContinuousOn (fun ζ : ℂ ↦ ((w - ζ) ^ m)⁻¹ * G ζ) A := fun m {w} hw ↦
    (((continuousOn_const.sub continuousOn_id).pow m).inv₀ fun ζ hζ ↦ pow_ne_zero _
      (norm_ne_zero_iff.mp (hδ.trans_le (hdist w hw ζ hζ)).ne')).mul (hG.mono hA_sub)
  have hF_meas : ∀ᶠ w in 𝓝 z,
      AEStronglyMeasurable (fun ζ : ℂ ↦ ((w - ζ) ^ (k + 1))⁻¹ * G ζ) μ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with w hw
    exact (hcont (k + 1) hw).aestronglyMeasurable hA_meas
  have hF_int : Integrable (fun ζ : ℂ ↦ ((z - ζ) ^ (k + 1))⁻¹ * G ζ) μ := by
    refine (integrable_const (max M 0 / δ ^ (k + 1))).mono'
      ((hcont (k + 1) (mem_ball_self hδ)).aestronglyMeasurable hA_meas) ?_
    rw [ae_restrict_iff' hA_meas]
    refine Filter.Eventually.of_forall fun ζ hζ ↦ ?_
    rw [norm_mul, norm_inv, norm_pow, ← div_eq_inv_mul]
    have hge : δ ^ (k + 1) ≤ ‖z - ζ‖ ^ (k + 1) :=
      pow_le_pow_left₀ hδ.le (hdist z (mem_ball_self hδ) ζ hζ) _
    have hMg : ‖G ζ‖ ≤ max M 0 := (hM ⟨ζ, hA_sub hζ, rfl⟩).trans (le_max_left _ _)
    have hδp : 0 < δ ^ (k + 1) := pow_pos hδ _
    gcongr
  have hF'_meas : AEStronglyMeasurable
      (fun ζ : ℂ ↦ -((k + 1 : ℕ) : ℂ) * (((z - ζ) ^ (k + 2))⁻¹ * G ζ)) μ :=
    (continuousOn_const.mul (hcont (k + 2) (mem_ball_self hδ))).aestronglyMeasurable hA_meas
  have hbound : ∀ᵐ ζ ∂μ, ∀ w ∈ ball z δ,
      ‖-((k + 1 : ℕ) : ℂ) * (((w - ζ) ^ (k + 2))⁻¹ * G ζ)‖ ≤
        ((k + 1 : ℕ) : ℝ) * max M 0 / δ ^ (k + 2) := by
    rw [ae_restrict_iff' hA_meas]
    refine Filter.Eventually.of_forall fun ζ hζ w hw ↦ ?_
    rw [norm_mul, norm_neg, Complex.norm_natCast, norm_mul, norm_inv, norm_pow,
      ← div_eq_inv_mul, ← mul_div_assoc]
    have hge : δ ^ (k + 2) ≤ ‖w - ζ‖ ^ (k + 2) := pow_le_pow_left₀ hδ.le (hdist w hw ζ hζ) _
    have hMg : ‖G ζ‖ ≤ max M 0 := (hM ⟨ζ, hA_sub hζ, rfl⟩).trans (le_max_left _ _)
    have hδp : 0 < δ ^ (k + 2) := pow_pos hδ _
    gcongr
  have hderiv_pt : ∀ᵐ ζ ∂μ, ∀ w ∈ ball z δ,
      HasDerivAt (fun u : ℂ ↦ ((u - ζ) ^ (k + 1))⁻¹ * G ζ)
        (-((k + 1 : ℕ) : ℂ) * (((w - ζ) ^ (k + 2))⁻¹ * G ζ)) w := by
    rw [ae_restrict_iff' hA_meas]
    refine Filter.Eventually.of_forall fun ζ hζ w hw ↦ ?_
    have hne : w - ζ ≠ 0 := norm_ne_zero_iff.mp (hδ.trans_le (hdist w hw ζ hζ)).ne'
    have hpow := ((hasDerivAt_id w).sub_const ζ).pow (k + 1)
    refine ((hpow.inv (pow_ne_zero _ hne)).mul_const (G ζ)).congr_deriv ?_
    have hpow_ne : (w - ζ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hne
    change -(↑(k + 1) * (w - ζ) ^ k * 1) / ((w - ζ) ^ (k + 1)) ^ 2 * G ζ =
      -↑(k + 1) * (((w - ζ) ^ (k + 2))⁻¹ * G ζ)
    field_simp [hne, hpow_ne]; ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_ball.mem_nhds (mem_ball_self hδ)) hF_meas hF_int hF'_meas hbound
    (integrable_const _) hderiv_pt).2
  simpa only [integral_const_mul] using hmain

private theorem holderOnWith_deriv_annulusCauchy
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {H : ℝ≥0} {G : ℂ → ℂ} (hG : HolderWith (2 * H) α G) :
    let V : ℂ → ℂ := fun w ↦
      (Real.pi : ℂ)⁻¹ * ∫ ζ in ball (0 : ℂ) 2 \ ball (0 : ℂ) 1, (w - ζ)⁻¹ * G ζ
    DifferentiableOn ℂ V (ball (0 : ℂ) 1) ∧
      ∃ C_V : ℝ≥0, C_V = ⟨(4 / (α : ℝ) + 1) * (8 / (1 - (α : ℝ))), by
          have : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
          have : (α : ℝ) < 1 := by exact_mod_cast hα1
          positivity⟩ ∧
        HolderOnWith (C_V * H) α (deriv V) (ball (0 : ℂ) 1) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα1
  let A : Set ℂ := ball (0 : ℂ) 2 \ ball (0 : ℂ) 1
  have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hG_cont : ContinuousOn G (closedBall (0 : ℂ) 2) := (hG.continuous hα).continuousOn
  let V : ℂ → ℂ := fun w ↦ (Real.pi : ℂ)⁻¹ * ∫ ζ in A, (w - ζ)⁻¹ * G ζ
  have hV_deriv : ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt V (-(Real.pi : ℂ)⁻¹ * ∫ ζ in A, ((z - ζ) ^ 2)⁻¹ * G ζ) z := fun z hz ↦ by
    have h := (hasDerivAt_annulus_setIntegral_sub_inv_pow hG_cont 0 hz).const_mul (Real.pi : ℂ)⁻¹
    simpa [V] using h.congr_deriv (by ring)
  have hV_diff : DifferentiableOn ℂ V (ball (0 : ℂ) 1) :=
    fun z hz ↦ (hV_deriv z hz).differentiableAt.differentiableWithinAt
  have hdV_diff : DifferentiableOn ℂ (deriv V) (ball (0 : ℂ) 1) := hV_diff.deriv isOpen_ball
  have hzero_ann : ∀ z ∈ ball (0 : ℂ) 1, ∫ ζ in A, ((z - ζ) ^ 3)⁻¹ = 0 := by
    intro z hz
    have hV1_zero : ∀ w ∈ ball (0 : ℂ) 1, ∫ ζ in A, ((w - ζ) ^ 1)⁻¹ * (1 : ℂ) = 0 := by
      intro w hw
      have hw1 : ‖w‖ ≤ 1 := (by simpa [mem_ball, dist_zero_right] using hw : ‖w‖ < 1).le
      have hw2 : ‖w‖ ≤ 2 := by linarith
      have hint2 := integrableOn_sub_inv_ball_zero w (r := 2)
      have hsplit : ∫ ζ in ball (0 : ℂ) 2, (w - ζ)⁻¹ =
          (∫ ζ in ball (0 : ℂ) 1, (w - ζ)⁻¹) + ∫ ζ in A, (w - ζ)⁻¹ := by
        rw [← setIntegral_union disjoint_sdiff_self_right hA_meas
          (hint2.mono_set (Metric.ball_subset_ball (by norm_num))) (hint2.mono_set sdiff_subset),
          Set.union_sdiff_cancel (Metric.ball_subset_ball (by norm_num))]
      have h1 := TauCeti.pi_inv_mul_integral_sub_inv_ball_zero zero_le_one w
      have h2 := TauCeti.pi_inv_mul_integral_sub_inv_ball_zero (by norm_num : (0 : ℝ) ≤ 2) w
      simp only [hw1, hw2, ↓reduceIte] at h1 h2
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h1' : ∫ ζ in ball (0 : ℂ) 1, (w - ζ)⁻¹ = (Real.pi : ℂ) * conj w := by
        rw [← h1]; field_simp [hpi]
      have h2' : ∫ ζ in ball (0 : ℂ) 2, (w - ζ)⁻¹ = (Real.pi : ℂ) * conj w := by
        rw [← h2]; field_simp [hpi]
      simp only [pow_one, mul_one]; linear_combination h2' - h1' - hsplit
    have h1 : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → HasDerivAt
        (fun u : ℂ ↦ ∫ ζ in A, ((u - ζ) ^ 1)⁻¹ * (1 : ℂ))
        (-((1 : ℕ) : ℂ) * ∫ ζ in A, ((w - ζ) ^ 2)⁻¹ * (1 : ℂ)) w :=
      fun hw ↦ hasDerivAt_annulus_setIntegral_sub_inv_pow (G := fun _ ↦ (1 : ℂ))
        continuousOn_const 0 hw
    have h2 := hasDerivAt_annulus_setIntegral_sub_inv_pow (G := fun _ ↦ (1 : ℂ))
      continuousOn_const 1 hz
    have hev1 : (fun w : ℂ ↦ ∫ ζ in A, ((w - ζ) ^ 2)⁻¹ * (1 : ℂ)) =ᶠ[𝓝 z] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have hd := (h1 hw).deriv
      have hev_w : (fun u : ℂ ↦ ∫ ζ in A, ((u - ζ) ^ 1)⁻¹ * (1 : ℂ)) =ᶠ[𝓝 w] 0 := by
        filter_upwards [isOpen_ball.mem_nhds hw] with u hu; exact hV1_zero u hu
      have hd0 : deriv (fun u : ℂ ↦ ∫ ζ in A, ((u - ζ) ^ 1)⁻¹ * (1 : ℂ)) w = 0 := by
        rw [hev_w.deriv_eq]; exact deriv_const w 0
      rw [hd0] at hd
      have h1ne : (-((1 : ℕ) : ℂ)) ≠ 0 := by norm_num
      simpa using (mul_eq_zero.mp hd.symm).resolve_left h1ne
    have hd2 := h2.deriv
    have hd1 : deriv (fun w : ℂ ↦ ∫ ζ in A, ((w - ζ) ^ 2)⁻¹ * (1 : ℂ)) z = 0 := by
      rw [hev1.deriv_eq]; exact deriv_const z 0
    have heq_f : (fun w : ℂ ↦ ∫ ζ in A, ((w - ζ) ^ (1 + 1))⁻¹ * (1 : ℂ)) =
        fun w : ℂ ↦ ∫ ζ in A, ((w - ζ) ^ 2)⁻¹ * (1 : ℂ) := rfl
    rw [heq_f, hd1] at hd2
    have h2ne : (-((2 : ℕ) : ℂ)) ≠ 0 := by norm_num
    simpa using (mul_eq_zero.mp hd2.symm).resolve_left h2ne
  have hd2V_bd : ∀ z ∈ ball (0 : ℂ) 1,
      ‖deriv (deriv V) z‖ ≤ (8 / (1 - (α : ℝ)) * (H : ℝ)) * (1 - ‖z‖) ^ ((α : ℝ) - 1) := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
    have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
    have hev : deriv V =ᶠ[𝓝 z]
        fun w : ℂ ↦ -(Real.pi : ℂ)⁻¹ * ∫ ζ in A, ((w - ζ) ^ 2)⁻¹ * G ζ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact (hV_deriv w hw).deriv
    have hint_A_fn : ∀ {F : ℂ → ℂ}, ContinuousOn F (closedBall 0 2 \ ball 0 1) →
        IntegrableOn (fun ζ : ℂ ↦ ((z - ζ) ^ 3)⁻¹ * F ζ) A := fun {F} hF ↦ by
      have hcont : ContinuousOn (fun ζ : ℂ ↦ ((z - ζ) ^ 3)⁻¹ * F ζ)
          (closedBall 0 2 \ ball 0 1) :=
        (((continuousOn_const.sub continuousOn_id).pow 3).inv₀ fun ζ hζ ↦
          pow_ne_zero _ (norm_ne_zero_iff.mp (by
            have h1 : 1 ≤ ‖ζ‖ := by simpa [mem_ball, dist_zero_right] using hζ.2
            change ‖z - ζ‖ ≠ 0
            rw [norm_sub_rev]; linarith [norm_sub_norm_le ζ z]))).mul hF
      exact (hcont.integrableOn_compact ((isCompact_closedBall 0 2).diff isOpen_ball)).mono_set
        (sdiff_subset_sdiff_left ball_subset_closedBall)
    have hd2 : deriv (deriv V) z =
        (2 / (Real.pi : ℂ)) * ∫ ζ in A, ((z - ζ) ^ 3)⁻¹ * (G ζ - G z) := by
      rw [hev.deriv_eq,
        ((hasDerivAt_annulus_setIntegral_sub_inv_pow hG_cont 1 hz).const_mul _).deriv]
      have hintG := hint_A_fn (hG_cont.mono sdiff_subset)
      have hintC := hint_A_fn (continuousOn_const (c := G z))
      have hsub_eq : (∫ ζ in A, ((z - ζ) ^ 3)⁻¹ * (G ζ - G z)) =
          ∫ ζ in A, ((z - ζ) ^ 3)⁻¹ * G ζ := by
        have h := integral_sub hintG hintC
        rw [integral_mul_const, hzero_ann z hz, zero_mul, sub_zero] at h
        rw [← h]; exact setIntegral_congr_fun hA_meas fun ζ _ ↦ by ring
      rw [hsub_eq]; push_cast; ring
    let Ann : Set ℂ := {ζ : ℂ | 1 - ‖z‖ ≤ ‖ζ - z‖ ∧ ‖ζ - z‖ ≤ 3}
    have hA_sub_Ann : A ⊆ Ann := fun ζ hζ ↦ by
      have h1 : ‖ζ‖ < 2 := by simpa [A, mem_ball, dist_zero_right] using hζ.1
      have h2 : 1 ≤ ‖ζ‖ := by simpa [A, mem_ball, dist_zero_right] using hζ.2
      exact ⟨by linarith [norm_sub_norm_le ζ z], by linarith [norm_sub_le ζ z]⟩
    have hcont_ann : ContinuousOn (fun ζ : ℂ ↦ (2 * (H : ℝ)) * ‖ζ - z‖ ^ ((α : ℝ) - 3)) Ann :=
      continuousOn_const.mul ((continuous_id.sub continuous_const).norm.continuousOn.rpow
        continuousOn_const fun ζ hζ ↦ Or.inl (h1z.trans_le hζ.1).ne')
    have hcomp_ann : IsCompact Ann :=
      (isCompact_closedBall z 3).of_isClosed_subset
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
        fun ζ hζ ↦ by simpa [mem_closedBall, dist_eq_norm] using hζ.2
    have hint_ann : IntegrableOn (fun ζ : ℂ ↦ (2 * (H : ℝ)) * ‖ζ - z‖ ^ ((α : ℝ) - 3)) Ann :=
      hcont_ann.integrableOn_compact hcomp_ann
    have hint_diffA := hint_A_fn (F := fun ζ ↦ G ζ - G z)
      ((hG_cont.mono sdiff_subset).sub (continuousOn_const (c := G z)))
    rw [hd2, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    calc 2 / Real.pi * ‖∫ ζ in A, ((z - ζ) ^ 3)⁻¹ * (G ζ - G z)‖
        ≤ 2 / Real.pi * ∫ ζ in A, ‖((z - ζ) ^ 3)⁻¹ * (G ζ - G z)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ 2 / Real.pi * ∫ ζ in A, (2 * (H : ℝ)) * ‖ζ - z‖ ^ ((α : ℝ) - 3) := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint_diffA.norm (hint_ann.mono_set hA_sub_Ann)
              hA_meas fun ζ hζ ↦ ?_)
            (by positivity)
          have hpos : 0 < ‖ζ - z‖ := h1z.trans_le (hA_sub_Ann hζ).1
          rw [norm_mul, norm_inv, norm_pow, norm_sub_rev z ζ]
          have hGdiff : ‖G ζ - G z‖ ≤ (2 * (H : ℝ)) * ‖ζ - z‖ ^ (α : ℝ) := by
            simpa [dist_eq_norm] using hG.dist_le ζ z
          calc (‖ζ - z‖ ^ 3)⁻¹ * ‖G ζ - G z‖
              ≤ (‖ζ - z‖ ^ 3)⁻¹ * ((2 * (H : ℝ)) * ‖ζ - z‖ ^ (α : ℝ)) := by gcongr
            _ = (2 * (H : ℝ)) * ‖ζ - z‖ ^ ((α : ℝ) - 3) := by
                rw [show ((α : ℝ) - 3) = (α : ℝ) + (-3 : ℝ) by ring, Real.rpow_add hpos,
                  Real.rpow_neg hpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast]; ring
      _ ≤ 2 / Real.pi * ∫ ζ in Ann, (2 * (H : ℝ)) * ‖ζ - z‖ ^ ((α : ℝ) - 3) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_ann
            (Filter.Eventually.of_forall fun _ ↦ by positivity) hA_sub_Ann.eventuallySubset)
            (by positivity)
      _ ≤ 2 / Real.pi *
            ((2 * (H : ℝ)) * ((2 * Real.pi / (1 - (α : ℝ))) * (1 - ‖z‖) ^ ((α : ℝ) - 1))) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (integral_annulus_norm_sub_rpow_sub_three_le hα1 h1z (by linarith [norm_nonneg z]) z)
            (by positivity)) (by positivity)
      _ = (8 / (1 - (α : ℝ)) * (H : ℝ)) * (1 - ‖z‖) ^ ((α : ℝ) - 1) := by
          field_simp [Real.pi_ne_zero]; ring
  let C_V : ℝ≥0 := ⟨(4 / (α : ℝ) + 1) * (8 / (1 - (α : ℝ))), by positivity⟩
  refine ⟨hV_diff, C_V, rfl, HolderOnWith.of_dist_le fun z hz w hw ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (deriv V z), norm_sub_rev z]
  have hhl := hardyLittlewood_ball_one hα hα1 (by positivity) hdV_diff hd2V_bd hz hw
  change ‖deriv V w - deriv V z‖ ≤
    (((4 / (α : ℝ) + 1) * (8 / (1 - (α : ℝ)))) * (H : ℝ)) * ‖w - z‖ ^ (α : ℝ)
  linarith [show ((4 / (α : ℝ) + 1) * (8 / (1 - (α : ℝ))) * (H : ℝ)) * ‖w - z‖ ^ (α : ℝ) =
    (4 / (α : ℝ) + 1) * (8 / (1 - (α : ℝ)) * (H : ℝ)) * ‖w - z‖ ^ (α : ℝ) by ring]

private theorem exists_holderSeminorm_highOrderCauchyOp_zero_one_le
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ, IsDiskCkAlpha 0 α 1 f →
      IsDiskCkAlpha 0 α 1 (highOrderCauchyOp 0 1 f) ∧
        holderSeminorm α 1 (highOrderCauchyOp 0 1 f) ≤ C * holderSeminorm α 1 f := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα1
  obtain ⟨C_TC, hC_TC⟩ :=
    TauCeti.exists_contDiffOn_holderOnWith_fderiv_pi_inv_smul_integral_sub_inv_smul
      (F := ℂ) hα hα1 (0 : ℂ) (r := 2) (R := 1) (by norm_num) zero_le_one
  let C_V : ℝ≥0 := ⟨(4 / (α : ℝ) + 1) * (8 / (1 - (α : ℝ))), by positivity⟩
  refine ⟨(3 * C_TC + C_V : ℝ≥0) + 1, by positivity, fun f hf_orig ↦ ?_⟩
  have hf := isDiskCkAlpha_iff.mp hf_orig
  have hmh : MemHolder α ((closedBall (0 : ℂ) 1).domRestrict f) := by
    simpa using hf.2 0 0 rfl
  let H : ℝ≥0 := nnHolderNorm α ((closedBall (0 : ℂ) 1).domRestrict f)
  have hH_coe : (H : ℝ) = holderSeminorm α 1 f := by rw [holderSeminorm_def]
  let g : ℂ → ℂ := fun z ↦ f z - f 0
  have hg_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g z‖ ≤ H := fun z hz ↦ by
    have h1 := norm_sub_le_holderSeminorm hmh hz (mem_closedBall_self zero_le_one)
    have h2 : ‖z - 0‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
    have h3 : ‖z - 0‖ ^ (α : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow (norm_nonneg _) h2 hα_pos.le
    rw [← hH_coe] at h1
    calc ‖g z‖ ≤ (H : ℝ) * ‖z - 0‖ ^ (α : ℝ) := h1
      _ ≤ (H : ℝ) * 1 := by gcongr
      _ = H := mul_one _
  let χ : ℂ → ℝ := fun z ↦ max 0 (min 1 (2 - ‖z‖))
  have hχ_bounds : ∀ z : ℂ, 0 ≤ χ z ∧ χ z ≤ 1 := fun z ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_lip : ∀ z w : ℂ, |χ z - χ w| ≤ ‖z - w‖ := fun z w ↦ by
    have h1 : |(2 - ‖z‖) - (2 - ‖w‖)| ≤ ‖z - w‖ := by
      rw [show (2 - ‖z‖) - (2 - ‖w‖) = -(‖z‖ - ‖w‖) by ring, abs_neg]
      exact abs_norm_sub_norm_le z w
    have h2 : |min 1 (2 - ‖z‖) - min 1 (2 - ‖w‖)| ≤ |(2 - ‖z‖) - (2 - ‖w‖)| :=
      (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
    exact ((abs_max_sub_max_le_max _ _ _ _).trans (by simp)).trans (h2.trans h1)
  let G : ℂ → ℂ := fun z ↦ (χ z : ℂ) * g (unitDiskProj z)
  have hG_supp : Function.support G ⊆ closedBall (0 : ℂ) 2 := fun z hz ↦ by
    by_contra hnot
    have hgt : 2 < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hnot
    have hχ0 : χ z = 0 := by
      have hm : min 1 (2 - ‖z‖) = 2 - ‖z‖ := min_eq_right (by linarith)
      simp only [χ, hm, max_eq_left (by linarith : 2 - ‖z‖ ≤ 0)]
    exact hz (by simp [G, hχ0])
  have hG_bd : ∀ z : ℂ, ‖G z‖ ≤ H := fun z ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_bounds z).1]
    exact (mul_le_mul_of_nonneg_left (hg_bd _ (unitDiskProj_mem z)) (hχ_bounds z).1).trans
      (mul_le_of_le_one_left (NNReal.coe_nonneg H) (hχ_bounds z).2)
  have hG_hol : HolderWith (2 * H) α G := by
    rw [← holderOnWith_univ]
    refine HolderOnWith.of_dist_le fun z _ w _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsplit : G z - G w =
        (χ z : ℂ) * (g (unitDiskProj z) - g (unitDiskProj w)) +
          ((χ z - χ w : ℝ) : ℂ) * g (unitDiskProj w) := by simp [G]; ring
    have hterm1 : ‖(χ z : ℂ) * (g (unitDiskProj z) - g (unitDiskProj w))‖ ≤
        (H : ℝ) * ‖z - w‖ ^ (α : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_bounds z).1]
      have hproj : ‖unitDiskProj z - unitDiskProj w‖ ≤ ‖z - w‖ := by
        simpa [dist_eq_norm] using lipschitzWith_unitDiskProj.dist_le_mul z w
      have hgd : ‖g (unitDiskProj z) - g (unitDiskProj w)‖ ≤
          (H : ℝ) * ‖unitDiskProj z - unitDiskProj w‖ ^ (α : ℝ) := by
        simpa [g, sub_sub_sub_cancel_right, hH_coe] using
          norm_sub_le_holderSeminorm hmh (unitDiskProj_mem z) (unitDiskProj_mem w)
      calc χ z * ‖g (unitDiskProj z) - g (unitDiskProj w)‖
          ≤ 1 * ((H : ℝ) * ‖unitDiskProj z - unitDiskProj w‖ ^ (α : ℝ)) :=
            mul_le_mul (hχ_bounds z).2 hgd (norm_nonneg _) zero_le_one
        _ ≤ (H : ℝ) * ‖z - w‖ ^ (α : ℝ) := by rw [one_mul]; gcongr
    have hterm2 : ‖((χ z - χ w : ℝ) : ℂ) * g (unitDiskProj w)‖ ≤ (H : ℝ) * ‖z - w‖ ^ (α : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hχ_pow : |χ z - χ w| ≤ ‖z - w‖ ^ (α : ℝ) := by
        by_cases h1 : ‖z - w‖ ≤ 1
        · calc |χ z - χ w| ≤ ‖z - w‖ := hχ_lip z w
            _ = ‖z - w‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ‖z - w‖ ^ (α : ℝ) := by
                by_cases h0 : ‖z - w‖ = 0
                · simp [h0, Real.zero_rpow hα_pos.ne']
                · exact Real.rpow_le_rpow_of_exponent_ge
                    (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) h1 hα_lt.le
        · push Not at h1
          have h1_le : (1 : ℝ) ≤ ‖z - w‖ ^ (α : ℝ) := by
            simpa using Real.rpow_le_rpow zero_le_one h1.le hα_pos.le
          have habs1 : |χ z - χ w| ≤ 1 := abs_le.mpr
            ⟨by linarith [(hχ_bounds z).1, (hχ_bounds w).2],
              by linarith [(hχ_bounds z).2, (hχ_bounds w).1]⟩
          exact habs1.trans h1_le
      calc |χ z - χ w| * ‖g (unitDiskProj w)‖
          ≤ ‖z - w‖ ^ (α : ℝ) * (H : ℝ) :=
            mul_le_mul hχ_pow (hg_bd _ (unitDiskProj_mem w)) (norm_nonneg _)
              (Real.rpow_nonneg (norm_nonneg _) _)
        _ = (H : ℝ) * ‖z - w‖ ^ (α : ℝ) := mul_comm _ _
    rw [hsplit]
    calc ‖(χ z : ℂ) * (g (unitDiskProj z) - g (unitDiskProj w)) +
            ((χ z - χ w : ℝ) : ℂ) * g (unitDiskProj w)‖
        ≤ (H : ℝ) * ‖z - w‖ ^ (α : ℝ) + (H : ℝ) * ‖z - w‖ ^ (α : ℝ) :=
          (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
      _ = ((2 * H : ℝ≥0) : ℝ) * ‖z - w‖ ^ (α : ℝ) := by push_cast; ring
  have hTC := hC_TC hG_supp hG_hol hG_bd
  obtain ⟨hTG_cd, hTG_hol, _, _⟩ := hTC
  let T_G : ℂ → ℂ := fun w ↦ (Real.pi : ℂ)⁻¹ * ∫ ζ, (w - ζ)⁻¹ * G ζ
  let V : ℂ → ℂ := fun w ↦
    (Real.pi : ℂ)⁻¹ * ∫ ζ in ball (0 : ℂ) 2 \ ball (0 : ℂ) 1, (w - ζ)⁻¹ * G ζ
  obtain ⟨hV_diff, C_V', hCV_eq, hV_hol⟩ := holderOnWith_deriv_annulusCauchy hα hα1 hG_hol
  have hdecomp : ∀ w ∈ ball (0 : ℂ) 1, cauchyGreenOp 1 f w = f 0 * conj w + T_G w - V w := by
    intro w hw
    have hw1 : ‖w‖ ≤ 1 := (by simpa [mem_ball, dist_zero_right] using hw : ‖w‖ < 1).le
    have hint_all : Integrable (fun ζ : ℂ ↦ (w - ζ)⁻¹ * G ζ) := by
      have h1 := integrableOn_sub_inv_mul_bounded_closedBall (hG_hol.continuous hα).continuousOn
        (fun ζ _ ↦ hG_bd ζ) w (R := 2)
      exact (integrableOn_iff_integrable_of_support_subset
        (fun ζ hζ ↦ hG_supp fun h0 ↦ hζ (by simp [h0]))).mp h1
    have hTG_ball : ∫ ζ, (w - ζ)⁻¹ * G ζ = ∫ ζ in ball (0 : ℂ) 2, (w - ζ)⁻¹ * G ζ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun ζ hζ ↦ by by_contra h; exact hζ (hG_supp fun h0 ↦ h (by simp [h0]))),
        ← setIntegral_congr_set (ball_ae_eq_closedBall (0 : ℂ) 2)]
    have hsplit : ∫ ζ in ball (0 : ℂ) 2, (w - ζ)⁻¹ * G ζ =
        (∫ ζ in ball (0 : ℂ) 1, (w - ζ)⁻¹ * G ζ) +
          ∫ ζ in ball (0 : ℂ) 2 \ ball (0 : ℂ) 1, (w - ζ)⁻¹ * G ζ := by
      rw [← setIntegral_union disjoint_sdiff_self_right
        (measurableSet_ball.diff measurableSet_ball)
        (hint_all.integrableOn.mono_set (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)))
        (hint_all.integrableOn.mono_set sdiff_subset),
        Set.union_sdiff_cancel (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2))]
    have hG_on_B1 : EqOn (fun ζ ↦ (w - ζ)⁻¹ * G ζ) (fun ζ ↦ (w - ζ)⁻¹ * (f ζ - f 0))
        (ball (0 : ℂ) 1) := fun ζ hζ ↦ by
      have h1 : ‖ζ‖ ≤ 1 := (by simpa [mem_ball, dist_zero_right] using hζ : ‖ζ‖ < 1).le
      have hχ1 : χ ζ = 1 := by
        have hm : min 1 (2 - ‖ζ‖) = 1 := min_eq_left (by linarith)
        simp only [χ, hm, max_eq_right zero_le_one]
      simp [G, hχ1, unitDiskProj, h1, g]
    have hB1_eq : (Real.pi : ℂ)⁻¹ * ∫ ζ in ball (0 : ℂ) 1, (w - ζ)⁻¹ * G ζ =
        cauchyGreenOp 1 f w - f 0 * conj w := by
      rw [setIntegral_congr_fun measurableSet_ball hG_on_B1]
      have hconst : (Real.pi : ℂ)⁻¹ * ∫ ζ in ball (0 : ℂ) 1, (w - ζ)⁻¹ * f 0 = f 0 * conj w := by
        rw [integral_mul_const, ← mul_assoc,
          TauCeti.pi_inv_mul_integral_sub_inv_ball_zero zero_le_one]
        simp [hw1, mul_comm]
      have hint_c : IntegrableOn (fun ζ : ℂ ↦ (w - ζ)⁻¹ * f 0) (ball (0 : ℂ) 1) :=
        (integrableOn_sub_inv_ball_zero w).mul_const _
      have hint_f : IntegrableOn (fun ζ : ℂ ↦ (w - ζ)⁻¹ * f ζ) (ball (0 : ℂ) 1) :=
        ((hint_all.integrableOn.congr_fun hG_on_B1 measurableSet_ball).add hint_c).congr
          (Filter.Eventually.of_forall fun ζ ↦ by dsimp; ring)
      rw [cauchyGreenOp_apply, ← hconst, ← mul_sub, ← integral_sub hint_f hint_c]
      congr 1; exact setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ by ring
    have hTV : T_G w - V w = (Real.pi : ℂ)⁻¹ * ∫ ζ in ball (0 : ℂ) 1, (w - ζ)⁻¹ * G ζ := by
      simp only [T_G, V, hTG_ball, hsplit]; ring
    linear_combination -hTV - hB1_eq
  have hEq_ball : ∀ z ∈ ball (0 : ℂ) 1,
      highOrderCauchyOp 0 1 f z = TauCeti.wirtingerDeriv T_G z 1 - deriv V z := by
    intro z hz
    have hfd_T1 := (hasFDerivAt_cauchyGreenOp_ball_one hα hα1 hf_orig hz).fderiv
    have hlhs : TauCeti.wirtingerDeriv (cauchyGreenOp 1 f) z 1 = highOrderCauchyOp 0 1 f z := by
      rw [TauCeti.wirtingerDeriv_apply, hfd_T1, smul_eq_mul, smul_eq_mul,
        wirtingerCLM_apply, wirtingerCLM_apply]
      have hI1 : Complex.I • (1 : ℂ) = Complex.I := by rw [smul_eq_mul, mul_one]
      rw [hI1, map_one, Complex.conj_I,
        show Complex.I * (highOrderCauchyOp 0 1 f z * Complex.I + f z * -Complex.I) =
          (highOrderCauchyOp 0 1 f z - f z) * Complex.I ^ 2 by ring, Complex.I_sq]
      ring
    have hev : cauchyGreenOp 1 f =ᶠ[𝓝 z] fun w ↦ f 0 * conj w + T_G w - V w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact hdecomp w hw
    have hd_conj : DifferentiableAt ℝ (fun w : ℂ ↦ f 0 * conj w) z :=
      (differentiableAt_const _).mul Complex.conjCLE.differentiableAt
    have hd_TG : DifferentiableAt ℝ T_G z :=
      (hTG_cd.contDiffAt (isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (by norm_num) hz))).differentiableAt one_ne_zero
    have hd_V : DifferentiableAt ℂ V z := hV_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hw_conj : TauCeti.wirtingerDeriv (fun w : ℂ ↦ f 0 * conj w) z 1 = 0 := by
      have hcomp : (ContinuousLinearMap.lsmul ℝ ℂ (f 0)).comp
          Complex.conjCLE.toContinuousLinearMap = wirtingerCLM 0 (f 0) := by
        ext v; simp [wirtingerCLM_apply]
      have hfd : fderiv ℝ (fun w : ℂ ↦ f 0 * conj w) z = wirtingerCLM 0 (f 0) := by
        rw [← hcomp]; exact ((ContinuousLinearMap.lsmul ℝ ℂ (f 0)).comp
          Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.fderiv
      have hI1 : Complex.I • (1 : ℂ) = Complex.I := by rw [smul_eq_mul, mul_one]
      rw [TauCeti.wirtingerDeriv_apply, hfd, hI1, wirtingerCLM_apply,
        wirtingerCLM_apply, map_one, Complex.conj_I]
      simp only [mul_one, zero_add, zero_mul, mul_neg, smul_eq_mul, sub_neg_eq_add, mul_eq_zero,
        inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
      rw [mul_left_comm, Complex.I_mul_I]
      ring
    have hw_V : TauCeti.wirtingerDeriv V z 1 = deriv V z := by
      rw [hd_V.wirtingerDeriv_eq_fderiv]; rfl
    have hrhs : TauCeti.wirtingerDeriv (cauchyGreenOp 1 f) z 1 =
        TauCeti.wirtingerDeriv T_G z 1 - deriv V z := by
      rw [hev.wirtingerDeriv_eq]
      have h1 : TauCeti.wirtingerDeriv ((fun w ↦ f 0 * conj w + T_G w) - V) z 1 =
          TauCeti.wirtingerDeriv (fun w ↦ f 0 * conj w + T_G w) z 1 -
            TauCeti.wirtingerDeriv V z 1 :=
        congrArg (fun L ↦ L 1)
          (TauCeti.wirtingerDeriv_sub (hd_conj.add hd_TG) (hd_V.restrictScalars ℝ))
      have h2 : TauCeti.wirtingerDeriv (fun w ↦ f 0 * conj w + T_G w) z 1 =
          TauCeti.wirtingerDeriv (fun w ↦ f 0 * conj w) z 1 + TauCeti.wirtingerDeriv T_G z 1 :=
        congrArg (fun L ↦ L 1) (TauCeti.wirtingerDeriv_add hd_conj hd_TG)
      change TauCeti.wirtingerDeriv ((fun w ↦ f 0 * conj w + T_G w) - V) z 1 = _
      rw [h1, h2, hw_conj, zero_add, hw_V]
    exact hlhs.symm.trans hrhs
  have hhol_ball : HolderOnWith ((3 * C_TC + C_V) * H) α (highOrderCauchyOp 0 1 f)
      (ball (0 : ℂ) 1) := by
    refine HolderOnWith.of_dist_le fun z hz w hw ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hEq_ball z hz, hEq_ball w hw]
    have hTG_sub : ‖TauCeti.wirtingerDeriv T_G z 1 - TauCeti.wirtingerDeriv T_G w 1‖ ≤
        ‖fderiv ℝ T_G z - fderiv ℝ T_G w‖ := by
      simpa using TauCeti.norm_wirtingerDeriv_apply_sub_le z w (1 : ℂ)
    have hTG_d : ‖fderiv ℝ T_G z - fderiv ℝ T_G w‖ ≤
        ((3 * C_TC) * H : ℝ≥0) * ‖z - w‖ ^ (α : ℝ) := by
      have h := hTG_hol.dist_le (ball_subset_closedBall hz) (ball_subset_closedBall hw)
      have h3 : (C_TC * (2 * H + H) : ℝ≥0) = (3 * C_TC) * H := by ring
      simpa [T_G, dist_eq_norm, h3] using h
    have hV_d : ‖deriv V z - deriv V w‖ ≤ (C_V * H : ℝ≥0) * ‖z - w‖ ^ (α : ℝ) := by
      have h := hV_hol.dist_le hz hw
      have hCV_eq' : C_V' = C_V := by ext; simp [hCV_eq, C_V]
      rw [hCV_eq'] at h
      simpa [V, dist_eq_norm] using h
    have htri : ‖TauCeti.wirtingerDeriv T_G z 1 - deriv V z -
        (TauCeti.wirtingerDeriv T_G w 1 - deriv V w)‖ ≤
        ‖TauCeti.wirtingerDeriv T_G z 1 - TauCeti.wirtingerDeriv T_G w 1‖ +
          ‖deriv V z - deriv V w‖ := by
      have : TauCeti.wirtingerDeriv T_G z 1 - deriv V z -
          (TauCeti.wirtingerDeriv T_G w 1 - deriv V w) =
          (TauCeti.wirtingerDeriv T_G z 1 - TauCeti.wirtingerDeriv T_G w 1) -
            (deriv V z - deriv V w) := by ring
      rw [this]; exact norm_sub_le _ _
    calc _ ≤ ((3 * C_TC) * H : ℝ≥0) * ‖z - w‖ ^ (α : ℝ) +
            (C_V * H : ℝ≥0) * ‖z - w‖ ^ (α : ℝ) := by linarith
      _ = (((3 * C_TC + C_V) * H : ℝ≥0) : ℝ) * ‖z - w‖ ^ (α : ℝ) := by push_cast; ring
  have hcont_cl := continuousOn_highOrderCauchyOp_zero_closedBall hα zero_lt_one hf_orig
  have hhol_cl := holderOnWith_closedBall_of_ball_of_continuousOn zero_lt_one hcont_cl hhol_ball
  refine ⟨isDiskCkAlpha_iff.mpr ⟨by rw [Nat.cast_zero, contDiffOn_zero]; exact hcont_cl,
      fun i j hij ↦ ?_⟩, ?_⟩
  · have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj; simp only [wirtingerIter_zero_zero]
    exact ⟨(3 * C_TC + C_V) * H, HolderWith.restrict_iff.mpr hhol_cl⟩
  · have hle := holderSeminorm_le_of_holderOnWith hhol_cl
    rw [NNReal.coe_mul, hH_coe] at hle
    have hnn := holderSeminorm_nonneg α 1 f
    linarith

private theorem setIntegral_ball_rescale {R : ℝ} (hR : 0 < R) (g : ℂ → ℂ) :
    ∫ ζ in ball (0 : ℂ) R, g ζ = (R ^ 2 : ℝ) • ∫ η in ball (0 : ℂ) 1, g ((R : ℂ) * η) := by
  have hball : (R : ℝ) • ball (0 : ℂ) 1 = ball (0 : ℂ) R := smul_unitBall_of_pos hR
  have h := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure ℂ)) g (ball (0 : ℂ) 1) hR
  rw [Complex.finrank_real_complex, hball] at h
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  have h' : (R ^ 2 : ℝ) • ∫ η in ball (0 : ℂ) 1, g (R • η) = ∫ ζ in ball (0 : ℂ) R, g ζ := by
    rw [h, smul_smul, mul_inv_cancel₀ hR2, one_smul]
  simpa only [Complex.real_smul] using h'.symm

private theorem cauchyGreenOp_rescale {R : ℝ} (hR : 0 < R) (f : ℂ → ℂ) (z : ℂ) :
    cauchyGreenOp R f z =
      (R : ℂ) * cauchyGreenOp 1 (fun u ↦ f ((R : ℂ) * u)) ((R : ℂ)⁻¹ * z) := by
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [cauchyGreenOp_apply, cauchyGreenOp_apply, setIntegral_ball_rescale hR,
    Complex.real_smul, Complex.ofReal_pow, mul_left_comm (R : ℂ) (Real.pi : ℂ)⁻¹]
  congr 1
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun η _ ↦ ?_
  have hfac : z - (R : ℂ) * η = (R : ℂ) * ((R : ℂ)⁻¹ * z - η) := by field_simp [hR_ne]
  calc (R : ℂ) ^ 2 * ((z - (R : ℂ) * η)⁻¹ * f ((R : ℂ) * η))
      = (R : ℂ) * (((R : ℂ) * ((R : ℂ) * ((R : ℂ)⁻¹ * z - η))⁻¹) * f ((R : ℂ) * η)) := by
        rw [← hfac]; ring
    _ = (R : ℂ) * (((R : ℂ)⁻¹ * z - η)⁻¹ * f ((R : ℂ) * η)) := by
        rw [mul_inv]; field_simp [hR_ne]

private theorem highOrderCauchyOp_zero_rescale {R : ℝ} (hR : 0 < R) (f : ℂ → ℂ) (z : ℂ) :
    highOrderCauchyOp 0 R f z =
      highOrderCauchyOp 0 1 (fun u ↦ f ((R : ℂ) * u)) ((R : ℂ)⁻¹ * z) := by
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [highOrderCauchyOp_zero_apply, highOrderCauchyOp_zero_apply, setIntegral_ball_rescale hR,
    Complex.real_smul, Complex.ofReal_pow, mul_inv_cancel_left₀ hR_ne, ← integral_const_mul]
  congr 1; refine setIntegral_congr_fun measurableSet_ball fun η _ ↦ ?_
  have hfac : (R : ℂ) * η - z = (R : ℂ) * (η - (R : ℂ)⁻¹ * z) := by field_simp [hR_ne]
  rw [hfac, mul_pow]; field_simp [hR_ne]

private theorem isDiskCkAlpha_zero_rescale {α : ℝ≥0} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf_orig : IsDiskCkAlpha 0 α R f) :
    IsDiskCkAlpha 0 α 1 (fun u ↦ f ((R : ℂ) * u)) ∧
      holderSeminorm α 1 (fun u ↦ f ((R : ℂ) * u)) ≤ R ^ (α : ℝ) * holderSeminorm α R f := by
  have hf := isDiskCkAlpha_iff.mp hf_orig
  have hf_cont : ContinuousOn f (closedBall (0 : ℂ) R) := by
    have := hf.1; rwa [Nat.cast_zero, contDiffOn_zero] at this
  have hmaps : MapsTo (fun u : ℂ ↦ (R : ℂ) * u)
      (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) R) := by
    intro u hu; rw [mem_closedBall, dist_zero_right] at hu ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]; nlinarith
  have hhol : HolderOnWith (nnHolderNorm α ((closedBall (0 : ℂ) R).domRestrict f) *
      R.toNNReal ^ (α : ℝ)) α (fun u ↦ f ((R : ℂ) * u)) (closedBall (0 : ℂ) 1) := by
    refine HolderOnWith.of_dist_le fun u hu v hv ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hmh : MemHolder α ((closedBall (0 : ℂ) R).domRestrict f) := by simpa using hf.2 0 0 rfl
    have h1 := norm_sub_le_holderSeminorm hmh (hmaps hu) (hmaps hv)
    have h2 : ‖(R : ℂ) * u - (R : ℂ) * v‖ = R * ‖u - v‖ := by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [h2, Real.mul_rpow hR.le (norm_nonneg _)] at h1
    simpa [holderSeminorm_def, Real.coe_toNNReal R hR.le, mul_assoc, mul_left_comm] using h1
  refine ⟨isDiskCkAlpha_iff.mpr ⟨by
      rw [Nat.cast_zero, contDiffOn_zero]
      exact hf_cont.comp (continuousOn_const.mul continuousOn_id) hmaps,
      fun i j hij ↦ by
        have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        subst hi; subst hj; simp only [wirtingerIter_zero_zero]
        exact ⟨_, HolderWith.restrict_iff.mpr hhol⟩⟩, ?_⟩
  have hle := holderSeminorm_le_of_holderOnWith hhol
  simpa [holderSeminorm_def, Real.coe_toNNReal R hR.le, mul_comm] using hle

/-- **Lemma 3.3 (Hölder seminorm bound, `main.tex:284`)**: there exists a constant `C > 0`
depending only on `α ∈ (0, 1)` (strictly independent of `R > 0`) such that for every `R > 0` and
`f ∈ C^α(D_R)`, `^2 T f ∈ C^α(D_R)` and `H_α[^2 T f] ≤ C * H_α[f]`. -/
theorem holderSeminorm_highOrderCauchyOp_zero_le
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : ℂ → ℂ, IsDiskCkAlpha 0 α R f →
      IsDiskCkAlpha 0 α R (highOrderCauchyOp 0 R f) ∧
        holderSeminorm α R (highOrderCauchyOp 0 R f) ≤ C * holderSeminorm α R f := by
  obtain ⟨C, hC_pos, hC⟩ := exists_holderSeminorm_highOrderCauchyOp_zero_one_le hα hα1
  refine ⟨C, hC_pos, fun R hR f hf ↦ ?_⟩
  obtain ⟨hfR, hsemR⟩ := isDiskCkAlpha_zero_rescale hR hf
  obtain ⟨hT1_orig, hsem1⟩ := hC _ hfR
  have hT1 := isDiskCkAlpha_iff.mp hT1_orig
  have hmaps : MapsTo (fun z : ℂ ↦ (R : ℂ)⁻¹ * z) (closedBall (0 : ℂ) R)
      (closedBall (0 : ℂ) 1) := by
    intro z hz; rw [mem_closedBall, dist_zero_right] at hz ⊢
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact (inv_mul_le_iff₀ hR).mpr (by linarith)
  let K : ℝ≥0 := nnHolderNorm α ((closedBall (0 : ℂ) 1).domRestrict
    (highOrderCauchyOp 0 1 (fun u ↦ f ((R : ℂ) * u))))
  have hhol : HolderOnWith (K * (R⁻¹).toNNReal ^ (α : ℝ)) α (highOrderCauchyOp 0 R f)
      (closedBall (0 : ℂ) R) := by
    refine HolderOnWith.of_dist_le fun z hz w hw ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, highOrderCauchyOp_zero_rescale hR,
      highOrderCauchyOp_zero_rescale hR]
    have hmh1 : MemHolder α ((closedBall (0 : ℂ) 1).domRestrict
        (highOrderCauchyOp 0 1 (fun u ↦ f ((R : ℂ) * u)))) := by simpa using hT1.2 0 0 rfl
    have h1 := norm_sub_le_holderSeminorm hmh1 (hmaps hz) (hmaps hw)
    have h2 : ‖(R : ℂ)⁻¹ * z - (R : ℂ)⁻¹ * w‖ = R⁻¹ * ‖z - w‖ := by
      rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [h2, Real.mul_rpow (inv_nonneg.mpr hR.le) (norm_nonneg _)] at h1
    simpa [K, holderSeminorm_def, Real.coe_toNNReal R⁻¹ (inv_nonneg.mpr hR.le),
      mul_assoc, mul_left_comm] using h1
  refine ⟨isDiskCkAlpha_iff.mpr ⟨by
      rw [Nat.cast_zero, contDiffOn_zero]
      exact continuousOn_highOrderCauchyOp_zero_closedBall hα hR hf,
      fun i j hij ↦ by
        have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        subst hi; subst hj; simp only [wirtingerIter_zero_zero]
        exact ⟨_, HolderWith.restrict_iff.mpr hhol⟩⟩, ?_⟩
  have hle := holderSeminorm_le_of_holderOnWith hhol
  rw [NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal R⁻¹ (inv_nonneg.mpr hR.le),
    Real.inv_rpow hR.le] at hle
  have hK_eq : (K : ℝ) =
      holderSeminorm α 1 (highOrderCauchyOp 0 1 (fun u ↦ f ((R : ℂ) * u))) := by
    rw [holderSeminorm_def]
  have hRα_ne : R ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  calc holderSeminorm α R (highOrderCauchyOp 0 R f)
      ≤ (K : ℝ) * (R ^ (α : ℝ))⁻¹ := hle
    _ ≤ (C * (R ^ (α : ℝ) * holderSeminorm α R f)) * (R ^ (α : ℝ))⁻¹ := by
        rw [hK_eq]
        exact mul_le_mul_of_nonneg_right
          (hsem1.trans (mul_le_mul_of_nonneg_left hsemR hC_pos.le)) (by positivity)
    _ = C * holderSeminorm α R f := by field_simp [hRα_ne]

/-- **Lemma 3.3 (`k = 0` base case, `main.tex:281–285`)**: for `0 < R`, `0 < α < 1`, and
`f ∈ C^α(D_R)`, `T f ∈ C^{1+α}(D_R)`, `∂̄(T f) = f` on `D_R`, and `∂(T f) = ^2 T f` on `D_R`. -/
theorem cauchyGreenOp_isDiskC1Alpha
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf_orig : IsDiskCkAlpha 0 α R f) :
    IsDiskCkAlpha 1 α R (cauchyGreenOp R f) ∧
      (∀ z ∈ closedBall (0 : ℂ) R,
        conjWirtingerDerivOn (closedBall (0 : ℂ) R) (cauchyGreenOp R f) z = f z) ∧
      (∀ z ∈ closedBall (0 : ℂ) R,
        wirtingerDerivOn (closedBall (0 : ℂ) R) (cauchyGreenOp R f) z =
          highOrderCauchyOp 0 R f z) := by
  have hf := isDiskCkAlpha_iff.mp hf_orig
  have hf_cont : ContinuousOn f (closedBall (0 : ℂ) R) := by
    have := hf.1; rwa [Nat.cast_zero, contDiffOn_zero] at this
  have hT_cont := continuousOn_cauchyGreenOp_closedBall hf_cont
  have h2T_cont := continuousOn_highOrderCauchyOp_zero_closedBall hα hR hf_orig
  let G : ℂ → (ℂ →L[ℝ] ℂ) := fun z ↦ wirtingerCLM (highOrderCauchyOp 0 R f z) (f z)
  have hG_cont : ContinuousOn G (closedBall (0 : ℂ) R) := by
    have h1 : Continuous (fun p : ℂ × ℂ ↦ wirtingerCLM p.1 p.2) :=
      ((ContinuousLinearMap.lsmul ℝ ℂ).continuous.comp continuous_fst).add
        (((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip
          Complex.conjCLE.toContinuousLinearMap).continuous.comp
          ((ContinuousLinearMap.lsmul ℝ ℂ).continuous.comp continuous_snd))
    exact h1.comp_continuousOn (h2T_cont.prodMk hf_cont)
  have hG_deriv : ∀ z ∈ ball (0 : ℂ) R, HasFDerivAt (cauchyGreenOp R f) (G z) z := by
    intro z hz
    have hfR := (isDiskCkAlpha_zero_rescale hR hf_orig).1
    have hu : (R : ℂ)⁻¹ * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right] at hz ⊢
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
      exact (inv_mul_lt_iff₀ hR).mpr (by linarith)
    have hfd1 := hasFDerivAt_cauchyGreenOp_ball_one hα hα1 hfR hu
    have hlin : HasFDerivAt (fun w : ℂ ↦ (R : ℂ)⁻¹ * w)
        (ContinuousLinearMap.lsmul ℝ ℂ (R : ℂ)⁻¹) z :=
      (ContinuousLinearMap.lsmul ℝ ℂ (R : ℂ)⁻¹).hasFDerivAt
    have hcomp := (ContinuousLinearMap.lsmul ℝ ℂ (R : ℂ)).hasFDerivAt.comp _ (hfd1.comp z hlin)
    have hfun : (⇑(ContinuousLinearMap.lsmul ℝ ℂ (R : ℂ)) ∘
        cauchyGreenOp 1 (fun u ↦ f ((R : ℂ) * u)) ∘ HMul.hMul (R : ℂ)⁻¹) =
        cauchyGreenOp R f := funext fun w ↦ (cauchyGreenOp_rescale hR f w).symm
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hclm : (ContinuousLinearMap.lsmul ℝ ℂ (R : ℂ)).comp
        ((wirtingerCLM (highOrderCauchyOp 0 1 (fun u ↦ f ((R : ℂ) * u)) ((R : ℂ)⁻¹ * z))
          (f ((R : ℂ) * ((R : ℂ)⁻¹ * z)))).comp
          (ContinuousLinearMap.lsmul ℝ ℂ (R : ℂ)⁻¹)) = G z := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
        wirtingerCLM_apply, G, ← highOrderCauchyOp_zero_rescale hR, mul_inv_cancel_left₀ hR_ne,
        map_mul, map_inv₀, Complex.conj_ofReal]
      field_simp [hR_ne]
    rw [hfun, hclm] at hcomp
    exact hcomp
  obtain ⟨_, hcd, hfd⟩ :=
    contDiffOn_closedBall_of_contDiffOn_ball_of_continuousOn_fderiv hR hT_cont hG_cont hG_deriv
  have hdbar : ∀ z ∈ closedBall (0 : ℂ) R,
      conjWirtingerDerivOn (closedBall (0 : ℂ) R) (cauchyGreenOp R f) z = f z := fun z hz ↦ by
    rw [conjWirtingerDerivOn_apply, hfd z hz]
    simp only [G, wirtingerCLM_apply, mul_one, map_one]
    rw [Complex.conj_I,
      show Complex.I * (highOrderCauchyOp 0 R f z * Complex.I + f z * -Complex.I) =
        (highOrderCauchyOp 0 R f z - f z) * Complex.I ^ 2 by ring, Complex.I_sq]
    ring
  have hdel : ∀ z ∈ closedBall (0 : ℂ) R,
      wirtingerDerivOn (closedBall (0 : ℂ) R) (cauchyGreenOp R f) z =
        highOrderCauchyOp 0 R f z := fun z hz ↦ by
    rw [wirtingerDerivOn_apply, hfd z hz]
    simp only [G, wirtingerCLM_apply, mul_one, map_one]
    rw [Complex.conj_I,
      show Complex.I * (highOrderCauchyOp 0 R f z * Complex.I + f z * -Complex.I) =
        (highOrderCauchyOp 0 R f z - f z) * Complex.I ^ 2 by ring, Complex.I_sq]
    ring
  obtain ⟨_, _, hC⟩ := holderSeminorm_highOrderCauchyOp_zero_le hα hα1
  have h2T_mh : MemHolder α ((closedBall (0 : ℂ) R).domRestrict (highOrderCauchyOp 0 R f)) := by
    simpa using (isDiskCkAlpha_iff.mp (hC R hR f hf_orig).1).2 0 0 rfl
  refine ⟨isDiskCkAlpha_iff.mpr ⟨hcd, fun i j hij ↦ ?_⟩, hdbar, hdel⟩
  have hcases : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [wirtingerIter_one_zero]
    have hcongr : (closedBall (0 : ℂ) R).domRestrict
        (wirtingerDerivOn (closedBall (0 : ℂ) R) (cauchyGreenOp R f)) =
        (closedBall (0 : ℂ) R).domRestrict (highOrderCauchyOp 0 R f) :=
      funext fun z ↦ hdel z.1 z.2
    rwa [hcongr]
  · rw [wirtingerIter_zero_one]
    have hcongr : (closedBall (0 : ℂ) R).domRestrict
        (conjWirtingerDerivOn (closedBall (0 : ℂ) R) (cauchyGreenOp R f)) =
        (closedBall (0 : ℂ) R).domRestrict f :=
      funext fun z ↦ hdbar z.1 z.2
    rw [hcongr]; simpa using hf.2 0 0 rfl

end Lemma33

end Papers.arxiv_2206_08314

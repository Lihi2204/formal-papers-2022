module

public import Papers.arxiv_2206_08314.CauchyRegularity

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.Analysis.PDE.Green.ComplexPompeiu
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.Complex.Wirtinger.Holder
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Green.Examples.CurveArea.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle

/-!
# Boundary-Value Identity for `^2 T` (Lemma 3.10)

This module proves Lemma 3.10 of Yifei Pan's paper *On local existence of solutions for nonlinear
systems of Cauchy-Riemann operator of any order in the plane* (`arXiv:2206.08314v1`) under
standard Lean axioms: for `f ∈ C¹(D_R)` (in particular `C^{1+α}(D_R)`),
`^2 T f = T(∂ f) - S_b f` on `ball 0 R`.

## Main declarations

- `highOrderCauchyOp_zero_eq_sub_conjCauchyBoundaryOp_of_contDiffOn`
- `highOrderCauchyOp_zero_eq_sub_conjCauchyBoundaryOp`

## Source correspondence

- `main.tex` (`arXiv:2206.08314v1`), Section 3:
  Lemma 3.10 (lines 448–451).
-/

public section

namespace Papers.arxiv_2206_08314

open MeasureTheory Complex Set Metric Filter
open scoped NNReal Real Topology ComplexConjugate RealInnerProductSpace Pointwise

/-! ### 4. Lemma 3.10: Boundary-Value Identity `^2 T f = T(∂ f) - S_b f` -/

section Lemma310

private theorem bump_cutoff_wirtingerDeriv_continuous_and_bound
    {φ : ContDiffBump (0 : ℂ)} {Mφ : ℝ} (hMφ0 : 0 ≤ Mφ)
    (hφ_bd : ∀ u : ℂ, ‖fderiv ℝ φ u‖ ≤ Mφ) {c : ℝ} (hc : 0 < c) (z : ℂ) :
    ContDiff ℝ 1 (fun u : ℂ ↦ φ (c⁻¹ • (u - z))) ∧
      Continuous (fun ζ ↦ TauCeti.wirtingerDeriv (fun u ↦ (φ (c⁻¹ • (u - z)) : ℂ)) ζ 1) ∧
      ∀ ζ : ℂ, ‖TauCeti.wirtingerDeriv (fun u ↦ (φ (c⁻¹ • (u - z)) : ℂ)) ζ 1‖ ≤ c⁻¹ * Mφ := by
  have hφ_cd : ContDiff ℝ 1 φ := φ.contDiff (n := 1)
  have hψ_cd : ContDiff ℝ 1 (fun u : ℂ ↦ φ (c⁻¹ • (u - z))) :=
    hφ_cd.comp ((contDiff_const (c := c⁻¹)).smul (contDiff_id.sub contDiff_const))
  have hcd_c : ContDiff ℝ 1 (fun u : ℂ ↦ (φ (c⁻¹ • (u - z)) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hψ_cd
  have hfc := hcd_c.continuous_fderiv one_ne_zero
  refine ⟨hψ_cd, ?_, fun ζ ↦ ?_⟩
  · have hrew : (fun ζ ↦ TauCeti.wirtingerDeriv (fun u ↦ (φ (c⁻¹ • (u - z)) : ℂ)) ζ 1) =
        fun ζ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (fun u ↦ (φ (c⁻¹ • (u - z)) : ℂ)) ζ 1 -
          Complex.I * fderiv ℝ (fun u ↦ (φ (c⁻¹ • (u - z)) : ℂ)) ζ Complex.I) := by
      funext ζ; simp [TauCeti.wirtingerDeriv_apply, smul_eq_mul]
    rw [hrew]
    exact continuous_const.mul
      (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp hfc).sub
        (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp hfc)))
  · have h1 := TauCeti.norm_wirtingerDeriv_apply_le
      (g := fun u : ℂ ↦ (φ (c⁻¹ • (u - z)) : ℂ)) (x := ζ) (1 : ℂ)
    rw [norm_one, mul_one] at h1
    have hl : HasFDerivAt (fun u : ℂ ↦ c⁻¹ • (u - z))
        (ContinuousLinearMap.lsmul ℝ ℂ c⁻¹) ζ :=
      (((hasFDerivAt_id ζ).sub_const z).const_smul c⁻¹).congr_fderiv (by
        ext v; simp [Complex.real_smul, smul_eq_mul])
    have hfd : HasFDerivAt (fun u : ℂ ↦ (φ (c⁻¹ • (u - z)) : ℂ))
        (Complex.ofRealCLM.toContinuousLinearMap.comp
          ((fderiv ℝ φ (c⁻¹ • (ζ - z))).comp (ContinuousLinearMap.lsmul ℝ ℂ c⁻¹))) ζ :=
      Complex.ofRealCLM.hasFDerivAt.comp ζ
        ((hφ_cd.differentiable one_ne_zero _).hasFDerivAt.comp ζ hl)
    rw [hfd.fderiv] at h1
    have hop1 : ‖Complex.ofRealCLM.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp
    have hop2 : ‖ContinuousLinearMap.lsmul ℝ ℂ c⁻¹‖ ≤ c⁻¹ :=
      ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun v ↦ by
        rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hc.le]
    calc _ ≤ ‖Complex.ofRealCLM.toContinuousLinearMap‖ *
          (‖fderiv ℝ φ (c⁻¹ • (ζ - z))‖ * ‖ContinuousLinearMap.lsmul ℝ ℂ c⁻¹‖) :=
          h1.trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)))
      _ ≤ 1 * (Mφ * c⁻¹) :=
          mul_le_mul hop1 (mul_le_mul (hφ_bd _) hop2 (norm_nonneg _) hMφ0)
            (by positivity) zero_le_one
      _ = c⁻¹ * Mφ := by ring

/-- **Lemma 3.10 (`C¹` form, `main.tex:448–451`)**: for `0 < R`,
`ContDiffOn ℝ 1 f (closedBall 0 R)`, and `z ∈ ball 0 R`, `^2 T f(z) = T(∂ f)(z) - S_b f(z)`. -/
theorem highOrderCauchyOp_zero_eq_sub_conjCauchyBoundaryOp_of_contDiffOn
    {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f (closedBall (0 : ℂ) R))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    highOrderCauchyOp 0 R f z =
      cauchyGreenOp R (wirtingerDerivOn (closedBall (0 : ℂ) R) f) z -
        conjCauchyBoundaryOp R f z := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hu := uniqueDiffOn_closedBall_zero hR
  have hz_lt : ‖z‖ < R := by simpa [mem_ball, dist_zero_right] using hz
  have hf_cont : ContinuousOn f (closedBall (0 : ℂ) R) := hf.continuousOn
  have hfd_cont :
      ContinuousOn (fderivWithin ℝ f (closedBall (0 : ℂ) R)) (closedBall (0 : ℂ) R) := by
    have h := hf
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_fderivWithin hu] at h
    simpa [Nat.cast_zero, contDiffOn_zero] using h.2.2
  obtain ⟨M₀, hM₀⟩ :=
    ((isCompact_closedBall (0 : ℂ) R).image_of_continuousOn hfd_cont.norm).bddAbove
  set M₁ : ℝ := max M₀ 0
  have hM₁ : 0 ≤ M₁ := le_max_right _ _
  have hfd_bd : ∀ ζ ∈ closedBall (0 : ℂ) R, ‖fderivWithin ℝ f (closedBall (0 : ℂ) R) ζ‖ ≤ M₁ :=
    fun ζ hζ ↦ (hM₀ ⟨ζ, hζ, rfl⟩).trans (le_max_left _ _)
  have hlip : ∀ ζ ∈ closedBall (0 : ℂ) R, ‖f ζ - f z‖ ≤ M₁ * ‖ζ - z‖ := fun ζ hζ ↦ by
    simpa using (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_fderivWithin_le
      (hf.differentiableOn one_ne_zero) hfd_bd (ball_subset_closedBall hz) hζ
  have hq_le : ∀ ζ ∈ closedBall (0 : ℂ) R, ‖(f ζ - f z) / (ζ - z)‖ ≤ M₁ := fun ζ hζ ↦ by
    by_cases hζz : ζ = z
    · subst hζz; simp [hM₁]
    · rw [norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hζz))).mpr (hlip ζ hζ)
  have hwirt_bd : ∀ ζ ∈ ball (0 : ℂ) R, ‖TauCeti.wirtingerDeriv f ζ 1‖ ≤ M₁ := fun ζ hζ ↦ by
    have h1 := TauCeti.norm_wirtingerDeriv_apply_le (g := f) (x := ζ) (1 : ℂ)
    rw [norm_one, mul_one, ← fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hζ)] at h1
    exact h1.trans (hfd_bd ζ (ball_subset_closedBall hζ))
  have hw_cont : ContinuousOn (fun ζ ↦ TauCeti.wirtingerDeriv f ζ 1) (ball (0 : ℂ) R) :=
    ((contDiffOn_wirtingerDerivOn hu hf).continuousOn.mono ball_subset_closedBall).congr
      fun ζ hζ ↦ (wirtingerDerivOn_eq_tauCeti_of_mem_nhds (closedBall_mem_nhds_of_mem hζ)).symm
  have hint_inv_R : IntegrableOn (fun ζ : ℂ ↦ ‖ζ - z‖⁻¹) (ball (0 : ℂ) R) :=
    (integrableOn_sub_inv_ball_zero z (r := R)).norm.congr
      (Filter.Eventually.of_forall fun ζ ↦ by dsimp only; rw [norm_inv, norm_sub_rev z ζ])
  have hint_w :
      IntegrableOn (fun ζ : ℂ ↦ TauCeti.wirtingerDeriv f ζ 1 / (ζ - z)) (ball (0 : ℂ) R) := by
    refine (hint_inv_R.const_mul M₁).mono'
      ((hw_cont.aestronglyMeasurable measurableSet_ball).div₀
        (continuous_id.sub continuous_const).aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_ball]
    exact Filter.Eventually.of_forall fun ζ hζ ↦ by
      rw [norm_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hwirt_bd ζ hζ) (inv_nonneg.mpr (norm_nonneg _))
  have hint_main : IntegrableOn
      (fun ζ : ℂ ↦ TauCeti.wirtingerDeriv f ζ 1 / (ζ - z) - (f ζ - f z) / (ζ - z) ^ 2)
      (ball (0 : ℂ) R) := by
    refine (hint_inv_R.const_mul (2 * M₁)).mono'
      ((hint_w.aestronglyMeasurable).sub
        ((((hf_cont.mono ball_subset_closedBall).sub continuousOn_const).aestronglyMeasurable
          measurableSet_ball).div₀
          ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable)) ?_
    rw [ae_restrict_iff' measurableSet_ball]
    refine Filter.Eventually.of_forall fun ζ hζ ↦ ?_
    by_cases hζz : ζ = z
    · subst hζz; simp
    · have hp : 0 < ‖ζ - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζz)
      have ha : ‖TauCeti.wirtingerDeriv f ζ 1 / (ζ - z)‖ ≤ M₁ * ‖ζ - z‖⁻¹ := by
        rw [norm_div, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hwirt_bd ζ hζ) (by positivity)
      have hb : ‖(f ζ - f z) / (ζ - z) ^ 2‖ ≤ M₁ * ‖ζ - z‖⁻¹ := by
        rw [norm_div, norm_pow, sq]
        calc ‖f ζ - f z‖ / (‖ζ - z‖ * ‖ζ - z‖)
            ≤ (M₁ * ‖ζ - z‖) / (‖ζ - z‖ * ‖ζ - z‖) := by
              gcongr; exact hlip ζ (ball_subset_closedBall hζ)
          _ = M₁ * ‖ζ - z‖⁻¹ := by field_simp [hp.ne']
      exact (norm_sub_le _ _).trans (by linarith)
  let φ : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hφ_cd : ContDiff ℝ 1 φ := φ.contDiff (n := 1)
  obtain ⟨Mφ₀, hMφ₀⟩ := ((isCompact_closedBall (0 : ℂ) 2).image_of_continuousOn
    (hφ_cd.continuous_fderiv one_ne_zero).norm.continuousOn).bddAbove
  set Mφ : ℝ := max Mφ₀ 0
  have hMφ : 0 ≤ Mφ := le_max_right _ _
  have hφ_fd_bd : ∀ u : ℂ, ‖fderiv ℝ φ u‖ ≤ Mφ := fun u ↦ by
    by_cases hu2 : u ∈ closedBall (0 : ℂ) 2
    · exact (hMφ₀ ⟨u, hu2, rfl⟩).trans (le_max_left _ _)
    · have hev : (φ : ℂ → ℝ) =ᶠ[𝓝 u] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hu2] with v hv
        have hv2 : 2 < ‖v‖ := by simpa [mem_closedBall, dist_zero_right] using hv
        exact φ.zero_of_le_dist (by simpa [dist_zero_right] using hv2.le)
      rw [hev.fderiv_eq]
      change ‖fderiv ℝ (fun _ : ℂ ↦ (0 : ℝ)) u‖ ≤ Mφ
      rw [fderiv_const_apply, norm_zero]; exact hMφ
  have hr_eq : ∀ r : ℝ, ‖z‖ < r → r < R →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), conj (deriv (circleMap (0 : ℂ) r) θ) *
          ((f (circleMap (0 : ℂ) r θ) - f z) / (circleMap (0 : ℂ) r θ - z))) =
        -(2 * Complex.I) * ∫ ζ in ball (0 : ℂ) r,
          (TauCeti.wirtingerDeriv f ζ 1 / (ζ - z) - (f ζ - f z) / (ζ - z) ^ 2) := by
    intro r hzr hrR
    have hr_pos : 0 < r := (norm_nonneg z).trans_lt hzr
    let ε : ℕ → ℝ := fun n ↦ (r - ‖z‖) / (3 * ((n : ℝ) + 1))
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by simp only [ε]; positivity
    have hε_lim : Tendsto ε atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 := h1.const_mul ((r - ‖z‖) / 3)
      rw [mul_zero] at h2
      refine h2.congr fun n ↦ ?_
      simp only [ε, div_eq_mul_inv, mul_inv]; ring
    have hε_small : ∀ n : ℕ, 2 * ε n < r - ‖z‖ := fun n ↦ by
      simp only [ε]
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h3 : 2 / (3 * ((n : ℝ) + 1)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith [sub_pos.mpr hzr, show 2 * ((r - ‖z‖) / (3 * ((n : ℝ) + 1))) =
        (r - ‖z‖) * (2 / (3 * ((n : ℝ) + 1))) by ring]
    let ψ : ℕ → ℂ → ℝ := fun n ζ ↦ φ ((ε n)⁻¹ • (ζ - z))
    let g : ℕ → ℂ → ℂ := fun n ζ ↦ ((1 - ψ n ζ : ℝ) : ℂ) * ((f ζ - f z) / (ζ - z))
    have hψ_all := fun n ↦
      bump_cutoff_wirtingerDeriv_continuous_and_bound hMφ hφ_fd_bd (hε_pos n) z
    have hgreen_n : ∀ n : ℕ,
        (∫ θ in (0 : ℝ)..(2 * Real.pi), conj (deriv (circleMap (0 : ℂ) r) θ) *
            ((f (circleMap (0 : ℂ) r θ) - f z) / (circleMap (0 : ℂ) r θ - z))) =
          -(2 * Complex.I) * ∫ ζ in ball (0 : ℂ) r, TauCeti.wirtingerDeriv (g n) ζ 1 := by
      intro n
      have hψ_cd := (hψ_all n).1
      have hg_cd : ContDiffOn ℝ 1 (g n) (ball (0 : ℂ) R) := by
        intro ζ hζ
        by_cases hζ_in : ζ ∈ ball z (ε n)
        · have hev : g n =ᶠ[𝓝 ζ] 0 := by
            filter_upwards [isOpen_ball.mem_nhds hζ_in] with u hu
            have hle : ‖(ε n)⁻¹ • (u - z)‖ ≤ 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos n).le)]
              have hu_lt : ‖u - z‖ < ε n := by simpa [mem_ball, dist_eq_norm] using hu
              exact (inv_mul_le_iff₀ (hε_pos n)).mpr (by linarith [hu_lt])
            have hψ1 : ψ n u = 1 :=
              φ.one_of_mem_closedBall (by simpa [mem_closedBall, dist_zero_right] using hle)
            simp [g, hψ1]
          exact ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev).contDiffWithinAt
        · have hζz : ζ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ hζ_in (h ▸ mem_ball_self (hε_pos n))
          have hf_at : ContDiffAt ℝ 1 f ζ := hf.contDiffAt (closedBall_mem_nhds_of_mem hζ)
          have h1ψ : ContDiffAt ℝ 1 (fun u ↦ ((1 - ψ n u : ℝ) : ℂ)) ζ :=
            Complex.ofRealCLM.contDiff.contDiffAt.comp ζ (contDiffAt_const.sub hψ_cd.contDiffAt)
          have hinv_cd : ContDiffAt ℝ 1 (fun u : ℂ ↦ (u - z)⁻¹) ζ :=
            (((contDiffAt_id (𝕜 := ℂ)).sub contDiffAt_const).inv hζz).restrict_scalars ℝ
          have hq_cd : ContDiffAt ℝ 1 (fun u : ℂ ↦ (f u - f z) / (u - z)) ζ := by
            rw [show (fun u : ℂ ↦ (f u - f z) / (u - z)) = fun u ↦ (f u - f z) * (u - z)⁻¹ from
              funext fun u ↦ div_eq_mul_inv _ _]
            exact (hf_at.sub contDiffAt_const).mul hinv_cd
          exact (h1ψ.mul hq_cd).contDiffWithinAt
      have htrace : circleMap (0 : ℂ) r '' uIcc 0 (2 * Real.pi) ⊆ ball (0 : ℂ) R := by
        rintro _ ⟨θ, _, rfl⟩
        rw [mem_ball, dist_zero_right]; simp [circleMap, Real.norm_of_nonneg hr_pos.le, hrR]
      have hindex : ∀ w ∉ ball (0 : ℂ) R,
          TauCeti.Contour.windingNumber (circleMap (0 : ℂ) r) 0 (2 * Real.pi) w = 0 := fun w hw ↦
        TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist hr_pos.le
          (by have : R ≤ ‖w‖ := by simpa [mem_ball, dist_zero_right] using hw
              simpa [dist_zero_right] using hrR.trans_le this)
      have hgr := (PaperLib.Green.green_ac_conj_winding (by positivity)
        (TauCeti.absolutelyContinuousOnInterval_circleMap 0 r 0 (2 * Real.pi))
        (by simp [circleMap, Complex.exp_two_pi_mul_I]) isOpen_ball htrace hg_cd hindex).2.2
      have hlhs : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          starRingEnd ℂ (deriv (circleMap (0 : ℂ) r) θ) • g n (circleMap (0 : ℂ) r θ)) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), conj (deriv (circleMap (0 : ℂ) r) θ) *
            ((f (circleMap (0 : ℂ) r θ) - f z) / (circleMap (0 : ℂ) r θ - z)) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hdist : 2 ≤ dist ((ε n)⁻¹ • (circleMap (0 : ℂ) r θ - z)) 0 := by
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos n).le),
            le_inv_mul_iff₀' (hε_pos n)]
          have h1 : ‖circleMap (0 : ℂ) r θ‖ = r := by
            simp [circleMap, Real.norm_of_nonneg hr_pos.le]
          linarith [norm_sub_norm_le (circleMap (0 : ℂ) r θ) z, hε_small n]
        have hψ0 : ψ n (circleMap (0 : ℂ) r θ) = 0 := φ.zero_of_le_dist hdist
        simp [g, hψ0, smul_eq_mul]
      have hrhs : (∫ ζ in ball (0 : ℂ) R,
          (TauCeti.Green.windingWeight (circleMap (0 : ℂ) r) 0 (2 * Real.pi) ζ : ℂ) •
            TauCeti.wirtingerDeriv (g n) ζ 1) =
          ∫ ζ in ball (0 : ℂ) r, TauCeti.wirtingerDeriv (g n) ζ 1 := by
        have hpt : ∀ ζ : ℂ,
            (TauCeti.Green.windingWeight (circleMap (0 : ℂ) r) 0 (2 * Real.pi) ζ : ℂ) •
              TauCeti.wirtingerDeriv (g n) ζ 1 =
            (ball (0 : ℂ) r).indicator (fun u ↦ TauCeti.wirtingerDeriv (g n) u 1) ζ := fun ζ ↦ by
          rw [TauCeti.Green.Examples.windingWeight_circleMap hr_pos]
          by_cases hζ : ζ ∈ ball (0 : ℂ) r <;> simp [hζ]
        simp_rw [hpt]
        rw [setIntegral_indicator measurableSet_ball,
          Set.inter_eq_right.mpr (Metric.ball_subset_ball hrR.le)]
      rw [← hlhs, hgr, hrhs, smul_eq_mul]
    have hsplit_n : ∀ n : ℕ,
        (∫ ζ in ball (0 : ℂ) r, TauCeti.wirtingerDeriv (g n) ζ 1) =
          (∫ ζ in ball (0 : ℂ) r, ((1 - ψ n ζ : ℝ) : ℂ) *
            (TauCeti.wirtingerDeriv f ζ 1 / (ζ - z) - (f ζ - f z) / (ζ - z) ^ 2)) -
          ∫ ζ in ball (0 : ℂ) r,
            TauCeti.wirtingerDeriv (fun u ↦ (ψ n u : ℂ)) ζ 1 * ((f ζ - f z) / (ζ - z)) := by
      intro n
      have hψ_cd := (hψ_all n).1
      have hae_eq : ∀ᵐ ζ ∂volume.restrict (ball (0 : ℂ) r),
          TauCeti.wirtingerDeriv (g n) ζ 1 =
            ((1 - ψ n ζ : ℝ) : ℂ) *
              (TauCeti.wirtingerDeriv f ζ 1 / (ζ - z) - (f ζ - f z) / (ζ - z) ^ 2) -
            TauCeti.wirtingerDeriv (fun u ↦ (ψ n u : ℂ)) ζ 1 * ((f ζ - f z) / (ζ - z)) := by
        have hne : ∀ᵐ ζ : ℂ ∂volume, ζ ≠ z := by rw [ae_iff]; simp
        rw [ae_restrict_iff' measurableSet_ball]
        filter_upwards [hne] with ζ hζz hζr
        have hζR : ζ ∈ ball (0 : ℂ) R := Metric.ball_subset_ball hrR.le hζr
        have hsub_ne : ζ - z ≠ 0 := sub_ne_zero.mpr hζz
        have hf_d : DifferentiableAt ℝ f ζ :=
          (hf.contDiffAt (closedBall_mem_nhds_of_mem hζR)).differentiableAt one_ne_zero
        have hinv_d : DifferentiableAt ℂ (fun u : ℂ ↦ (u - z)⁻¹) ζ :=
          (differentiableAt_id.sub_const z).inv hsub_ne
        have hq_rew : (fun u : ℂ ↦ (f u - f z) / (u - z)) = fun u ↦ (u - z)⁻¹ • (f u - f z) := by
          funext u; simp [div_eq_inv_mul]
        have hq_d : DifferentiableAt ℝ (fun u : ℂ ↦ (f u - f z) / (u - z)) ζ := by
          rw [hq_rew]; exact (hinv_d.restrictScalars ℝ).smul (hf_d.sub_const (f z))
        have h1ψ_d : DifferentiableAt ℝ (fun u ↦ ((1 - ψ n u : ℝ) : ℂ)) ζ :=
          Complex.ofRealCLM.differentiableAt.comp ζ
            ((differentiableAt_const (1 : ℝ)).sub (hψ_cd.differentiable one_ne_zero ζ))
        have hg_rule : TauCeti.wirtingerDeriv (g n) ζ 1 =
            ((1 - ψ n ζ : ℝ) : ℂ) * TauCeti.wirtingerDeriv (fun u ↦ (f u - f z) / (u - z)) ζ 1 +
              TauCeti.wirtingerDeriv (fun u ↦ ((1 - ψ n u : ℝ) : ℂ)) ζ 1 *
                ((f ζ - f z) / (ζ - z)) := by
          simpa [g, smul_eq_mul] using TauCeti.wirtingerDeriv_smul_apply h1ψ_d hq_d 1
        have hinv_w : TauCeti.wirtingerDeriv (fun u : ℂ ↦ (u - z)⁻¹) ζ 1 = -((ζ - z) ^ 2)⁻¹ := by
          have h_inv_deriv : deriv (fun u : ℂ ↦ (u - z)⁻¹) ζ = -((ζ - z) ^ 2)⁻¹ :=
            ((((hasDerivAt_id ζ).sub_const z).inv hsub_ne).congr_deriv
              (by simp only [id]; ring)).deriv
          rw [hinv_d.wirtingerDeriv_eq_fderiv, fderiv_apply_one_eq_deriv, h_inv_deriv]
        have hsub_w : TauCeti.wirtingerDeriv (fun u ↦ f u - f z) ζ 1 =
            TauCeti.wirtingerDeriv f ζ 1 := by
          have hc : TauCeti.wirtingerDeriv (fun _ : ℂ ↦ f z) ζ 1 = 0 := by simp
          have hrew : (fun u : ℂ ↦ f u - f z) = f - fun _ : ℂ ↦ f z := rfl
          rw [hrew]
          simpa [hc] using congrArg (fun L ↦ L 1)
            (TauCeti.wirtingerDeriv_sub hf_d (differentiableAt_const (f z)))
        have hq_rule : TauCeti.wirtingerDeriv (fun u ↦ (f u - f z) / (u - z)) ζ 1 =
            TauCeti.wirtingerDeriv f ζ 1 / (ζ - z) - (f ζ - f z) / (ζ - z) ^ 2 := by
          rw [hq_rew, TauCeti.wirtingerDeriv_smul_apply (hinv_d.restrictScalars ℝ)
            (hf_d.sub_const (f z)) 1, hinv_w, hsub_w]
          simp [smul_eq_mul, div_eq_mul_inv]; ring
        have h1ψ_w : TauCeti.wirtingerDeriv (fun u ↦ ((1 - ψ n u : ℝ) : ℂ)) ζ 1 =
            -TauCeti.wirtingerDeriv (fun u ↦ (ψ n u : ℂ)) ζ 1 := by
          have hrew : (fun u : ℂ ↦ ((1 - ψ n u : ℝ) : ℂ)) =
              (fun _ : ℂ ↦ (1 : ℂ)) - (fun u ↦ (ψ n u : ℂ)) := by funext u; simp
          have hψc : DifferentiableAt ℝ (fun u ↦ (ψ n u : ℂ)) ζ :=
            Complex.ofRealCLM.differentiableAt.comp ζ (hψ_cd.differentiable one_ne_zero ζ)
          have hc : TauCeti.wirtingerDeriv (fun _ : ℂ ↦ (1 : ℂ)) ζ 1 = 0 := by simp
          rw [hrew]
          simpa [hc] using congrArg (fun L ↦ L 1)
            (TauCeti.wirtingerDeriv_sub (differentiableAt_const (1 : ℂ)) hψc)
        rw [hg_rule, hq_rule, h1ψ_w]; ring
      have hint1 : IntegrableOn (fun ζ : ℂ ↦ ((1 - ψ n ζ : ℝ) : ℂ) *
          (TauCeti.wirtingerDeriv f ζ 1 / (ζ - z) - (f ζ - f z) / (ζ - z) ^ 2))
          (ball (0 : ℂ) r) := by
        refine (hint_main.mono_set (Metric.ball_subset_ball hrR.le)).norm.mono'
          ((Complex.continuous_ofReal.comp (continuous_const.sub hψ_cd.continuous))
            |>.aestronglyMeasurable.mul
            (hint_main.mono_set (Metric.ball_subset_ball hrR.le)).aestronglyMeasurable) ?_
        rw [ae_restrict_iff' measurableSet_ball]
        exact Filter.Eventually.of_forall fun ζ _ ↦ by
          have h01 : 0 ≤ 1 - ψ n ζ ∧ 1 - ψ n ζ ≤ 1 :=
            ⟨sub_nonneg.mpr φ.le_one, sub_le_self 1 φ.nonneg⟩
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h01.1]
          exact mul_le_of_le_one_left (norm_nonneg _) h01.2
      have hint2 : IntegrableOn (fun ζ : ℂ ↦
          TauCeti.wirtingerDeriv (fun u ↦ (ψ n u : ℂ)) ζ 1 * ((f ζ - f z) / (ζ - z)))
          (ball (0 : ℂ) r) := by
        refine (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (ε n)⁻¹ * Mφ * M₁)).mono'
          ((hψ_all n).2.1.aestronglyMeasurable.mul
            ((((hf_cont.mono (ball_subset_closedBall.trans
              (Metric.closedBall_subset_closedBall hrR.le))).sub
              continuousOn_const).aestronglyMeasurable measurableSet_ball).div₀
              (continuous_id.sub continuous_const).aestronglyMeasurable)) ?_
        rw [ae_restrict_iff' measurableSet_ball]
        exact Filter.Eventually.of_forall fun ζ hζ ↦ by
          rw [norm_mul]
          exact mul_le_mul ((hψ_all n).2.2 ζ)
            (hq_le ζ (ball_subset_closedBall (Metric.ball_subset_ball hrR.le hζ)))
            (norm_nonneg _) (by positivity)
      rw [integral_congr_ae hae_eq, integral_sub hint1 hint2]
    have hlim1 : Tendsto (fun n : ℕ ↦ ∫ ζ in ball (0 : ℂ) r, ((1 - ψ n ζ : ℝ) : ℂ) *
        (TauCeti.wirtingerDeriv f ζ 1 / (ζ - z) - (f ζ - f z) / (ζ - z) ^ 2)) atTop
        (𝓝 (∫ ζ in ball (0 : ℂ) r,
          (TauCeti.wirtingerDeriv f ζ 1 / (ζ - z) - (f ζ - f z) / (ζ - z) ^ 2))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ζ ↦ ‖TauCeti.wirtingerDeriv f ζ 1 / (ζ - z) - (f ζ - f z) / (ζ - z) ^ 2‖)
        (fun n ↦ (Complex.continuous_ofReal.comp
          (continuous_const.sub (hψ_all n).1.continuous)).aestronglyMeasurable.mul
          (hint_main.mono_set (Metric.ball_subset_ball hrR.le)).aestronglyMeasurable)
        (hint_main.mono_set (Metric.ball_subset_ball hrR.le)).norm ?_ ?_
      · intro n; rw [ae_restrict_iff' measurableSet_ball]
        exact Filter.Eventually.of_forall fun ζ _ ↦ by
          have h01 : 0 ≤ 1 - ψ n ζ ∧ 1 - ψ n ζ ≤ 1 :=
            ⟨sub_nonneg.mpr φ.le_one, sub_le_self 1 φ.nonneg⟩
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h01.1]
          exact mul_le_of_le_one_left (norm_nonneg _) h01.2
      · have hne : ∀ᵐ ζ : ℂ ∂volume, ζ ≠ z := by rw [ae_iff]; simp
        rw [ae_restrict_iff' measurableSet_ball]
        filter_upwards [hne] with ζ hζz _
        have hp : 0 < ‖ζ - z‖ / 2 := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hζz)) two_pos
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(Metric.tendsto_nhds.mp hε_lim) (‖ζ - z‖ / 2) hp] with n hn
        have hlt : ε n < ‖ζ - z‖ / 2 := by simpa [Real.dist_eq, abs_of_pos (hε_pos n)] using hn
        have hdist : 2 ≤ dist ((ε n)⁻¹ • (ζ - z)) 0 := by
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos n).le),
            le_inv_mul_iff₀' (hε_pos n)]; linarith
        have hψ0 : ψ n ζ = 0 := φ.zero_of_le_dist hdist
        simp [hψ0]
    have hlim2 : Tendsto (fun n : ℕ ↦ ∫ ζ in ball (0 : ℂ) r,
          TauCeti.wirtingerDeriv (fun u ↦ (ψ n u : ℂ)) ζ 1 * ((f ζ - f z) / (ζ - z)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa using hε_lim.const_mul (4 * Real.pi * Mφ * M₁))
      have hzero_out : ∀ ζ : ℂ, ζ ∉ closedBall z (2 * ε n) →
          TauCeti.wirtingerDeriv (fun u ↦ (ψ n u : ℂ)) ζ 1 * ((f ζ - f z) / (ζ - z)) = 0 := by
        intro ζ hζ
        have hev : (fun u : ℂ ↦ (ψ n u : ℂ)) =ᶠ[𝓝 ζ] 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hζ] with u hu
          have hgt : 2 * ε n < ‖u - z‖ := by simpa [mem_closedBall, dist_eq_norm] using hu
          have hdist : 2 ≤ dist ((ε n)⁻¹ • (u - z)) 0 := by
            rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos n).le),
              le_inv_mul_iff₀' (hε_pos n)]; linarith
          have hψ0 : ψ n u = 0 := φ.zero_of_le_dist hdist
          simp [hψ0]
        rw [hev.wirtingerDeriv_eq]; simp
      have hbd_n : ∀ ζ ∈ ball (0 : ℂ) r,
          ‖TauCeti.wirtingerDeriv (fun u ↦ (ψ n u : ℂ)) ζ 1 * ((f ζ - f z) / (ζ - z))‖ ≤
            (closedBall z (2 * ε n)).indicator (fun _ ↦ (ε n)⁻¹ * Mφ * M₁) ζ := fun ζ hζ ↦ by
        by_cases hmem : ζ ∈ closedBall z (2 * ε n)
        · rw [Set.indicator_of_mem hmem, norm_mul]
          exact mul_le_mul ((hψ_all n).2.2 ζ)
            (hq_le ζ (ball_subset_closedBall (Metric.ball_subset_ball hrR.le hζ)))
            (norm_nonneg _) (by positivity)
        · rw [Set.indicator_of_notMem hmem, hzero_out ζ hmem, norm_zero]
      have hsub_cb : closedBall z (2 * ε n) ⊆ ball (0 : ℂ) r := fun ζ hζ ↦ by
        rw [mem_ball, dist_zero_right]
        have h1 : ‖ζ - z‖ ≤ 2 * ε n := by simpa [mem_closedBall, dist_eq_norm] using hζ
        have htri : ‖ζ‖ ≤ ‖ζ - z‖ + ‖z‖ := by simpa using norm_add_le (ζ - z) z
        linarith [hε_small n]
      have hint_ind : IntegrableOn
          ((closedBall z (2 * ε n)).indicator (fun _ : ℂ ↦ (ε n)⁻¹ * Mφ * M₁)) (ball (0 : ℂ) r) :=
        (integrableOn_const (hs := measure_ball_lt_top.ne)).indicator measurableSet_closedBall
      calc ‖∫ ζ in ball (0 : ℂ) r,
            TauCeti.wirtingerDeriv (fun u ↦ (ψ n u : ℂ)) ζ 1 * ((f ζ - f z) / (ζ - z))‖
          ≤ ∫ ζ in ball (0 : ℂ) r,
              ‖TauCeti.wirtingerDeriv (fun u ↦ (ψ n u : ℂ)) ζ 1 * ((f ζ - f z) / (ζ - z))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ζ in ball (0 : ℂ) r,
              (closedBall z (2 * ε n)).indicator (fun _ ↦ (ε n)⁻¹ * Mφ * M₁) ζ := by
            refine setIntegral_mono_on ?_ hint_ind measurableSet_ball hbd_n
            refine hint_ind.mono' ((hψ_all n).2.1.aestronglyMeasurable.mul
              ((((hf_cont.mono (ball_subset_closedBall.trans
                (Metric.closedBall_subset_closedBall hrR.le))).sub
                continuousOn_const).aestronglyMeasurable measurableSet_ball).div₀
                (continuous_id.sub continuous_const).aestronglyMeasurable)).norm ?_
            rw [ae_restrict_iff' measurableSet_ball]
            exact Filter.Eventually.of_forall fun ζ hζ ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd_n ζ hζ
        _ = volume.real (closedBall z (2 * ε n)) * ((ε n)⁻¹ * Mφ * M₁) := by
            rw [setIntegral_indicator measurableSet_closedBall,
              Set.inter_eq_right.mpr hsub_cb, setIntegral_const, smul_eq_mul]
        _ = (4 * Real.pi * Mφ * M₁) * ε n := by
            have hvol : volume.real (closedBall z (2 * ε n)) = Real.pi * (2 * ε n) ^ 2 := by
              simp [Measure.real_def, Complex.volume_closedBall,
                ENNReal.toReal_ofReal (hε_pos n).le]; ring
            rw [hvol]; field_simp [(hε_pos n).ne']; ring
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        -(2 * Complex.I) * ∫ ζ in ball (0 : ℂ) r, TauCeti.wirtingerDeriv (g n) ζ 1) atTop
        (𝓝 (-(2 * Complex.I) * ∫ ζ in ball (0 : ℂ) r,
          (TauCeti.wirtingerDeriv f ζ 1 / (ζ - z) - (f ζ - f z) / (ζ - z) ^ 2))) := by
      simp_rw [hsplit_n]; simpa using (hlim1.sub hlim2).const_mul (-(2 * Complex.I))
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ hgreen_n n) hlim_rhs
  let rseq : ℕ → ℝ := fun n ↦ R - (R - ‖z‖) / ((n : ℝ) + 2)
  have hr_bounds : ∀ n : ℕ, ‖z‖ < rseq n ∧ rseq n < R ∧ (‖z‖ + R) / 2 ≤ rseq n := fun n ↦ by
    have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (R - ‖z‖) / ((n : ℝ) + 2) ≤ (R - ‖z‖) / 2 :=
      div_le_div_of_nonneg_left (by linarith) two_pos h1
    have h3 : 0 < (R - ‖z‖) / ((n : ℝ) + 2) := div_pos (by linarith) (by linarith)
    exact ⟨by simp only [rseq]; linarith, by simp only [rseq]; linarith,
      by simp only [rseq]; linarith⟩
  have hr_lim : Tendsto rseq atTop (𝓝 R) := by
    have h1 : Tendsto (fun n : ℕ ↦ (R - ‖z‖) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (R - ‖z‖)
    simpa [rseq] using tendsto_const_nhds.sub h1
  have hlhs_lim : Tendsto (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      conj (deriv (circleMap (0 : ℂ) (rseq n)) θ) *
        ((f (circleMap (0 : ℂ) (rseq n) θ) - f z) / (circleMap (0 : ℂ) (rseq n) θ - z))) atTop
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), conj (deriv (circleMap (0 : ℂ) R) θ) *
        ((f (circleMap (0 : ℂ) R θ) - f z) / (circleMap (0 : ℂ) R θ - z)))) := by
    simp_rw [intervalIntegral.integral_of_le h2pi]
    obtain ⟨Mf₀, hMf₀⟩ :=
      ((isCompact_closedBall (0 : ℂ) R).image_of_continuousOn hf_cont.norm).bddAbove
    set B : ℝ := R * ((max Mf₀ 0 + ‖f z‖) / ((R - ‖z‖) / 2))
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro n
      have hrp : 0 < rseq n := (norm_nonneg z).trans_lt (hr_bounds n).1
      have hne : ∀ θ : ℝ, circleMap (0 : ℂ) (rseq n) θ - z ≠ 0 := fun θ ↦
        norm_ne_zero_iff.mp (by
          have : ‖circleMap (0 : ℂ) (rseq n) θ‖ = rseq n := by
            simp [circleMap, Real.norm_of_nonneg hrp.le]
          linarith [norm_sub_norm_le (circleMap (0 : ℂ) (rseq n) θ) z, (hr_bounds n).1])
      exact ((continuous_conj_deriv_circleMap (rseq n)).mul
        (((hf_cont.comp_continuous (continuous_circleMap (0 : ℂ) (rseq n)) fun θ ↦ by
          rw [mem_closedBall, dist_zero_right]; simp [circleMap, Real.norm_of_nonneg hrp.le,
            (hr_bounds n).2.1.le]).sub continuous_const).div
          ((continuous_circleMap (0 : ℂ) (rseq n)).sub continuous_const) hne))
          |>.aestronglyMeasurable
    · intro n; refine Filter.Eventually.of_forall fun θ ↦ ?_
      have hrp : 0 < rseq n := (norm_nonneg z).trans_lt (hr_bounds n).1
      have hcm : ‖circleMap (0 : ℂ) (rseq n) θ‖ = rseq n := by
        simp [circleMap, Real.norm_of_nonneg hrp.le]
      have hden : (R - ‖z‖) / 2 ≤ ‖circleMap (0 : ℂ) (rseq n) θ - z‖ := by
        linarith [norm_sub_norm_le (circleMap (0 : ℂ) (rseq n) θ) z, (hr_bounds n).2.2]
      have hcd : ‖conj (deriv (circleMap (0 : ℂ) (rseq n)) θ)‖ = rseq n := by
        rw [Complex.norm_conj, deriv_circleMap, norm_mul, Complex.norm_I, mul_one, hcm]
      have hfm : ‖f (circleMap (0 : ℂ) (rseq n) θ) - f z‖ ≤ max Mf₀ 0 + ‖f z‖ := by
        have hmem : circleMap (0 : ℂ) (rseq n) θ ∈ closedBall (0 : ℂ) R := by
          rw [mem_closedBall, dist_zero_right, hcm]; exact (hr_bounds n).2.1.le
        have hle1 : ‖f (circleMap (0 : ℂ) (rseq n) θ)‖ ≤ max Mf₀ 0 :=
          (hMf₀ ⟨_, hmem, rfl⟩).trans (le_max_left Mf₀ 0)
        exact (norm_sub_le _ _).trans (by linarith)
      rw [norm_mul, norm_div, hcd]
      have hpos : 0 < (R - ‖z‖) / 2 := by linarith
      exact mul_le_mul (hr_bounds n).2.1.le (div_le_div₀ (by positivity) hfm hpos hden)
        (by positivity) hR.le
    · refine Filter.Eventually.of_forall fun θ ↦ ?_
      have hc_lim : Tendsto (fun n : ℕ ↦ circleMap (0 : ℂ) (rseq n) θ) atTop
          (𝓝[closedBall (0 : ℂ) R] (circleMap (0 : ℂ) R θ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Filter.Eventually.of_forall fun n ↦ by
            have hrp : 0 < rseq n := (norm_nonneg z).trans_lt (hr_bounds n).1
            rw [mem_closedBall, dist_zero_right]; simp [circleMap, Real.norm_of_nonneg hrp.le,
              (hr_bounds n).2.1.le])
        simp only [circleMap, zero_add]
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_lim).mul tendsto_const_nhds
      have hcd_lim : Tendsto (fun n : ℕ ↦ conj (deriv (circleMap (0 : ℂ) (rseq n)) θ)) atTop
          (𝓝 (conj (deriv (circleMap (0 : ℂ) R) θ))) := by
        simp_rw [deriv_circleMap]
        exact Complex.continuous_conj.continuousAt.tendsto.comp
          ((hc_lim.mono_right nhdsWithin_le_nhds).mul tendsto_const_nhds)
      have hne : circleMap (0 : ℂ) R θ - z ≠ 0 := norm_ne_zero_iff.mp (by
        have : ‖circleMap (0 : ℂ) R θ‖ = R := by simp [circleMap, Real.norm_of_nonneg hR.le]
        linarith [norm_sub_norm_le (circleMap (0 : ℂ) R θ) z])
      have hmemR : circleMap (0 : ℂ) R θ ∈ closedBall (0 : ℂ) R := by
        rw [mem_closedBall, dist_zero_right]; simp [circleMap, Real.norm_of_nonneg hR.le]
      exact hcd_lim.mul ((((hf_cont _ hmemR).tendsto.comp hc_lim).sub tendsto_const_nhds).div
        ((hc_lim.mono_right nhdsWithin_le_nhds).sub tendsto_const_nhds) hne)
  have hrhs_lim : Tendsto (fun n : ℕ ↦ -(2 * Complex.I) * ∫ ζ in ball (0 : ℂ) (rseq n),
      (TauCeti.wirtingerDeriv f ζ 1 / (ζ - z) - (f ζ - f z) / (ζ - z) ^ 2)) atTop
      (𝓝 (-(2 * Complex.I) * ∫ ζ in ball (0 : ℂ) R,
        (TauCeti.wirtingerDeriv f ζ 1 / (ζ - z) - (f ζ - f z) / (ζ - z) ^ 2))) := by
    have hind : ∀ n : ℕ, (∫ ζ in ball (0 : ℂ) (rseq n),
        (TauCeti.wirtingerDeriv f ζ 1 / (ζ - z) - (f ζ - f z) / (ζ - z) ^ 2)) =
        ∫ ζ in ball (0 : ℂ) R, (ball (0 : ℂ) (rseq n)).indicator
          (fun u ↦ TauCeti.wirtingerDeriv f u 1 / (u - z) - (f u - f z) / (u - z) ^ 2) ζ := by
      intro n
      rw [setIntegral_indicator measurableSet_ball,
        Set.inter_eq_right.mpr (Metric.ball_subset_ball (hr_bounds n).2.1.le)]
    simp_rw [hind]
    refine (tendsto_integral_of_dominated_convergence
      (fun ζ ↦ ‖TauCeti.wirtingerDeriv f ζ 1 / (ζ - z) - (f ζ - f z) / (ζ - z) ^ 2‖)
      (fun n ↦ hint_main.aestronglyMeasurable.indicator measurableSet_ball)
      hint_main.norm
      (fun n ↦ Filter.Eventually.of_forall fun ζ ↦ by
        by_cases h : ζ ∈ ball (0 : ℂ) (rseq n) <;> simp [h]) ?_).const_mul _
    rw [ae_restrict_iff' measurableSet_ball]
    refine Filter.Eventually.of_forall fun ζ hζ ↦ ?_
    have hζ_lt : ‖ζ‖ < R := by simpa [mem_ball, dist_zero_right] using hζ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Metric.tendsto_nhds.mp hr_lim) (R - ‖ζ‖) (sub_pos.mpr hζ_lt)] with n hn
    have hlt : ‖ζ‖ < rseq n := by
      have : |rseq n - R| < R - ‖ζ‖ := by simpa [Real.dist_eq] using hn
      linarith [(abs_lt.mp this).1]
    rw [Set.indicator_of_mem (by simpa [mem_ball, dist_zero_right] using hlt)]
  have hfinal := tendsto_nhds_unique hlhs_lim
    (hrhs_lim.congr fun n ↦ (hr_eq (rseq n) (hr_bounds n).1 (hr_bounds n).2.1).symm)
  have hpiI : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * -(2 * Complex.I) = -(Real.pi : ℂ)⁻¹ := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi, Complex.I_ne_zero]
  have hS_split : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), conj (deriv (circleMap (0 : ℂ) R) θ) *
        ((f (circleMap (0 : ℂ) R θ) - f z) / (circleMap (0 : ℂ) R θ - z))) =
      conjCauchyBoundaryOp R f z := by
    have hne : ∀ θ : ℝ, circleMap (0 : ℂ) R θ - z ≠ 0 := fun θ ↦ norm_ne_zero_iff.mp (by
      have : ‖circleMap (0 : ℂ) R θ‖ = R := by simp [circleMap, Real.norm_of_nonneg hR.le]
      linarith [norm_sub_norm_le (circleMap (0 : ℂ) R θ) z])
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ conj (deriv (circleMap (0 : ℂ) R) θ) *
        ((circleMap (0 : ℂ) R θ - z)⁻¹ * f (circleMap (0 : ℂ) R θ))) volume 0 (2 * Real.pi) :=
      ((continuous_conj_deriv_circleMap R).mul
        ((((continuous_circleMap (0 : ℂ) R).sub continuous_const).inv₀ hne).mul
          (hf_cont.comp_continuous (continuous_circleMap (0 : ℂ) R) fun θ ↦ by
            rw [mem_closedBall, dist_zero_right]; simp [circleMap, Real.norm_of_nonneg hR.le])))
        |>.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ conj (deriv (circleMap (0 : ℂ) R) θ) *
        ((circleMap (0 : ℂ) R θ - z)⁻¹ * f z)) volume 0 (2 * Real.pi) :=
      ((continuous_conj_deriv_circleMap R).mul
        ((((continuous_circleMap (0 : ℂ) R).sub continuous_const).inv₀ hne).mul continuous_const))
        |>.intervalIntegrable _ _
    have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi), conj (deriv (circleMap (0 : ℂ) R) θ) *
          ((f (circleMap (0 : ℂ) R θ) - f z) / (circleMap (0 : ℂ) R θ - z)) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), conj (deriv (circleMap (0 : ℂ) R) θ) *
          ((circleMap (0 : ℂ) R θ - z)⁻¹ * f (circleMap (0 : ℂ) R θ))) -
        ∫ θ in (0 : ℝ)..(2 * Real.pi), conj (deriv (circleMap (0 : ℂ) R) θ) *
          ((circleMap (0 : ℂ) R θ - z)⁻¹ * f z) := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun θ _ ↦ by rw [div_eq_inv_mul]; ring
    rw [hcongr, mul_sub, ← conjCauchyBoundaryOp_apply,
      ← conjCauchyBoundaryOp_apply R (fun _ ↦ f z) z,
      conjCauchyBoundaryOp_const_eq_zero hR (f z) hz, sub_zero]
  have hint_q : IntegrableOn (fun ζ : ℂ ↦ (f ζ - f z) / (ζ - z) ^ 2) (ball (0 : ℂ) R) :=
    (hint_w.sub hint_main).congr (Filter.Eventually.of_forall fun ζ ↦ by
      change (TauCeti.wirtingerDeriv f ζ 1 / (ζ - z) -
        (TauCeti.wirtingerDeriv f ζ 1 / (ζ - z) - (f ζ - f z) / (ζ - z) ^ 2)) = _
      ring)
  have hmul := congrArg ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ·) hfinal
  rw [hS_split, ← mul_assoc, hpiI, integral_sub hint_w hint_q, mul_sub] at hmul
  have hterm1 : -(Real.pi : ℂ)⁻¹ * ∫ ζ in ball (0 : ℂ) R, TauCeti.wirtingerDeriv f ζ 1 / (ζ - z) =
      cauchyGreenOp R (wirtingerDerivOn (closedBall (0 : ℂ) R) f) z := by
    rw [cauchyGreenOp_apply, neg_mul, ← mul_neg, ← integral_neg]
    congr 1; refine setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_
    rw [wirtingerDerivOn_eq_tauCeti_of_mem_nhds (closedBall_mem_nhds_of_mem hζ),
      ← neg_sub ζ z, inv_neg, div_eq_inv_mul]; ring
  rw [hterm1, ← highOrderCauchyOp_zero_apply] at hmul
  rw [hmul]; ring

/-- **Lemma 3.10 (`C^{1+α}` form, `main.tex:448–451`)**: for `0 < R`, `α : ℝ≥0`,
`f ∈ C^{1+α}(D_R)`, and `z ∈ ball 0 R`, `^2 T f(z) = T(∂ f)(z) - S_b f(z)`. -/
theorem highOrderCauchyOp_zero_eq_sub_conjCauchyBoundaryOp
    {α : ℝ≥0} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ} (hf : IsDiskCkAlpha 1 α R f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    highOrderCauchyOp 0 R f z =
      cauchyGreenOp R (wirtingerDerivOn (closedBall (0 : ℂ) R) f) z -
        conjCauchyBoundaryOp R f z :=
  highOrderCauchyOp_zero_eq_sub_conjCauchyBoundaryOp_of_contDiffOn hR
    (isDiskCkAlpha_iff.mp hf).1 hz

end Lemma310

end Papers.arxiv_2206_08314

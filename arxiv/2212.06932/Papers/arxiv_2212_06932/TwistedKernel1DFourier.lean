module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06932.TwistedKernel1DPos
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# Holomorphy and Fourier Representation of the Positive-Half-Plane 1D Kernel (Proposition B.6)

Completes Proposition B.6 (`PropDefineg`) in 1D from Appendix B of Klyuev and Raman,
*Multiplication Kernels for the Analytic Langlands Program in Genus Zero*, `arXiv:2212.06932`:
* `propDefineg_holo_s_1D` and `twistedKernelRepPos1D_deriv_holo_s_1D`: holomorphy in
  `s ∈ {s | Re s > 0} \ 2ℤ` of `twistedKernelRepPos1D a s y` and all its `y`-derivatives.
* `propDefineg_fourier_1D`: Fourier transform representation of `twistedQuadDistC a s` by
  `((π/2) * ‖a‖)⁻¹ * rieszFourierConstBilin s * twistedKernelRepPos1D a s`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_06932

open MeasureTheory Filter Topology SchwartzMap TemperedDistribution
open scoped Real InnerProductSpace FourierTransform ComplexConjugate ENNReal ContDiff LineDeriv

section PropDefineg1DFourier

private lemma ae_ne_zero_C : ∀ᵐ u : ℂ ∂volume, u ≠ 0 := by rw [ae_iff]; simp

private lemma norm_cpow_of_ne_zero {u : ℂ} (hu : u ≠ 0) (s : ℂ) :
    ‖(‖u‖ : ℂ) ^ s‖ = ‖u‖ ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hu) s

private lemma continuous_cutoffFar0 : Continuous cutoffFar0 := by
  rw [show cutoffFar0 = fun x => 1 - cutoffNear0 x from funext cutoffFar0_def]
  exact continuous_const.sub cutoffNear0_contDiff.continuous

private lemma funLaplacian_apply (f : ℂ → ℂ) (x : ℂ) :
    funLaplacian f x =
      TauCeti.iteratedFDerivAlong ℝ [(1 : ℂ), (1 : ℂ)] f x +
        TauCeti.iteratedFDerivAlong ℝ [Complex.I, Complex.I] f x := by
  rw [funLaplacian_def]

theorem exists_closedBall_compl_evenInt {s₀ : ℂ} (hs₀ : ∀ k : ℤ, s₀ ≠ 2 * (k : ℂ)) :
    ∃ r > 0, Metric.closedBall s₀ r ⊆ {s : ℂ | ∀ k : ℤ, s ≠ 2 * (k : ℂ)} := by
  let k₀ : ℤ := round (s₀.re / 2)
  refine ⟨min (1 / 4) (‖s₀ - 2 * (k₀ : ℂ)‖ / 2),
    lt_min (by norm_num) (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hs₀ k₀)))),
    fun s hs k hk => ?_⟩
  have hdist : ‖s - s₀‖ ≤ min (1 / 4) (‖s₀ - 2 * (k₀ : ℂ)‖ / 2) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hs
  by_cases hkk : k = k₀
  · subst hkk
    have h1 : ‖s₀ - 2 * (k₀ : ℂ)‖ ≤ ‖s₀ - 2 * (k₀ : ℂ)‖ / 2 := by
      have : ‖s - s₀‖ = ‖s₀ - 2 * (k₀ : ℂ)‖ := by rw [hk, ← norm_neg]; ring_nf
      linarith [hdist.trans (min_le_right _ _)]
    linarith [norm_pos_iff.mpr (sub_ne_zero.mpr (hs₀ k₀))]
  · have hge1 : (1 : ℝ) ≤ |(k : ℝ) - (k₀ : ℝ)| := by
      have : (1 : ℤ) ≤ |k - k₀| := Int.one_le_abs (sub_ne_zero.mpr hkk)
      exact_mod_cast this
    have hre1 : (1 : ℝ) ≤ |s₀.re - 2 * (k : ℝ)| := by
      have h1 := abs_sub_round (s₀.re / 2)
      have h2 := abs_sub_le (k : ℝ) (s₀.re / 2) (k₀ : ℝ)
      rw [abs_sub_comm (k : ℝ) (s₀.re / 2)] at h2
      have h3 : (1 / 2 : ℝ) ≤ |s₀.re / 2 - (k : ℝ)| := by linarith
      have h4 : |s₀.re - 2 * (k : ℝ)| = 2 * |s₀.re / 2 - (k : ℝ)| := by
        rw [show s₀.re - 2 * (k : ℝ) = 2 * (s₀.re / 2 - (k : ℝ)) by ring, abs_mul,
          abs_of_pos two_pos]
      linarith
    have hre2 : |s₀.re - 2 * (k : ℝ)| ≤ ‖s - s₀‖ := by
      rw [hk, ← norm_neg, show -(2 * (k : ℂ) - s₀) = s₀ - 2 * (k : ℂ) by ring]
      simpa using Complex.abs_re_le_norm (s₀ - 2 * (k : ℂ))
    linarith [hdist.trans (min_le_left _ _)]

/-- Proposition B.6 (`PropDefineg`), holomorphy in `s` on `{s | Re s > 0 ∧ s ∉ 2ℤ}`. -/
theorem propDefineg_holo_s_1D (a y : ℂ) :
    DifferentiableOn ℂ (fun s : ℂ => twistedKernelRepPos1D a s y)
      {s : ℂ | 0 < s.re ∧ ∀ k : ℤ, s ≠ 2 * (k : ℂ)} := fun s₀ hs₀ => by
  have hre0 : 0 < s₀.re := hs₀.1
  let δ : ℝ := s₀.re / 2; have hδ : 0 < δ := half_pos hre0
  let m : ℕ := Nat.floor ((s₀.re + δ) / 2) + 1
  have hfar_d : DifferentiableAt ℂ
      (fun s : ℂ => ∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s)) * (cutoffFar0 x : ℂ) * quadExpEC (-a⁻¹) (x + y))
      s₀ := by
    let g : ℂ → ℂ := fun x => (cutoffFar0 x : ℂ) * quadExpEC (-a⁻¹) (x + y)
    let F : ℂ → ℂ → ℂ := fun s x => ((‖x‖ : ℂ) ^ (-2 - s)) * g x
    let F' : ℂ → ℂ → ℂ := fun s x => -(((‖x‖ : ℂ) ^ (-2 - s)) * Complex.log (‖x‖ : ℂ)) * g x
    let bd : ℂ → ℝ := Set.indicator (Metric.ball (0 : ℂ) 1)ᶜ
      (fun x => (4 / s₀.re) * ‖x‖ ^ (-2 - s₀.re / 4))
    have hbd_int : Integrable bd volume :=
      (integrable_indicator_iff measurableSet_ball.compl).mpr <|
        (integrableOn_compl_ball_norm_rpow (α := -2 - s₀.re / 4) (by linarith)
          zero_lt_one).const_mul _
    have hg_m : AEStronglyMeasurable g volume :=
      ((Complex.continuous_ofReal.comp continuous_cutoffFar0).mul
        ((continuous_quadExpEC (-a⁻¹)).comp
          (continuous_id.add continuous_const))).aestronglyMeasurable
    have hg_le : ∀ x, ‖g x‖ ≤ 1 := fun x => by
      rw [norm_mul, norm_quadExpEC, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact abs_cutoffFar0_le_one x
    have hmeasF : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) volume :=
      Filter.Eventually.of_forall fun s =>
        (measurable_norm_cpow (-2 - s)).aestronglyMeasurable.mul hg_m
    have hF_int : Integrable (F s₀) volume := by
      simpa [F, g, cutoffFar0_def, mul_assoc] using integrable_farTerm_1D cutoffNear0_contDiff
        cutoffNear0_hasCompactSupport
        (Filter.eventually_of_mem (Metric.closedBall_mem_nhds 0 zero_lt_one)
          fun _ hx => cutoffNear0_eq_one_of_norm_le (by simpa [Metric.mem_closedBall] using hx))
        hre0 (-a⁻¹) y
    have hmeasF' : AEStronglyMeasurable (F' s₀) volume :=
      (((measurable_norm_cpow (-2 - s₀)).mul (Complex.measurable_log.comp
        (Complex.continuous_ofReal.measurable.comp
          continuous_norm.measurable))).neg.aestronglyMeasurable).mul hg_m
    have hdiff : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (fun z => F z x) (F' s x) s :=
      Filter.Eventually.of_forall fun x s _ => by
        by_cases hx : ‖x‖ ≤ 1
        · have hgx : g x = 0 := by simp [g, cutoffFar0_eq_zero_of_norm_le hx]
          simp [F, F', hgx, hasDerivAt_const]
        · push Not at hx
          have hx0 : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast (show 0 < ‖x‖ by linarith).ne'
          have h1 := ((hasDerivAt_const s (-2 : ℂ)).sub (hasDerivAt_id s)).const_cpow (Or.inl hx0)
          simpa [F, F'] using h1.mul_const (g x)
    have hbound : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball s₀ δ, ‖F' s x‖ ≤ bd x :=
      Filter.Eventually.of_forall fun x s hs => by
        by_cases hx : x ∈ Metric.ball (0 : ℂ) 1
        · have hgx : g x = 0 := by
            have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
            simp [g, cutoffFar0_eq_zero_of_norm_le hx1.le]
          simp only [F', hgx, mul_zero, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => mul_nonneg (by positivity)
            (Real.rpow_nonneg (norm_nonneg _) _)) x
        · have hx1 : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball] using hx
          have hx0 : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx1; linarith
          have hsre : s₀.re / 2 < s.re := by
            have h1 := (Complex.abs_re_le_norm (s - s₀)).trans_lt
              (by simpa [Metric.mem_ball, dist_eq_norm] using hs : ‖s - s₀‖ < δ)
            rw [Complex.sub_re] at h1; dsimp [δ] at h1; linarith [(abs_lt.mp h1).1]
          dsimp only [F', bd]; rw [Set.indicator_of_mem hx, norm_mul, norm_neg, norm_mul,
            norm_cpow_of_ne_zero hx0, ← Complex.ofReal_log (by linarith : 0 ≤ ‖x‖),
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1)]
          have hlog : Real.log ‖x‖ ≤ ‖x‖ ^ (s₀.re / 4) / (s₀.re / 4) :=
            Real.log_le_rpow_div (by linarith) (by linarith)
          have hcp : ‖x‖ ^ (-2 - s).re ≤ ‖x‖ ^ (-2 - s₀.re / 2) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by simp; linarith)
          have hnn : 0 ≤ ‖x‖ ^ (-2 - s).re * Real.log ‖x‖ :=
            mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.log_nonneg hx1)
          refine (mul_le_mul_of_nonneg_left (hg_le x) hnn).trans ?_
          rw [mul_one]
          refine (mul_le_mul hcp hlog (Real.log_nonneg hx1)
            (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq ?_
          rw [show ‖x‖ ^ (s₀.re / 4) / (s₀.re / 4) = (4 / s₀.re) * ‖x‖ ^ (s₀.re / 4) by field_simp,
            ← mul_assoc, mul_comm (‖x‖ ^ (-2 - s₀.re / 2)), mul_assoc,
            ← Real.rpow_add (by linarith)]
          congr 2; ring
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hδ)) hmeasF hF_int hmeasF' hbound hbd_int hdiff).2.differentiableAt
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
      integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [F, g, mul_assoc]))
  have hnear := nearFun_contDiff_hasCompactSupport
    cutoffNear0_contDiff cutoffNear0_hasCompactSupport (-a⁻¹) y
  let φ : 𝓢(ℂ, ℂ) := compactSmoothToSchwartz _ hnear.1 hnear.2
  have hnear_d : DifferentiableWithinAt ℂ (fun s => rieszDistC (-2 - s) φ)
      {s : ℂ | 0 < s.re ∧ ∀ k : ℤ, s ≠ 2 * (k : ℂ)} s₀ :=
    ((differentiableOn_rieszDistC_apply φ).comp ((differentiableOn_const (-2 : ℂ)).sub
      differentiableOn_id) fun s (hs : s ∈ {s : ℂ | 0 < s.re ∧ ∀ k : ℤ, s ≠ 2 * (k : ℂ)}) =>
        neg_two_sub_not_evenNegInt hs.2) s₀ hs₀
  refine (hfar_d.differentiableWithinAt.add hnear_d).congr_of_eventuallyEq ?_ ?_
  · refine nhdsWithin_le_nhds (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hδ)) fun s hs => ?_)
    have hm : s.re < 2 * (m : ℝ) := by
      have hs' : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have h1 : s.re - s₀.re ≤ δ :=
        (le_abs_self _).trans ((Complex.abs_re_le_norm (s - s₀)).trans hs'.le)
      dsimp [m]; push_cast; linarith [Nat.lt_floor_add_one ((s₀.re + δ) / 2)]
    dsimp only [Pi.add_apply]
    rw [twistedKernelRepPos1D_eq_any_m a hm y,
      twistedKernelRepPos1DWith_eq_far_add_riesz cutoffNear0_contDiff cutoffNear0_hasCompactSupport
        hm y]; simp only [cutoffFar0_def]; rfl
  · have hm0 : s₀.re < 2 * (m : ℝ) := by
      dsimp [m]; push_cast; linarith [Nat.lt_floor_add_one ((s₀.re + δ) / 2)]
    dsimp only [Pi.add_apply]
    rw [twistedKernelRepPos1D_eq_any_m a hm0 y,
      twistedKernelRepPos1DWith_eq_far_add_riesz cutoffNear0_contDiff cutoffNear0_hasCompactSupport
        hm0 y]; simp only [cutoffFar0_def]; rfl

/-- Cauchy-integral lift of holomorphy across real directional derivatives `fderiv ℝ (F s) y v`. -/
private lemma differentiableOn_fderiv_of_locallyBounded {U : Set ℂ} {F : ℂ → ℂ → ℂ}
    (hF_cd : ∀ s ∈ U, ContDiff ℝ 1 (F s))
    (hF_holo : ∀ y : ℂ, DifferentiableOn ℂ (fun s => F s y) U) (v : ℂ)
    (hbd : ∀ s₀ ∈ U, ∃ r > 0, Metric.closedBall s₀ r ⊆ U ∧
      ∀ y₀ : ℂ, ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Metric.closedBall s₀ r, ∀ y ∈ Metric.closedBall y₀ 1,
        ‖fderiv ℝ (F s) y v‖ ≤ M) (y : ℂ) :
    DifferentiableOn ℂ (fun s => fderiv ℝ (F s) y v) U := fun s₀ hs₀ => by
  obtain ⟨r, hr, hsub, hM_all⟩ := hbd s₀ hs₀
  obtain ⟨M, hM0, hM⟩ := hM_all y
  let t : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ * (1 + ‖v‖)⁻¹
  have ht_pos : ∀ n, 0 < t n := fun n => by positivity
  have ht_tend : Tendsto t atTop (𝓝 (0 : ℝ)) := by
    simpa [t] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const (1 + ‖v‖)⁻¹
  let q : ℕ → ℂ → ℂ := fun n ζ => ((t n : ℂ)⁻¹) * (F ζ (y + t n • v) - F ζ y)
  have hlin : ∀ u : ℝ, HasDerivAt (fun w : ℝ => y + w • v) v u := fun u => by
    simpa using ((hasDerivAt_id u).smul_const v).const_add y
  have hq_lim : ∀ ζ ∈ Metric.closedBall s₀ r,
      Tendsto (fun n => q n ζ) atTop (𝓝 (fderiv ℝ (F ζ) y v)) := fun ζ hζ => by
    have hd : HasDerivAt (fun u : ℝ => F ζ (y + u • v)) (fderiv ℝ (F ζ) y v) 0 := by
      have h1 := ((hF_cd ζ (hsub hζ)).differentiable one_ne_zero (y + (0 : ℝ) • v)).hasFDerivAt
        |>.comp_hasDerivAt 0 (hlin 0)
      rwa [zero_smul, add_zero] at h1
    have hsl := hd.tendsto_slope_zero_right.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht_tend
        (Filter.Eventually.of_forall fun n => Set.mem_Ioi.mpr (ht_pos n)))
    refine hsl.congr fun n => ?_; simp [q, Complex.real_smul]
  have hq_bd : ∀ n, ∀ ζ ∈ Metric.closedBall s₀ r, ‖q n ζ‖ ≤ M := fun n ζ hζ => by
    have hdiff : ∀ u ∈ Set.Icc (0 : ℝ) (t n),
        HasDerivAt (fun w : ℝ => F ζ (y + w • v)) (fderiv ℝ (F ζ) (y + u • v) v) u := fun u _ =>
      ((hF_cd ζ (hsub hζ)).differentiable one_ne_zero (y + u • v)).hasFDerivAt.comp_hasDerivAt u
        (hlin u)
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (hdiff u hu).differentiableAt)
      (fun u hu => by
        rw [(hdiff u hu).deriv]
        refine hM ζ hζ (y + u • v) ?_
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hu.1]
        have hu_le : u ≤ (1 + ‖v‖)⁻¹ := hu.2.trans (mul_le_of_le_one_left (by positivity)
          (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))
        exact (mul_le_mul_of_nonneg_right hu_le (norm_nonneg v)).trans
          (by rw [inv_mul_eq_div, div_le_one (by positivity)]; linarith))
      (convex_Icc 0 (t n)) ⟨le_rfl, (ht_pos n).le⟩ ⟨(ht_pos n).le, le_rfl⟩
    simp only [zero_smul, add_zero, sub_zero, Real.norm_of_nonneg (ht_pos n).le] at hmv
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (ht_pos n).le,
      inv_mul_le_iff₀ (ht_pos n)]
    linarith
  have hcm_mem : ∀ θ : ℝ, circleMap s₀ r θ ∈ Metric.closedBall s₀ r := fun θ => by
    simp [Metric.mem_closedBall, dist_eq_norm, circleMap, abs_of_pos hr]
  have hq_cont : ∀ n, Continuous (fun θ : ℝ => q n (circleMap s₀ r θ)) := fun n =>
    (((differentiableOn_const _).mul (((hF_holo _).sub (hF_holo _)).mono hsub)).continuousOn
      |>.comp_continuous (continuous_circleMap s₀ r) hcm_mem)
  have hder_cm : Continuous (fun θ : ℝ => deriv (circleMap s₀ r) θ) := by
    have : (fun θ : ℝ => deriv (circleMap s₀ r) θ) = fun θ => circleMap 0 r θ * Complex.I :=
      funext fun θ => deriv_circleMap s₀ r θ
    rw [this]; exact (continuous_circleMap 0 r).mul continuous_const
  have hrep : ∀ s ∈ Metric.ball s₀ r,
      fderiv ℝ (F s) y v = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ ζ in C(s₀, r), (ζ - s)⁻¹ • fderiv ℝ (F ζ) y v := fun s hs => by
    have hds : 0 < r - ‖s - s₀‖ := sub_pos.mpr (by simpa [Metric.mem_ball, dist_eq_norm] using hs)
    have hci : ∀ n, q n s = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ ζ in C(s₀, r), (ζ - s)⁻¹ • q n ζ := fun n => by
      have hq_d : DifferentiableOn ℂ (q n) (Metric.closedBall s₀ r) :=
        (differentiableOn_const _).mul (((hF_holo _).sub (hF_holo _)).mono hsub)
      rw [hq_d.circleIntegral_sub_inv_smul hs, smul_smul,
        inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_smul]
    have htend_int : Tendsto (fun n => ∮ ζ in C(s₀, r), (ζ - s)⁻¹ • q n ζ) atTop
        (𝓝 (∮ ζ in C(s₀, r), (ζ - s)⁻¹ • fderiv ℝ (F ζ) y v)) := by
      simp_rw [circleIntegral_def_Icc]
      refine tendsto_integral_of_dominated_convergence (fun _ => r * ((r - ‖s - s₀‖)⁻¹ * M))
        (fun n => (hder_cm.smul ((((continuous_circleMap s₀ r).sub continuous_const).inv₀ fun θ =>
          sub_ne_zero.mpr fun h => by
            have h1 : ‖circleMap s₀ r θ - s₀‖ = r := by simp [circleMap, abs_of_pos hr]
            rw [h] at h1; linarith).smul (hq_cont n))).aestronglyMeasurable)
        (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
        (fun n => Filter.Eventually.of_forall fun θ => ?_)
        (Filter.Eventually.of_forall fun θ => ((hq_lim _ (hcm_mem θ)).const_smul _).const_smul _)
      have hsub_ge : r - ‖s - s₀‖ ≤ ‖circleMap s₀ r θ - s‖ := by
        have h1 := norm_sub_norm_le (circleMap s₀ r θ - s₀) (s - s₀)
        have h2 : ‖circleMap s₀ r θ - s₀‖ = r := by simp [circleMap, abs_of_pos hr]
        rw [show (circleMap s₀ r θ - s₀) - (s - s₀) = circleMap s₀ r θ - s by ring, h2] at h1
        linarith
      rw [norm_smul, norm_smul, norm_inv, deriv_circleMap, norm_mul, norm_circleMap_zero,
        abs_of_pos hr, Complex.norm_I, mul_one]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (inv_anti₀ hds hsub_ge) (hq_bd n _ (hcm_mem θ))
        (norm_nonneg _) (by positivity)) hr.le
    exact tendsto_nhds_unique (hq_lim s (Metric.ball_subset_closedBall hs))
      ((htend_int.const_smul _).congr fun n => (hci n).symm)
  have hci_int : CircleIntegrable (fun ζ => fderiv ℝ (F ζ) y v) s₀ r := by
    rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)]
    have hm : AEStronglyMeasurable
        (fun θ => fderiv ℝ (F (circleMap s₀ r θ)) y v)
        (volume.restrict (Set.Icc 0 (2 * Real.pi))) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun n => (hq_cont n).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun θ => hq_lim _ (hcm_mem θ))
    exact (integrableOn_const (C := M) (hs := isCompact_Icc.measure_lt_top.ne)).mono' hm
      (Filter.Eventually.of_forall fun θ =>
        hM _ (hcm_mem θ) y (Metric.mem_closedBall_self zero_le_one))
  have hda : DifferentiableAt ℂ
      (fun s => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(s₀, r), (ζ - s)⁻¹ • fderiv ℝ (F ζ) y v)
      s₀ :=
    ((Complex.hasDerivAt_circleIntegral_sub_inv_smul (w := s₀) hci_int
      (by simp [abs_of_pos hr, hr.ne])).const_smul
        (2 * Real.pi * Complex.I : ℂ)⁻¹).differentiableAt
  exact (hda.congr_of_eventuallyEq (Filter.eventually_of_mem
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) hrep)).differentiableWithinAt

theorem twistedKernelRepPos1D_deriv_holo_s_1D (a : ℂ) (vs : List ℂ) :
    ∀ y : ℂ, DifferentiableOn ℂ
      (fun s : ℂ => TauCeti.iteratedFDerivAlong ℝ vs (twistedKernelRepPos1D a s) y)
      {s : ℂ | 0 < s.re ∧ ∀ k : ℤ, s ≠ 2 * (k : ℂ)} := by
  let U : Set ℂ := {s : ℂ | 0 < s.re ∧ ∀ k : ℤ, s ≠ 2 * (k : ℂ)}
  have hbd_all : ∀ ds : List ℂ, ∀ s₀ ∈ U, ∃ r > 0, Metric.closedBall s₀ r ⊆ U ∧
      ∀ y₀ : ℂ, ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Metric.closedBall s₀ r, ∀ y ∈ Metric.closedBall y₀ 1,
        ‖TauCeti.iteratedFDerivAlong ℝ ds (twistedKernelRepPos1D a s) y‖ ≤ M := fun ds s₀ hs₀ => by
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := exists_closedBall_compl_evenInt hs₀.2
    let r : ℝ := min (s₀.re / 2) r₁
    have hr : 0 < r := lt_min (half_pos hs₀.1) hr₁
    have hsub : Metric.closedBall s₀ r ⊆ U := fun s hs => by
      have hre : s₀.re / 2 ≤ s.re := by
        have := (Complex.abs_re_le_norm (s - s₀)).trans ((by simpa [Metric.mem_closedBall,
          dist_eq_norm] using hs : ‖s - s₀‖ ≤ r).trans (min_le_left _ _))
        rw [Complex.sub_re] at this; linarith [abs_sub_le_iff.mp this |>.2]
      exact ⟨by linarith [hs₀.1],
        hr₁_sub (Metric.closedBall_subset_closedBall (min_le_right _ _) hs)⟩
    refine ⟨r, hr, hsub, fun y₀ => ?_⟩
    let K : Set ℂ := (fun s => -2 - s) '' Metric.closedBall s₀ r
    have hK : IsCompact K := (isCompact_closedBall s₀ r).image (continuous_const.sub continuous_id)
    obtain ⟨MK, hMK0, hMK⟩ := norm_iteratedFDeriv_norm_sub_cpow_le_of_compact ds.length hK
    let Vp : ℝ := ∏ j : Fin ds.length, ‖ds.get j‖
    let m : ℕ := Nat.floor ((s₀.re + r) / 2) + 2
    have hshift_cont : ContinuousOn (fun s : ℂ => rieszShiftCoeff (-2 - s) m)
        (Metric.closedBall s₀ r) := by
      rw [rieszShiftCoeff_def]
      refine (by fun_prop : ContinuousOn (fun s : ℂ => ∏ j ∈ Finset.range m,
          (-2 - s + 2 * ((j : ℂ) + 1)) ^ 2) (Metric.closedBall s₀ r)).inv₀ fun s hs => ?_
      exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero 2 <| by
        intro h0; exact neg_two_sub_not_evenNegInt (hsub hs).2 j (by linear_combination h0)
    obtain ⟨CS, hCS⟩ := (isCompact_closedBall s₀ r).exists_bound_of_continuousOn hshift_cont
    let H : ℂ × ℂ × ℂ → ℂ := fun p => TauCeti.iteratedFDerivAlong ℝ ds
      (funLaplacian^[m] (fun u : ℂ => (cutoffNear0 u : ℂ) * quadExpEC p.1 (u + p.2.1))) p.2.2
    have hKprod : IsCompact (Metric.closedBall y₀ 1 ×ˢ Metric.closedBall (0 : ℂ) 2) :=
      (isCompact_closedBall y₀ 1).prod (isCompact_closedBall (0 : ℂ) 2)
    obtain ⟨CH, hCH⟩ := hKprod.exists_bound_of_continuousOn
      (f := fun p : ℂ × ℂ => H (-a⁻¹, p.1, p.2))
      ((hasTemperateGrowth_near_deriv m ds).1.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn
    let bf : ℂ → ℝ := Set.indicator (Metric.ball (0 : ℂ) 1)ᶜ
      (fun x => MK * Vp * ‖x‖ ^ (-2 - s₀.re / 2))
    have hbf_int : Integrable bf volume :=
      (integrable_indicator_iff measurableSet_ball.compl).mpr <|
        (integrableOn_compl_ball_norm_rpow (α := -2 - s₀.re / 2) (by linarith [hs₀.1])
          zero_lt_one).const_mul _
    let bn : ℂ → ℝ := Set.indicator (Metric.closedBall (0 : ℂ) 2)
      (fun x => 2 ^ (2 * m) * ‖x‖ ^ (-2 - (s₀.re + r) + 2 * (m : ℝ)))
    have hbn_int : Integrable bn volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr <|
        (integrableOn_closedBall_norm_rpow (α := -2 - (s₀.re + r) + 2 * (m : ℝ))
          (by dsimp [m]; push_cast; linarith [Nat.lt_floor_add_one ((s₀.re + r) / 2)])
          2).const_mul _
    refine ⟨(∫ x, bf x) + max CS 0 * max CH 0 * ∫ x, bn x, by
      have h1 : 0 ≤ ∫ x, bf x := integral_nonneg fun x => Set.indicator_nonneg (fun _ _ =>
        mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)) x
      have h2 : 0 ≤ ∫ x, bn x := integral_nonneg fun x => Set.indicator_nonneg (fun _ _ =>
        mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)) x
      positivity, fun s hs y hy => ?_⟩
    have hsre_lo : s₀.re / 2 ≤ s.re := by
      have := (Complex.abs_re_le_norm (s - s₀)).trans ((by simpa [Metric.mem_closedBall,
        dist_eq_norm] using hs : ‖s - s₀‖ ≤ r).trans (min_le_left _ _))
      rw [Complex.sub_re] at this; linarith [abs_sub_le_iff.mp this |>.2]
    have hsre_hi : s.re ≤ s₀.re + r := by
      have := (Complex.abs_re_le_norm (s - s₀)).trans (by simpa [Metric.mem_closedBall,
        dist_eq_norm] using hs : ‖s - s₀‖ ≤ r)
      rw [Complex.sub_re] at this; linarith [abs_sub_le_iff.mp this |>.1]
    have hm_s : s.re + 2 < 2 * (m : ℝ) := by
      dsimp [m]; push_cast; linarith [Nat.lt_floor_add_one ((s₀.re + r) / 2)]
    rw [(twistedKernelRepPos1D_y_smooth_and_deriv (hsub hs).1 (hsub hs).2 (by linarith) y).2 ds]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbf_int
        (Filter.Eventually.of_forall fun x => ?_))
      by_cases hx : x ∈ Metric.ball (0 : ℂ) 1
      · simp only [cutoffFar0_eq_zero_of_norm_le (by simpa [Metric.mem_ball] using hx : ‖x‖ < 1).le,
          Complex.ofReal_zero, mul_zero, zero_mul, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => mul_nonneg (by positivity)
          (Real.rpow_nonneg (norm_nonneg _) _)) x
      · have hx1 : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball] using hx
        have hx0 : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx1; linarith
        dsimp only [bf]; rw [Set.indicator_of_mem hx, norm_mul, norm_mul, norm_quadExpEC, mul_one,
          Complex.norm_real, Real.norm_eq_abs,
          iteratedFDerivAlong_eq_iteratedFDeriv_of_contDiffAt ds
            ((contDiffAt_norm_sub_cpow hx0 (-2 - s)).of_le (by simp))]
        have hle := (ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ ds.length (fun w => ((‖x - w‖ : ℂ) ^ (-2 - s))) 0)
          (fun i => ds.get i)).trans (mul_le_mul_of_nonneg_right
            (hMK (-2 - s) ⟨s, hs, rfl⟩ x 0 hx0) (by positivity))
        rw [sub_zero] at hle
        have h1 : ‖iteratedFDeriv ℝ ds.length (fun w => ((‖x - w‖ : ℂ) ^ (-2 - s))) 0
            (fun i => ds.get i)‖ ≤ MK * ‖x‖ ^ (-2 - s₀.re / 2) * Vp :=
          hle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx1
              (by simp; linarith [Nat.cast_nonneg (α := ℝ) ds.length])) hMK0) (by positivity))
        exact (mul_le_mul h1 (abs_cutoffFar0_le_one x) (abs_nonneg _) (by positivity)).trans_eq
          (by rw [mul_one]; ring)
    · rw [norm_mul, mul_assoc]
      refine mul_le_mul ((hCS s hs).trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _)
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hbn_int.const_mul _)
        (Filter.Eventually.of_forall fun x => ?_))
      by_cases hx : x ∈ Metric.closedBall (0 : ℂ) 2
      · have hx2 : ‖x‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hx
        dsimp only [bn]; rw [Set.indicator_of_mem hx, norm_mul]
        by_cases hx0 : x = 0
        · have hre_pos : 0 < (-2 - s + 2 * (m : ℂ)).re := by simp; linarith
          have hne0 : (-2 - s + 2 * (m : ℂ)) ≠ 0 := fun h0 => by
            rw [h0, Complex.zero_re] at hre_pos; linarith
          rw [hx0, norm_zero, Complex.ofReal_zero, Complex.zero_cpow hne0, norm_zero, zero_mul]
          exact mul_nonneg (le_max_right _ _) (mul_nonneg (by positivity)
            (Real.rpow_nonneg (by positivity) _))
        · rw [norm_cpow_of_ne_zero hx0]
          have hpow : ‖x‖ ^ (-2 - s + 2 * (m : ℂ)).re ≤
              2 ^ (2 * m) * ‖x‖ ^ (-2 - (s₀.re + r) + 2 * (m : ℝ)) := by
            have hdif : 0 ≤ (-2 - s + 2 * (m : ℂ)).re - (-2 - (s₀.re + r) + 2 * (m : ℝ)) := by
              simp; linarith
            rw [show (-2 - s + 2 * (m : ℂ)).re = (-2 - (s₀.re + r) + 2 * (m : ℝ)) +
                ((-2 - s + 2 * (m : ℂ)).re - (-2 - (s₀.re + r) + 2 * (m : ℝ))) by ring,
              Real.rpow_add (norm_pos_iff.mpr hx0), mul_comm]
            refine mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow (norm_nonneg x) hx2 hdif).trans ?_)
              (Real.rpow_nonneg (norm_nonneg x) _)
            have hle2m : (-2 - s + 2 * (m : ℂ)).re - (-2 - (s₀.re + r) + 2 * (m : ℝ)) ≤
                (2 * m : ℝ) := by
              simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.re_ofNat,
                Complex.mul_re, Complex.natCast_re, Complex.im_ofNat, Complex.natCast_im,
                mul_zero, sub_zero]
              dsimp [m]; push_cast; linarith [hs₀.1, Nat.lt_floor_add_one ((s₀.re + r) / 2)]
            exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle2m).trans_eq
              (by rw [show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast])
          have hHle : ‖H (-a⁻¹, y, x)‖ ≤ max CH 0 := (hCH (y, x) ⟨hy, hx⟩).trans (le_max_left _ _)
          exact (mul_le_mul hpow hHle (norm_nonneg _) (by positivity)).trans_eq (by ring)
      · have hx2 : 2 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
        have h0 : (fun u : ℂ => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u + y)) =ᶠ[𝓝 x] 0 :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx2)
            fun u hu => by dsimp only; rw [cutoffNear0_eq_zero_of_le_norm (le_of_lt hu)]; simp
        have hH0 := TauCeti.iteratedFDerivAlong_eq_zero_of_eventuallyEq_zero (𝕜 := ℝ)
          (notMem_tsupport_iff_eventuallyEq.mp fun hmem => (notMem_tsupport_iff_eventuallyEq.mpr h0)
            (tsupport_funLaplacian_iterate_subset m _ hmem)) ds
        dsimp only; rw [hH0, mul_zero, norm_zero]
        exact mul_nonneg (le_max_right _ _) (Set.indicator_nonneg (fun _ _ =>
          mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)) x)
  induction vs with
  | nil => intro y; simpa using propDefineg_holo_s_1D a y
  | cons d ds ih =>
    intro y
    simpa only [TauCeti.iteratedFDerivAlong_cons_apply] using
      differentiableOn_fderiv_of_locallyBounded (U := U)
        (F := fun s w => TauCeti.iteratedFDerivAlong ℝ ds (twistedKernelRepPos1D a s) w)
        (fun s hs => ((propDefineg_smooth_y_1D hs.1 hs.2).iteratedFDerivAlong ds (by simp)).of_le
          (by simp : ((1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
        ih d (by simpa only [TauCeti.iteratedFDerivAlong_cons_apply] using hbd_all (d :: ds)) y

private lemma funLaplacian_iterate_comp_neg (m : ℕ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (x : ℂ) :
    funLaplacian^[m] (fun u => f (-u)) x = (funLaplacian^[m] f) (-x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show funLaplacian^[m] (fun u => f (-u)) = fun u => (funLaplacian^[m] f) (-u) from funext ih]
    have hφ : ∀ z : ℂ, HasFDerivAt (fun u : ℂ => -u) (-ContinuousLinearMap.id ℝ ℂ) z := fun z =>
      (hasFDerivAt_id z).neg
    have hg := contDiff_funLaplacian_iterate m hf
    simp only [funLaplacian_apply,
      TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt hφ hg _ (by simp)]
    have hneg : ∀ d : ℂ, TauCeti.iteratedFDerivAlong ℝ [-d, -d] (funLaplacian^[m] f) (-x) =
        TauCeti.iteratedFDerivAlong ℝ [d, d] (funLaplacian^[m] f) (-x) := fun d => by
      rw [iteratedFDerivAlong_eq_iteratedFDeriv_of_contDiffAt [-d, -d]
            (hg.contDiffAt.of_le (by simp)),
          iteratedFDerivAlong_eq_iteratedFDeriv_of_contDiffAt [d, d]
            (hg.contDiffAt.of_le (by simp))]
      have hget : ∀ c : ℂ, (fun i : Fin 2 => [c, c].get i) = fun _ => c := fun c =>
        funext fun i => by fin_cases i <;> rfl
      change (iteratedFDeriv ℝ 2 (funLaplacian^[m] f) (-x)) (fun i => [-d, -d].get i) =
        (iteratedFDeriv ℝ 2 (funLaplacian^[m] f) (-x)) (fun i => [d, d].get i)
      rw [hget (-d), hget d]
      have := (iteratedFDeriv ℝ 2 (funLaplacian^[m] f) (-x)).map_smul_univ (fun _ => (-1 : ℝ))
        (fun _ => d)
      simpa using this
    simpa [List.map] using congrArg₂ (· + ·) (hneg 1) (hneg Complex.I)

private lemma hasTemperateGrowth_prodMk {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {f : E → F₁} {g : E → F₂}
    (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth) :
    (fun x => (f x, g x)).HasTemperateGrowth := by
  have heq : (fun x => (f x, g x)) =
      fun x => ContinuousLinearMap.inl ℝ F₁ F₂ (f x) + ContinuousLinearMap.inr ℝ F₁ F₂ (g x) :=
    funext fun x => by simp
  rw [heq]
  exact ((ContinuousLinearMap.inl ℝ F₁ F₂).hasTemperateGrowth.comp hf).add
    ((ContinuousLinearMap.inr ℝ F₁ F₂).hasTemperateGrowth.comp hg)

/-- Proposition B.6 (`PropDefineg`), Fourier transform identity in 1D: for `a ≠ 0`, `Re s > 0`,
`s ∉ 2ℤ`, `complexBilinFourierDistC (twistedQuadDistC a s)` is represented by
`y ↦ ((π / 2) * ‖a‖)⁻¹ * rieszFourierConstBilin s * twistedKernelRepPos1D a s y`. -/
theorem propDefineg_fourier_1D {a s : ℂ} (ha : a ≠ 0) (hs_re : 0 < s.re)
    (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) :
    IsRepresentedBy (complexBilinFourierDistC (twistedQuadDistC a s))
      (fun y : ℂ => (((Real.pi / 2 : ℝ) * ‖a‖ : ℝ) : ℂ)⁻¹ *
        rieszFourierConstBilin s * twistedKernelRepPos1D a s y) := by
  let c_a : ℂ := (((Real.pi / 2 : ℝ) * ‖a‖ : ℝ) : ℂ)⁻¹
  let m : ℕ := Nat.floor (s.re / 2) + 1
  have hm : s.re < 2 * (m : ℝ) := by
    dsimp [m]; push_cast; linarith [Nat.lt_floor_add_one (s.re / 2)]
  obtain ⟨Cg, Ng, hCg0, hCg⟩ := propDefineg_polyGrowth_1D ha hs_re hs
  have hcont : Continuous (fun y => c_a * rieszFourierConstBilin s * twistedKernelRepPos1D a s y) :=
    continuous_const.mul (propDefineg_smooth_y_1D hs_re hs).continuous
  rw [isRepresentedBy_iff]
  refine ⟨hcont.locallyIntegrable, fun h => ⟨integrable_poly_mul_schwartz
    (C := ‖c_a * rieszFourierConstBilin s‖ * Cg) (N := Ng) hcont.aestronglyMeasurable
    (fun y => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hCg y) (norm_nonneg _)).trans_eq (by ring)) h, ?_⟩⟩
  have hna : -a⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha)
  have hfHat_rep : IsRepresentedBy (complexBilinFourierDistC (c_a • quadExpECDist (-a⁻¹)))
      (quadExpEC a) := by
    rw [map_smul]
    have hrep := lemFourierTransform_quadExpEC_complexBilin (-a⁻¹) hna
    rw [isRepresentedBy_iff] at hrep ⊢
    refine ⟨(continuous_quadExpEC a).locallyIntegrable, fun g => ?_⟩
    obtain ⟨hint, heq⟩ := hrep.2 g
    have hconst : ∀ w : ℂ, c_a * ((((Real.pi / 2 : ℝ) / ‖-a⁻¹‖ : ℝ) : ℂ) *
        quadExpEC (-(-a⁻¹)⁻¹) w) = quadExpEC a w := fun w => by
      have h1 : (Real.pi / 2 : ℝ) / ‖-a⁻¹‖ = (Real.pi / 2) * ‖a‖ := by
        rw [norm_neg, norm_inv, div_inv_eq_mul]
      rw [h1, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (mul_pos (half_pos Real.pi_pos)
        (norm_pos_iff.mpr ha)).ne'), one_mul, inv_neg, neg_neg, inv_inv]
    refine ⟨(hint.const_mul c_a).congr (Filter.Eventually.of_forall fun w => by
      dsimp only; rw [← mul_assoc, hconst w]), ?_⟩
    rw [smul_apply, smul_eq_mul, heq, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => by
      dsimp only; rw [← mul_assoc, hconst w])
  have hTf_rep : IsRepresentedBy (c_a • quadExpECDist (-a⁻¹))
      (fun x => c_a * quadExpEC (-a⁻¹) x) := by
    have hrep := isRepresentedBy_quadExpECDist (-a⁻¹)
    rw [isRepresentedBy_iff] at hrep ⊢
    refine ⟨(continuous_const.mul (continuous_quadExpEC (-a⁻¹))).locallyIntegrable, fun g => ?_⟩
    obtain ⟨hint, heq⟩ := hrep.2 g
    exact ⟨(hint.const_mul c_a).congr (Filter.Eventually.of_forall fun _ => by dsimp only; ring), by
      rw [smul_apply, smul_eq_mul, heq, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; ring)⟩
  obtain ⟨fh, hfh_eq, hfh_four⟩ := lemma_conv_schwartz_of_bounded_complexBilinC
    (f := fun x => c_a * quadExpEC (-a⁻¹) x)
    (continuous_const.mul (continuous_quadExpEC (-a⁻¹))).aestronglyMeasurable
    ⟨‖c_a‖, fun x => by rw [norm_mul, norm_quadExpEC, mul_one]⟩
    hTf_rep hfHat_rep (hasTemperateGrowth_quadExpEC a) h
  have hfh_rew : ∀ x : ℂ, fh x = c_a * ∫ y : ℂ, h y * quadExpEC (-a⁻¹) (x - y) := fun x => by
    rw [hfh_eq x,
      ← integral_sub_left_eq_self (fun u => c_a * quadExpEC (-a⁻¹) u * h (x - u)) volume x,
      ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      dsimp only; simp only [sub_sub_cancel]; ring)
  have hstep1 : complexBilinFourierDistC (twistedQuadDistC a s) h =
      rieszFourierConstBilin s * rieszDistC (-2 - s) fh := by
    rw [complexBilinFourierDistC_apply, twistedQuadDistC_apply, ← hfh_four,
      ← complexBilinFourierDistC_apply, complexBilinFourierDistC_rieszDistC_meromorphic hs,
      smul_apply, smul_eq_mul, show -s - 2 = -2 - s by ring]
  have hρ1_tg : (fun x : ℂ => (cutoffNear0 x : ℂ)).HasTemperateGrowth := by
    let φρ := compactSmoothToSchwartz (fun x => (cutoffNear0 x : ℂ))
      (Complex.ofRealCLM.contDiff.comp cutoffNear0_contDiff)
      (cutoffNear0_hasCompactSupport.comp_left Complex.ofReal_zero)
    have heq : (fun x : ℂ => (cutoffNear0 x : ℂ)) = ⇑φρ :=
      funext fun x => (compactSmoothToSchwartz_apply (fun x => (cutoffNear0 x : ℂ)) _ _ x).symm
    rw [heq]; exact φρ.hasTemperateGrowth
  have hρ2_tg : (fun x : ℂ => (cutoffFar0 x : ℂ)).HasTemperateGrowth := by
    have : (fun x : ℂ => (cutoffFar0 x : ℂ)) = fun x => 1 - (cutoffNear0 x : ℂ) :=
      funext fun x => by simp [cutoffFar0_def, Complex.ofReal_sub]
    rw [this]; exact (Function.HasTemperateGrowth.const (1 : ℂ)).sub hρ1_tg
  let fh₁ : 𝓢(ℂ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x => (cutoffNear0 x : ℂ)) fh
  let fh₂ : 𝓢(ℂ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x => (cutoffFar0 x : ℂ)) fh
  have hsum : fh = fh₁ + fh₂ := by
    ext x
    rw [add_apply, SchwartzMap.smulLeftCLM_apply_apply hρ1_tg,
      SchwartzMap.smulLeftCLM_apply_apply hρ2_tg]
    simp only [cutoffFar0_def, Complex.ofReal_sub, Complex.ofReal_one]; ring
  have h0_fh₂ : (0 : ℂ) ∉ tsupport (fh₂ : ℂ → ℂ) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with x hx
    simp [fh₂, SchwartzMap.smulLeftCLM_apply_apply hρ2_tg,
      cutoffFar0_eq_zero_of_norm_le (by simpa [Metric.mem_closedBall] using hx)]
  have hpart := rieszDistC_partition_decomp (neg_two_sub_not_evenNegInt hs)
    (m := m) (by simp; linarith) hsum h0_fh₂
  have hfar_both : (∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s)) * fh₂ x) =
      c_a * ∫ y : ℂ, (∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s)) * (cutoffFar0 x : ℂ) *
        quadExpEC (-a⁻¹) (x + y)) * h y ∧
      Integrable (fun y : ℂ => (∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s)) * (cutoffFar0 x : ℂ) *
        quadExpEC (-a⁻¹) (x + y)) * h y) volume := by
    have hfar_int_x : Integrable (fun x : ℂ => ‖((‖x‖ : ℂ) ^ (-2 - s)) * (cutoffFar0 x : ℂ)‖)
        volume := by
      have h1 := (integrable_farTerm_1D cutoffNear0_contDiff cutoffNear0_hasCompactSupport
        (Filter.eventually_of_mem (Metric.closedBall_mem_nhds 0 zero_lt_one)
          fun _ hx => cutoffNear0_eq_one_of_norm_le (by simpa [Metric.mem_closedBall] using hx))
        hs_re (-a⁻¹) 0).norm
      exact h1.congr (Filter.Eventually.of_forall fun x => by
        dsimp only; rw [norm_mul, norm_quadExpEC, mul_one]; simp [cutoffFar0_def])
    have hprod_int : Integrable (fun p : ℂ × ℂ =>
        (((‖p.1‖ : ℂ) ^ (-2 - s)) * (cutoffFar0 p.1 : ℂ)) * (h p.2 * quadExpEC (-a⁻¹) (p.1 - p.2)))
        (volume.prod volume) := by
      refine (hfar_int_x.mul_prod h.integrable.norm).mono' ?_
        (Filter.Eventually.of_forall fun p => ?_)
      · exact (((measurable_norm_cpow (-2 - s)).aestronglyMeasurable.comp_fst.mul
          ((Complex.continuous_ofReal.comp continuous_cutoffFar0
            ).comp continuous_fst).aestronglyMeasurable).mul
          ((h.continuous.comp continuous_snd).aestronglyMeasurable.mul
            ((continuous_quadExpEC (-a⁻¹)).comp (continuous_fst.sub continuous_snd)
              ).aestronglyMeasurable))
      · rw [norm_mul, norm_mul, norm_mul, norm_quadExpEC, mul_one]
    have hy_eq : ∀ y : ℂ, (∫ x : ℂ, (((‖x‖ : ℂ) ^ (-2 - s)) * (cutoffFar0 x : ℂ)) *
        (h y * quadExpEC (-a⁻¹) (x - y))) =
        (∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s)) * (cutoffFar0 x : ℂ) * quadExpEC (-a⁻¹) (x + y)) * h y :=
      fun y => by
        rw [← integral_neg_eq_self (f := fun x : ℂ =>
            (((‖x‖ : ℂ) ^ (-2 - s)) * (cutoffFar0 x : ℂ)) * (h y * quadExpEC (-a⁻¹) (x - y))),
          ← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        have hcf : cutoffFar0 (-x) = cutoffFar0 x := cutoffFar0_neg x
        have hqe : quadExpEC (-a⁻¹) (-x - y) = quadExpEC (-a⁻¹) (x + y) := by
          simp [quadExpEC_apply, show (-x - y) ^ 2 = (x + y) ^ 2 by ring]
        rw [norm_neg, hcf, hqe]; ring
    refine ⟨?_, hprod_int.integral_prod_right.congr (Filter.Eventually.of_forall hy_eq)⟩
    calc ∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s)) * fh₂ x
        = c_a * ∫ x : ℂ, ∫ y : ℂ, (((‖x‖ : ℂ) ^ (-2 - s)) * (cutoffFar0 x : ℂ)) *
            (h y * quadExpEC (-a⁻¹) (x - y)) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [show fh₂ x = (cutoffFar0 x : ℂ) * fh x from
            SchwartzMap.smulLeftCLM_apply_apply hρ2_tg fh x, hfh_rew x, ← integral_const_mul,
            ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; ring)
      _ = c_a * ∫ y : ℂ, (∫ x : ℂ, (((‖x‖ : ℂ) ^ (-2 - s)) * (cutoffFar0 x : ℂ)) *
            (h y * quadExpEC (-a⁻¹) (x - y))) := by rw [integral_integral_swap hprod_int]
      _ = _ := by congr 1; exact integral_congr_ae (Filter.Eventually.of_forall hy_eq)
  have hlap_pull : ∀ (j : ℕ) (x : ℂ),
      funLaplacian^[j]
          (fun z => ∫ y : ℂ, h y * ((cutoffNear0 z : ℂ) * quadExpEC (-a⁻¹) (z - y))) x =
        ∫ y : ℂ, h y *
          (funLaplacian^[j] (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u - y)) x) := by
    intro j; induction j with
    | zero => intro x; rfl
    | succ j ih =>
      intro x; rw [Function.iterate_succ_apply', show funLaplacian^[j] _ = _ from funext ih]
      let G : ℂ → ℂ → ℂ := fun z y =>
        funLaplacian^[j] (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u - y)) z
      have hG_tg : (fun p : ℂ × ℂ => G p.2 p.1).HasTemperateGrowth := by
        have h1 := (hasTemperateGrowth_near_deriv j []).comp
          (hasTemperateGrowth_prodMk (Function.HasTemperateGrowth.const (-a⁻¹))
            (hasTemperateGrowth_prodMk (-ContinuousLinearMap.fst ℝ ℂ ℂ).hasTemperateGrowth
              (ContinuousLinearMap.snd ℝ ℂ ℂ).hasTemperateGrowth))
        have heq : (fun p : ℂ × ℂ => G p.2 p.1) =
            (fun p : ℂ × ℂ => TauCeti.iteratedFDerivAlong ℝ []
              (funLaplacian^[j] (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u + -p.1)))
              p.2) := funext fun ⟨y, z⟩ => by
          dsimp [G]; rw [TauCeti.iteratedFDerivAlong_nil]
          have : (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u - y)) =
              fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u + -y) :=
            funext fun u => by simp [sub_eq_add_neg]
          rw [this]
        rw [heq]; exact h1
      have hG_cd : ContDiffOn ℝ ∞ (Function.uncurry fun y z : ℂ => G z y)
          (Set.univ ×ˢ Metric.ball x 1) := hG_tg.1.contDiffOn
      choose NG CG hCG using fun i : ℕ => hG_tg.2 i
      let N : ℕ := (Finset.range 3).sup NG
      let C : ℝ := (Finset.range 3).sup' ⟨0, by simp⟩ fun i => max (CG i) 0
      have hC0 : 0 ≤ C := (le_max_right (CG 0) 0).trans
        (Finset.le_sup' (fun i => max (CG i) 0) (Finset.mem_range.mpr (by decide : 0 < 3)))
      let B : ℝ := 2 + ‖x‖
      have hpull : ∀ vs : List ℂ, vs.length ≤ 2 →
          TauCeti.iteratedFDerivAlong ℝ vs (fun z => ∫ y, h y * G z y) x =
            ∫ y, h y * TauCeti.iteratedFDerivAlong ℝ vs (fun z => G z y) x := fun vs hvs => by
        have hbd_int : Integrable (fun y => (C * B ^ N * (1 + ‖y‖) ^ N) * ‖h y‖) volume :=
          ((integrable_poly_mul_schwartz (f := fun y : ℂ => (((1 + ‖y‖) ^ N : ℝ) : ℂ))
            (Complex.continuous_ofReal.comp
              ((continuous_const.add continuous_norm).pow N)).aestronglyMeasurable
            (C := 1) (N := N)
            (fun y => by
              rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]) h).norm
            |>.const_mul (C * B ^ N)).congr (Filter.Eventually.of_forall fun y => by
              dsimp only
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring)
        have hres := contDiffOn_integral_mul_C MeasurableSet.univ Metric.isOpen_ball 2
          h.continuous.aestronglyMeasurable (fun _ h => (h trivial).elim) (F := G) hG_cd hbd_int
          (fun _ => by positivity) fun z hz i hi y _ => by
            have hz1 : ‖z‖ ≤ 1 + ‖x‖ := by
              have hlt : ‖z - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
              have := norm_add_le (z - x) x; rw [sub_add_cancel] at this; linarith
            have hp : 1 + ‖((y, z) : ℂ × ℂ)‖ ≤ B * (1 + ‖y‖) := by
              rw [Prod.norm_def]; dsimp [B]
              have hy_le : ‖y‖ ≤ ‖y‖ + (1 + ‖x‖) := le_add_of_nonneg_right (by positivity)
              have := max_le hy_le (hz1.trans (le_add_of_nonneg_left (norm_nonneg y)))
              nlinarith [norm_nonneg y, norm_nonneg x]
            have hmem : i ∈ Finset.range 3 := Finset.mem_range.mpr (by omega)
            have hder : ‖iteratedFDeriv ℝ i (fun z' => G z' y) z‖ ≤
                ‖iteratedFDeriv ℝ i (fun p : ℂ × ℂ => G p.2 p.1) (y, z)‖ := by
              have hshift_cd : ContDiff ℝ ∞
                  (fun p : ℂ × ℂ => (fun q : ℂ × ℂ => G q.2 q.1) (p + (y, 0))) :=
                hG_tg.1.comp (contDiff_id.add contDiff_const)
              have heq2 : (fun z' => G z' y) =
                  (fun p : ℂ × ℂ => (fun q : ℂ × ℂ => G q.2 q.1) (p + (y, 0))) ∘
                    (ContinuousLinearMap.inr ℝ ℂ ℂ) := by
                ext z'; simp
              rw [heq2, ContinuousLinearMap.iteratedFDeriv_comp_right
                (ContinuousLinearMap.inr ℝ ℂ ℂ) hshift_cd z (by simp)]
              refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
              rw [iteratedFDeriv_comp_add_right (f := fun q : ℂ × ℂ => G q.2 q.1)]
              have hinr : ‖ContinuousLinearMap.inr ℝ ℂ ℂ‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp [Prod.norm_def]
              have hprod : ∏ _ : Fin i, ‖ContinuousLinearMap.inr ℝ ℂ ℂ‖ ≤ 1 := by
                simpa using pow_le_one₀ (norm_nonneg _) hinr
              simpa using mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
            have hG_bd : ‖iteratedFDeriv ℝ i (fun z' => G z' y) z‖ ≤ C * B ^ N * (1 + ‖y‖) ^ N :=
              hder.trans ((hCG i (y, z)).trans ((mul_le_mul ((le_max_left _ _).trans
                (Finset.le_sup' (fun j => max (CG j) 0) hmem)) ((pow_le_pow_left₀ (by positivity)
                  hp _).trans (pow_le_pow_right₀
                    (by dsimp [B]; nlinarith [norm_nonneg x, norm_nonneg y])
                    (Finset.le_sup (f := NG) hmem))) (by positivity) hC0).trans_eq
                (by rw [mul_pow]; ring)))
            exact (mul_le_mul_of_nonneg_left hG_bd (norm_nonneg _)).trans_eq (mul_comm _ _)
        exact hres.2.2 x (Metric.mem_ball_self zero_lt_one) vs hvs
      rw [funLaplacian_apply]
      rw [hpull [1, 1] le_rfl, hpull [Complex.I, Complex.I] le_rfl]
      have hint_d : ∀ d : ℂ, Integrable (fun y => h y * TauCeti.iteratedFDerivAlong ℝ [d, d]
          (fun z => G z y) x) volume := fun d => by
        obtain ⟨Nd, Cd, hCd⟩ := ((hasTemperateGrowth_near_deriv j [d, d]).comp
          (hasTemperateGrowth_prodMk (Function.HasTemperateGrowth.const (-a⁻¹))
            (hasTemperateGrowth_prodMk (-ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth
              (Function.HasTemperateGrowth.const x)))).2 0
        exact (integrable_poly_mul_schwartz (C := max Cd 0) (N := Nd)
          ((hasTemperateGrowth_near_deriv j [d, d]).1.continuous.comp
            (continuous_const.prodMk (continuous_neg.prodMk continuous_const))).aestronglyMeasurable
          (fun y => by
            have := hCd y; simp only [norm_iteratedFDeriv_zero] at this
            exact this.trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) h).congr
          (Filter.Eventually.of_forall fun y => by
            dsimp only [G, Function.comp_apply, Pi.neg_apply]; rw [mul_comm]
            have heq : (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u + -y)) =
                fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u - y) :=
              funext fun u => by simp [sub_eq_add_neg]
            rw [heq])
      rw [← integral_add (hint_d 1) (hint_d Complex.I)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
        dsimp only [G]; rw [Function.iterate_succ_apply', funLaplacian_apply]; ring)
  have hnear_both : (∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) * (planarLaplacian^[m] fh₁) x) =
      c_a * ∫ y : ℂ, (∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) *
        funLaplacian^[m] (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u + y)) x) * h y ∧
      Integrable (fun y : ℂ => (∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) *
        funLaplacian^[m] (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u + y)) x) * h y)
        volume := by
    have hfh₁_eq : (fh₁ : ℂ → ℂ) = fun z =>
        c_a * ∫ y : ℂ, h y * ((cutoffNear0 z : ℂ) * quadExpEC (-a⁻¹) (z - y)) := by
      funext z; rw [show fh₁ z = (cutoffNear0 z : ℂ) * fh z from
        SchwartzMap.smulLeftCLM_apply_apply hρ1_tg fh z, hfh_rew z, ← integral_const_mul,
        ← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; ring)
    have hlap_fh₁ : ∀ x : ℂ, (planarLaplacian^[m] fh₁) x =
        c_a * ∫ y : ℂ, h y *
          funLaplacian^[m] (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u - y)) x :=
      fun x => by
      rw [← congrFun (funLaplacian_iterate_schwartz m fh₁) x, hfh₁_eq]
      have hsc : ∀ (j : ℕ) (f : ℂ → ℂ), ContDiff ℝ ∞ f → ∀ w : ℂ,
          funLaplacian^[j] (fun z => c_a * f z) w = c_a * funLaplacian^[j] f w := fun j => by
        induction j with
        | zero => intro _ _ _; rfl
        | succ j ih =>
          intro f hf w; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            show funLaplacian^[j] (fun z => c_a * f z) = fun z => c_a * funLaplacian^[j] f z from
              funext fun u => ih f hf u]
          have hg := contDiff_funLaplacian_iterate j hf
          simp only [funLaplacian_apply,
            iteratedFDerivAlong_const_mul [1, 1] c_a (hg.contDiffAt.of_le (by simp)),
            iteratedFDerivAlong_const_mul [Complex.I, Complex.I] c_a
              (hg.contDiffAt.of_le (by simp))]
          ring
      have hcd_int : ContDiff ℝ ∞
          (fun z => ∫ y : ℂ, h y * ((cutoffNear0 z : ℂ) * quadExpEC (-a⁻¹) (z - y))) := by
        have h1 : ContDiff ℝ ∞ (fh₁ : ℂ → ℂ) := fh₁.smooth'
        have hca : c_a ≠ 0 := inv_ne_zero (by exact_mod_cast (mul_pos (half_pos Real.pi_pos)
          (norm_pos_iff.mpr ha)).ne')
        simpa [hfh₁_eq, inv_mul_cancel_left₀ hca] using contDiff_const (c := c_a⁻¹) |>.mul h1
      rw [hsc m _ hcd_int x, hlap_pull m x]
    let kn : ℂ → ℝ := Set.indicator (Metric.closedBall (0 : ℂ) 2)
      (fun x => ‖x‖ ^ (-2 - s.re + 2 * (m : ℝ)))
    have hkn_int : Integrable kn volume := (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_closedBall_norm_rpow (α := -2 - s.re + 2 * (m : ℝ)) (by linarith) 2)
    obtain ⟨NH, CH, hCH⟩ := (hasTemperateGrowth_near_deriv m []).2 0
    let BH : ℝ := 1 + ‖-a⁻¹‖ + 2
    have hprod_int : Integrable (fun p : ℂ × ℂ => ((‖p.1‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) *
        (h p.2 * funLaplacian^[m] (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u - p.2)) p.1))
        (volume.prod volume) := by
      have hy_int : Integrable (fun y : ℂ => max CH 0 * BH ^ NH * (1 + ‖y‖) ^ NH * ‖h y‖) volume :=
        ((integrable_poly_mul_schwartz (f := fun y : ℂ => (((1 + ‖y‖) ^ NH : ℝ) : ℂ))
          (Complex.continuous_ofReal.comp
            ((continuous_const.add continuous_norm).pow NH)).aestronglyMeasurable
          (C := 1) (N := NH)
          (fun y => by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul])
          h).norm.const_mul (max CH 0 * BH ^ NH)).congr
          (Filter.Eventually.of_forall fun y => by
            dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring)
      refine (hkn_int.mul_prod hy_int).mono' ?_
        ((Measure.quasiMeasurePreserving_fst.ae ae_ne_zero_C).mono fun ⟨x, y⟩ hx0 => ?_)
      · exact ((measurable_norm_cpow _).aestronglyMeasurable.comp_fst.mul
          ((h.continuous.comp continuous_snd).aestronglyMeasurable.mul
            (((hasTemperateGrowth_near_deriv m []).1.continuous.comp
              ((continuous_const (y := (-a⁻¹ : ℂ))).prodMk
                (continuous_snd.neg.prodMk continuous_fst))).congr fun p => by
                rw [Function.comp_apply, TauCeti.iteratedFDerivAlong_nil]
                dsimp only [Pi.neg_apply]
                have : (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u + -p.2)) =
                    fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u - p.2) :=
                  funext fun u => by simp [sub_eq_add_neg]
                rw [this]).aestronglyMeasurable))
      · by_cases hx : x ∈ Metric.closedBall (0 : ℂ) 2
        · have hx2 : ‖x‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hx
          dsimp only [kn]
          rw [Set.indicator_of_mem hx, norm_mul, norm_mul, norm_cpow_of_ne_zero hx0]
          have hbd := hCH (-a⁻¹, -y, x)
          simp only [norm_iteratedFDeriv_zero, TauCeti.iteratedFDerivAlong_nil] at hbd
          have hp : 1 + ‖((-a⁻¹, -y, x) : ℂ × ℂ × ℂ)‖ ≤ BH * (1 + ‖y‖) := by
            rw [Prod.norm_def, Prod.norm_def, norm_neg (y)]; dsimp [BH]
            have hmax := max_le (by linarith [norm_nonneg y] : ‖-a⁻¹‖ ≤ ‖-a⁻¹‖ + 2 + ‖y‖)
              (max_le (by linarith [norm_nonneg (-a⁻¹)] : ‖y‖ ≤ ‖-a⁻¹‖ + 2 + ‖y‖)
                (by linarith [norm_nonneg (-a⁻¹), norm_nonneg y] : ‖x‖ ≤ ‖-a⁻¹‖ + 2 + ‖y‖))
            nlinarith [norm_nonneg (-a⁻¹), norm_nonneg y]
          have hH_le :
              ‖funLaplacian^[m] (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u - y)) x‖ ≤
                max CH 0 * BH ^ NH * (1 + ‖y‖) ^ NH := by
            have heq : (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u - y)) =
                fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u + -y) := by
              funext u; simp [sub_eq_add_neg]
            rw [heq]
            exact (hbd.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) hp NH)
              (by positivity) (le_max_right _ _))).trans_eq (by rw [mul_pow]; ring)
          have hre : (-2 - s + 2 * (m : ℂ)).re = -2 - s.re + 2 * (m : ℝ) := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hH_le (norm_nonneg _)).trans_eq (mul_comm _ _))
            (Real.rpow_nonneg (norm_nonneg _) _)
        · have hx2 : 2 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
          have h0 : (fun u : ℂ => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u - y)) =ᶠ[𝓝 x] 0 :=
            Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx2)
              fun u hu => by dsimp only; rw [cutoffNear0_eq_zero_of_le_norm (le_of_lt hu)]; simp
          have hL0 :
              funLaplacian^[m] (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u - y)) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm =>
              (notMem_tsupport_iff_eventuallyEq.mpr h0)
                (tsupport_funLaplacian_iterate_subset m _ hm)
          rw [hL0, mul_zero, mul_zero, norm_zero]
          exact mul_nonneg (Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) x)
            (by positivity)
    have hy_eq : ∀ y : ℂ, (∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) *
        (h y * funLaplacian^[m] (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u - y)) x)) =
        (∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) *
          funLaplacian^[m] (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u + y)) x) * h y :=
      fun y => by
        rw [← integral_neg_eq_self (f := fun x : ℂ => ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) *
          (h y * funLaplacian^[m] (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u - y)) x)),
          ← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        have hcd : ContDiff ℝ ∞ (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u - y)) :=
          (Complex.ofRealCLM.contDiff.comp cutoffNear0_contDiff).mul
            ((hasTemperateGrowth_quadExpEC (-a⁻¹)).1.comp (contDiff_id.sub contDiff_const))
        rw [norm_neg, ← funLaplacian_iterate_comp_neg m hcd x,
          show (fun u => (cutoffNear0 (-u) : ℂ) * quadExpEC (-a⁻¹) (-u - y)) =
            fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u + y) from funext fun u => by
              simp [cutoffNear0_neg, quadExpEC_apply,
                show (-u - y) ^ 2 = (u + y) ^ 2 by ring]]; ring
    refine ⟨?_, hprod_int.integral_prod_right.congr (Filter.Eventually.of_forall hy_eq)⟩
    calc ∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) * (planarLaplacian^[m] fh₁) x
        = c_a * ∫ x : ℂ, ∫ y : ℂ, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) *
            (h y * funLaplacian^[m]
              (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u - y)) x) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [hlap_fh₁ x, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; ring)
      _ = c_a * ∫ y : ℂ, ∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) *
            (h y * funLaplacian^[m]
              (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u - y)) x) := by
          rw [integral_integral_swap hprod_int]
      _ = _ := by congr 1; exact integral_congr_ae (Filter.Eventually.of_forall hy_eq)
  let I_far : ℂ := ∫ y : ℂ, (∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s)) * (cutoffFar0 x : ℂ) *
      quadExpEC (-a⁻¹) (x + y)) * h y
  let I_near : ℂ := ∫ y : ℂ, (∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - s + 2 * (m : ℂ))) *
      funLaplacian^[m] (fun u => (cutoffNear0 u : ℂ) * quadExpEC (-a⁻¹) (u + y)) x) * h y
  rw [hstep1, hpart, hfar_both.1, hnear_both.1]
  change rieszFourierConstBilin s * (rieszShiftCoeff (-2 - s) m * (c_a * I_near) + c_a * I_far) = _
  rw [show rieszFourierConstBilin s * (rieszShiftCoeff (-2 - s) m * (c_a * I_near) + c_a * I_far) =
        c_a * rieszFourierConstBilin s * (I_far + rieszShiftCoeff (-2 - s) m * I_near) by ring]
  dsimp only [I_far, I_near]
  rw [← integral_const_mul, ← integral_add hfar_both.2 (hnear_both.2.const_mul _),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [twistedKernelRepPos1D_def, twistedKernelRepPos1DWith_def, cutoffFar0_def, m]
  ring

end PropDefineg1DFourier

end Papers.arxiv_2212_06932

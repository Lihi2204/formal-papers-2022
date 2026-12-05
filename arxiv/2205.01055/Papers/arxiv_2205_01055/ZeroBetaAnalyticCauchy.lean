module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01055.ZeroBetaAnalyticVolterra

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Section 1 Analytic Fourier–Wiener Local Cauchy Existence for $\beta = 0$

Establishes the joint space-time $C^\infty$ regularity tower for the Volterra fixed point and
proves the local-in-time classical Cauchy existence theorem `exists_analytic_zero_beta_cauchy_sol`
for $\partial_t^2 u = \alpha (\partial_x u)^2$ together with the explicit Lorentzian witness
`exists_analytic_zero_beta_sol_witness` (`main.tex`, lines 266–275).

## Main declarations

- `Papers.arxiv_2205_01055.exists_analytic_zero_beta_cauchy_sol`,
  `Papers.arxiv_2205_01055.exists_analytic_zero_beta_sol_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Spatial Derivative Operators and $C^\infty$ Regularity Tower -/

section RegularityTower

private lemma ae_neg_iff {P : ℝ → Prop} :
    (∀ᵐ ξ ∂(volume : Measure ℝ), P (-ξ)) ↔ ∀ᵐ ξ ∂(volume : Measure ℝ), P ξ :=
  ⟨fun h ↦ by simpa using (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h,
    fun h ↦ (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h⟩

private lemma norm_cexp_I_mul (x ξ : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))‖ = 1 := by
  rw [show Complex.I * (x : ℂ) * (ξ : ℂ) = ((x * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma integral_norm_coeFn_L1 (w : Lp ℂ 1 (volume : Measure ℝ)) :
    ∫ ξ : ℝ, ‖(w : ℝ → ℂ) ξ‖ = ‖w‖ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable w),
    ← ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn w)]
  exact (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)).symm

private lemma cont_cexpI (x : ℝ) :
    Continuous (fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma integrable_fourierDeriv (m : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ)
    (w : Lp ℂ 1 (volume : Measure ℝ)) :
    Integrable (fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
      ((Complex.I * (ξ : ℂ)) ^ m * ((Real.exp (-r * |ξ|) : ℂ) * (w : ℝ → ℂ) ξ))) volume := by
  have hc : Continuous (fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
      ((Complex.I * (ξ : ℂ)) ^ m * (Real.exp (-r * |ξ|) : ℂ))) := (cont_cexpI x).mul
    (((continuous_const.mul Complex.continuous_ofReal).pow m).mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))))
  refine (integrable_abs_pow_mul_exp_neg_mul_L1 hr w m).mono'
    ((hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable w)).congr
      (.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)) (.of_forall fun ξ ↦ ?_)
  simp only [norm_mul, norm_pow, norm_cexp_I_mul, one_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _)]; exact le_of_eq (by ring)

private def fourierDerivCLM (m : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Lp ℂ 1 (volume : Measure ℝ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        ((Complex.I * (ξ : ℂ)) ^ m * ((Real.exp (-r * |ξ|) : ℂ) * (w : ℝ → ℂ) ξ))
      map_add' := fun w₁ w₂ ↦ by
        rw [← integral_add (integrable_fourierDeriv m hr x w₁) (integrable_fourierDeriv m hr x w₂)]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add w₁ w₂] with ξ hξ
        simp only [Pi.add_apply] at hξ; rw [hξ]; ring
      map_smul' := fun c w ↦ by
        simp only [RingHom.id_apply]; change _ = (c : ℂ) * _
        rw [← MeasureTheory.integral_const_mul]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_smul c w] with ξ hξ
        simp only [Pi.smul_apply, Complex.real_smul] at hξ; rw [hξ]; ring }
    ((Nat.factorial m : ℝ) / r ^ m) fun w ↦ by
      rw [← integral_norm_coeFn_L1 w, ← MeasureTheory.integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (.of_forall fun _ ↦ norm_nonneg _) ((L1.integrable_coeFn w).norm.const_mul _)
        (.of_forall fun ξ ↦ ?_))
      dsimp only; rw [norm_mul, norm_mul, norm_pow, norm_cexp_I_mul, one_mul, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_pow_mul_exp_neg_mul_le hr m ξ) (norm_nonneg _)

private def realFourierDerivH (m : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ↥hermitianL1Submodule →L[ℝ] ℝ :=
  Complex.reCLM.comp ((fourierDerivCLM m hr x).comp (Submodule.subtypeL hermitianL1Submodule))

private lemma realFourierDerivH_coe (m : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ)
    (w : ↥hermitianL1Submodule) :
    realFourierDerivH m hr x w = (fourierDerivCLM m hr x w.1).re := rfl

private lemma realFourierDerivH_apply (m : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ)
    (w : ↥hermitianL1Submodule) :
    realFourierDerivH m hr x w = iteratedDeriv m (realAnalyticFourierEval r w.1) x :=
  (iteratedDeriv_realAnalyticFourierEval hr w.1 m x).symm

private lemma realFourierDerivH_expWeightH (m : ℕ) {ρ₀ t : ℝ} (ht0 : 0 ≤ t) (ht : t < ρ₀)
    (x : ℝ) (w : ↥hermitianL1Submodule) :
    realFourierDerivH m (sub_pos.mpr ht) x (expWeightH t w) =
      iteratedDeriv m (realAnalyticFourierEval ρ₀ w.1) x := by
  have heq : fourierDerivCLM m (sub_pos.mpr ht) x (expWeightLp t w.1) =
      fourierDerivCLM m (ht0.trans_lt ht) x w.1 := by
    dsimp only [fourierDerivCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    refine integral_congr_ae ?_; filter_upwards [expWeightLp_coeFn t w.1] with ξ hξ
    rw [hξ, max_eq_left ht0]
    have hexp : (Real.exp (-((ρ₀ - t) * |ξ|)) : ℂ) * ((Real.exp (-(t * |ξ|)) : ℂ) *
        (w.1 : ℝ → ℂ) ξ) = (Real.exp (-ρ₀ * |ξ|) : ℂ) * (w.1 : ℝ → ℂ) ξ := by
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
    rw [show -(ρ₀ - t) * |ξ| = -((ρ₀ - t) * |ξ|) by ring, hexp]
  rw [realFourierDerivH_coe, expWeightH_coe, heq]
  exact (iteratedDeriv_realAnalyticFourierEval (ht0.trans_lt ht) w.1 m x).symm

private lemma realFourierDerivH_volterraKernelH (m : ℕ) {ρ₀ t s : ℝ} (ht : t < ρ₀) (hst : s ≤ t)
    (x : ℝ) (w : ↥hermitianL1Submodule) :
    realFourierDerivH m (sub_pos.mpr ht) x (volterraKernelH ρ₀ t s w) =
      (t - s) * iteratedDeriv (m + 1) (fun y ↦ (realAnalyticFourierEval (ρ₀ - s) w.1 y) ^ 2) x := by
  have hs' : 0 < ρ₀ - s := sub_pos.mpr (hst.trans_lt ht)
  let ψ := MeasureTheory.convolution (fun η : ℝ ↦ (Real.exp (-(ρ₀ - s) * |η|) : ℂ) *
    (w.1 : ℝ → ℂ) η) (fun η : ℝ ↦ (Real.exp (-(ρ₀ - s) * |η|) : ℂ) * (w.1 : ℝ → ℂ) η)
    (ContinuousLinearMap.mul ℝ ℂ) volume
  have hint : fourierDerivCLM m (sub_pos.mpr ht) x (volterraKernelLp ρ₀ t s w.1 w.1) =
      ((t - s : ℝ) : ℂ) * ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        ((Complex.I * (ξ : ℂ)) ^ (m + 1) * ψ ξ) := by
    dsimp only [fourierDerivCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← MeasureTheory.integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [volterraKernelLp_coeFn ρ₀ t s w.1 w.1] with ξ hξ
    rw [hξ, volterraKernelFun_apply]; dsimp only; rw [min_eq_left ht.le, min_eq_left hst]
    have hexp : (Real.exp (-(ρ₀ - t) * |ξ|) : ℂ) * (Real.exp ((ρ₀ - t) * |ξ|) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, show -(ρ₀ - t) * |ξ| + (ρ₀ - t) * |ξ| = 0 by ring,
        Real.exp_zero, Complex.ofReal_one]
    calc Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * ((Complex.I * (ξ : ℂ)) ^ m *
          ((Real.exp (-(ρ₀ - t) * |ξ|) : ℂ) * (((t - s : ℝ) : ℂ) * (Complex.I * (ξ : ℂ)) *
            (Real.exp ((ρ₀ - t) * |ξ|) : ℂ) * ψ ξ)))
        = ((t - s : ℝ) : ℂ) * (Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
            ((Complex.I * (ξ : ℂ)) ^ m * (Complex.I * (ξ : ℂ)) *
              ((Real.exp (-(ρ₀ - t) * |ξ|) : ℂ) * (Real.exp ((ρ₀ - t) * |ξ|) : ℂ)) * ψ ξ)) := by
          ring
      _ = _ := by rw [hexp, mul_one, ← pow_succ]
  rw [realFourierDerivH_coe, volterraKernelH_coe, hint, Complex.re_ofReal_mul,
    iteratedDeriv_realAnalyticFourierEval_sq hs' w.2 (m + 1) x]

private lemma continuous_fourierDeriv_comp {X : Type*} [TopologicalSpace X] (m : ℕ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) {r : X → ℝ} (hr : Continuous r) (hr_ge : ∀ p, r₀ ≤ r p)
    {g : X → Lp ℂ 1 (volume : Measure ℝ)} (hg : Continuous g) {y : X → ℝ} (hy : Continuous y) :
    Continuous (fun p : X ↦ iteratedDeriv m (realAnalyticFourierEval (r p) (g p)) (y p)) := by
  let r₁ := r₀ / 2; have hr₁ : 0 < r₁ := half_pos hr₀
  let h : X → Lp ℂ 1 (volume : Measure ℝ) := fun p ↦ expWeightLp (r p - r₁) (g p)
  have hh : Continuous h := continuous_expWeightLp.comp ((hr.sub continuous_const).prodMk hg)
  have heq : (fun p : X ↦ iteratedDeriv m (realAnalyticFourierEval (r p) (g p)) (y p)) =
      fun p : X ↦ (fourierDerivCLM m hr₁ (y p) (h p)).re := by
    ext p; rw [iteratedDeriv_realAnalyticFourierEval (hr₀.trans_le (hr_ge p)) (g p) m (y p)]
    congr 1; dsimp only [fourierDerivCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    refine integral_congr_ae ?_; filter_upwards [expWeightLp_coeFn (r p - r₁) (g p)] with ξ hξ
    rw [hξ, max_eq_left (by dsimp only [r₁]; linarith [hr_ge p] : 0 ≤ r p - r₁)]
    have hexp : (Real.exp (-r₁ * |ξ|) : ℂ) * (Real.exp (-((r p - r₁) * |ξ|)) : ℂ) =
        (Real.exp (-r p * |ξ|) : ℂ) := by rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [← mul_assoc (Real.exp (-r₁ * |ξ|) : ℂ), hexp]
  rw [heq]; refine Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun p₀ ↦ ?_)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 :
      Tendsto (fun p : X ↦ ((Nat.factorial m : ℝ) / r₁ ^ m) * ‖h p - h p₀‖) (𝓝 p₀) (𝓝 0) := by
    have hca : ContinuousAt
        (fun p : X ↦ ((Nat.factorial m : ℝ) / r₁ ^ m) * ‖h p - h p₀‖) p₀ :=
      continuousAt_const.mul (hh.continuousAt.sub continuousAt_const).norm
    simpa [sub_self] using hca.tendsto
  have h2c : Continuous (fun x : ℝ ↦ fourierDerivCLM m hr₁ x (h p₀)) :=
    continuous_of_dominated (fun x ↦ (integrable_fourierDeriv m hr₁ x (h p₀)).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun ξ ↦ by
        rw [norm_mul, norm_cexp_I_mul, one_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I,
          one_mul, Complex.norm_real, Real.norm_eq_abs])
      (integrable_abs_pow_mul_exp_neg_mul_L1 hr₁ (h p₀) m) (.of_forall fun ξ ↦
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const)).mul continuous_const)
  have h2 : Tendsto (fun p : X ↦ ‖fourierDerivCLM m hr₁ (y p) (h p₀) -
      fourierDerivCLM m hr₁ (y p₀) (h p₀)‖) (𝓝 p₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ((h2c.comp hy).continuousAt (x := p₀))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using h1.add h2) (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fourierDerivCLM m hr₁ (y p) (h p₀)) _).trans
    (add_le_add_left ?_ _)
  rw [← map_sub]; exact ((fourierDerivCLM m hr₁ (y p)).le_opNorm (h p - h p₀)).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by positivity) _)
      (norm_nonneg _))

private lemma intervalIntegral_double_eq_mul_sub {h : ℝ → ℝ} (hh : Continuous h) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..τ, h s = ∫ s in (0 : ℝ)..t, (t - s) * h s := by
  have hidh : Continuous (fun s ↦ s * h s) := continuous_id.mul hh
  have hcuh : ∀ u : ℝ, Continuous (fun s ↦ u * h s) := fun u ↦ continuous_const.mul hh
  have h1 : ∀ u : ℝ, ∫ s in (0 : ℝ)..u, (u - s) * h s =
      u * (∫ s in (0 : ℝ)..u, h s) - ∫ s in (0 : ℝ)..u, s * h s := fun u ↦ by
    rw [show (fun s ↦ (u - s) * h s) = fun s ↦ u * h s - s * h s from funext fun s ↦ sub_mul ..,
      intervalIntegral.integral_sub ((hcuh u).intervalIntegrable 0 u) (hidh.intervalIntegrable 0 u),
      intervalIntegral.integral_const_mul]
  have hD : ∀ u : ℝ, HasDerivAt (fun r ↦ (∫ τ in (0 : ℝ)..r, ∫ s in (0 : ℝ)..τ, h s) -
      (r * (∫ s in (0 : ℝ)..r, h s) - ∫ s in (0 : ℝ)..r, s * h s)) 0 u := fun u ↦ by
    have hc : Continuous (fun τ ↦ ∫ s in (0 : ℝ)..τ, h s) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
        (f := fun _ s ↦ h s) (hh.comp continuous_snd) continuous_id
    have hF1 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hF2 := intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 u)
      hh.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt
    have hF3 := intervalIntegral.integral_hasDerivAt_right (hidh.intervalIntegrable 0 u)
      hidh.stronglyMeasurable.stronglyMeasurableAtFilter hidh.continuousAt
    exact (hF1.sub (((hasDerivAt_id u).mul hF2).sub hF3)).congr_deriv (by simp)
  have hc := is_const_of_deriv_eq_zero (fun u ↦ (hD u).differentiableAt) (fun u ↦ (hD u).deriv) t 0
  have h0 : (∫ τ in (0 : ℝ)..0, ∫ s in (0 : ℝ)..τ, h s) -
      (0 * (∫ s in (0 : ℝ)..0, h s) - ∫ s in (0 : ℝ)..0, s * h s) = 0 := by simp
  rw [h0, sub_eq_zero] at hc; rw [hc, h1 t]

private lemma hasFDerivWithinAt_Ico_prod_univ_of_partials {T : ℝ} {F F_t F_x : ℝ → ℝ → ℝ}
    {t₀ x₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T)
    (hFt : ∀ t ∈ Ico 0 T, ∀ x, HasDerivWithinAt (fun s ↦ F s x) (F_t t x) (Ico 0 T) t)
    (hFt_cont : ContinuousWithinAt (uncurry F_t) (Ico 0 T ×ˢ univ) (t₀, x₀))
    (hFx : HasDerivAt (F t₀) (F_x t₀ x₀) x₀) :
    HasFDerivWithinAt (uncurry F) (F_t t₀ x₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      F_x t₀ x₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (Ico 0 T ×ˢ univ) (t₀, x₀) := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨δ₁, hδ₁, hbd1⟩ := Metric.continuousWithinAt_iff.mp hFt_cont (c / 2) (half_pos hc)
  obtain ⟨δ₂, hδ₂, hbd2⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hFx.hasFDerivAt.isLittleO) (half_pos hc))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨t, x⟩ hdist hp ↦ ?_⟩
  have hdt : |t - t₀| ≤ ‖(t, x) - (t₀, x₀)‖ := norm_fst_le ((t, x) - (t₀, x₀))
  have hdx : |x - x₀| ≤ ‖(t, x) - (t₀, x₀)‖ := norm_snd_le ((t, x) - (t₀, x₀))
  have hx_bd : ‖F t₀ x - F t₀ x₀ - F_x t₀ x₀ * (x - x₀)‖ ≤ (c / 2) * |x - x₀| := by
    simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using
      hbd2 (by simpa [dist_eq_norm] using hdx.trans_lt (hdist.trans_le (min_le_right _ _)))
  have ht_bd : ‖F t x - F t₀ x - F_t t₀ x₀ * (t - t₀)‖ ≤ (c / 2) * |t - t₀| := by
    have hsub : uIcc t₀ t ⊆ Ico 0 T := ordConnected_Ico.uIcc_subset ht₀ hp.1
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ F s x - F_t t₀ x₀ * s) (f' := fun s ↦ F_t s x - F_t t₀ x₀)
      (fun s hs ↦ (((hFt s (hsub hs) x).mono hsub).sub
        ((hasDerivWithinAt_id s _).const_mul (F_t t₀ x₀))).congr_deriv (by ring))
      (fun s hs ↦ by
        have hrs : |s - t₀| ≤ |t - t₀| := by
          rcases le_total t₀ t with hle | hle
          · rw [uIcc_of_le hle] at hs; rw [abs_of_nonneg (sub_nonneg.mpr hs.1),
              abs_of_nonneg (sub_nonneg.mpr hle)]; linarith [hs.2]
          · rw [uIcc_of_ge hle] at hs; rw [abs_of_nonpos (sub_nonpos.mpr hs.2),
              abs_of_nonpos (sub_nonpos.mpr hle)]; linarith [hs.1]
        have hd_s : dist (s, x) (t₀, x₀) < δ₁ := (max_le_max hrs (le_refl _)).trans_lt
          ((by simpa [dist_eq_norm] using hdist : max |t - t₀| |x - x₀| < min δ₁ δ₂).trans_le
            (min_le_left _ _))
        exact (hbd1 ⟨hsub hs, mem_univ x⟩ hd_s).le)
      (convex_uIcc t₀ t) left_mem_uIcc right_mem_uIcc
    simpa [show (F t x - F_t t₀ x₀ * t) - (F t₀ x - F_t t₀ x₀ * t₀) =
      F t x - F t₀ x - F_t t₀ x₀ * (t - t₀) by ring, Real.norm_eq_abs] using hmvt
  have hsum : F t x - F t₀ x₀ - (F_t t₀ x₀ * (t - t₀) + F_x t₀ x₀ * (x - x₀)) =
      (F t x - F t₀ x - F_t t₀ x₀ * (t - t₀)) +
        (F t₀ x - F t₀ x₀ - F_x t₀ x₀ * (x - x₀)) := by
    ring
  have htri : ‖F t x - F t₀ x₀ - (F_t t₀ x₀ * (t - t₀) + F_x t₀ x₀ * (x - x₀))‖ ≤
      c * ‖(t, x) - (t₀, x₀)‖ := by
    rw [hsum]
    refine ((norm_add_le _ _).trans (add_le_add ht_bd hx_bd)).trans ?_
    have hc2 : 0 ≤ c / 2 := half_pos hc |>.le
    calc (c / 2) * |t - t₀| + (c / 2) * |x - x₀|
        ≤ (c / 2) * ‖(t, x) - (t₀, x₀)‖ + (c / 2) * ‖(t, x) - (t₀, x₀)‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hdt hc2) (mul_le_mul_of_nonneg_left hdx hc2)
      _ = c * ‖(t, x) - (t₀, x₀)‖ := by ring
  simpa [uncurry, smul_eq_mul, mul_comm, dist_eq_norm] using htri

private lemma hasDerivAt_intervalIntegral_space {T : ℝ} {A A_x : ℝ → ℝ → ℝ}
    (hA_cd : ContDiffOn ℝ 1 (uncurry A) (Ico 0 T ×ˢ univ))
    (hAx_deriv : ∀ s ∈ Ico 0 T, ∀ x, HasDerivAt (A s) (A_x s x) x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..t₀, A s x) (∫ s in (0 : ℝ)..t₀, A_x s x₀) x₀ := by
  have huIcc : uIcc 0 t₀ ⊆ Ico 0 T := by
    rw [uIcc_of_le ht₀.1]; exact fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₀.2⟩
  have hF : ContDiffOn ℝ 1 (fun x s ↦ A s x).uncurry (univ ×ˢ uIcc 0 t₀) :=
    hA_cd.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ ⟨huIcc hp.2, mem_univ _⟩
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := x₀)
    Filter.univ_mem hF
  have hcongr : ∫ s in (0 : ℝ)..t₀, fderiv ℝ (fun y ↦ A s y) x₀ =
      ∫ s in (0 : ℝ)..t₀, A_x s x₀ • (1 : ℝ →L[ℝ] ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [(hAx_deriv s (huIcc hs) x₀).hasFDerivAt.fderiv]
      exact ContinuousLinearMap.ext fun z ↦ by simp [smul_eq_mul, mul_comm]
  rw [hcongr, intervalIntegral.integral_smul_const] at hfd; simpa using hfd.hasDerivAt

private lemma integral_cutoff_Ico {A : ℝ → ℝ → ℝ} {T₁ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ T₁) (x : ℝ) :
    ∫ s in (0 : ℝ)..t, A (max 0 (min s T₁)) x = ∫ s in (0 : ℝ)..t, A s x := by
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht0] at hs; rw [min_eq_left (hs.2.trans ht1), max_eq_right hs.1]

private lemma hasDerivWithinAt_intervalIntegral_time {T : ℝ} (hT : 0 < T) {A : ℝ → ℝ → ℝ}
    (hA : ContinuousOn (uncurry A) (Ico 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s ↦ ∫ r in (0 : ℝ)..s, A r x) (A t x) (Ico 0 T) t := by
  let T₁ := (t + T) / 2; have htT₁ : t < T₁ := by dsimp [T₁]; linarith [ht.2]
  have hT₁T : T₁ < T := by dsimp [T₁]; linarith [ht.2]
  have hA_ext : Continuous (fun s : ℝ ↦ A (max 0 (min s T₁)) x) :=
    hA.comp_continuous ((continuous_const.max (continuous_id.min continuous_const)).prodMk
      continuous_const) fun s ↦ ⟨⟨le_max_left _ _, max_lt hT ((min_le_right _ _).trans_lt
        hT₁T)⟩, mem_univ _⟩
  have hd := intervalIntegral.integral_hasDerivAt_right (hA_ext.intervalIntegrable 0 t)
    hA_ext.stronglyMeasurable.stronglyMeasurableAtFilter hA_ext.continuousAt
  rw [min_eq_left htT₁.le, max_eq_right ht.1] at hd
  have hnhds : Ico 0 T₁ ∈ 𝓝[Ico 0 T] t :=
    mem_nhdsWithin.mpr ⟨Iio T₁, isOpen_Iio, htT₁, fun _ hs ↦ ⟨hs.2.1, hs.1⟩⟩
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq
    (eventually_of_mem hnhds fun r hr ↦ (integral_cutoff_Ico hr.1 hr.2.le x).symm)
    (integral_cutoff_Ico ht.1 htT₁.le x).symm

private lemma contDiffOn_Ico_prod_univ_intervalIntegral_zero {T : ℝ} (hT : 0 < T) {A : ℝ → ℝ → ℝ}
    (hA : ContinuousOn (uncurry A) (Ico 0 T ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, A s p.2) (Ico 0 T ×ˢ univ) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  let T₁ := (t₀ + T) / 2; have hT₁ : t₀ < T₁ := by dsimp [T₁]; linarith [ht₀.2]
  have hT₁T : T₁ < T := by dsimp [T₁]; linarith [ht₀.2]
  have hc_Aext : Continuous (fun p : ℝ × ℝ ↦ A (max 0 (min p.1 T₁)) p.2) :=
    hA.comp_continuous ((continuous_const.max (continuous_fst.min continuous_const)).prodMk
      continuous_snd) fun p ↦ ⟨⟨le_max_left _ _, max_lt hT ((min_le_right _ _).trans_lt hT₁T)⟩,
        mem_univ _⟩
  have hc_Jext := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0 : ℝ)) (f := fun (x : ℝ × ℝ) (s : ℝ) ↦ A (max 0 (min s T₁)) x.2)
    (hc_Aext.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))) continuous_fst
  have hnhds : Ico 0 T₁ ×ˢ univ ∈ 𝓝[Ico 0 T ×ˢ univ] (t₀, x₀) := mem_nhdsWithin.mpr
    ⟨Iio T₁ ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hT₁, mem_univ _⟩,
      fun _ ⟨⟨ht1, _⟩, ⟨ht0, _⟩, _⟩ ↦ ⟨⟨ht0, ht1⟩, mem_univ _⟩⟩
  exact (hc_Jext.continuousAt (x := (t₀, x₀))).continuousWithinAt.congr_of_eventuallyEq
    (eventually_of_mem hnhds fun ⟨t, x⟩ ⟨ht, _⟩ ↦ (integral_cutoff_Ico ht.1 ht.2.le x).symm)
    (integral_cutoff_Ico ht₀.1 hT₁.le x₀).symm

private lemma contDiffOn_Ico_prod_univ_intervalIntegral {T : ℝ} (hT : 0 < T) :
    ∀ (n : ℕ) (A : ℝ → ℝ → ℝ), ContDiffOn ℝ n (uncurry A) (Ico 0 T ×ˢ univ) →
      ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, A s p.2) (Ico 0 T ×ˢ univ)
  | 0, A, hA => by
    rw [Nat.cast_zero, contDiffOn_zero] at hA ⊢
    exact contDiffOn_Ico_prod_univ_intervalIntegral_zero hT hA
  | n + 1, A, hA => by
    have hu : UniqueDiffOn ℝ (Ico 0 T ×ˢ univ) :=
      UniqueDiffOn.prod (uniqueDiffOn_Ico (0 : ℝ) T) (uniqueDiffOn_univ (E := ℝ))
    have hA_cd1 : ContDiffOn ℝ 1 (uncurry A) (Ico 0 T ×ˢ univ) := hA.of_le (by simp)
    have hA_n : ContDiffOn ℝ n (uncurry A) (Ico 0 T ×ˢ univ) := hA.of_le (by simp)
    rw [Nat.cast_add, Nat.cast_one,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu] at hA ⊢
    obtain ⟨_, A', hA'_cd, hA'_deriv⟩ := hA
    let Ax : ℝ → ℝ → ℝ := fun s x ↦ A' (s, x) (0, 1)
    have hAx_cd : ContDiffOn ℝ n (uncurry Ax) (Ico 0 T ×ˢ univ) :=
      hA'_cd.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))
    have hJx_cd := contDiffOn_Ico_prod_univ_intervalIntegral hT n Ax hAx_cd
    let F' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦
      A p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ s in (0 : ℝ)..p.1, Ax s p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
    refine ⟨by simp, F', (hA_n.smul contDiffOn_const).add (hJx_cd.smul contDiffOn_const), ?_⟩
    rintro ⟨t₀, x₀⟩ ⟨(ht₀ : t₀ ∈ Ico 0 T), _⟩
    have hAx_d : ∀ s ∈ Ico 0 T, ∀ x, HasDerivAt (A s) (Ax s x) x := fun s hs x ↦ by
      have hd := ((hA'_deriv (s, x) ⟨hs, mem_univ _⟩).comp x ((hasFDerivAt_const s x).prodMk
        (hasFDerivAt_id x)).hasFDerivWithinAt (fun y _ ↦ ⟨hs, mem_univ _⟩)).hasFDerivAt
        Filter.univ_mem |>.hasDerivAt
      exact hd.congr_deriv (by simp [Ax])
    exact hasFDerivWithinAt_Ico_prod_univ_of_partials (F := fun t x ↦ ∫ s in (0 : ℝ)..t, A s x)
      (F_t := A) (F_x := fun t x ↦ ∫ s in (0 : ℝ)..t, Ax s x) ht₀
      (fun t ht x ↦ hasDerivWithinAt_intervalIntegral_time hT hA_n.continuousOn ht x)
      (hA_n.continuousOn.continuousWithinAt ⟨ht₀, mem_univ _⟩)
      (hasDerivAt_intervalIntegral_space hA_cd1 hAx_d ht₀ x₀)

private def clampT {T : ℝ} (hT : 0 < T) (t : ℝ) : ↥(Icc 0 T) :=
  ⟨max 0 (min t T), le_max_left _ _, max_le hT.le (min_le_right _ _)⟩

private def vSol (ρ₀ : ℝ) {T : ℝ} (hT : 0 < T)
    (w : C(↥(Icc 0 T), ↥hermitianL1Submodule)) (t x : ℝ) : ℝ :=
  realAnalyticFourierEval (ρ₀ - (clampT hT t).1) (w (clampT hT t)).1 x

private lemma continuous_V {ρ₀ T : ℝ} (hρ₀ : 0 < ρ₀) (hT : 0 < T) (hTρ : T ≤ ρ₀ / 2)
    (w : C(↥(Icc 0 T), ↥hermitianL1Submodule)) (m : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv m (vSol ρ₀ hT w p.1) p.2) :=
  continuous_fourierDeriv_comp m (half_pos hρ₀)
    (continuous_const.sub (continuous_subtype_val.comp
      ((Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _).comp
        continuous_fst)))
    (fun p ↦ by change ρ₀ / 2 ≤ ρ₀ - (clampT hT p.1).1; linarith [(clampT hT p.1).2.2, hTρ])
    (continuous_subtype_val.comp (w.continuous.comp
      ((Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _).comp
        continuous_fst))) continuous_snd

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_iteratedDeriv_infty :
    ∀ (m : ℕ) {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (iteratedDeriv m f)
  | 0, _, hf => by simpa using hf
  | m + 1, _, hf => by
    rw [iteratedDeriv_succ']
    exact contDiff_iteratedDeriv_infty m (contDiff_infty_iff_deriv.mp hf).2

private lemma coe_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

private lemma continuous_vSol_deriv {ρ₀ T : ℝ} (hρ₀ : 0 < ρ₀) (hT : 0 < T) (hTρ : T ≤ ρ₀ / 2)
    (w : C(↥(Icc 0 T), ↥hermitianL1Submodule)) (m : ℕ) (x : ℝ) :
    Continuous (fun s ↦ iteratedDeriv m (vSol ρ₀ hT w s) x) :=
  continuous_fourierDeriv_comp m (half_pos hρ₀)
    (continuous_const.sub (continuous_subtype_val.comp
      (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _)))
    (fun s ↦ by change ρ₀ / 2 ≤ ρ₀ - (clampT hT s).1; linarith [(clampT hT s).2.2, hTρ])
    (continuous_subtype_val.comp (w.continuous.comp
      (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _)))
    continuous_const

private lemma continuous_duhamelSum {ρ₀ T : ℝ} (hρ₀ : 0 < ρ₀) (hT : 0 < T) (hTρ : T ≤ ρ₀ / 2)
    (w : C(↥(Icc 0 T), ↥hermitianL1Submodule)) (m : ℕ) (x : ℝ) :
    Continuous (fun s ↦ ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) *
      iteratedDeriv j (vSol ρ₀ hT w s) x * iteratedDeriv (m + 1 - j) (vSol ρ₀ hT w s) x) :=
  continuous_finset_sum_real (Finset.range (m + 2)) fun j _ ↦
    (continuous_const.mul (continuous_vSol_deriv hρ₀ hT hTρ w j x)).mul
      (continuous_vSol_deriv hρ₀ hT hTρ w (m + 1 - j) x)

private lemma v_duhamel_nl {ρ₀ T : ℝ} (hρ₀ : 0 < ρ₀) (hT : 0 < T) (hTρ : T ≤ ρ₀ / 2)
    (w : C(↥(Icc 0 T), ↥hermitianL1Submodule)) (m : ℕ) {t : ℝ} (ht : t ∈ Ico 0 T)
    (ht_lt : t < ρ₀) (x : ℝ) :
    ∫ s in (0 : ℝ)..t, realFourierDerivH m (sub_pos.mpr ht_lt) x
        (volterraKernelH ρ₀ t (volterraClampIcc hT ⟨t, ht.1, ht.2.le⟩ s).1
          (w (volterraClampIcc hT ⟨t, ht.1, ht.2.le⟩ s))) =
      ∫ s in (0 : ℝ)..t, (t - s) * ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) *
        iteratedDeriv j (vSol ρ₀ hT w s) x * iteratedDeriv (m + 1 - j) (vSol ρ₀ hT w s) x := by
  let t' : ↥(Icc 0 T) := ⟨t, ht.1, ht.2.le⟩
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs; rcases hs with ⟨hs0, hst⟩
  have hc : volterraClampIcc hT t' s = ⟨s, hs0, hst.trans ht.2.le⟩ :=
    Subtype.ext (by rw [volterraClampIcc_apply]; dsimp [t']; rw [min_eq_left hst, max_eq_right hs0])
  have hs_c : clampT hT s = ⟨s, hs0, hst.trans ht.2.le⟩ :=
    Subtype.ext (by dsimp [clampT]; rw [min_eq_left (hst.trans ht.2.le), max_eq_right hs0])
  have hρs : 0 < ρ₀ - (clampT hT s).1 :=
    (half_pos hρ₀).trans_le (by have h := (clampT hT s).2.2; linarith)
  have hv_cd : ContDiff ℝ ∞ (vSol ρ₀ hT w s) :=
    contDiff_realAnalyticFourierEval hρs (w (clampT hT s)).1
  have hB_eq : iteratedDeriv (m + 1) (fun y ↦ (vSol ρ₀ hT w s y) ^ 2) x =
      ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) *
        iteratedDeriv j (vSol ρ₀ hT w s) x * iteratedDeriv (m + 1 - j) (vSol ρ₀ hT w s) x := by
    rw [show (fun y ↦ (vSol ρ₀ hT w s y) ^ 2) = vSol ρ₀ hT w s * vSol ρ₀ hT w s from
        funext fun _ ↦ sq _,
      iteratedDeriv_mul (hv_cd.contDiffAt.of_le (coe_le_infty _))
        (hv_cd.contDiffAt.of_le (coe_le_infty _))]
  have hv_s : vSol ρ₀ hT w s =
      realAnalyticFourierEval (ρ₀ - s) (w ⟨s, hs0, hst.trans ht.2.le⟩).1 := by
    change realAnalyticFourierEval (ρ₀ - (clampT hT s).1) (w (clampT hT s)).1 = _; rw [hs_c]
  have hker := realFourierDerivH_volterraKernelH m ht_lt hst x (w ⟨s, hs0, hst.trans ht.2.le⟩)
  rw [← hv_s, hB_eq] at hker
  rw [hc, hker]

private lemma v_duhamel {α ρ₀ T : ℝ} (hρ₀ : 0 < ρ₀) (hT : 0 < T) (hTρ : T ≤ ρ₀ / 2)
    {f' g' : ℝ → ℝ} {wf wg : ↥hermitianL1Submodule}
    (hwf : ∀ x, f' x = realAnalyticFourierEval ρ₀ wf.1 x)
    (hwg : ∀ x, g' x = realAnalyticFourierEval ρ₀ wg.1 x)
    {w : C(↥(Icc 0 T), ↥hermitianL1Submodule)}
    (hw_fix : ∀ t : ↥(Icc 0 T), w t = expWeightH t.1 (wf + t.1 • wg) +
      α • ∫ s in (0 : ℝ)..t.1,
        volterraKernelH ρ₀ t.1 (volterraClampIcc hT t s).1 (w (volterraClampIcc hT t s)))
    (m : ℕ) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    iteratedDeriv m (vSol ρ₀ hT w t) x = iteratedDeriv m f' x + iteratedDeriv m g' x * t +
      α * ∫ τ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..τ,
        ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) *
          iteratedDeriv j (vSol ρ₀ hT w s) x * iteratedDeriv (m + 1 - j) (vSol ρ₀ hT w s) x := by
  have : CompleteSpace ↥hermitianL1Submodule := isClosed_hermitianL1Submodule.completeSpace_coe
  let t' : ↥(Icc 0 T) := ⟨t, ht.1, ht.2.le⟩
  have hclamp_t : clampT hT t = t' := Subtype.ext (by
    dsimp [clampT, t']; rw [min_eq_left ht.2.le, max_eq_right ht.1])
  have ht_le : t ≤ T := ht.2.le; have ht_lt : t < ρ₀ := by linarith
  have hρt : 0 < ρ₀ - t := sub_pos.mpr ht_lt
  have hi_H : IntervalIntegrable (fun s ↦
      volterraKernelH ρ₀ t (volterraClampIcc hT t' s).1 (w (volterraClampIcc hT t' s)))
      volume 0 t :=
    ((continuous_volterraKernelH_comp hT w).comp
      ((continuous_const (y := t')).prodMk continuous_id)).intervalIntegrable 0 t
  let L := realFourierDerivH m hρt x
  have hre := congrArg L (hw_fix t'); rw [map_add, map_smul] at hre
  change L (w t') = L (expWeightH t (wf + t • wg)) + α • L (∫ s in (0 : ℝ)..t,
    volterraKernelH ρ₀ t (volterraClampIcc hT t' s).1 (w (volterraClampIcc hT t' s))) at hre
  rw [← L.intervalIntegral_comp_comm hi_H] at hre
  have hlin : L (expWeightH t (wf + t • wg)) = iteratedDeriv m f' x + iteratedDeriv m g' x * t := by
    rw [realFourierDerivH_expWeightH m ht.1 ht_lt, ← realFourierDerivH_apply m hρ₀ x, map_add,
      map_smul, realFourierDerivH_apply, realFourierDerivH_apply,
      show realAnalyticFourierEval ρ₀ wf.1 = f' from funext fun y ↦ (hwf y).symm,
      show realAnalyticFourierEval ρ₀ wg.1 = g' from funext fun y ↦ (hwg y).symm, smul_eq_mul,
      mul_comm]
  have hL_lhs : L (w t') = iteratedDeriv m (vSol ρ₀ hT w t) x := by
    have hv : vSol ρ₀ hT w t = realAnalyticFourierEval (ρ₀ - t) (w t').1 := by
      change realAnalyticFourierEval (ρ₀ - (clampT hT t).1) (w (clampT hT t)).1 = _; rw [hclamp_t]
    rw [realFourierDerivH_apply, hv]
  rw [hL_lhs, hlin, smul_eq_mul] at hre; change _ = _ + _ + α * _ at hre
  rw [v_duhamel_nl hρ₀ hT hTρ w m ht ht_lt x,
    ← intervalIntegral_double_eq_mul_sub (continuous_duhamelSum hρ₀ hT hTρ w m x) t] at hre
  exact hre

private lemma v_hasDerivWithinAt_time {α ρ₀ T : ℝ} (hρ₀ : 0 < ρ₀) (hT : 0 < T) (hTρ : T ≤ ρ₀ / 2)
    {f' g' : ℝ → ℝ} {wf wg : ↥hermitianL1Submodule}
    (hwf : ∀ x, f' x = realAnalyticFourierEval ρ₀ wf.1 x)
    (hwg : ∀ x, g' x = realAnalyticFourierEval ρ₀ wg.1 x)
    {w : C(↥(Icc 0 T), ↥hermitianL1Submodule)}
    (hw_fix : ∀ t : ↥(Icc 0 T), w t = expWeightH t.1 (wf + t.1 • wg) +
      α • ∫ s in (0 : ℝ)..t.1,
        volterraKernelH ρ₀ t.1 (volterraClampIcc hT t s).1 (w (volterraClampIcc hT t s)))
    (m : ℕ) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s ↦ iteratedDeriv m (vSol ρ₀ hT w s) x)
      (iteratedDeriv m g' x + α * ∫ s in (0 : ℝ)..t, ∑ j ∈ Finset.range (m + 2),
        ((m + 1).choose j : ℝ) * iteratedDeriv j (vSol ρ₀ hT w s) x *
          iteratedDeriv (m + 1 - j) (vSol ρ₀ hT w s) x) (Ico 0 T) t := by
  let B : ℝ → ℝ := fun s ↦ ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) *
    iteratedDeriv j (vSol ρ₀ hT w s) x * iteratedDeriv (m + 1 - j) (vSol ρ₀ hT w s) x
  have hcI : Continuous (fun τ ↦ ∫ s in (0 : ℝ)..τ, B s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (f := fun _ s ↦ B s) ((continuous_duhamelSum hρ₀ hT hTρ w m x).comp continuous_snd)
      continuous_id
  have hd := ((hasDerivAt_const t (iteratedDeriv m f' x)).fun_add
    ((hasDerivAt_id t).const_mul (iteratedDeriv m g' x))).fun_add
    ((intervalIntegral.integral_hasDerivAt_right (hcI.intervalIntegrable 0 t)
      hcI.stronglyMeasurable.stronglyMeasurableAtFilter hcI.continuousAt).const_mul α)
  refine (hd.congr_deriv
      (by simp only [zero_add, mul_one, B])).hasDerivWithinAt.congr_of_eventuallyEq
    (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ v_duhamel hρ₀ hT hTρ hwf hwg hw_fix m hs x)
    (v_duhamel hρ₀ hT hTρ hwf hwg hw_fix m ht x)

private lemma v_cd_tower {α ρ₀ T : ℝ} (hρ₀ : 0 < ρ₀) (hT : 0 < T) (hTρ : T ≤ ρ₀ / 2)
    {f' g' : ℝ → ℝ} {wf wg : ↥hermitianL1Submodule}
    (hwf : ∀ x, f' x = realAnalyticFourierEval ρ₀ wf.1 x)
    (hwg : ∀ x, g' x = realAnalyticFourierEval ρ₀ wg.1 x)
    {w : C(↥(Icc 0 T), ↥hermitianL1Submodule)}
    (hw_fix : ∀ t : ↥(Icc 0 T), w t = expWeightH t.1 (wf + t.1 • wg) +
      α • ∫ s in (0 : ℝ)..t.1,
        volterraKernelH ρ₀ t.1 (volterraClampIcc hT t s).1 (w (volterraClampIcc hT t s))) :
    ∀ (n m : ℕ), ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ iteratedDeriv m (vSol ρ₀ hT w p.1) p.2)
      (Ico 0 T ×ˢ univ)
  | 0, m => by
    rw [Nat.cast_zero, contDiffOn_zero]; exact (continuous_V hρ₀ hT hTρ w m).continuousOn
  | n + 1, m => by
    have hu : UniqueDiffOn ℝ (Ico 0 T ×ˢ univ) :=
      UniqueDiffOn.prod (uniqueDiffOn_Ico (0 : ℝ) T) (uniqueDiffOn_univ (E := ℝ))
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
    let V : ℕ → ℝ → ℝ → ℝ := fun k s y ↦ iteratedDeriv k (vSol ρ₀ hT w s) y
    let B : ℝ → ℝ → ℝ := fun s x ↦ ∑ j ∈ Finset.range (m + 2),
      ((m + 1).choose j : ℝ) * V j s x * V (m + 1 - j) s x
    let V_t : ℝ → ℝ → ℝ := fun t x ↦ iteratedDeriv m g' x + α * ∫ s in (0 : ℝ)..t, B s x
    have hg'_cd : ContDiff ℝ ∞ g' := (show g' = realAnalyticFourierEval ρ₀ wg.1 from
      funext hwg) ▸ contDiff_realAnalyticFourierEval hρ₀ wg.1
    have hV_cd : ∀ k, ContDiffOn ℝ n (uncurry (V k)) (Ico 0 T ×ˢ univ) := fun k ↦
      v_cd_tower hρ₀ hT hTρ hwf hwg hw_fix n k
    have hB_cd : ContDiffOn ℝ n (uncurry B) (Ico 0 T ×ˢ univ) :=
      ContDiffOn.sum fun j _ ↦ (contDiffOn_const.mul (hV_cd j)).mul (hV_cd (m + 1 - j))
    have hVt_cd : ContDiffOn ℝ n (uncurry V_t) (Ico 0 T ×ˢ univ) :=
      (((contDiff_iteratedDeriv_infty m hg'_cd).comp contDiff_snd).contDiffOn.of_le
        (coe_le_infty _)).add
        (contDiffOn_const.mul (contDiffOn_Ico_prod_univ_intervalIntegral hT n B hB_cd))
    refine ⟨by simp, fun p ↦ V_t p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        V (m + 1) p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ,
      (hVt_cd.smul contDiffOn_const).add ((hV_cd (m + 1)).smul contDiffOn_const),
      fun ⟨t₀, x₀⟩ ⟨ht₀, _⟩ ↦ ?_⟩
    have hFx : HasDerivAt (V m t₀) (V (m + 1) t₀ x₀) x₀ := by
      have ht₀_le : (clampT hT t₀).1 ≤ T := (clampT hT t₀).2.2
      have hρt₀ : ρ₀ / 2 ≤ ρ₀ - (clampT hT t₀).1 := by linarith
      have hv_cd := contDiff_realAnalyticFourierEval
        ((half_pos hρ₀).trans_le hρt₀) (w (clampT hT t₀)).1
      change HasDerivAt (iteratedDeriv m (vSol ρ₀ hT w t₀))
        (iteratedDeriv (m + 1) (vSol ρ₀ hT w t₀) x₀) x₀
      rw [iteratedDeriv_succ]
      exact ((contDiff_iteratedDeriv_infty m hv_cd).differentiable (by simp) x₀).hasDerivAt
    exact hasFDerivWithinAt_Ico_prod_univ_of_partials ht₀
      (fun t ht x ↦ v_hasDerivWithinAt_time hρ₀ hT hTρ hwf hwg hw_fix m ht x)
      (hVt_cd.continuousOn.continuousWithinAt ⟨ht₀, mem_univ _⟩) hFx

end RegularityTower

/-! ### 2. Main Analytic Cauchy Existence Theorem and Lorentzian Witness -/

/-- Analytic Fourier–Wiener local-in-time existence theorem for the $\beta = 0$ cosmological wave
equation $\partial_t^2 u = \alpha (\partial_x u)^2$ (`main.tex`, lines 266–275). -/
theorem exists_analytic_zero_beta_cauchy_sol
    (α ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) (f g f' g' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (wf wg : ↥hermitianL1Submodule)
    (hwf : ∀ x, f' x = realAnalyticFourierEval ρ₀ wf.1 x)
    (hwg : ∀ x, g' x = realAnalyticFourierEval ρ₀ wg.1 x) :
    ∃ T > 0, ∃ u : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (uncurry u) (Ico 0 T ×ˢ univ) ∧
      IsCosmologicalWaveSolBefore α 0 T f g u := by
  obtain ⟨T, hT, hTρ, w, hw_fix⟩ := exists_volterra_fixedPoint α ρ₀ hρ₀ wf wg
  let v : ℝ → ℝ → ℝ := vSol ρ₀ hT w
  have hρ_pos : ∀ t : ℝ, 0 < ρ₀ - (clampT hT t).1 := fun t ↦
    (half_pos hρ₀).trans_le (by have h := (clampT hT t).2.2; linarith)
  have hv_diff : ∀ s, Differentiable ℝ (v s) := fun s ↦
    (contDiff_realAnalyticFourierEval (hρ_pos s) (w (clampT hT s)).1).differentiable (by simp)
  have hv_cont : Continuous (uncurry v) := by
    change Continuous (fun p : ℝ × ℝ ↦ v p.1 p.2)
    simpa only [iteratedDeriv_zero] using continuous_V hρ₀ hT hTρ w 0
  have hv_cd : ContDiffOn ℝ ∞ (uncurry v) (Ico 0 T ×ˢ univ) := contDiffOn_infty.mpr fun n ↦ by
    change ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ v p.1 p.2) (Ico 0 T ×ˢ univ)
    simpa only [iteratedDeriv_zero] using v_cd_tower hρ₀ hT hTρ hwf hwg hw_fix n 0
  have hf_cd : ContDiff ℝ ∞ f := contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hf x).differentiableAt,
    (show deriv f = realAnalyticFourierEval ρ₀ wf.1 from funext fun x ↦
      (hf x).deriv.trans (hwf x)) ▸ contDiff_realAnalyticFourierEval hρ₀ wf.1⟩
  have hg_cd : ContDiff ℝ ∞ g := contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hg x).differentiableAt,
    (show deriv g = realAnalyticFourierEval ρ₀ wg.1 from funext fun x ↦
      (hg x).deriv.trans (hwg x)) ▸ contDiff_realAnalyticFourierEval hρ₀ wg.1⟩
  let A1 : ℝ → ℝ → ℝ := fun τ x ↦ ∫ s in (0 : ℝ)..τ, (v s x) ^ 2
  let u : ℝ → ℝ → ℝ := fun t x ↦ f x + g x * t + α * ∫ τ in (0 : ℝ)..t, A1 τ x
  have hI1 : ContDiffOn ℝ ∞ (uncurry A1) (Ico 0 T ×ˢ univ) := contDiffOn_infty.mpr fun n ↦
    contDiffOn_Ico_prod_univ_intervalIntegral hT n (fun s x ↦ (v s x) ^ 2)
      ((hv_cd.pow 2).of_le (coe_le_infty _))
  have hI2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..p.1, A1 τ p.2) (Ico 0 T ×ˢ univ) :=
    contDiffOn_infty.mpr fun n ↦ contDiffOn_Ico_prod_univ_intervalIntegral hT n A1
      (hI1.of_le (coe_le_infty _))
  have hu_cd : ContDiffOn ℝ ∞ (uncurry u) (Ico 0 T ×ˢ univ) :=
    (((hf_cd.comp contDiff_snd).contDiffOn).add
      (((hg_cd.comp contDiff_snd).contDiffOn).mul contDiffOn_fst)).add (contDiffOn_const.mul hI2)
  have hvsq_cont : ∀ x, Continuous (fun s ↦ (v s x) ^ 2) := fun x ↦
    (hv_cont.comp (continuous_id.prodMk continuous_const)).pow 2
  have hI1_cont : ∀ x, Continuous (fun τ ↦ A1 τ x) := fun x ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (f := fun _ s ↦ (v s x) ^ 2) ((hvsq_cont x).comp continuous_snd) continuous_id
  have hut : ∀ x s, HasDerivAt (fun r ↦ u r x) (g x + α * A1 s x) s := fun x s ↦
    (((hasDerivAt_const s (f x)).fun_add ((hasDerivAt_id s).const_mul (g x))).fun_add
      ((intervalIntegral.integral_hasDerivAt_right ((hI1_cont x).intervalIntegrable 0 s)
        (hI1_cont x).stronglyMeasurable.stronglyMeasurableAtFilter
        (hI1_cont x).continuousAt).const_mul α)).congr_deriv (by simp)
  refine ⟨T, hT, u, hu_cd, ?_⟩
  rw [isCosmologicalWaveSolBefore_iff]
  refine ⟨hT, hu_cd.of_le (by simp),
    (hu_cd.mono (Set.prod_mono Ioo_subset_Ico_self Subset.rfl)).of_le (by simp),
    fun x ↦ by simp [u, A1], fun x ↦ (hut x 0).hasDerivWithinAt.congr_deriv (by simp [A1]),
    fun t ht x ↦ ?_⟩
  have hutt : HasDerivAt (fun s ↦ g x + α * A1 s x) (α * (v t x) ^ 2) t :=
    ((hasDerivAt_const t (g x)).fun_add ((intervalIntegral.integral_hasDerivAt_right
      ((hvsq_cont x).intervalIntegrable 0 t)
      (hvsq_cont x).stronglyMeasurable.stronglyMeasurableAtFilter
      (hvsq_cont x).continuousAt).const_mul α)).congr_deriv (by simp)
  have hvx_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ (v p.1 y) ^ 2) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ (v p.1 y) ^ 2) p.2) =
        fun p : ℝ × ℝ ↦ 2 * v p.1 p.2 * iteratedDeriv 1 (v p.1) p.2 := funext fun p ↦ by
      have hd := (hv_diff p.1 p.2).hasDerivAt
      rw [(hd.fun_pow 2).deriv, iteratedDeriv_one]; simp
    rw [heq]; exact (continuous_const.mul hv_cont).mul (continuous_V hρ₀ hT hTρ w 1)
  have hinner : ∀ s ∈ Ico 0 T, ∀ y,
      HasDerivAt (fun z ↦ (v s z) ^ 2) (deriv (fun z ↦ (v s z) ^ 2) y) y := fun s _ y ↦
    ((hv_diff s y).hasDerivAt.fun_pow 2).differentiableAt.hasDerivAt
  have houter : ∀ τ ∈ Ico 0 T, ∀ y, HasDerivAt (A1 τ)
      (∫ s in (0 : ℝ)..τ, deriv (fun z ↦ (v s z) ^ 2) y) y := fun τ hτ y ↦
    hasDerivAt_intervalIntegral_space ((hv_cd.pow 2).of_le (by simp)) hinner hτ y
  have hux_int := hasDerivAt_intervalIntegral_space (A := A1) (hI1.of_le (by simp)) houter
    (Ioo_subset_Ico_self ht) x
  have hV0 := v_duhamel hρ₀ hT hTρ hwf hwg hw_fix 0 (Ioo_subset_Ico_self ht) x
  simp only [iteratedDeriv_zero, Nat.zero_add] at hV0
  have hux : deriv (u t) x = v t x := by
    have hdu := ((hf x).fun_add ((hg x).mul_const t)).fun_add (hux_int.const_mul α)
    have hv_t : v t x = vSol ρ₀ hT w t x := rfl
    rw [hdu.deriv, hv_t, hV0]; congr 2
    refine intervalIntegral.integral_congr fun τ _ ↦ intervalIntegral.integral_congr fun s _ ↦ ?_
    have hd := (hv_diff s x).hasDerivAt
    rw [(hd.fun_pow 2).deriv, Finset.sum_range_succ, Finset.sum_range_one]; simp; ring
  rw [show (deriv fun r ↦ u r x) = fun s ↦ g x + α * A1 s x from funext fun s ↦ (hut x s).deriv,
    hutt.deriv, hux]; ring

private lemma integrable_abs_mul_exp_neg {r : ℝ} (hr : 0 < r) :
    Integrable (fun ξ : ℝ ↦ |ξ| * Real.exp (-r * |ξ|)) volume := by
  refine ((TauCeti.integrable_exp_neg_mul_abs (half_pos hr)).const_mul (2 / r)).mono'
    (continuous_abs.aestronglyMeasurable.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable)
    (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))]
  have hbd := abs_pow_mul_exp_neg_mul_le (half_pos hr) 1 ξ
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hbd
  have hsp : Real.exp (-r * |ξ|) = Real.exp (-(r / 2 * |ξ|)) * Real.exp (-(r / 2 * |ξ|)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsp, ← mul_assoc]
  calc |ξ| * Real.exp (-(r / 2 * |ξ|)) * Real.exp (-(r / 2 * |ξ|))
      ≤ (1 / (r / 2)) * Real.exp (-(r / 2 * |ξ|)) :=
        mul_le_mul_of_nonneg_right (by simpa [neg_mul] using hbd) (Real.exp_nonneg _)
    _ = 2 / r * Real.exp (-(r / 2 * |ξ|)) := by ring

/-- Explicit Lorentzian data witness (`f(x) = 1 / (1 + x^2)`, `g = 0`, `ρ₀ = 1 / 2`) for
`exists_analytic_zero_beta_cauchy_sol`, establishing non-vacuity for every coupling `α : ℝ`. -/
theorem exists_analytic_zero_beta_sol_witness (α : ℝ) :
    ∃ T > 0, ∃ u : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (uncurry u) (Ico 0 T ×ˢ univ) ∧
      IsCosmologicalWaveSolBefore α 0 T (fun x ↦ 1 / (1 + x ^ 2)) 0 u := by
  let wfFun : ℝ → ℂ := fun ξ ↦ (Complex.I * (ξ : ℂ) / 2) * (Real.exp (-|ξ| / 2) : ℂ)
  have hwf_int : Integrable wfFun volume := by
    refine ((integrable_abs_mul_exp_neg (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (1 / 2)).mono'
      (((continuous_const.mul Complex.continuous_ofReal).div_const 2).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_abs.neg).div_const 2)))).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      show -(1 / 2 : ℝ) * |ξ| = -|ξ| / 2 by ring]; ring_nf; exact le_rfl
  let wfLp : Lp ℂ 1 (volume : Measure ℝ) := (memLp_one_iff_integrable.mpr hwf_int).toLp wfFun
  have hwfLp_coe : (wfLp : ℝ → ℂ) =ᵐ[volume] wfFun :=
    MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hwf_int)
  let wf : ↥hermitianL1Submodule := ⟨wfLp, by
    rw [mem_hermitianL1Submodule_iff]
    filter_upwards [hwfLp_coe, ae_neg_iff.mpr hwfLp_coe] with ξ hξ hξn; rw [hξn, hξ]
    simp only [wfFun, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat,
      Complex.ofReal_neg, abs_neg]; ring⟩
  have hJ0 : ∀ y : ℝ, ∫ ξ : ℝ, Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)) *
      (Real.exp (-|ξ|) : ℂ) = ((2 / (1 + y ^ 2) : ℝ) : ℂ) := fun y ↦ by
    have hIoi : ∀ z : ℝ, ∫ ξ in Ioi (0 : ℝ), Complex.exp (Complex.I * (z : ℂ) * (ξ : ℂ)) *
        (Real.exp (-|ξ|) : ℂ) = 1 / (1 - Complex.I * (z : ℂ)) := fun z ↦ by
      let c : ℂ := Complex.I * (z : ℂ) - 1
      have hc0 : c ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [c] at this
      have hc1 : 1 - Complex.I * (z : ℂ) ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this
      let F : ℝ → ℂ := fun ξ ↦ Complex.exp (c * (ξ : ℂ)) / c
      have hderiv : ∀ ξ ∈ Ici (0 : ℝ), HasDerivAt F
          (Complex.exp (Complex.I * (z : ℂ) * (ξ : ℂ)) * (Real.exp (-|ξ|) : ℂ)) ξ := fun ξ hξ ↦ by
        have hd : HasDerivAt F (Complex.exp (c * (ξ : ℂ))) ξ := by
          simpa [F] using (((hasDerivAt_id ξ).ofReal_comp.const_mul c).cexp.div_const c).congr_deriv
            (by field_simp [hc0]; simp)
        refine hd.congr_deriv ?_
        rw [abs_of_nonneg hξ, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; dsimp [c]; push_cast
        ring
      have hint_z : IntegrableOn (fun ξ : ℝ ↦
          Complex.exp (Complex.I * (z : ℂ) * (ξ : ℂ)) * (Real.exp (-|ξ|) : ℂ)) (Ioi 0) volume :=
        ((TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1) z).congr
          (.of_forall fun ξ ↦ by dsimp only; rw [one_mul]; congr 2; ring)).integrableOn
      have hlim : Tendsto F atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have heq : (fun ξ : ℝ ↦ ‖F ξ‖) = fun ξ : ℝ ↦ Real.exp (-ξ) / ‖c‖ := funext fun ξ ↦ by
          rw [norm_div, show c * (ξ : ℂ) = ((-ξ : ℝ) : ℂ) + (((z * ξ : ℝ) : ℂ) * Complex.I) by
            dsimp [c]; push_cast; ring, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I,
            mul_one, Complex.norm_exp_ofReal]
        simpa [heq] using Real.tendsto_exp_neg_atTop_nhds_zero.div_const ‖c‖
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_z hlim]
      dsimp [F]; simp only [mul_zero, Complex.exp_zero, zero_sub]
      field_simp [hc0, hc1]; dsimp [c]; ring
    have hi : Integrable (fun ξ : ℝ ↦
        Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)) * (Real.exp (-|ξ|) : ℂ)) volume :=
      (TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1) y).congr
        (.of_forall fun ξ ↦ by dsimp only; rw [one_mul]; congr 2; ring)
    rw [← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hi, compl_Iic]
    have hneg : ∫ ξ in Iic (0 : ℝ), Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)) *
        (Real.exp (-|ξ|) : ℂ) = ∫ ξ in Ioi (0 : ℝ),
        Complex.exp (Complex.I * ((-y : ℝ) : ℂ) * (ξ : ℂ)) * (Real.exp (-|ξ|) : ℂ) := by
      have hc := integral_comp_neg_Iic (0 : ℝ) (fun ξ : ℝ ↦
        Complex.exp (Complex.I * ((-y : ℝ) : ℂ) * (ξ : ℂ)) * (Real.exp (-|ξ|) : ℂ))
      simp only [neg_zero, abs_neg] at hc; rw [← hc]
      refine setIntegral_congr_fun measurableSet_Iic fun ξ _ ↦ ?_; congr 2; push_cast; ring
    rw [hneg, hIoi y, hIoi (-y)]
    have hy0 : (1 + y ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + y ^ 2).ne'
    have h1 : 1 - Complex.I * (y : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    have h2 : 1 + Complex.I * (y : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    rw [Complex.ofReal_neg, mul_neg, sub_neg_eq_add]; push_cast; field_simp [h1, h2, hy0]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (1 - Complex.I * (y : ℂ) + (1 + Complex.I * (y : ℂ))) * (1 + (y : ℂ) ^ 2)
        = 2 * (1 - Complex.I ^ 2 * (y : ℂ) ^ 2) := by rw [hI2]; ring
      _ = (1 + Complex.I * (y : ℂ)) * (1 - Complex.I * (y : ℂ)) * 2 := by ring
  have hwf_eval : ∀ x : ℝ, -2 * x / (1 + x ^ 2) ^ 2 = realAnalyticFourierEval (1 / 2) wf.1 x := by
    intro x
    have hg0 : Integrable (fun ξ : ℝ ↦ (Real.exp (-|ξ|) : ℂ)) volume :=
      (TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1)).ofReal.congr
        (.of_forall fun ξ ↦ by simp)
    have hg1 : Integrable (fun ξ : ℝ ↦ |ξ| * ‖(Real.exp (-|ξ|) : ℂ)‖) volume :=
      (integrable_abs_mul_exp_neg (by norm_num : (0 : ℝ) < 1)).congr (.of_forall fun ξ ↦ by
        dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), neg_mul,
          one_mul])
    have hden : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).fun_pow 2)).congr_deriv (by simp)
    have hd_rat : HasDerivAt (fun y : ℝ ↦ ((2 / (1 + y ^ 2) : ℝ) : ℂ))
        ((-4 * x / (1 + x ^ 2) ^ 2 : ℝ) : ℂ) x :=
      (((hasDerivAt_const x (2 : ℝ)).fun_div hden (by positivity)).congr_deriv
        (by simp; ring)).ofReal_comp
    have hint_val := (hasDerivAt_integral_cexp_mul hg0 hg1 x).unique ((funext hJ0) ▸ hd_rat)
    have hcongr : (fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (Real.exp (-(1 / 2) * |ξ|) : ℂ) * (wf.1 : ℝ → ℂ) ξ) =ᵐ[volume] fun ξ : ℝ ↦
        (1 / 2 : ℂ) * (Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
          (Complex.I * (ξ : ℂ) * (Real.exp (-|ξ|) : ℂ))) := by
      filter_upwards [hwfLp_coe] with ξ hξ; change _ * (wfLp : ℝ → ℂ) ξ = _
      rw [hξ]; dsimp only [wfFun]
      have hexp : (Real.exp (-(1 / 2) * |ξ|) : ℂ) * (Real.exp (-|ξ| / 2) : ℂ) =
          (Real.exp (-|ξ|) : ℂ) := by rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      calc Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * (Real.exp (-(1 / 2) * |ξ|) : ℂ) *
            (Complex.I * (ξ : ℂ) / 2 * (Real.exp (-|ξ| / 2) : ℂ))
          = (1 / 2 : ℂ) * (Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * (Complex.I * (ξ : ℂ) *
              ((Real.exp (-(1 / 2) * |ξ|) : ℂ) * (Real.exp (-|ξ| / 2) : ℂ)))) := by ring
        _ = _ := by rw [hexp]
    have hev : analyticFourierEval (1 / 2) wf.1 x = ((-2 * x / (1 + x ^ 2) ^ 2 : ℝ) : ℂ) := by
      rw [analyticFourierEval_apply, integral_congr_ae hcongr, MeasureTheory.integral_const_mul,
        hint_val]
      push_cast; ring
    rw [realAnalyticFourierEval_apply, hev, Complex.ofReal_re]
  have hf_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 1 / (1 + y ^ 2)) (-2 * x / (1 + x ^ 2) ^ 2) x :=
    fun x ↦ by
      have hden : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).fun_pow 2)).congr_deriv (by simp)
      exact ((hasDerivAt_const x (1 : ℝ)).fun_div hden (by positivity)).congr_deriv (by simp)
  exact exists_analytic_zero_beta_cauchy_sol α (1 / 2) (by norm_num) (fun x ↦ 1 / (1 + x ^ 2)) 0
    (fun x ↦ -2 * x / (1 + x ^ 2) ^ 2) 0 hf_deriv (fun x ↦ hasDerivAt_const x 0) wf 0 hwf_eval
    (fun _ ↦ by simp [realAnalyticFourierEval_apply, analyticFourierEval_apply])

end Papers.arxiv_2205_01055

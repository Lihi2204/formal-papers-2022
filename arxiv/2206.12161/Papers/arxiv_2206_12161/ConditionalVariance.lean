module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Xi Geng, "On the lack
   of Gaussian tail for rough line integrals along fractional Brownian paths", arXiv:2206.12161,
   https://arxiv.org/abs/2206.12161, DOI: https://doi.org/10.1007/s00440-023-01242-4. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.StochasticProcess.FbmCameronMartin
public import PaperLib.Probability.StochasticProcess.FbmSmallBall
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2206_12161.RoughLineIntegral
public import Papers.arxiv_2206_12161.SobolevFunctional

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2206_12161.HolderEmbedding
import Papers.arxiv_2206_12161.RoughLineConvergence

/-!
# Conditional Variance Representation and Gaussian Tail Reduction

Formalizes Section 3.1 (`\label{subsec:FracRepCV}`, `\label{lem:CVviaPLA}`,
`\label{prop:fSobRepCV}`) and Step 1 of Section 3.3 (`\label{eq:GauFctLower}`,
`\label{eq:TailIntegralSub}`) of Boedihardjo–Geng (`arXiv:2206.12161`), unconditionally under
standard Lean axioms.

## Main declarations

* `ae_integrable_sobolevVarFunctional_kernel`, `condExp_charFun_semiDiscreteRoughIntegral`,
  `condExp_charFun_roughLineIntegral`, `condExp_roughLineIntegral_eq_zero`,
  `condExp_sq_semiDiscreteRoughIntegral`, `condExp_sq_roughLineIntegral`,
  `condExp_sq_roughLineIntegral_eq_lim_semiDiscrete`,
  `condExp_sq_roughLineIntegral_eq_paleyWiener_sq`:
  conditional Gaussianity, conditional variance representation, and Paley–Wiener identity.
* `gaussianReal_abs_tail_lower`, `roughLineIntegral_tail_ge_condGaussian`,
  `roughLineIntegral_tail_ge_exp_condVar_tail`:
  Step 1 conditional-Gaussian tail lower bound.

## Source correspondence (`main.tex`)

* `\label{lem:CVviaPLA}`, `\label{eq:CVviaPLA}`, `\label{eq:ChF}`:
  `condExp_charFun_semiDiscreteRoughIntegral`, `condExp_charFun_roughLineIntegral`,
  `condExp_sq_roughLineIntegral_eq_lim_semiDiscrete`.
* `\label{prop:fSobRepCV}`, `\label{eq:RepCV}`, `\label{eq:CVWie}`:
  `ae_integrable_sobolevVarFunctional_kernel`, `condExp_roughLineIntegral_eq_zero`,
  `condExp_sq_semiDiscreteRoughIntegral`, `condExp_sq_roughLineIntegral`,
  `condExp_sq_roughLineIntegral_eq_paleyWiener_sq`.
* Section 3.3 Step 1 (`\label{eq:GauFctLower}`, `\label{eq:TailIntegralSub}`):
  `gaussianReal_abs_tail_lower`, `roughLineIntegral_tail_ge_condGaussian`,
  `roughLineIntegral_tail_ge_exp_condVar_tail`.

-/

public section

namespace Papers.arxiv_2206_12161

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped Topology NNReal ENNReal RealInnerProductSpace

/-! ### Section 1: Conditional Gaussianity, `lem:CVviaPLA`, and `prop:fSobRepCV` -/

section ConditionalVariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma measurable_liminf_ofReal_toReal {m₀ : MeasurableSpace Ω}
    {v : ℕ → Ω → ℝ} (hv : ∀ k, Measurable[m₀] (v k)) :
    Measurable[m₀] (fun ω ↦ (liminf (fun k ↦ ENNReal.ofReal (v k ω)) atTop).toReal) :=
  ENNReal.measurable_toReal.comp
    (Measurable.liminf fun k ↦ ENNReal.measurable_ofReal.comp (hv k))

private lemma liminf_ofReal_toReal_ae_eq {v : ℕ → Ω → ℝ} {w : Ω → ℝ}
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ v k ω) atTop (𝓝 (w ω)) ∧ 0 ≤ w ω) :
    (fun ω ↦ (liminf (fun k ↦ ENNReal.ofReal (v k ω)) atTop).toReal) =ᵐ[P] w := by
  filter_upwards [hlim] with ω ⟨ht, hnn⟩
  have hof : Tendsto (fun k ↦ ENNReal.ofReal (v k ω)) atTop (𝓝 (ENNReal.ofReal (w ω))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  rw [hof.liminf_eq, ENNReal.toReal_ofReal hnn]

private lemma ae_eq_condExp_of_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsProbabilityMeasure P] {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ mΩ)
    {f_seq g_seq : ℕ → Ω → E} {f g_m g : Ω → E}
    (hf_seq : ∀ k, Integrable (f_seq k) P)
    (hcond : ∀ k, P[f_seq k | m₀] =ᵐ[P] g_seq k)
    (hf : Integrable f P)
    (hg_m_sm : StronglyMeasurable[m₀] g_m)
    (hg_m_int : Integrable g_m P)
    (hg_eq : g_m =ᵐ[P] g)
    (hf_lim : ∀ s, MeasurableSet[m₀] s →
      Tendsto (fun k ↦ ∫ ω in s, f_seq k ω ∂P) atTop (𝓝 (∫ ω in s, f ω ∂P)))
    (hg_lim : ∀ s, MeasurableSet[m₀] s →
      Tendsto (fun k ↦ ∫ ω in s, g_seq k ω ∂P) atTop (𝓝 (∫ ω in s, g_m ω ∂P))) :
    P[f | m₀] =ᵐ[P] g := by
  have hmain : g_m =ᵐ[P] P[f | m₀] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm₀ hf
      (fun _ _ _ ↦ hg_m_int.integrableOn) (fun s hs _ ↦ ?_) hg_m_sm.aestronglyMeasurable
    have heq_k : ∀ k, ∫ ω in s, g_seq k ω ∂P = ∫ ω in s, f_seq k ω ∂P := fun k ↦ by
      rw [setIntegral_congr_ae (hm₀ s hs)
        ((hcond k).symm.mono fun ω hω _ ↦ hω), setIntegral_condExp hm₀ (hf_seq k) hs]
    exact tendsto_nhds_unique (hg_lim s hs) (by simpa only [heq_k] using hf_lim s hs)
  exact hmain.symm.trans hg_eq

private lemma tendsto_setIntegral_sq_of_L2 {s : Set Ω} {f_seq : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hfs : ∀ k, Integrable (fun ω ↦ (f_seq k ω) ^ 2) P)
    (hf : Integrable (fun ω ↦ (f ω) ^ 2) P)
    (hdiff_int : ∀ k, Integrable (fun ω ↦ |f_seq k ω - f ω| ^ 2) P)
    (hL2 : Tendsto (fun k ↦ ∫ ω, |f_seq k ω - f ω| ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ ω in s, (f_seq k ω) ^ 2 ∂P) atTop (𝓝 (∫ ω in s, (f ω) ^ 2 ∂P)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set B : ℝ := ∫ ω, (f ω) ^ 2 ∂P
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  set ε : ℝ := δ / (2 * (B + 1))
  have hε_pos : 0 < ε := by positivity
  have hεB : ε * B < δ / 2 := by
    calc ε * B < ε * (B + 1) := mul_lt_mul_of_pos_left (by linarith) hε_pos
      _ = δ / 2 := by dsimp only [ε]; field_simp
  have hfac_pos : 0 < 1 + ε⁻¹ := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hL2) ((δ / 2) / (1 + ε⁻¹)) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hsmall : ∫ ω, |f_seq k ω - f ω| ^ 2 ∂P < (δ / 2) / (1 + ε⁻¹) := by
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
    exact h1
  have hpt : ∀ ω : Ω, |(f_seq k ω) ^ 2 - (f ω) ^ 2| ≤
      (1 + ε⁻¹) * |f_seq k ω - f ω| ^ 2 + ε * (f ω) ^ 2 := fun ω ↦ by
    set a := f_seq k ω
    set b := f ω
    have h1 : |a ^ 2 - b ^ 2| = |a - b| * |a + b| := by
      rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
    have h2 : |a + b| ≤ |a - b| + 2 * |b| := by
      have : a + b = (a - b) + 2 * b := by ring
      rw [this]
      calc |(a - b) + 2 * b| ≤ |a - b| + |2 * b| := abs_add_le _ _
        _ = |a - b| + 2 * |b| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h3 : 2 * |a - b| * |b| ≤ ε⁻¹ * |a - b| ^ 2 + ε * |b| ^ 2 := by
      have hsq : 0 ≤ (|a - b| - ε * |b|) ^ 2 := sq_nonneg _
      have hmul : 2 * ε * |a - b| * |b| ≤ |a - b| ^ 2 + ε ^ 2 * |b| ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hε_pos.le)
      have hL : ε⁻¹ * (2 * ε * |a - b| * |b|) = 2 * |a - b| * |b| := by field_simp [hε_pos.ne']
      have hR : ε⁻¹ * (|a - b| ^ 2 + ε ^ 2 * |b| ^ 2) = ε⁻¹ * |a - b| ^ 2 + ε * |b| ^ 2 := by
        field_simp [hε_pos.ne']
      linarith
    have h4 : |a - b| * |a + b| ≤ |a - b| ^ 2 + 2 * |a - b| * |b| := by
      calc |a - b| * |a + b| ≤ |a - b| * (|a - b| + 2 * |b|) :=
            mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = |a - b| ^ 2 + 2 * |a - b| * |b| := by ring
    rw [h1]
    rw [sq_abs b] at h3
    linarith [h3, h4]
  rw [Real.dist_eq, ← integral_sub (hfs k).integrableOn hf.integrableOn]
  calc |∫ ω in s, ((f_seq k ω) ^ 2 - (f ω) ^ 2) ∂P|
      ≤ ∫ ω in s, |(f_seq k ω) ^ 2 - (f ω) ^ 2| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, |(f_seq k ω) ^ 2 - (f ω) ^ 2| ∂P :=
        setIntegral_le_integral ((hfs k).sub hf).abs (.of_forall fun _ ↦ abs_nonneg _)
    _ ≤ ∫ ω, ((1 + ε⁻¹) * |f_seq k ω - f ω| ^ 2 + ε * (f ω) ^ 2) ∂P :=
        integral_mono ((hfs k).sub hf).abs
          (((hdiff_int k).const_mul _).add (hf.const_mul _)) hpt
    _ = (1 + ε⁻¹) * (∫ ω, |f_seq k ω - f ω| ^ 2 ∂P) + ε * B := by
        rw [integral_add ((hdiff_int k).const_mul _) (hf.const_mul _),
          integral_const_mul, integral_const_mul]
    _ < (1 + ε⁻¹) * ((δ / 2) / (1 + ε⁻¹)) + δ / 2 :=
        add_lt_add (mul_lt_mul_of_pos_left hsmall hfac_pos) hεB
    _ = δ := by field_simp [hfac_pos.ne']; ring

private lemma ae_tendsto_norm_sq_dyadicStep_pli {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H)
    (hH1 : H < 1 / 2) {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (m : ℕ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n
          (cellAvgCoeff φ m n (fun t ↦ X t ω))‖ ^ 2) atTop
        (𝓝 (sobolevVarFunctional H φ (dyadicPLI m (fun t ↦ X t.toNNReal ω)))) ∧
      0 ≤ sobolevVarFunctional H φ (dyadicPLI m (fun t ↦ X t.toNNReal ω)) := by
  have hexp := auxExponents hH0 hH1
  filter_upwards [ae_goodPath hH0 hH1 hX] with ω ⟨_, hx, _⟩
  rw [← norm_sq_uPli hH0 hH1 hφ hM₀ hM₁ m hx]
  refine ⟨?_, sq_nonneg _⟩
  have hnorm : Tendsto (fun n ↦ ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n
        (cellAvgCoeff φ m n (fun t ↦ X t ω))‖) atTop
      (𝓝 ‖uPli hH0 hH1 hφ hM₀ hM₁ m hx‖) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set C₁ : ℝ := 3 * M₁ * Real.sqrt (3 * FbmSobolevSpace.dyadicApproxConst H (auxGamma H)) *
      holderSeminorm01 (auxGamma H) (fun t ↦ X t.toNNReal ω)
    have hpow : Tendsto (fun n : ℕ ↦ C₁ * (2 : ℝ) ^ (-(n : ℝ) * (auxGamma H + H - 1 / 2)))
        atTop (𝓝 0) := by
      have hEq : (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℝ) * (auxGamma H + H - 1 / 2))) =
          fun n : ℕ ↦ ((2 : ℝ) ^ (-(auxGamma H + H - 1 / 2))) ^ n := funext fun n ↦ by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _) n, ← Real.rpow_mul zero_le_two]; congr 1; ring
      have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℝ) * (auxGamma H + H - 1 / 2)))
          atTop (𝓝 0) := by
        rw [hEq]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_pos_of_pos two_pos _).le
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hexp.2.2.2.2.1]))
      simpa using h0.const_mul C₁
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpow
    exact (abs_norm_sub_norm_le _ _).trans
      (norm_dyadicStep_sub_uPli_le hH0 hH1 hφ hM₀ hM₁ m n (fun t ↦ X t ω) hx)
  exact hnorm.pow 2

private lemma ae_tendsto_norm_sq_dyadicStep_diag {H M₀ M₁ M₂ : ℝ} (hH0 : 1 / 4 < H)
    (hH1 : H < 1 / 2) {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂) :
    ∀ᵐ ω ∂P,
      Tendsto (fun m ↦ ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m
          (cellAvgCoeff φ m m (fun t ↦ X t ω))‖ ^ 2) atTop
        (𝓝 (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω))) ∧
      0 ≤ sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω) := by
  have hexp := auxExponents hH0 hH1
  filter_upwards [ae_goodPath hH0 hH1 hX] with ω ⟨hxc, hx, _⟩
  rw [← norm_sq_uPath hH0 hH1 hφ hM₀ hM₁ hxc hx]
  refine ⟨?_, sq_nonneg _⟩
  have hnorm : Tendsto (fun m ↦ ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m
        (cellAvgCoeff φ m m (fun t ↦ X t ω))‖) atTop
      (𝓝 ‖uPath hH0 hH1 hφ hM₀ hM₁ hxc hx‖) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set A₁ : ℝ := 3 * M₁ * Real.sqrt (3 * FbmSobolevSpace.dyadicApproxConst H (auxGamma H)) *
      holderSeminorm01 (auxGamma H) (fun t ↦ X t.toNNReal ω)
    set A₂ : ℝ := Real.sqrt (1 + H * (1 - 2 * H) /
        ((2 * auxBeta H + 2 * H - 1) * (2 * auxBeta H + 2 * H))) *
      (4 * M₁ + 20 * M₂) * (1 + holderSeminorm01 (auxGamma H) (fun t ↦ X t.toNNReal ω) ^ 2)
    have hpow1 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℝ) * (auxGamma H + H - 1 / 2)))
        atTop (𝓝 0) := by
      have hEq : (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℝ) * (auxGamma H + H - 1 / 2))) =
          fun m : ℕ ↦ ((2 : ℝ) ^ (-(auxGamma H + H - 1 / 2))) ^ m := funext fun m ↦ by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _) m, ← Real.rpow_mul zero_le_two]; congr 1; ring
      rw [hEq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_pos_of_pos two_pos _).le
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hexp.2.2.2.2.1]))
    have hpow2 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℝ) * (auxGamma H - auxBeta H)))
        atTop (𝓝 0) := by
      have hEq : (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℝ) * (auxGamma H - auxBeta H))) =
          fun m : ℕ ↦ ((2 : ℝ) ^ (-(auxGamma H - auxBeta H))) ^ m := funext fun m ↦ by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _) m, ← Real.rpow_mul zero_le_two]; congr 1; ring
      rw [hEq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_pos_of_pos two_pos _).le
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hexp.2.2.1]))
    have hrhs : Tendsto (fun m : ℕ ↦
        A₁ * (2 : ℝ) ^ (-(m : ℝ) * (auxGamma H + H - 1 / 2)) +
        A₂ * (2 : ℝ) ^ (-(m : ℝ) * (auxGamma H - auxBeta H))) atTop (𝓝 0) := by
      simpa using (hpow1.const_mul A₁).add (hpow2.const_mul A₂)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hrhs
    have h1 := norm_dyadicStep_sub_uPli_le hH0 hH1 hφ hM₀ hM₁ m m (fun t ↦ X t ω) hx
    have h2 := norm_uPli_sub_uPath_le hH0 hH1 hφ hM₀ hM₁ hM₂ m hxc hx
    have htri : ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m
          (cellAvgCoeff φ m m (fun t ↦ X t ω)) - uPath hH0 hH1 hφ hM₀ hM₁ hxc hx‖ ≤
        ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m
          (cellAvgCoeff φ m m (fun t ↦ X t ω)) - uPli hH0 hH1 hφ hM₀ hM₁ m hx‖ +
        ‖uPli hH0 hH1 hφ hM₀ hM₁ m hx - uPath hH0 hH1 hφ hM₀ hM₁ hxc hx‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le
        (FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m
          (cellAvgCoeff φ m m (fun t ↦ X t ω)) - uPli hH0 hH1 hφ hM₀ hM₁ m hx)
        (uPli hH0 hH1 hφ hM₀ hM₁ m hx - uPath hH0 hH1 hφ hM₀ hM₁ hxc hx)
    exact (abs_norm_sub_norm_le _ _).trans (htri.trans (add_le_add h1 h2))
  exact hnorm.pow 2

private lemma condExp_charFun_of_stepApprox {H M₀ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hM₀ : ∀ y, |φ y| ≤ M₀)
    (mk nk : ℕ → ℕ) {F V : Ω → ℝ} (θ : ℝ)
    (hF_ae : ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ dyadicBilinearIntegral φ X Y (mk k) (nk k) ω) atTop (𝓝 (F ω)))
    (hV_ae : ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 (nk k)
          (cellAvgCoeff φ (mk k) (nk k) (fun t ↦ X t ω))‖ ^ 2) atTop (𝓝 (V ω)) ∧ 0 ≤ V ω) :
    P[fun ω ↦ Complex.exp (((θ * F ω : ℝ) : ℂ) * Complex.I) |
        MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance] =ᵐ[P]
      fun ω ↦ Complex.exp (((-(θ ^ 2 / 2) * V ω : ℝ) : ℂ)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmX : MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance ≤ mΩ :=
    (Measurable.of_eval hXm).comap_le
  let v_seq : ℕ → Ω → ℝ := fun k ω ↦
    ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 (nk k)
      (cellAvgCoeff φ (mk k) (nk k) (fun t ↦ X t ω))‖ ^ 2
  have hv_m : ∀ k, Measurable[MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance]
      (v_seq k) := fun k ↦
    (measurable_norm_dyadicStep_cellAvg (pos_of_quarter_lt hH0) hH1 hφ hM₀
      (mk k) (nk k)).pow_const 2
  let v_lim : Ω → ℝ := fun ω ↦ (liminf (fun k ↦ ENNReal.ofReal (v_seq k ω)) atTop).toReal
  have hv_lim_m : Measurable[MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance] v_lim :=
    measurable_liminf_ofReal_toReal hv_m
  have hv_eq : v_lim =ᵐ[P] V := liminf_ofReal_toReal_ae_eq hV_ae
  let f_seq : ℕ → Ω → ℂ := fun k ω ↦
    Complex.exp (((θ * dyadicBilinearIntegral φ X Y (mk k) (nk k) ω : ℝ) : ℂ) * Complex.I)
  let f : Ω → ℂ := fun ω ↦ Complex.exp (((θ * F ω : ℝ) : ℂ) * Complex.I)
  let g_seq : ℕ → Ω → ℂ := fun k ω ↦ Complex.exp (((-(θ ^ 2 / 2) * v_seq k ω : ℝ) : ℂ))
  let g_m : Ω → ℂ := fun ω ↦ Complex.exp (((-(θ ^ 2 / 2) * v_lim ω : ℝ) : ℂ))
  have hf_m : ∀ k, Measurable (f_seq k) := fun k ↦
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul
        (measurable_dyadicBilinearIntegral hXm hYm hφ hM₀ (mk k) (nk k)))).mul measurable_const)
  have hf_int : ∀ k, Integrable (f_seq k) P := fun k ↦
    (integrable_const (1 : ℝ)).mono' (hf_m k).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        dsimp only [f_seq]; rw [Complex.norm_exp_ofReal_mul_I])
  have hf_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ f_seq k ω) atTop (𝓝 (f ω)) := by
    filter_upwards [hF_ae] with ω hω
    exact (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp (hω.const_mul θ)).mul tendsto_const_nhds)
  have hf_int_lim : Integrable f P :=
    (integrable_const (1 : ℝ)).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hf_m k).aestronglyMeasurable) hf_ae)
      (.of_forall fun ω ↦ by
        dsimp only [f]; rw [Complex.norm_exp_ofReal_mul_I])
  have hnorm_exp_le : ∀ r : ℝ, 0 ≤ r → ‖Complex.exp (((-(θ ^ 2 / 2) * r : ℝ) : ℂ))‖ ≤ 1 :=
    fun r hr ↦ by
      rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg θ])
  have hg_m_sm : StronglyMeasurable[MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance]
      g_m :=
    (Complex.continuous_exp.measurable.comp (Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul hv_lim_m))).stronglyMeasurable
  have hg_m_int : Integrable g_m P :=
    (integrable_const (1 : ℝ)).mono' (hg_m_sm.mono hmX).aestronglyMeasurable
      (.of_forall fun ω ↦ hnorm_exp_le _ ENNReal.toReal_nonneg)
  refine ae_eq_condExp_of_approx (g_seq := g_seq) hmX hf_int (fun k ↦ ?_) hf_int_lim hg_m_sm
    hg_m_int (hv_eq.mono fun ω hω ↦ by simp only [g_m, hω]) (fun s _ ↦ ?_) (fun s _ ↦ ?_)
  · have hc := condExp_charFun_dyadicStepSum (pos_of_quarter_lt hH0) hH1 hX hY hXm hYm hXY (nk k)
      (measurable_cellAvgCoeff hφ hM₀ (mk k) (nk k)) θ
    have hL : (fun ω ↦ Complex.exp (Complex.I * (θ : ℂ) *
        ((∑ j : Fin (2 ^ nk k), cellAvgCoeff φ (mk k) (nk k) (fun t ↦ X t ω) j *
          (Y ⟨((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ nk k, by positivity⟩ ω -
            Y ⟨(j.1 : ℝ) / (2 : ℝ) ^ nk k, by positivity⟩ ω) : ℝ) : ℂ))) = f_seq k := by
      funext ω; dsimp only [f_seq]
      rw [dyadicBilinearIntegral_def, cellAvgCoeff_def]; congr 1; push_cast; ring
    have hR : (fun ω ↦ Complex.exp (-(↑θ ^ 2 / 2 : ℂ) *
        (↑‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 (nk k)
          (cellAvgCoeff φ (mk k) (nk k) (fun t ↦ X t ω))‖ : ℂ) ^ 2)) = g_seq k := by
      funext ω; dsimp only [g_seq, v_seq]; congr 1; push_cast; ring
    simpa only [hL, hR] using hc
  · exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hf_m k).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ .of_forall fun ω ↦ by
        dsimp only [f_seq]; rw [Complex.norm_exp_ofReal_mul_I])
      (ae_restrict_of_ae hf_ae)
  · refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (Complex.continuous_exp.measurable.comp
        (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul ((hv_m k).mono hmX le_rfl)))).aestronglyMeasurable)
      (integrable_const _)
      (fun k ↦ .of_forall fun ω ↦ hnorm_exp_le _ (sq_nonneg _))
      (ae_restrict_of_ae ?_)
    filter_upwards [hV_ae, hv_eq] with ω ⟨ht, _⟩ heq
    dsimp only [g_seq, g_m]; rw [heq]
    exact (Complex.continuous_exp.tendsto _).comp
      ((Complex.continuous_ofReal.tendsto _).comp (ht.const_mul _))

private lemma condExp_sq_of_stepApprox {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (mk nk : ℕ → ℕ) {F V : Ω → ℝ}
    (hF_asm : AEStronglyMeasurable F P)
    (hF_int : Integrable (fun ω ↦ |F ω| ^ (2 : ℝ)) P)
    (hF_L2 : Tendsto (fun k ↦ ∫ ω,
      |dyadicBilinearIntegral φ X Y (mk k) (nk k) ω - F ω| ^ (2 : ℝ) ∂P) atTop (𝓝 0))
    (hV_ae : ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 (nk k)
          (cellAvgCoeff φ (mk k) (nk k) (fun t ↦ X t ω))‖ ^ 2) atTop (𝓝 (V ω)) ∧ 0 ≤ V ω) :
    P[fun ω ↦ (F ω) ^ 2 |
        MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance] =ᵐ[P] V := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmX : MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance ≤ mΩ :=
    (Measurable.of_eval hXm).comap_le
  have hexp := auxExponents hH0 hH1
  have hγ0 : 0 < (auxGammaNN hH0 : ℝ) := by rw [auxGammaNN_def]; exact hexp.2.2.2.2.2
  have hγH : (auxGammaNN hH0 : ℝ) < H := by rw [auxGammaNN_def]; exact hexp.2.2.2.1
  let v_seq : ℕ → Ω → ℝ := fun k ω ↦
    ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 (nk k)
      (cellAvgCoeff φ (mk k) (nk k) (fun t ↦ X t ω))‖ ^ 2
  have hv_m : ∀ k, Measurable[MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance]
      (v_seq k) := fun k ↦
    (measurable_norm_dyadicStep_cellAvg (pos_of_quarter_lt hH0) hH1 hφ.continuous hM₀
      (mk k) (nk k)).pow_const 2
  let v_lim : Ω → ℝ := fun ω ↦ (liminf (fun k ↦ ENNReal.ofReal (v_seq k ω)) atTop).toReal
  have hv_lim_m : Measurable[MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance] v_lim :=
    measurable_liminf_ofReal_toReal hv_m
  have hv_eq : v_lim =ᵐ[P] V := liminf_ofReal_toReal_ae_eq hV_ae
  obtain ⟨C, _, hC_le⟩ := norm_dyadicStep_cellAvg_uniform_le hH0 hH1 hφ hM₀ hM₁
  let dom : Ω → ℝ := fun ω ↦ (2 * C) ^ 2 * (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ 2)
  have hdom_int : Integrable dom P :=
    ((integrable_const (1 : ℝ)).add
      (by simpa only [Real.rpow_two] using
        hX.integrable_holderNorm01_rpow hγ0 hγH two_pos)).const_mul _
  have hv_dom : ∀ k, ∀ᵐ ω ∂P, ‖v_seq k ω‖ ≤ dom ω := fun k ↦ by
    filter_upwards [ae_goodPath hH0 hH1 hX] with ω ⟨_, hx, hN⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := hC_le (mk k) (nk k) (fun t ↦ X t ω) hx
    rw [hN] at h1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2 : (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal) ^ 2 ≤
        2 * (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ 2) := by
      nlinarith [sq_nonneg (1 - (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal)]
    calc v_seq k ω ≤ (C * (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal)) ^ 2 := hsq
      _ = C ^ 2 * (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal) ^ 2 := by ring
      _ ≤ C ^ 2 * (2 * (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg C)
      _ ≤ dom ω := by
          dsimp only [dom]
          nlinarith [sq_nonneg C, sq_nonneg (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal]
  have hv_lim_int : Integrable v_lim P := by
    refine hdom_int.mono' (hv_lim_m.mono hmX le_rfl).aestronglyMeasurable ?_
    filter_upwards [hV_ae, hv_eq, ae_all_iff.mpr hv_dom] with ω ⟨ht, _⟩ heq hdom_k
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    change v_lim ω ≤ dom ω
    rw [heq]
    exact le_of_tendsto ht (.of_forall fun k ↦ by
      have hk := hdom_k k
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hk
      exact hk)
  have hf_seq_int : ∀ k,
      Integrable (fun ω ↦ (dyadicBilinearIntegral φ X Y (mk k) (nk k) ω) ^ 2) P :=
    fun k ↦ by
      have h := (integral_abs_rpow_dyadicStepSum (pos_of_quarter_lt hH0) hH1 hX hY hXm hYm hXY
        (nk k) (measurable_cellAvgCoeff hφ.continuous hM₀ (mk k) (nk k)) two_pos
        (integrable_norm_rpow_dyadicStep_cellAvg hH0 hH1 hX hXm hφ hM₀ hM₁ (mk k) (nk k)
          two_pos)).1
      simpa only [dyadicBilinearIntegral_def, cellAvgCoeff_def, Real.rpow_two, sq_abs] using h
  have hf_int : Integrable (fun ω ↦ (F ω) ^ 2) P := by
    simpa only [Real.rpow_two, sq_abs] using hF_int
  have hdiff_int : ∀ k, Integrable
      (fun ω ↦ |dyadicBilinearIntegral φ X Y (mk k) (nk k) ω - F ω| ^ 2) P := fun k ↦ by
    have hm : AEStronglyMeasurable (dyadicBilinearIntegral φ X Y (mk k) (nk k)) P :=
      (measurable_dyadicBilinearIntegral hXm hYm hφ.continuous hM₀
        (mk k) (nk k)).aestronglyMeasurable
    have hasm : AEStronglyMeasurable
        (fun ω ↦ |dyadicBilinearIntegral φ X Y (mk k) (nk k) ω - F ω| ^ 2) P :=
      (continuous_pow 2 : Continuous fun x : ℝ ↦ x ^ 2).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable (hm.sub hF_asm))
    have hdom2 : Integrable
        (fun ω ↦ 2 * ((dyadicBilinearIntegral φ X Y (mk k) (nk k) ω) ^ 2 + (F ω) ^ 2)) P :=
      ((hf_seq_int k).add hf_int).const_mul (2 : ℝ)
    exact hdom2.mono' hasm (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_abs]
      nlinarith [sq_nonneg (dyadicBilinearIntegral φ X Y (mk k) (nk k) ω + F ω)])
  refine ae_eq_condExp_of_approx (g_seq := v_seq) hmX hf_seq_int (fun k ↦ ?_) hf_int
    hv_lim_m.stronglyMeasurable hv_lim_int hv_eq (fun s _ ↦ ?_) (fun s _ ↦ ?_)
  · have h := condExp_sq_dyadicStepSum (pos_of_quarter_lt hH0) hH1 hX hY hXm hYm hXY (nk k)
      (measurable_cellAvgCoeff hφ.continuous hM₀ (mk k) (nk k))
      (by simpa only [Real.rpow_two] using
        integrable_norm_rpow_dyadicStep_cellAvg hH0 hH1 hX hXm hφ hM₀ hM₁ (mk k) (nk k) two_pos)
    have hL : (fun ω ↦ (dyadicBilinearIntegral φ X Y (mk k) (nk k) ω) ^ 2) = fun ω ↦
        (∑ j : Fin (2 ^ nk k), cellAvgCoeff φ (mk k) (nk k) (fun t ↦ X t ω) j *
          (Y ⟨((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ nk k, by positivity⟩ ω -
            Y ⟨(j.1 : ℝ) / (2 : ℝ) ^ nk k, by positivity⟩ ω)) ^ 2 := by
      funext ω; rw [dyadicBilinearIntegral_def, cellAvgCoeff_def]
    rw [hL]; exact h
  · exact tendsto_setIntegral_sq_of_L2 hf_seq_int hf_int hdiff_int
      (by simpa only [Real.rpow_two] using hF_L2)
  · refine tendsto_integral_of_dominated_convergence dom
      (fun k ↦ ((hv_m k).mono hmX le_rfl).aestronglyMeasurable) hdom_int.integrableOn
      (fun k ↦ ae_restrict_of_ae (hv_dom k)) (ae_restrict_of_ae ?_)
    filter_upwards [hV_ae, hv_eq] with ω ⟨ht, _⟩ heq
    rwa [heq]

/-- Almost surely the Gagliardo double-integral kernel of `φ ∘ X` is integrable on `ℝ × ℝ`
(final statement of Proposition `\label{prop:fSobRepCV}`, `main.tex` line 375). -/
theorem ae_integrable_sobolevVarFunctional_kernel {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H)
    (hH1 : H < 1 / 2) {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁) :
    ∀ᵐ ω ∂P, Integrable
      (fun p : ℝ × ℝ ↦
        (Set.indicator (Set.Icc (0 : ℝ) 1) (fun t ↦ φ (X t.toNNReal ω)) p.1 -
          Set.indicator (Set.Icc (0 : ℝ) 1) (fun t ↦ φ (X t.toNNReal ω)) p.2) ^ 2 /
          |p.1 - p.2| ^ (2 - 2 * H))
      (volume : Measure (ℝ × ℝ)) := by
  filter_upwards [ae_goodPath hH0 hH1 hX] with ω ⟨hxc, hx, _⟩
  have hsp := ofHolder_path_specs hφ hM₀ hM₁ hxc hx
  exact integrable_sobolevVarFunctional_kernel_ofHolder (pos_of_quarter_lt hH0) hH1
    (auxExponents hH0 hH1).2.2.2.2.1 ((abs_nonneg _).trans (hM₀ 0))
    (mul_nonneg ((abs_nonneg _).trans (hM₁ 0)) (holderSeminorm01_nonneg _ _))
    hsp.1 hsp.2.1 hsp.2.2

/-- Conditional characteristic function of the semi-discretized rough line integral
`semiDiscreteRoughIntegral φ X Y m` given `X`. -/
theorem condExp_charFun_semiDiscreteRoughIntegral {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H)
    (hH1 : H < 1 / 2) {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (m : ℕ) (θ : ℝ) :
    P[fun ω ↦ Complex.exp (((θ * semiDiscreteRoughIntegral φ X Y m ω : ℝ) : ℂ) * Complex.I) |
        MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance] =ᵐ[P]
      fun ω ↦ Complex.exp (((-(θ ^ 2 / 2) *
        sobolevVarFunctional H φ (fun t ↦ dyadicPLI m (fun s ↦ X s.toNNReal ω) t) : ℝ) : ℂ)) :=
  condExp_charFun_of_stepApprox hH0 hH1 hX hY hXm hYm hXY hφ.continuous hM₀
    (fun _ ↦ m) id θ
    (tendsto_ae_dyadicBilinearIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ m)
    (ae_tendsto_norm_sq_dyadicStep_pli hH0 hH1 hX hφ hM₀ hM₁ m)

/-- Conditional characteristic function of the rough line integral `roughLineIntegral φ X Y`
given `X` (`\label{eq:ChF}` and conditional Gaussianity in Proposition `\label{prop:fSobRepCV}`). -/
theorem condExp_charFun_roughLineIntegral {H M₀ M₁ M₂ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂) (θ : ℝ) :
    P[fun ω ↦ Complex.exp (((θ * roughLineIntegral φ X Y ω : ℝ) : ℂ) * Complex.I) |
        MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance] =ᵐ[P]
      fun ω ↦ Complex.exp (((-(θ ^ 2 / 2) *
        sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω) : ℝ) : ℂ)) :=
  condExp_charFun_of_stepApprox hH0 hH1 hX hY hXm hYm hXY hφ.continuous hM₀
    (fun m ↦ m) (fun m ↦ m) θ
    (by simpa only [dyadicRoughLineIntegral_def] using
      tendsto_ae_dyadicRoughLineIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hM₂)
    (ae_tendsto_norm_sq_dyadicStep_diag hH0 hH1 hX hφ hM₀ hM₁ hM₂)

/-- Conditional mean zero of the rough line integral given `X`
(Proposition `\label{prop:fSobRepCV}`). -/
theorem condExp_roughLineIntegral_eq_zero {H M₀ M₁ M₂ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂) :
    P[roughLineIntegral φ X Y |
        MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance] =ᵐ[P] 0 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmX : MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance ≤ mΩ :=
    (Measurable.of_eval hXm).comap_le
  have hL1 := tendsto_Lp_dyadicRoughLineIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hM₂ le_rfl
  have hf_m : ∀ m, Measurable (dyadicRoughLineIntegral φ X Y m) := fun m ↦ by
    have : dyadicRoughLineIntegral φ X Y m = dyadicBilinearIntegral φ X Y m m :=
      funext (dyadicRoughLineIntegral_def φ X Y m)
    rw [this]; exact measurable_dyadicBilinearIntegral hXm hYm hφ.continuous hM₀ m m
  have hf_seq : ∀ m, Integrable (dyadicRoughLineIntegral φ X Y m) P := fun m ↦ by
    have h := (integral_abs_rpow_dyadicStepSum (pos_of_quarter_lt hH0) hH1 hX hY hXm hYm hXY m
      (measurable_cellAvgCoeff hφ.continuous hM₀ m m) zero_lt_one
      (integrable_norm_rpow_dyadicStep_cellAvg hH0 hH1 hX hXm hφ hM₀ hM₁ m m zero_lt_one)).1
    have h1 : Integrable (fun ω ↦ |dyadicRoughLineIntegral φ X Y m ω|) P := by
      simpa only [dyadicRoughLineIntegral_def, dyadicBilinearIntegral_def, cellAvgCoeff_def,
        Real.rpow_one] using h
    exact h1.mono' (hf_m m).aestronglyMeasurable
      (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
  have hf_asm : AEStronglyMeasurable (roughLineIntegral φ X Y) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hf_m m).aestronglyMeasurable)
      (tendsto_ae_dyadicRoughLineIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hM₂)
  have hf : Integrable (roughLineIntegral φ X Y) P :=
    (by simpa only [Real.rpow_one] using hL1.1 :
        Integrable (fun ω ↦ |roughLineIntegral φ X Y ω|) P).mono' hf_asm
      (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
  refine ae_eq_condExp_of_approx (g_seq := fun _ _ ↦ (0 : ℝ)) hmX hf_seq (fun m ↦ ?_) hf
    stronglyMeasurable_const (integrable_const (0 : ℝ)) EventuallyEq.rfl (fun s _ ↦ ?_)
    (fun s _ ↦ by simp)
  · have h := condExp_dyadicStepSum_eq_zero (pos_of_quarter_lt hH0) hH1 hX hY hXm hYm hXY m
      (measurable_cellAvgCoeff hφ.continuous hM₀ m m)
      (by simpa only [Real.rpow_one] using
        integrable_norm_rpow_dyadicStep_cellAvg hH0 hH1 hX hXm hφ hM₀ hM₁ m m zero_lt_one)
    have hfun : dyadicRoughLineIntegral φ X Y m = fun ω ↦
        ∑ j : Fin (2 ^ m), cellAvgCoeff φ m m (fun t ↦ X t ω) j *
          (Y ⟨((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m, by positivity⟩ ω -
            Y ⟨(j.1 : ℝ) / (2 : ℝ) ^ m, by positivity⟩ ω) := by
      funext ω; rw [dyadicRoughLineIntegral_def, dyadicBilinearIntegral_def, cellAvgCoeff_def]
    rw [hfun]; exact h
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa only [Real.rpow_one] using hL1.2)
    rw [Real.norm_eq_abs, ← integral_sub (hf_seq m).integrableOn hf.integrableOn]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_le_integral ((hf_seq m).sub hf).abs (.of_forall fun _ ↦ abs_nonneg _))

/-- Conditional variance of the semi-discretized rough line integral
`semiDiscreteRoughIntegral φ X Y m` given `X`. -/
theorem condExp_sq_semiDiscreteRoughIntegral {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (m : ℕ) :
    P[fun ω ↦ (semiDiscreteRoughIntegral φ X Y m ω) ^ 2 |
        MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance] =ᵐ[P]
      fun ω ↦ sobolevVarFunctional H φ (fun t ↦ dyadicPLI m (fun s ↦ X s.toNNReal ω) t) := by
  have hL2 := tendsto_Lp_dyadicBilinearIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ m
    (by norm_num : (1 : ℝ) ≤ 2)
  have hF_asm : AEStronglyMeasurable (semiDiscreteRoughIntegral φ X Y m) P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (measurable_dyadicBilinearIntegral hXm hYm hφ.continuous hM₀
        m n).aestronglyMeasurable)
      (tendsto_ae_dyadicBilinearIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ m)
  exact condExp_sq_of_stepApprox hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ (fun _ ↦ m) id
    hF_asm hL2.1 hL2.2 (ae_tendsto_norm_sq_dyadicStep_pli hH0 hH1 hX hφ hM₀ hM₁ m)

/-- **Proposition `\label{prop:fSobRepCV}` / `\label{eq:RepCV}`**: fractional Sobolev-norm
representation of the conditional variance of the rough line integral given `X`. -/
theorem condExp_sq_roughLineIntegral {H M₀ M₁ M₂ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂) :
    P[fun ω ↦ (roughLineIntegral φ X Y ω) ^ 2 |
        MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance] =ᵐ[P]
      fun ω ↦ sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω) := by
  have hL2 := tendsto_Lp_dyadicRoughLineIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hM₂
    (by norm_num : (1 : ℝ) ≤ 2)
  have hF_asm : AEStronglyMeasurable (roughLineIntegral φ X Y) P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ by
        have : dyadicRoughLineIntegral φ X Y m = dyadicBilinearIntegral φ X Y m m :=
          funext (dyadicRoughLineIntegral_def φ X Y m)
        rw [this]
        exact (measurable_dyadicBilinearIntegral hXm hYm hφ.continuous hM₀
          m m).aestronglyMeasurable)
      (tendsto_ae_dyadicRoughLineIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hM₂)
  exact condExp_sq_of_stepApprox hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁
    (fun m ↦ m) (fun m ↦ m) hF_asm hL2.1
    (by simpa only [dyadicRoughLineIntegral_def] using hL2.2)
    (ae_tendsto_norm_sq_dyadicStep_diag hH0 hH1 hX hφ hM₀ hM₁ hM₂)

/-- **Lemma `\label{lem:CVviaPLA}` / `\label{eq:CVviaPLA}`**: the conditional variance of the rough
line integral is the almost sure limit of the conditional variances of the semi-discretized
piecewise-linear approximations. -/
theorem condExp_sq_roughLineIntegral_eq_lim_semiDiscrete {H M₀ M₁ M₂ : ℝ} (hH0 : 1 / 4 < H)
    (hH1 : H < 1 / 2) {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂) :
    ∀ᵐ ω ∂P, Tendsto
      (fun m ↦ P[fun ω' ↦ (semiDiscreteRoughIntegral φ X Y m ω') ^ 2 |
        MeasurableSpace.comap (fun ω' (t : ℝ≥0) ↦ X t ω') inferInstance] ω) atTop
      (𝓝 (P[fun ω' ↦ (roughLineIntegral φ X Y ω') ^ 2 |
        MeasurableSpace.comap (fun ω' (t : ℝ≥0) ↦ X t ω') inferInstance] ω)) := by
  have hexp := auxExponents hH0 hH1
  have hsemi : ∀ᵐ ω ∂P, ∀ m : ℕ,
      P[fun ω' ↦ (semiDiscreteRoughIntegral φ X Y m ω') ^ 2 |
        MeasurableSpace.comap (fun ω' (t : ℝ≥0) ↦ X t ω') inferInstance] ω =
      sobolevVarFunctional H φ (fun t ↦ dyadicPLI m (fun s ↦ X s.toNNReal ω) t) :=
    ae_all_iff.mpr fun m ↦
      condExp_sq_semiDiscreteRoughIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ m
  filter_upwards [ae_goodPath hH0 hH1 hX, hsemi,
      condExp_sq_roughLineIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hM₂] with
    ω ⟨hxc, hx, _⟩ hsm hlim
  simp_rw [hsm, hlim, ← norm_sq_uPli hH0 hH1 hφ hM₀ hM₁ _ hx,
    ← norm_sq_uPath hH0 hH1 hφ hM₀ hM₁ hxc hx]
  have hnorm : Tendsto (fun m ↦ ‖uPli hH0 hH1 hφ hM₀ hM₁ m hx‖) atTop
      (𝓝 ‖uPath hH0 hH1 hφ hM₀ hM₁ hxc hx‖) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set A₂ : ℝ := Real.sqrt (1 + H * (1 - 2 * H) /
        ((2 * auxBeta H + 2 * H - 1) * (2 * auxBeta H + 2 * H))) *
      (4 * M₁ + 20 * M₂) * (1 + holderSeminorm01 (auxGamma H) (fun t ↦ X t.toNNReal ω) ^ 2)
    have hpow : Tendsto (fun m : ℕ ↦ A₂ * (2 : ℝ) ^ (-(m : ℝ) * (auxGamma H - auxBeta H)))
        atTop (𝓝 0) := by
      have hEq : (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℝ) * (auxGamma H - auxBeta H))) =
          fun m : ℕ ↦ ((2 : ℝ) ^ (-(auxGamma H - auxBeta H))) ^ m := funext fun m ↦ by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _) m, ← Real.rpow_mul zero_le_two]; congr 1; ring
      have h0 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℝ) * (auxGamma H - auxBeta H)))
          atTop (𝓝 0) := by
        rw [hEq]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_pos_of_pos two_pos _).le
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hexp.2.2.1]))
      simpa using h0.const_mul A₂
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hpow
    exact (abs_norm_sub_norm_le _ _).trans (norm_uPli_sub_uPath_le hH0 hH1 hφ hM₀ hM₁ hM₂ m hxc hx)
  exact hnorm.pow 2

/-- **Equation `\label{eq:CVWie}`**: almost surely, the conditional variance of the rough line
integral given `X` equals the second moment of the Paley–Wiener integral of `φ ∘ X` against `Y`. -/
theorem condExp_sq_roughLineIntegral_eq_paleyWiener_sq {H M₀ M₁ M₂ : ℝ} (hH0 : 1 / 4 < H)
    (hH1 : H < 1 / 2) {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂) :
    ∀ᵐ ω ∂P, ∃ u : FbmSobolevSpace H (lt_trans (by norm_num) hH0) hH1,
      (u.toLp =ᵐ[volume] Set.indicator (Set.Icc (0 : ℝ) 1) (fun t ↦ φ (X t.toNNReal ω))) ∧
      P[fun ω' ↦ (roughLineIntegral φ X Y ω') ^ 2 |
          MeasurableSpace.comap (fun ω' (t : ℝ≥0) ↦ X t ω') inferInstance] ω =
        ∫ ω', (fbmPaleyWiener (lt_trans (by norm_num) hH0) hH1 hY u ω') ^ 2 ∂P := by
  filter_upwards [ae_goodPath hH0 hH1 hX,
      condExp_sq_roughLineIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hM₂] with
    ω ⟨hxc, hx, _⟩ hcv
  refine ⟨uPath hH0 hH1 hφ hM₀ hM₁ hxc hx, ?_, ?_⟩
  · rw [uPath_def]; exact FbmSobolevSpace.ofHolder_toLp_ae ..
  · have hpw : ∫ ω', (fbmPaleyWiener (lt_trans (by norm_num) hH0) hH1 hY
          (uPath hH0 hH1 hφ hM₀ hM₁ hxc hx) ω') ^ 2 ∂P =
        ‖uPath hH0 hH1 hφ hM₀ hM₁ hxc hx‖ ^ 2 := by
      have hsq : (fun ω' ↦ (fbmPaleyWiener (lt_trans (by norm_num) hH0) hH1 hY
            (uPath hH0 hH1 hφ hM₀ hM₁ hxc hx) ω') ^ 2) =
          fun ω' ↦ fbmPaleyWiener (lt_trans (by norm_num) hH0) hH1 hY
            (uPath hH0 hH1 hφ hM₀ hM₁ hxc hx) ω' *
          fbmPaleyWiener (lt_trans (by norm_num) hH0) hH1 hY
            (uPath hH0 hH1 hφ hM₀ hM₁ hxc hx) ω' := funext fun _ ↦ sq _
      rw [hsq, integral_fbmPaleyWiener_mul, real_inner_self_eq_norm_sq]
    rw [hpw, norm_sq_uPath, hcv]

end ConditionalVariance

/-! ### Section 2: Step 1 Gaussian tail reduction (`eq:GauFctLower`, `eq:TailIntegralSub`) -/

section GaussianTailReduction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Equation `\label{eq:GauFctLower}`**: elementary lower bound on the two-sided tail of a
standard normal random variable: `P(|Z| > r) ≥ C₁ * exp(-C₂ * r²)` for all `r > 0`. -/
theorem gaussianReal_abs_tail_lower :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ r : ℝ, 0 < r →
      C₁ * Real.exp (-C₂ * r ^ 2) ≤ (gaussianReal 0 1).real {z : ℝ | r < |z|} := by
  set C₁ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁, 1, one_pos, fun r hr ↦ ?_⟩
  have hsub : Set.Ioc r (r + 1) ⊆ {z : ℝ | r < |z|} := fun z hz ↦ by
    change r < |z|
    rw [abs_of_pos (hr.trans hz.1)]
    exact hz.1
  have hmono : (gaussianReal 0 1).real (Set.Ioc r (r + 1)) ≤
      (gaussianReal 0 1).real {z : ℝ | r < |z|} :=
    measureReal_mono hsub (measure_ne_top _ _)
  refine le_trans ?_ hmono
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioc r (r + 1)),
    ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ioc fun z _ ↦ gaussianPDFReal_nonneg _ _ _)]
  have hpt : ∀ z ∈ Set.Ioc r (r + 1),
      C₁ * Real.exp (-1 * r ^ 2) ≤ gaussianPDFReal 0 1 z := fun z hz ↦ by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsq : z ^ 2 ≤ 2 * r ^ 2 + 2 := by
      have hz0 : 0 ≤ z := (hr.trans hz.1).le
      have h1 : z ^ 2 ≤ (r + 1) ^ 2 := pow_le_pow_left₀ hz0 hz.2 2
      nlinarith [sq_nonneg (r - 1)]
    have hexp_le : -1 + -1 * r ^ 2 ≤ -(z ^ 2) / 2 := by linarith
    calc C₁ * Real.exp (-1 * r ^ 2)
        = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-1) * Real.exp (-1 * r ^ 2)) := by
          dsimp only [C₁]; ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1 + -1 * r ^ 2) := by
          rw [← Real.exp_add]
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
  have hint_const : IntegrableOn (fun _ : ℝ ↦ C₁ * Real.exp (-1 * r ^ 2))
      (Set.Ioc r (r + 1)) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  calc C₁ * Real.exp (-1 * r ^ 2)
      = ∫ _ in Set.Ioc r (r + 1), (C₁ * Real.exp (-1 * r ^ 2)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), show r + 1 - r = 1 by ring, one_mul]
    _ ≤ ∫ z in Set.Ioc r (r + 1), gaussianPDFReal 0 1 z :=
        setIntegral_mono_on hint_const (integrable_gaussianPDFReal 0 1).integrableOn
          measurableSet_Ioc hpt

private lemma integral_gaussianReal_scale {f : ℝ → ℝ} (hf : Continuous f) (σ : ℝ) :
    ∫ z : ℝ, f z ∂gaussianReal 0 (σ ^ 2).toNNReal =
      ∫ z : ℝ, f (σ * z) ∂gaussianReal 0 1 := by
  have hmap : gaussianReal 0 (σ ^ 2).toNNReal = (gaussianReal 0 1).map (σ * ·) := by
    rw [gaussianReal_map_const_mul σ]
    congr 1
    · ring
    · ext; simp [Real.coe_toNNReal _ (sq_nonneg σ)]
  rw [hmap, integral_map (by fun_prop) hf.aestronglyMeasurable]

private lemma aestronglyMeasurable_condGaussian_tail {H M₀ M₁ M₂ : ℝ} (hH0 : 1 / 4 < H)
    (hH1 : H < 1 / 2) {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂) (lam : ℝ) :
    AEStronglyMeasurable (fun ω ↦
      (gaussianReal 0 1).real
        {z : ℝ | lam < Real.sqrt (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)) * |z|}) P := by
  let fk : ℕ → ℝ → ℝ := fun k z ↦ max 0 (min 1 (((k : ℝ) + 1) * (|z| - lam)))
  have hfk_cont : ∀ k, Continuous (fk k) := fun k ↦ by dsimp only [fk]; fun_prop
  have hfk_bdd : ∀ k z, |fk k z| ≤ 1 := fun k z ↦ by
    have h0 : 0 ≤ fk k z := le_max_left _ _
    have h1 : fk k z ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [abs_of_nonneg h0]; exact h1
  have hinner_cont : ∀ k, Continuous (fun σ : ℝ ↦ ∫ z : ℝ, fk k (σ * z) ∂gaussianReal 0 1) :=
    fun k ↦ by
      rw [continuous_iff_seqContinuous]
      intro u v huv
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ ((hfk_cont k).comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        (integrable_const _)
        (fun n ↦ .of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hfk_bdd k _)
        (.of_forall fun z ↦ ((hfk_cont k).tendsto _).comp (huv.mul_const z))
  have hsqrt_asm : AEStronglyMeasurable
      (fun ω ↦ Real.sqrt (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω))) P := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ ((measurable_norm_dyadicStep_cellAvg (pos_of_quarter_lt hH0) hH1 hφ.continuous
        hM₀ m m).mono (Measurable.of_eval hXm).comap_le le_rfl).aestronglyMeasurable) ?_
    filter_upwards [ae_tendsto_norm_sq_dyadicStep_diag hH0 hH1 hX hφ hM₀ hM₁ hM₂] with ω ⟨ht, _⟩
    have h1 := (Real.continuous_sqrt.tendsto _).comp ht
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h1
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ (hinner_cont k).comp_aestronglyMeasurable hsqrt_asm) (.of_forall fun ω ↦ ?_)
  set σ : ℝ := Real.sqrt (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω))
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
  have hset_m : MeasurableSet {z : ℝ | lam < σ * |z|} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_abs) |>.measurableSet
  have hlim : Tendsto (fun k ↦ ∫ z : ℝ, fk k (σ * z) ∂gaussianReal 0 1) atTop
      (𝓝 (∫ z : ℝ, Set.indicator {z : ℝ | lam < σ * |z|} 1 z ∂gaussianReal 0 1)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ ((hfk_cont k).comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (integrable_const _)
      (fun k ↦ .of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hfk_bdd k _)
      (.of_forall fun z ↦ ?_)
    have habs : |σ * z| = σ * |z| := by rw [abs_mul, abs_of_nonneg hσ_nn]
    by_cases hz : lam < σ * |z|
    · rw [Set.indicator_of_mem (show z ∈ {z : ℝ | lam < σ * |z|} from hz), Pi.one_apply]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (σ * |z| - lam))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      have hpos : 0 < σ * |z| - lam := sub_pos.mpr hz
      have hge1 : 1 ≤ ((k : ℝ) + 1) * (|σ * z| - lam) := by
        rw [habs]
        have hkN : 1 / (σ * |z| - lam) < (k : ℝ) + 1 :=
          lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
        have hmul := mul_lt_mul_of_pos_right hkN hpos
        rw [div_mul_cancel₀ _ hpos.ne'] at hmul
        exact hmul.le
      simp only [fk, min_eq_left hge1, max_eq_right zero_le_one]
    · rw [Set.indicator_of_notMem (show z ∉ {z : ℝ | lam < σ * |z|} from hz)]
      refine tendsto_const_nhds.congr fun k ↦ ?_
      have hle0 : ((k : ℝ) + 1) * (|σ * z| - lam) ≤ 0 := by
        rw [habs]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      simp only [fk, min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
  simpa only [integral_indicator_one hset_m] using hlim

/-- Conditional-Gaussian tail lower bound (Section 3.3, Step 1): for every `lam > 0`,
`∫ ω, (gaussianReal 0 1).real {z | lam < √(I(X ω)) * |z|} ∂P ≤ P.real {ω | lam < |∫ φ(X) dY|}`. -/
theorem roughLineIntegral_tail_ge_condGaussian {H M₀ M₁ M₂ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂) {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, (gaussianReal 0 1).real
        {z : ℝ | lam < Real.sqrt (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)) * |z|} ∂P ≤
      P.real {ω | lam < |roughLineIntegral φ X Y ω|} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let _ := hlam
  let fk : ℕ → ℝ → ℝ := fun k z ↦ max 0 (min 1 (((k : ℝ) + 1) * (|z| - lam)))
  have hfk_cont : ∀ k, Continuous (fk k) := fun k ↦ by dsimp only [fk]; fun_prop
  have hfk_nn : ∀ k z, 0 ≤ fk k z := fun k z ↦ le_max_left _ _
  have hfk_le1 : ∀ k z, fk k z ≤ 1 := fun k z ↦ max_le zero_le_one (min_le_left _ _)
  have hfk_bdd : ∀ k z, ‖fk k z‖ ≤ 1 := fun k z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hfk_nn k z)]; exact hfk_le1 k z
  have hfk_le_ind : ∀ k z, fk k z ≤ Set.indicator {z : ℝ | lam < |z|} 1 z := fun k z ↦ by
    by_cases hz : lam < |z|
    · rw [Set.indicator_of_mem (show z ∈ {z : ℝ | lam < |z|} from hz), Pi.one_apply]
      exact hfk_le1 k z
    · rw [Set.indicator_of_notMem (show z ∉ {z : ℝ | lam < |z|} from hz)]
      have hle0 : ((k : ℝ) + 1) * (|z| - lam) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      simp only [fk, min_eq_right (hle0.trans zero_le_one), max_eq_left hle0, le_rfl]
  have hinner_cont : ∀ k, Continuous (fun σ : ℝ ↦ ∫ z : ℝ, fk k (σ * z) ∂gaussianReal 0 1) :=
    fun k ↦ by
      rw [continuous_iff_seqContinuous]
      intro u v huv
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ ((hfk_cont k).comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ .of_forall fun z ↦ hfk_bdd k _)
        (.of_forall fun z ↦ ((hfk_cont k).tendsto _).comp (huv.mul_const z))
  have hinner_bdd : ∀ k σ, ‖∫ z : ℝ, fk k (σ * z) ∂gaussianReal 0 1‖ ≤ 1 := fun k σ ↦ by
    calc ‖∫ z : ℝ, fk k (σ * z) ∂gaussianReal 0 1‖
        ≤ ∫ z : ℝ, ‖fk k (σ * z)‖ ∂gaussianReal 0 1 := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
          integral_mono
            ((integrable_const (1 : ℝ)).mono'
              ((hfk_cont k).comp (continuous_const.mul continuous_id)).norm.aestronglyMeasurable
              (.of_forall fun z ↦ by simpa [norm_norm] using hfk_bdd k (σ * z)))
            (integrable_const 1) (fun z ↦ hfk_bdd k (σ * z))
      _ = 1 := by simp
  have hD_m : ∀ m, Measurable (dyadicRoughLineIntegral φ X Y m) := fun m ↦ by
    have : dyadicRoughLineIntegral φ X Y m = dyadicBilinearIntegral φ X Y m m :=
      funext (dyadicRoughLineIntegral_def φ X Y m)
    rw [this]; exact measurable_dyadicBilinearIntegral hXm hYm hφ.continuous hM₀ m m
  have hI_ae := tendsto_ae_dyadicRoughLineIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hM₂
  have hI_aem : AEMeasurable (roughLineIntegral φ X Y) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun m ↦ (hD_m m).aemeasurable) hI_ae
  have hsqrt_ae : ∀ᵐ ω ∂P,
      Tendsto (fun m ↦ ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m
          (cellAvgCoeff φ m m (fun t ↦ X t ω))‖) atTop
        (𝓝 (Real.sqrt (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)))) := by
    filter_upwards [ae_tendsto_norm_sq_dyadicStep_diag hH0 hH1 hX hφ hM₀ hM₁ hM₂] with ω ⟨ht, _⟩
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto _).comp ht
  have hsqrt_asm : AEStronglyMeasurable
      (fun ω ↦ Real.sqrt (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω))) P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ ((measurable_norm_dyadicStep_cellAvg (pos_of_quarter_lt hH0) hH1 hφ.continuous
        hM₀ m m).mono (Measurable.of_eval hXm).comap_le le_rfl).aestronglyMeasurable)
      hsqrt_ae
  have hk_le : ∀ k : ℕ,
      ∫ ω, (∫ z : ℝ, fk k
          (Real.sqrt (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)) * z)
          ∂gaussianReal 0 1) ∂P ≤
        P.real {ω | lam < |roughLineIntegral φ X Y ω|} := fun k ↦ by
    have hm_eq : ∀ m : ℕ,
        ∫ ω, fk k (dyadicRoughLineIntegral φ X Y m ω) ∂P =
          ∫ ω, (∫ z : ℝ, fk k (‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m
            (cellAvgCoeff φ m m (fun t ↦ X t ω))‖ * z) ∂gaussianReal 0 1) ∂P := fun m ↦ by
      have hint : Integrable (fun ω ↦ fk k (dyadicRoughLineIntegral φ X Y m ω)) P :=
        (integrable_const (1 : ℝ)).mono'
          ((hfk_cont k).measurable.comp (hD_m m)).aestronglyMeasurable
          (.of_forall fun ω ↦ hfk_bdd k _)
      have h := integral_comp_dyadicStepSum (pos_of_quarter_lt hH0) hH1 hX hY hXm hYm hXY m
        (measurable_cellAvgCoeff hφ.continuous hM₀ m m) (hfk_cont k).stronglyMeasurable
        (by simpa only [dyadicRoughLineIntegral_def, dyadicBilinearIntegral_def,
          cellAvgCoeff_def] using hint)
      have h1 : ∫ ω, fk k (dyadicRoughLineIntegral φ X Y m ω) ∂P =
          ∫ ω, (∫ z : ℝ, fk k z ∂gaussianReal 0
            (‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m
              (cellAvgCoeff φ m m (fun t ↦ X t ω))‖ ^ 2).toNNReal) ∂P := by
        simpa only [dyadicRoughLineIntegral_def, dyadicBilinearIntegral_def,
          cellAvgCoeff_def] using h
      rw [h1]
      exact integral_congr_ae (.of_forall fun ω ↦ integral_gaussianReal_scale (hfk_cont k) _)
    have hL_lim : Tendsto (fun m ↦ ∫ ω, fk k (dyadicRoughLineIntegral φ X Y m ω) ∂P) atTop
        (𝓝 (∫ ω, fk k (roughLineIntegral φ X Y ω) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ ((hfk_cont k).measurable.comp (hD_m m)).aestronglyMeasurable) (integrable_const _)
        (fun m ↦ .of_forall fun ω ↦ hfk_bdd k _) ?_
      filter_upwards [hI_ae] with ω hω
      exact ((hfk_cont k).tendsto _).comp hω
    have hR_lim : Tendsto (fun m ↦
        ∫ ω, (∫ z : ℝ, fk k (‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m
          (cellAvgCoeff φ m m (fun t ↦ X t ω))‖ * z) ∂gaussianReal 0 1) ∂P) atTop
        (𝓝 (∫ ω, (∫ z : ℝ, fk k
          (Real.sqrt (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)) * z)
          ∂gaussianReal 0 1) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ ((hinner_cont k).measurable.comp
          ((measurable_norm_dyadicStep_cellAvg (pos_of_quarter_lt hH0) hH1 hφ.continuous
            hM₀ m m).mono (Measurable.of_eval hXm).comap_le le_rfl)).aestronglyMeasurable)
        (integrable_const _) (fun m ↦ .of_forall fun ω ↦ hinner_bdd k _) ?_
      filter_upwards [hsqrt_ae] with ω hω
      exact ((hinner_cont k).tendsto _).comp hω
    have heq_lim : ∫ ω, (∫ z : ℝ, fk k
          (Real.sqrt (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)) * z)
          ∂gaussianReal 0 1) ∂P =
        ∫ ω, fk k (roughLineIntegral φ X Y ω) ∂P :=
      tendsto_nhds_unique hR_lim (by simpa only [hm_eq] using hL_lim)
    rw [heq_lim]
    let I' : Ω → ℝ := hI_aem.mk (roughLineIntegral φ X Y)
    have hI'_m : Measurable I' := hI_aem.measurable_mk
    have hI'_ae : roughLineIntegral φ X Y =ᵐ[P] I' := hI_aem.ae_eq_mk
    have hset_m : MeasurableSet {ω : Ω | lam < |I' ω|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hI'_m)
    have hset_ae : ({ω : Ω | lam < |roughLineIntegral φ X Y ω|} : Set Ω) =ᵐ[P]
        {ω : Ω | lam < |I' ω|} := by
      filter_upwards [hI'_ae] with ω hω
      simp [hω]
    rw [measureReal_congr hset_ae, ← integral_indicator_one hset_m]
    refine integral_mono_ae
      ((integrable_const (1 : ℝ)).mono'
        ((hfk_cont k).comp_aestronglyMeasurable hI_aem.aestronglyMeasurable)
        (.of_forall fun ω ↦ hfk_bdd k _))
      ((integrable_const (1 : ℝ)).indicator hset_m) ?_
    filter_upwards [hI'_ae] with ω hω
    rw [hω]
    exact hfk_le_ind k (I' ω)
  have hlim_k : Tendsto (fun k ↦
      ∫ ω, (∫ z : ℝ, fk k
        (Real.sqrt (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)) * z)
        ∂gaussianReal 0 1) ∂P) atTop
      (𝓝 (∫ ω, (gaussianReal 0 1).real
        {z : ℝ | lam < Real.sqrt (sobolevVarFunctional H φ
          (fun t ↦ X t.toNNReal ω)) * |z|} ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hinner_cont k).comp_aestronglyMeasurable hsqrt_asm) (integrable_const _)
      (fun k ↦ .of_forall fun ω ↦ hinner_bdd k _) (.of_forall fun ω ↦ ?_)
    set σ : ℝ := Real.sqrt (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω))
    have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
    have hset_m : MeasurableSet {z : ℝ | lam < σ * |z|} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_abs) |>.measurableSet
    have h1 : Tendsto (fun k ↦ ∫ z : ℝ, fk k (σ * z) ∂gaussianReal 0 1) atTop
        (𝓝 (∫ z : ℝ, Set.indicator {z : ℝ | lam < σ * |z|} 1 z ∂gaussianReal 0 1)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ ((hfk_cont k).comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        (integrable_const _) (fun k ↦ .of_forall fun z ↦ hfk_bdd k _) (.of_forall fun z ↦ ?_)
      have habs : |σ * z| = σ * |z| := by rw [abs_mul, abs_of_nonneg hσ_nn]
      by_cases hz : lam < σ * |z|
      · rw [Set.indicator_of_mem (show z ∈ {z : ℝ | lam < σ * |z|} from hz), Pi.one_apply]
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (σ * |z| - lam))
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
        have hpos : 0 < σ * |z| - lam := sub_pos.mpr hz
        have hge1 : 1 ≤ ((k : ℝ) + 1) * (|σ * z| - lam) := by
          rw [habs]
          have hkN : 1 / (σ * |z| - lam) < (k : ℝ) + 1 :=
            lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
          have hmul := mul_lt_mul_of_pos_right hkN hpos
          rw [div_mul_cancel₀ _ hpos.ne'] at hmul
          exact hmul.le
        simp only [fk, min_eq_left hge1, max_eq_right zero_le_one]
      · rw [Set.indicator_of_notMem (show z ∉ {z : ℝ | lam < σ * |z|} from hz)]
        refine tendsto_const_nhds.congr fun k ↦ ?_
        have hle0 : ((k : ℝ) + 1) * (|σ * z| - lam) ≤ 0 := by
          rw [habs]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        simp only [fk, min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
    simpa only [integral_indicator_one hset_m] using h1
  exact le_of_tendsto hlim_k (.of_forall hk_le)

/-- **Equation `\label{eq:TailIntegralSub}`**: Step 1 reduction of the tail probability of the rough
line integral to the tail probability of the conditional variance functional
`sobolevVarFunctional H φ X`. -/
theorem roughLineIntegral_tail_ge_exp_condVar_tail {H M₀ M₁ M₂ : ℝ} (hH0 : 1 / 4 < H)
    (hH1 : H < 1 / 2) {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ lam > 0, ∀ r > 0,
      C₁ * Real.exp (-C₂ * lam ^ 2 / r) *
        P.real {ω | r < sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)} ≤
        P.real {ω | lam < |roughLineIntegral φ X Y ω|} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨C₁, hC₁, C₂, hC₂, hgauss⟩ := gaussianReal_abs_tail_lower
  refine ⟨C₁, hC₁, C₂, hC₂, fun lam hlam r hr ↦ ?_⟩
  let v_seq : ℕ → Ω → ℝ := fun m ω ↦
    ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m
      (cellAvgCoeff φ m m (fun t ↦ X t ω))‖ ^ 2
  have hv_m : ∀ m, Measurable (v_seq m) := fun m ↦
    ((measurable_norm_dyadicStep_cellAvg (pos_of_quarter_lt hH0) hH1 hφ.continuous hM₀ m m).mono
      (Measurable.of_eval hXm).comap_le le_rfl).pow_const 2
  let v_lim : Ω → ℝ := fun ω ↦ (liminf (fun m ↦ ENNReal.ofReal (v_seq m ω)) atTop).toReal
  have hv_lim_m : Measurable v_lim := measurable_liminf_ofReal_toReal hv_m
  have hv_eq : v_lim =ᵐ[P] fun ω ↦ sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω) :=
    liminf_ofReal_toReal_ae_eq (ae_tendsto_norm_sq_dyadicStep_diag hH0 hH1 hX hφ hM₀ hM₁ hM₂)
  set A : Set Ω := {ω | r < v_lim ω}
  have hA_m : MeasurableSet A := measurableSet_lt measurable_const hv_lim_m
  have hA_ae : (A : Set Ω) =ᵐ[P]
      {ω | r < sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)} := by
    filter_upwards [hv_eq] with ω hω
    simp [A, hω]
  have htail_int : Integrable (fun ω ↦ (gaussianReal 0 1).real
      {z : ℝ | lam < Real.sqrt (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)) * |z|}) P := by
    refine (integrable_const (1 : ℝ)).mono'
      (aestronglyMeasurable_condGaussian_tail hH0 hH1 hX hXm hφ hM₀ hM₁ hM₂ lam)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hind_le : ∀ᵐ ω ∂P,
      A.indicator (fun _ ↦ C₁ * Real.exp (-C₂ * lam ^ 2 / r)) ω ≤
        (gaussianReal 0 1).real
          {z : ℝ | lam < Real.sqrt (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)) * |z|} := by
    filter_upwards [hv_eq] with ω hω
    by_cases hA : ω ∈ A
    · rw [Set.indicator_of_mem hA]
      have hI_gt : r < sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω) := by
        rw [← hω]; exact hA
      have hI_pos : 0 < sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω) := hr.trans hI_gt
      have hsq_pos : 0 < Real.sqrt (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)) :=
        Real.sqrt_pos.mpr hI_pos
      set q : ℝ := lam / Real.sqrt (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω))
      have hq_pos : 0 < q := div_pos hlam hsq_pos
      have hset_eq : {z : ℝ | q < |z|} =
          {z : ℝ | lam < Real.sqrt (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)) * |z|} := by
        ext z; simp only [Set.mem_ofPred_eq, q, div_lt_iff₀ hsq_pos, mul_comm]
      have hq_sq : q ^ 2 = lam ^ 2 / sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω) := by
        dsimp only [q]; rw [div_pow, Real.sq_sqrt hI_pos.le]
      have hexp_le : -C₂ * lam ^ 2 / r ≤ -C₂ * q ^ 2 := by
        rw [hq_sq]
        have hdiv : lam ^ 2 / sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω) ≤ lam ^ 2 / r :=
          div_le_div_of_nonneg_left (sq_nonneg lam) hr hI_gt.le
        have hmul := mul_le_mul_of_nonneg_left hdiv hC₂.le
        have hL : -C₂ * lam ^ 2 / r = -(C₂ * (lam ^ 2 / r)) := by ring
        have hR : -C₂ * (lam ^ 2 / sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)) =
            -(C₂ * (lam ^ 2 / sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω))) := by ring
        linarith
      calc C₁ * Real.exp (-C₂ * lam ^ 2 / r)
          ≤ C₁ * Real.exp (-C₂ * q ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC₁.le
        _ ≤ (gaussianReal 0 1).real {z : ℝ | q < |z|} := hgauss q hq_pos
        _ = (gaussianReal 0 1).real
              {z : ℝ | lam < Real.sqrt (sobolevVarFunctional H φ
                (fun t ↦ X t.toNNReal ω)) * |z|} := by
            rw [hset_eq]
    · rw [Set.indicator_of_notMem hA]; exact measureReal_nonneg
  calc C₁ * Real.exp (-C₂ * lam ^ 2 / r) *
          P.real {ω | r < sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)}
      = C₁ * Real.exp (-C₂ * lam ^ 2 / r) * P.real A := by rw [measureReal_congr hA_ae]
    _ = ∫ ω, A.indicator (fun _ ↦ C₁ * Real.exp (-C₂ * lam ^ 2 / r)) ω ∂P := by
        rw [integral_indicator_const _ hA_m, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, (gaussianReal 0 1).real
          {z : ℝ | lam < Real.sqrt (sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)) * |z|} ∂P :=
        integral_mono_ae ((integrable_const _).indicator hA_m) htail_int hind_le
    _ ≤ P.real {ω | lam < |roughLineIntegral φ X Y ω|} :=
        roughLineIntegral_tail_ge_condGaussian hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hM₂ hlam

end GaussianTailReduction

end Papers.arxiv_2206_12161

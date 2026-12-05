module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Yen-Chi Lee, Min-Hsiu Hsieh, "On the Capacity of Zero-Drift First Arrival Position Channels in
   Diffusive Molecular Communication", arXiv:2201.11383 (v1), https://arxiv.org/abs/2201.11383,
   DOI: https://doi.org/10.1109/ICC51166.2024.10622901. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.MultivariateT.Basic

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2201_11383.MultivariateCauchy
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Cauchy.Affine
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.MultivariateT.Marginal
import TauCeti.Probability.Distributions.StudentT.Basic

/-!
# Logarithmic Moment Identities for Univariate and Multivariate Cauchy Distributions

Formalization of the integrability and exact logarithmic moment formulas for univariate,
$p$-variate, and central isotropic bivariate Cauchy distributions from Yen-Chi Lee and
Min-Hsiu Hsieh, *On the Capacity of Zero-Drift First Arrival Position Channels in Diffusive
Molecular Communication* (`arXiv:2201.11383v1`, <https://arxiv.org/abs/2201.11383>).

## Main declarations

* `Papers.arxiv_2201_11383.integrable_log_one_add_quad_multivariateCauchy`,
  `Papers.arxiv_2201_11383.integral_log_one_add_quad_multivariateCauchy`: integrability and
  logarithmic moment identity `𝔼[log (1 + ⟪x, S⁻¹ x⟫)] = ψ((1 + p) / 2) - ψ(1 / 2)` for a
  central $p$-variate Cauchy vector with positive-definite scale matrix `S`.
* `Papers.arxiv_2201_11383.integrable_log_one_add_sq_cauchyMeasure`,
  `Papers.arxiv_2201_11383.integral_log_one_add_sq_cauchyMeasure`: scaled univariate Cauchy
  logarithmic moment `𝔼[log (1 + (X / γ)²)] = 2 log 2` for `X ~ Cauchy(0, γ)`.
* `Papers.arxiv_2201_11383.integrable_log_one_add_sq_cauchyMeasure_unscaled`,
  `Papers.arxiv_2201_11383.integral_log_one_add_sq_cauchyMeasure_unscaled`: unscaled univariate
  Cauchy logarithmic moment `𝔼[log (1 + X²)] = 2 log (1 + γ)` for `X ~ Cauchy(0, γ)`.
* `Papers.arxiv_2201_11383.integrable_log_one_add_norm_sq_bivariateIsoCauchy`,
  `Papers.arxiv_2201_11383.integral_log_one_add_norm_sq_bivariateIsoCauchy`: isotropic bivariate
  Cauchy logarithmic moment `𝔼[log (1 + ‖k⁻¹ • X‖²)] = 2` for `X ~ Cauchy₂(0, k² I₂)`.

## Source correspondence

`arXiv:2201.11383v1`:

* Section IV-B (`section-MR-B.tex`, Eqs. `(9)`–`(10)`, lines 4–11):
  `integrable_log_one_add_sq_cauchyMeasure`, `integral_log_one_add_sq_cauchyMeasure`,
  `integrable_log_one_add_sq_cauchyMeasure_unscaled`, and
  `integral_log_one_add_sq_cauchyMeasure_unscaled`.
* Section IV-C (`section-MR-C.tex`, Eq. `(15)`, lines 8–11):
  `integrable_log_one_add_norm_sq_bivariateIsoCauchy` and
  `integral_log_one_add_norm_sq_bivariateIsoCauchy`.
* Appendix A (`Appendix-A.tex`, ):
  `integrable_log_one_add_quad_multivariateCauchy` and
  `integral_log_one_add_quad_multivariateCauchy`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_11383

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Topology

private lemma posDef_smul_one_fin2 {γ : ℝ} (hγ : 0 < γ) :
    (γ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_pos hγ)

private lemma inner_inv_smul_one_fin2_eq_norm_sq {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, (γ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin x⟫ = ‖γ⁻¹ • x‖ ^ 2 := by
  have hinv : (γ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (γ ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ (sq_pos_of_pos hγ).ne', one_smul]
  rw [hinv, map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos hγ, mul_pow, inv_pow]

private lemma aestronglyMeasurable_log_comp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Measurable f) :
    AEStronglyMeasurable (fun x ↦ Real.log (f x)) μ :=
  (Real.measurable_log.comp hf).aestronglyMeasurable

private lemma cauchyMeasure_zero_eq_map_mul {γ : ℝ} (hγ : 0 < γ) :
    cauchyMeasure 0 (NNReal.mk γ hγ.le) = (cauchyMeasure 0 1).map (fun t : ℝ ↦ γ * t) := by
  have h := cauchyMeasure_map_affine 0 1 0 γ
  have hnn : ‖γ‖₊ * (1 : ℝ≥0) = NNReal.mk γ hγ.le := by
    ext
    simp [Real.norm_of_nonneg hγ.le]
  simpa only [zero_add, mul_zero, hnn] using h.symm

private lemma integrable_log_gammaMeasure_one {a : ℝ} (ha : 0 < a) :
    Integrable Real.log (gammaMeasure a 1) := by
  have hfc : LocallyIntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Ioi 0) :=
    ((Real.continuousOn_log.mono (subset_compl_singleton_iff.mpr self_notMem_Ioi)).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).locallyIntegrableOn
      measurableSet_Ioi
  have hexp_top : (fun t : ℝ ↦ Real.exp (-t)) =O[atTop] (· ^ (-(a + 2))) := by
    simpa only [neg_one_mul] using
      (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-(a + 2))).isBigO
  have hf_top : (fun t : ℝ ↦ Real.log t * Real.exp (-t)) =O[atTop] (· ^ (-(a + 1))) := by
    simpa only [smul_eq_mul] using
      isBigO_rpow_top_log_smul (by linarith : a + 1 < a + 2) hexp_top
  have hexp_tendsto :
      Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝 (Real.exp (-0))) :=
    ((Real.continuous_exp.comp continuous_neg).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have hexp_bot : (fun t : ℝ ↦ Real.exp (-t)) =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
    simpa only [neg_zero, Real.rpow_zero] using
      Asymptotics.isBigO_const_of_tendsto hexp_tendsto (by simp)
  have hf_bot : (fun t : ℝ ↦ Real.log t * Real.exp (-t)) =O[𝓝[>] 0] (· ^ (-(a / 2))) := by
    simpa only [smul_eq_mul] using isBigO_rpow_zero_log_smul (half_pos ha) hexp_bot
  have hint_Ioi := mellin_convergent_of_isBigO_scalar hfc hf_top
    (by linarith : a < a + 1) hf_bot (half_lt_self ha)
  have hint_mul :
      IntegrableOn (fun t : ℝ ↦ (Real.Gamma a)⁻¹ * (t ^ (a - 1) * (Real.log t * Real.exp (-t))))
        (Ioi 0) :=
    hint_Ioi.const_mul (Real.Gamma a)⁻¹
  rw [integrable_gammaMeasure_iff_integrableOn_Ioi ha zero_lt_one]
  refine hint_mul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [Real.one_rpow, one_div, one_mul, smul_eq_mul]
  ring

private lemma integral_log_gammaMeasure_one {a : ℝ} (ha : 0 < a) :
    ∫ t, Real.log t ∂gammaMeasure a 1 = Real.digamma a := by
  rw [integral_gammaMeasure_eq_integral_Ioi ha zero_lt_one]
  have hcongr : ∫ t in Ioi (0 : ℝ),
        (1 ^ a / Real.Gamma a * t ^ (a - 1) * Real.exp (-(1 * t))) • Real.log t =
      (Real.Gamma a)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * (Real.log t * Real.exp (-t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [Real.one_rpow, one_div, one_mul, smul_eq_mul]
    ring
  rw [hcongr, ← (Real.hasDerivAt_Gamma_of_pos ha).deriv, Real.digamma_def, logDeriv_apply,
    div_eq_inv_mul]

private lemma integrable_log_chiSquaredMeasure {k : ℝ} (hk : 0 < k) :
    Integrable Real.log (chiSquaredMeasure k) := by
  have hk2 : 0 < k / 2 := half_pos hk
  have _ := isProbabilityMeasure_gammaMeasure hk2 zero_lt_one
  have hmap : chiSquaredMeasure k = (gammaMeasure (k / 2) 1).map (2 * ·) := by
    rw [chiSquaredMeasure_eq_gammaMeasure hk, gammaMeasure_map_const_mul two_pos]
  rw [hmap, integrable_map_measure Real.measurable_log.aestronglyMeasurable (by fun_prop)]
  have hae : (fun t : ℝ ↦ Real.log (2 * t)) =ᵐ[gammaMeasure (k / 2) 1]
      fun t : ℝ ↦ Real.log 2 + Real.log t := by
    filter_upwards [ae_pos_gammaMeasure (k / 2) 1] with t ht
    exact Real.log_mul two_ne_zero ht.ne'
  exact ((integrable_const (Real.log 2)).add (integrable_log_gammaMeasure_one hk2)).congr hae.symm

private lemma integral_log_chiSquaredMeasure {k : ℝ} (hk : 0 < k) :
    ∫ w, Real.log w ∂chiSquaredMeasure k = Real.digamma (k / 2) + Real.log 2 := by
  have hk2 : 0 < k / 2 := half_pos hk
  have _ := isProbabilityMeasure_gammaMeasure hk2 zero_lt_one
  have hmap : chiSquaredMeasure k = (gammaMeasure (k / 2) 1).map (2 * ·) := by
    rw [chiSquaredMeasure_eq_gammaMeasure hk, gammaMeasure_map_const_mul two_pos]
  rw [hmap, integral_map (by fun_prop) Real.measurable_log.aestronglyMeasurable]
  have hae : (fun t : ℝ ↦ Real.log (2 * t)) =ᵐ[gammaMeasure (k / 2) 1]
      fun t : ℝ ↦ Real.log 2 + Real.log t := by
    filter_upwards [ae_pos_gammaMeasure (k / 2) 1] with t ht
    exact Real.log_mul two_ne_zero ht.ne'
  rw [integral_congr_ae hae, integral_add (integrable_const (Real.log 2))
    (integrable_log_gammaMeasure_one hk2), integral_const, probReal_univ, one_smul,
    integral_log_gammaMeasure_one hk2, add_comm]

private lemma sqrt_mul_inv_mul_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    CFC.sqrt S * S⁻¹ * CFC.sqrt S = 1 := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hdet : (CFC.sqrt S).det ≠ 0 := by
    intro h
    have hpos := hS.det_pos
    rw [← hsq, Matrix.det_mul, h, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hmul : CFC.sqrt S * (CFC.sqrt S * S⁻¹ * CFC.sqrt S) = CFC.sqrt S * 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hsq,
      Matrix.mul_nonsing_inv S hS.det_pos.ne'.isUnit, Matrix.one_mul, Matrix.mul_one]
  calc
    CFC.sqrt S * S⁻¹ * CFC.sqrt S
        = ((CFC.sqrt S)⁻¹ * CFC.sqrt S) * (CFC.sqrt S * S⁻¹ * CFC.sqrt S) := by
            rw [Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mul]
    _ = (CFC.sqrt S)⁻¹ * (CFC.sqrt S * (CFC.sqrt S * S⁻¹ * CFC.sqrt S)) := by
            simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt S)⁻¹ * (CFC.sqrt S * 1) := by rw [hmul]
    _ = 1 := by rw [Matrix.mul_one, Matrix.nonsing_inv_mul _ hdet.isUnit]

private lemma map_quad_multivariateCauchy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (multivariateTMeasure 0 S 1).map (fun x : EuclideanSpace ℝ ι ↦ ⟪x, S⁻¹.toEuclideanLin x⟫) =
      ((chiSquaredMeasure (Fintype.card ι)).prod (chiSquaredMeasure 1)).map
        (fun z : ℝ × ℝ ↦ z.1 / z.2) := by
  let p : ℝ := (Fintype.card ι : ℝ)
  have _ := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (Fintype.card ι))
  have _ := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let μ_pi : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let P₀ : Measure ((ι → ℝ) × ℝ) := μ_pi.prod (chiSquaredMeasure 1)
  let T : (ι → ℝ) → EuclideanSpace ℝ ι :=
    fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 y)
  have hT_meas : Measurable T := by fun_prop
  have hG : multivariateGaussian 0 S = μ_pi.map T := by
    rw [multivariateGaussian_zero_eq_map_stdGaussian_sqrt S, ← map_pi_eq_stdGaussian,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hq_meas : Measurable fun x : EuclideanSpace ℝ ι ↦ ⟪x, S⁻¹.toEuclideanLin x⟫ :=
    (continuous_id.inner S⁻¹.toEuclideanLin.continuous_of_finiteDimensional).measurable
  have hLHS :
      (multivariateTMeasure 0 S 1).map (fun x : EuclideanSpace ℝ ι ↦ ⟪x, S⁻¹.toEuclideanLin x⟫) =
        P₀.map (fun w : (ι → ℝ) × ℝ ↦
          ⟪0 + √(1 / w.2) • T w.1, S⁻¹.toEuclideanLin (0 + √(1 / w.2) • T w.1)⟫) := by
    rw [multivariateTMeasure_of_posSemidef 0 zero_lt_one hS.posSemidef, hG,
      ← Measure.map_id (μ := chiSquaredMeasure 1),
      Measure.map_prod_map _ _ hT_meas measurable_id,
      Measure.map_map (by fun_prop) (hT_meas.prodMap measurable_id),
      Measure.map_map hq_meas (by fun_prop)]
    rfl
  have hsq_pi : μ_pi.map (fun y : ι → ℝ ↦ ∑ i, y i ^ 2) = chiSquaredMeasure p := by
    simpa [μ_pi, p] using map_sum_sq_pi_gaussianReal (ι := ι) 1
  have hRHS :
      ((chiSquaredMeasure p).prod (chiSquaredMeasure 1)).map (fun z : ℝ × ℝ ↦ z.1 / z.2) =
        P₀.map (fun w : (ι → ℝ) × ℝ ↦ (∑ i, w.1 i ^ 2) / w.2) := by
    rw [← hsq_pi, ← Measure.map_id (μ := chiSquaredMeasure 1),
      Measure.map_prod_map _ _ (by fun_prop) measurable_id,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hLHS, hRHS]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_pos_chiSquaredMeasure zero_lt_one)] with w hw
  have hsqrt : √(1 / w.2) * √(1 / w.2) = 1 / w.2 :=
    Real.mul_self_sqrt (div_nonneg zero_le_one hw.le)
  have hinner_one :
      ⟪WithLp.toLp 2 w.1, (1 : Matrix ι ι ℝ).toEuclideanLin (WithLp.toLp 2 w.1)⟫ =
        ∑ i, w.1 i ^ 2 := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, sq]
  simp only [zero_add, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  rw [← mul_assoc, hsqrt,
    Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin S S⁻¹ (WithLp.toLp 2 w.1),
    sqrt_mul_inv_mul_sqrt hS, hinner_one, one_div_mul_eq_div]

private lemma integrable_log_add_sub_log_chiSquared {p : ℝ} (hp : 0 < p) :
    Integrable (fun z : ℝ × ℝ ↦ Real.log (z.1 + z.2))
      ((chiSquaredMeasure p).prod (chiSquaredMeasure 1)) ∧
    Integrable (fun z : ℝ × ℝ ↦ Real.log z.2)
      ((chiSquaredMeasure p).prod (chiSquaredMeasure 1)) ∧
    (fun z : ℝ × ℝ ↦ Real.log (1 + z.1 / z.2)) =ᵐ[(chiSquaredMeasure p).prod (chiSquaredMeasure 1)]
      fun z : ℝ × ℝ ↦ Real.log (z.1 + z.2) - Real.log z.2 := by
  have _ := isProbabilityMeasure_chiSquaredMeasure hp.le
  have _ := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let μ_prod : Measure (ℝ × ℝ) := (chiSquaredMeasure p).prod (chiSquaredMeasure 1)
  have hsum_int : Integrable (fun z : ℝ × ℝ ↦ Real.log (z.1 + z.2)) μ_prod := by
    change Integrable (Real.log ∘ fun z : ℝ × ℝ ↦ z.1 + z.2) μ_prod
    rw [← integrable_map_measure Real.measurable_log.aestronglyMeasurable (by fun_prop)]
    change Integrable Real.log (chiSquaredMeasure p ∗ chiSquaredMeasure 1)
    rw [chiSquaredMeasure_conv_chiSquaredMeasure hp.le zero_le_one]
    exact integrable_log_chiSquaredMeasure (by positivity)
  have hsnd_int : Integrable (fun z : ℝ × ℝ ↦ Real.log z.2) μ_prod := by
    simpa using (integrable_const (1 : ℝ)).mul_prod (integrable_log_chiSquaredMeasure zero_lt_one)
  have hae : (fun z : ℝ × ℝ ↦ Real.log (1 + z.1 / z.2)) =ᵐ[μ_prod]
      fun z : ℝ × ℝ ↦ Real.log (z.1 + z.2) - Real.log z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pos_chiSquaredMeasure hp),
      Measure.quasiMeasurePreserving_snd.ae (ae_pos_chiSquaredMeasure zero_lt_one)] with z hz1 hz2
    have hdiv : 1 + z.1 / z.2 = (z.1 + z.2) / z.2 := by
      field_simp [hz2.ne']
      ring
    rw [hdiv, Real.log_div (add_pos hz1 hz2).ne' hz2.ne']
  exact ⟨hsum_int, hsnd_int, hae⟩

/-- Integrability of `x ↦ log (1 + ⟪x, S⁻¹ x⟫)` under a central $p$-variate Cauchy distribution
with `p > 0` and positive-definite scale `S`. -/
theorem integrable_log_one_add_quad_multivariateCauchy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 0 < Fintype.card ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.log (1 + ⟪x, S⁻¹.toEuclideanLin x⟫))
      (multivariateTMeasure 0 S 1) := by
  let p : ℝ := (Fintype.card ι : ℝ)
  have hp : 0 < p := Nat.cast_pos.mpr hι
  let μ_prod : Measure (ℝ × ℝ) := (chiSquaredMeasure p).prod (chiSquaredMeasure 1)
  have hq_meas : AEMeasurable (fun x : EuclideanSpace ℝ ι ↦ ⟪x, S⁻¹.toEuclideanLin x⟫)
      (multivariateTMeasure 0 S 1) :=
    (continuous_id.inner S⁻¹.toEuclideanLin.continuous_of_finiteDimensional).measurable.aemeasurable
  have hcomp : (fun x : EuclideanSpace ℝ ι ↦ Real.log (1 + ⟪x, S⁻¹.toEuclideanLin x⟫)) =
      (fun y : ℝ ↦ Real.log (1 + y)) ∘ fun x ↦ ⟪x, S⁻¹.toEuclideanLin x⟫ := rfl
  rw [hcomp, ← integrable_map_measure (aestronglyMeasurable_log_comp (by fun_prop)) hq_meas,
    map_quad_multivariateCauchy hS,
    integrable_map_measure (aestronglyMeasurable_log_comp (by fun_prop)) (by fun_prop)]
  obtain ⟨hsum_int, hsnd_int, hae⟩ := integrable_log_add_sub_log_chiSquared hp
  exact (hsum_int.sub hsnd_int).congr hae.symm

/-- Logarithmic moment identity `𝔼[log (1 + ⟪x, S⁻¹ x⟫)] = ψ((1 + p) / 2) - ψ(1 / 2)` for a
central $p$-variate Cauchy distribution with `p > 0` and positive-definite scale `S`. -/
theorem integral_log_one_add_quad_multivariateCauchy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 0 < Fintype.card ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ x : EuclideanSpace ℝ ι, Real.log (1 + ⟪x, S⁻¹.toEuclideanLin x⟫)
      ∂multivariateTMeasure 0 S 1 =
      Real.digamma ((1 + (Fintype.card ι : ℝ)) / 2) - Real.digamma (1 / 2) := by
  let p : ℝ := (Fintype.card ι : ℝ)
  have hp : 0 < p := Nat.cast_pos.mpr hι
  have _ := isProbabilityMeasure_chiSquaredMeasure hp.le
  have _ := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let μ_prod : Measure (ℝ × ℝ) := (chiSquaredMeasure p).prod (chiSquaredMeasure 1)
  have hq_meas : AEMeasurable (fun x : EuclideanSpace ℝ ι ↦ ⟪x, S⁻¹.toEuclideanLin x⟫)
      (multivariateTMeasure 0 S 1) :=
    (continuous_id.inner S⁻¹.toEuclideanLin.continuous_of_finiteDimensional).measurable.aemeasurable
  rw [← integral_map (f := fun y : ℝ ↦ Real.log (1 + y)) hq_meas
      (aestronglyMeasurable_log_comp (by fun_prop)),
    map_quad_multivariateCauchy hS,
    integral_map (by fun_prop) (aestronglyMeasurable_log_comp (by fun_prop))]
  obtain ⟨hsum_int, hsnd_int, hae⟩ := integrable_log_add_sub_log_chiSquared hp
  have hsum_val : ∫ z : ℝ × ℝ, Real.log (z.1 + z.2) ∂μ_prod =
      Real.digamma ((p + 1) / 2) + Real.log 2 := by
    rw [← integral_map (f := Real.log) (by fun_prop) Real.measurable_log.aestronglyMeasurable]
    change ∫ w, Real.log w ∂(chiSquaredMeasure p ∗ chiSquaredMeasure 1) = _
    rw [chiSquaredMeasure_conv_chiSquaredMeasure hp.le zero_le_one,
      integral_log_chiSquaredMeasure (by positivity)]
  have hsnd_val : ∫ z : ℝ × ℝ, Real.log z.2 ∂μ_prod = Real.digamma (1 / 2) + Real.log 2 := by
    simpa [probReal_univ, integral_log_chiSquaredMeasure zero_lt_one] using
      integral_prod_mul (μ := chiSquaredMeasure p) (ν := chiSquaredMeasure 1)
        (fun _ : ℝ ↦ (1 : ℝ)) Real.log
  rw [integral_congr_ae hae, integral_sub hsum_int hsnd_int, hsum_val, hsnd_val,
    show (p + 1) / 2 = (1 + (Fintype.card ι : ℝ)) / 2 by dsimp only [p]; ring]
  ring

private lemma digamma_one_sub_digamma_one_half :
    Real.digamma 1 - Real.digamma (1 / 2) = 2 * Real.log 2 := by
  rw [Real.digamma_sub_digamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one]
  have hint_orig :=
    Real.integrableOn_exp_sub_exp_div_one_sub_exp_Ioi (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  have hcongr : ∀ t ∈ Ioi (0 : ℝ),
      (Real.exp (-(1 / 2) * t) - Real.exp (-1 * t)) / (1 - Real.exp (-t)) =
        Real.exp (-t / 2) / (1 + Real.exp (-t / 2)) := by
    intro t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    set x : ℝ := Real.exp (-t / 2)
    have hx_lt : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hne1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx_lt.ne'
    have hne2 : 1 + x ≠ 0 := by positivity
    have hhalf : Real.exp (-(1 / 2) * t) = x := by
      dsimp only [x]; congr 1; ring
    have h1 : Real.exp (-1 * t) = x * x := by
      dsimp only [x]; rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-t) = x * x := by
      dsimp only [x]; rw [← Real.exp_add]; congr 1; ring
    rw [hhalf, h1, h2, show 1 - x * x = (1 - x) * (1 + x) by ring]
    field_simp [hne1, hne2]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint_deriv : IntegrableOn (fun t : ℝ ↦ Real.exp (-t / 2) / (1 + Real.exp (-t / 2)))
      (Ioi 0) :=
    hint_orig.congr_fun hcongr measurableSet_Ioi
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-s / 2)))
        (Real.exp (-t / 2) / (1 + Real.exp (-t / 2))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) t := by
      convert (hasDerivAt_id' t).neg.div_const (2 : ℝ) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s / 2))
        (Real.exp (-t / 2) * (-(1 / 2))) t := by
      simpa using (h1.exp.const_add (1 : ℝ))
    have hpos : 0 < 1 + Real.exp (-t / 2) := by positivity
    convert (h2.log hpos.ne').const_mul (-2 : ℝ) using 1
    ring
  have hcont_zero :
      ContinuousWithinAt (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-s / 2))) (Ici 0) 0 := by
    have hc : Continuous (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-s / 2))) :=
      continuous_const.mul (Continuous.log (by fun_prop) fun s ↦ by positivity)
    exact hc.continuousAt.continuousWithinAt
  have htendsto_top :
      Tendsto (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-s / 2))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun s : ℝ ↦ -s / 2) atTop atBot := by
      have hhalf : Tendsto (fun s : ℝ ↦ s * (1 / 2 : ℝ)) atTop atTop :=
        Tendsto.atTop_mul_const (by norm_num) tendsto_id
      refine (tendsto_neg_atTop_atBot.comp hhalf).congr fun s ↦ ?_
      dsimp only [Function.comp_apply]
      ring
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-s / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have hlog : Tendsto (fun s : ℝ ↦ Real.log (1 + Real.exp (-s / 2))) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa using hexp.const_add (1 : ℝ))
      simpa [Function.comp_def, Real.log_one] using h
    simpa using hlog.const_mul (-2 : ℝ)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont_zero hderiv hint_deriv htendsto_top
  have hval0 : -2 * Real.log (1 + Real.exp (-(0 : ℝ) / 2)) = -2 * Real.log 2 := by norm_num
  linarith

private lemma digamma_three_halves_sub_digamma_one_half :
    Real.digamma (3 / 2) - Real.digamma (1 / 2) = 2 := by
  have hreg : ∀ m : ℕ, (1 / 2 : ℝ) ≠ -(m : ℝ) := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.digamma_apply_add_one hreg]
  ring

private lemma measurable_euclideanSpace_single_fin1 :
    Measurable (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
    (continuous_pi fun i ↦ ?_).measurable
  fin_cases i
  exact continuous_id

private lemma multivariateTMeasure_fin1_one :
    multivariateTMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 1 =
      (cauchyMeasure 0 1).map (EuclideanSpace.single 0) := by
  rw [multivariateTMeasure_eq_map_single 0 Matrix.PosSemidef.one 1, studentTMeasure_one]
  simp

private lemma inner_one_inv_single_fin1 (t : ℝ) :
    ⟪EuclideanSpace.single (0 : Fin 1) t,
      (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin (EuclideanSpace.single 0 t)⟫ = t ^ 2 := by
  have hinv : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  rw [hinv, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    EuclideanSpace.inner_single_left]
  simp [sq]

private lemma integrable_log_one_add_sq_standard_cauchy :
    Integrable (fun t : ℝ ↦ Real.log (1 + t ^ 2)) (cauchyMeasure 0 1) := by
  have hint := integrable_log_one_add_quad_multivariateCauchy
    (ι := Fin 1) (by simp) Matrix.PosDef.one
  rw [multivariateTMeasure_fin1_one,
    integrable_map_measure (aestronglyMeasurable_log_comp (by fun_prop))
      measurable_euclideanSpace_single_fin1.aemeasurable] at hint
  refine hint.congr (ae_of_all _ fun t ↦ ?_)
  simp only [Function.comp_apply, inner_one_inv_single_fin1]

private lemma integral_log_one_add_sq_standard_cauchy :
    ∫ t : ℝ, Real.log (1 + t ^ 2) ∂cauchyMeasure 0 1 = 2 * Real.log 2 := by
  have hval := integral_log_one_add_quad_multivariateCauchy
    (ι := Fin 1) (by simp) Matrix.PosDef.one
  rw [multivariateTMeasure_fin1_one,
    integral_map measurable_euclideanSpace_single_fin1.aemeasurable
      (aestronglyMeasurable_log_comp (by fun_prop))] at hval
  simp_rw [inner_one_inv_single_fin1] at hval
  rw [hval]
  simp only [Fintype.card_fin, Nat.cast_one]
  rw [show (1 + (1 : ℝ)) / 2 = 1 by norm_num, digamma_one_sub_digamma_one_half]

/-- Integrability of `x ↦ log (1 + (x / γ) ^ 2)` under `cauchyMeasure 0 γ` for `γ > 0`. -/
theorem integrable_log_one_add_sq_cauchyMeasure {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun x : ℝ ↦ Real.log (1 + (x / γ) ^ 2)) (cauchyMeasure 0 (NNReal.mk γ hγ.le)) := by
  rw [cauchyMeasure_zero_eq_map_mul hγ,
    integrable_map_measure (aestronglyMeasurable_log_comp (by fun_prop)) (by fun_prop)]
  refine integrable_log_one_add_sq_standard_cauchy.congr (ae_of_all _ fun t ↦ ?_)
  simp [Function.comp_apply, mul_div_cancel_left₀ t hγ.ne']

/-- Logarithmic moment identity `𝔼[log (1 + (X / γ) ^ 2)] = 2 log 2` for `X ~ Cauchy(0, γ)`
with `γ > 0`. -/
theorem integral_log_one_add_sq_cauchyMeasure {γ : ℝ} (hγ : 0 < γ) :
    ∫ x : ℝ, Real.log (1 + (x / γ) ^ 2) ∂cauchyMeasure 0 (NNReal.mk γ hγ.le) = 2 * Real.log 2 := by
  rw [cauchyMeasure_zero_eq_map_mul hγ,
    integral_map (by fun_prop) (aestronglyMeasurable_log_comp (by fun_prop))]
  have hcongr : ∫ t : ℝ, Real.log (1 + (γ * t / γ) ^ 2) ∂cauchyMeasure 0 1 =
      ∫ t : ℝ, Real.log (1 + t ^ 2) ∂cauchyMeasure 0 1 := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp [mul_div_cancel_left₀ t hγ.ne']
  rw [hcongr, integral_log_one_add_sq_standard_cauchy]

/-- Integrability of `x ↦ log (1 + x ^ 2)` under `cauchyMeasure 0 γ` for `γ > 0`. -/
theorem integrable_log_one_add_sq_cauchyMeasure_unscaled {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) (cauchyMeasure 0 (NNReal.mk γ hγ.le)) := by
  let γ' : ℝ≥0 := NNReal.mk γ hγ.le
  have hγ_ne : γ' ≠ 0 := fun h ↦ hγ.ne' (congrArg NNReal.toReal h)
  change Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) (cauchyMeasure 0 γ')
  rw [integrable_cauchyMeasure_iff 0 hγ_ne]
  have h1 : Integrable (fun x : ℝ ↦ cauchyPDFReal 0 1 x * Real.log (1 + x ^ 2)) := by
    simpa [smul_eq_mul] using
      (integrable_cauchyMeasure_iff 0 one_ne_zero).mp integrable_log_one_add_sq_standard_cauchy
  let c : ℝ := min 1 γ
  have hc : 0 < c := lt_min zero_lt_one hγ
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ cauchyPDFReal 0 γ' x • Real.log (1 + x ^ 2)) volume :=
    (measurable_cauchyPDFReal 0 γ').aestronglyMeasurable.mul
      (aestronglyMeasurable_log_comp (by fun_prop))
  refine (h1.const_mul (γ / c ^ 2)).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hlog_nn : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by linarith [sq_nonneg x])
  have hc1 : c ^ 2 ≤ 1 := by nlinarith [min_le_left (1 : ℝ) γ]
  have hcγ : c ^ 2 ≤ γ ^ 2 := by nlinarith [min_le_right (1 : ℝ) γ]
  have hdenom : c ^ 2 * (1 + x ^ 2) ≤ x ^ 2 + γ ^ 2 := by nlinarith [sq_nonneg x]
  have hinv : (x ^ 2 + γ ^ 2)⁻¹ ≤ (c ^ 2 * (1 + x ^ 2))⁻¹ :=
    inv_anti₀ (by positivity) hdenom
  rw [smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (cauchyPDF_pos 0 hγ_ne x).le hlog_nn),
    symmetricCauchyPDF_eq hγ, cauchyPDFReal_def 0 1 x]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  calc
    (γ / Real.pi) * (x ^ 2 + γ ^ 2)⁻¹ * Real.log (1 + x ^ 2)
        ≤ (γ / Real.pi) * (c ^ 2 * (1 + x ^ 2))⁻¹ * Real.log (1 + x ^ 2) := by gcongr
    _ = (γ / c ^ 2) * (Real.pi⁻¹ * (x ^ 2 + 1 ^ 2)⁻¹ * Real.log (1 + x ^ 2)) := by
        rw [mul_inv, one_pow, add_comm (x ^ 2) 1]
        ring

private lemma hasDerivAt_integral_log_cauchy {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    HasDerivAt
      (fun γ : ℝ ↦ ∫ y : ℝ, cauchyPDFReal 0 1 y * Real.log (1 + γ ^ 2 * y ^ 2))
      (∫ y : ℝ, cauchyPDFReal 0 1 y * (2 * γ₀ * y ^ 2 / (1 + γ₀ ^ 2 * y ^ 2))) γ₀ := by
  let F : ℝ → ℝ → ℝ := fun γ y ↦ cauchyPDFReal 0 1 y * Real.log (1 + γ ^ 2 * y ^ 2)
  let F' : ℝ → ℝ → ℝ := fun γ y ↦ cauchyPDFReal 0 1 y * (2 * γ * y ^ 2 / (1 + γ ^ 2 * y ^ 2))
  let δ : ℝ := γ₀ / 2
  have hδ : 0 < δ := half_pos hγ₀
  have hF_int : ∀ γ > 0, Integrable (F γ) := by
    intro γ hγ
    have h1 : Integrable (fun y : ℝ ↦ cauchyPDFReal 0 1 y * Real.log (1 + y ^ 2)) := by
      simpa [smul_eq_mul] using
        (integrable_cauchyMeasure_iff 0 one_ne_zero).mp integrable_log_one_add_sq_standard_cauchy
    have hmeas : AEStronglyMeasurable (F γ) volume :=
      (measurable_cauchyPDFReal 0 1).aestronglyMeasurable.mul
        (aestronglyMeasurable_log_comp (by fun_prop))
    have hdom : Integrable
        ((fun y : ℝ ↦ Real.log (max 1 (γ ^ 2)) * cauchyPDFReal 0 1 y) +
          fun y : ℝ ↦ cauchyPDFReal 0 1 y * Real.log (1 + y ^ 2)) volume :=
      ((integrable_cauchyPDFReal (γ := 1) 0).const_mul (Real.log (max 1 (γ ^ 2)))).add h1
    refine hdom.mono' hmeas (ae_of_all _ fun y ↦ ?_)
    have hpdf_nn : 0 ≤ cauchyPDFReal 0 1 y := (cauchyPDF_pos 0 one_ne_zero y).le
    have hlog_nn : 0 ≤ Real.log (1 + γ ^ 2 * y ^ 2) :=
      Real.log_nonneg (by linarith [mul_nonneg (sq_nonneg γ) (sq_nonneg y)])
    have hle_prod : 1 + γ ^ 2 * y ^ 2 ≤ max 1 (γ ^ 2) * (1 + y ^ 2) := by
      have hm1 : 1 ≤ max 1 (γ ^ 2) := le_max_left 1 (γ ^ 2)
      have hm2 : γ ^ 2 ≤ max 1 (γ ^ 2) := le_max_right 1 (γ ^ 2)
      nlinarith [sq_nonneg y]
    have hlog_le :
        Real.log (1 + γ ^ 2 * y ^ 2) ≤ Real.log (max 1 (γ ^ 2)) + Real.log (1 + y ^ 2) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hle_prod
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpdf_nn hlog_nn)]
    dsimp only [Pi.add_apply]
    nlinarith
  have hF_meas : ∀ᶠ γ in 𝓝 γ₀, AEStronglyMeasurable (F γ) volume := by
    filter_upwards [Metric.ball_mem_nhds γ₀ hδ] with γ _
    exact (measurable_cauchyPDFReal 0 1).aestronglyMeasurable.mul
      (aestronglyMeasurable_log_comp (by fun_prop))
  have h_bound : ∀ᵐ y : ℝ ∂volume, ∀ γ ∈ Metric.ball γ₀ δ,
      ‖F' γ y‖ ≤ (4 / γ₀) * cauchyPDFReal 0 1 y := by
    refine ae_of_all _ fun y γ hγ ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hγ
    dsimp only [δ] at hγ
    have hγ_pos : 0 < γ := by linarith
    have hγ_gt : δ < γ := by dsimp only [δ]; linarith
    have hpdf_nn : 0 ≤ cauchyPDFReal 0 1 y := (cauchyPDF_pos 0 one_ne_zero y).le
    have hdenom_pos : 0 < 1 + γ ^ 2 * y ^ 2 := by positivity
    have hfrac_nn : 0 ≤ 2 * γ * y ^ 2 / (1 + γ ^ 2 * y ^ 2) := by positivity
    have hfrac_le : 2 * γ * y ^ 2 / (1 + γ ^ 2 * y ^ 2) ≤ 4 / γ₀ := by
      rw [div_le_div_iff₀ hdenom_pos hγ₀]
      have hsq : γ₀ * γ ≤ 2 * γ ^ 2 := by nlinarith
      nlinarith [sq_nonneg y]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpdf_nn hfrac_nn)]
    nlinarith
  have h_diff : ∀ᵐ y : ℝ ∂volume, ∀ γ ∈ Metric.ball γ₀ δ, HasDerivAt (F · y) (F' γ y) γ := by
    refine ae_of_all _ fun y γ _ ↦ ?_
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * y ^ 2) (2 * γ * y ^ 2) γ := by
      simpa using (((hasDerivAt_pow 2 γ).mul_const (y ^ 2)).const_add 1)
    have hpos : 0 < 1 + γ ^ 2 * y ^ 2 := by positivity
    exact (hinner.log hpos.ne').const_mul (cauchyPDFReal 0 1 y)
  have hF'_meas : AEStronglyMeasurable (F' γ₀) volume :=
    (measurable_cauchyPDFReal 0 1).aestronglyMeasurable.mul
      (Continuous.div (by fun_prop) (by fun_prop) fun y ↦ by positivity).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds γ₀ hδ)
    hF_meas (hF_int γ₀ hγ₀) hF'_meas h_bound
    ((integrable_cauchyPDFReal (γ := 1) 0).const_mul (4 / γ₀)) h_diff).2

private lemma integral_deriv_log_cauchy {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) :
    ∫ y : ℝ, cauchyPDFReal 0 1 y * (2 * γ * y ^ 2 / (1 + γ ^ 2 * y ^ 2)) = 2 / (1 + γ) := by
  let γ_inv : ℝ≥0 := NNReal.mk γ⁻¹ (inv_nonneg.mpr hγ.le)
  have hγ_inv_ne : γ_inv ≠ 0 := fun h ↦ (inv_pos.mpr hγ).ne' (congrArg NNReal.toReal h)
  have h1 : Integrable (cauchyPDFReal 0 1) := integrable_cauchyPDFReal 0
  have h2 : Integrable (cauchyPDFReal 0 γ_inv) := integrable_cauchyPDFReal 0
  have hγ2 : γ ^ 2 - 1 ≠ 0 := by
    intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : γ ^ 2 = 1 ^ 2) with rfl | hneg
    · exact hγ1 rfl
    · linarith
  have hpf : ∀ y : ℝ,
      cauchyPDFReal 0 1 y * (2 * γ * y ^ 2 / (1 + γ ^ 2 * y ^ 2)) =
        (2 / (γ ^ 2 - 1)) * (γ * cauchyPDFReal 0 1 y - cauchyPDFReal 0 γ_inv y) := by
    intro y
    have h1y : 1 + y ^ 2 ≠ 0 := by positivity
    have hγy : 1 + γ ^ 2 * y ^ 2 ≠ 0 := by positivity
    have hinv_y : y ^ 2 + (γ⁻¹) ^ 2 ≠ 0 := by positivity
    have hγ_inv_val : (γ_inv : ℝ) = γ⁻¹ := rfl
    rw [cauchyPDFReal_def 0 1 y, cauchyPDFReal_def 0 γ_inv y, hγ_inv_val]
    simp only [sub_zero, NNReal.coe_one, one_pow]
    field_simp [Real.pi_ne_zero, hγ.ne', hγ2, h1y, hγy, hinv_y]
    ring
  simp_rw [hpf]
  rw [integral_const_mul, integral_sub (h1.const_mul γ) h2, integral_const_mul,
    integral_cauchyPDFReal_eq_one 0 one_ne_zero, integral_cauchyPDFReal_eq_one 0 hγ_inv_ne,
    mul_one]
  have h1γ : 1 + γ ≠ 0 := by linarith
  field_simp [hγ2, h1γ]
  ring

/-- Logarithmic moment identity `𝔼[log (1 + X ^ 2)] = 2 log (1 + γ)` for `X ~ Cauchy(0, γ)`
with `γ > 0`. -/
theorem integral_log_one_add_sq_cauchyMeasure_unscaled {γ : ℝ} (hγ : 0 < γ) :
    ∫ x : ℝ, Real.log (1 + x ^ 2) ∂cauchyMeasure 0 (NNReal.mk γ hγ.le) = 2 * Real.log (1 + γ) := by
  let I : ℝ → ℝ := fun t ↦ ∫ y : ℝ, cauchyPDFReal 0 1 y * Real.log (1 + t ^ 2 * y ^ 2)
  let h : ℝ → ℝ := fun t ↦ I t - 2 * Real.log (1 + t)
  have hI_cont : ContinuousOn I (Ioi 0) := fun t ht ↦
    (hasDerivAt_integral_log_cauchy ht).continuousAt.continuousWithinAt
  have hlog_cont : ContinuousOn (fun t : ℝ ↦ 2 * Real.log (1 + t)) (Ioi 0) :=
    continuousOn_const.mul
      (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
        fun t ht ↦ by have : 0 < t := mem_Ioi.mp ht; exact (by positivity : (0 : ℝ) < 1 + t).ne')
  have hh_cont : ContinuousOn h (Ioi 0) := hI_cont.sub hlog_cont
  have hh_deriv : ∀ t ∈ Ioi (0 : ℝ), t ≠ 1 → HasDerivAt h 0 t := by
    intro t ht ht1
    have h1t : (0 : ℝ) < 1 + t := by have : 0 < t := mem_Ioi.mp ht; linarith
    have hdI := hasDerivAt_integral_log_cauchy ht
    rw [integral_deriv_log_cauchy ht ht1] at hdI
    have hdlog : HasDerivAt (fun s : ℝ ↦ 2 * Real.log (1 + s)) (2 / (1 + t)) t := by
      simpa [div_eq_mul_inv] using
        (((hasDerivAt_id t).const_add (1 : ℝ)).log h1t.ne').const_mul (2 : ℝ)
    have hdsub :
        HasDerivAt (fun s : ℝ ↦ I s - 2 * Real.log (1 + s)) (2 / (1 + t) - 2 / (1 + t)) t :=
      hdI.sub hdlog
    rwa [sub_self] at hdsub
  have hh1 : h 1 = 0 := by
    dsimp only [h, I]
    have heq : ∫ y : ℝ, cauchyPDFReal 0 1 y * Real.log (1 + 1 ^ 2 * y ^ 2) =
        ∫ y : ℝ, Real.log (1 + y ^ 2) ∂cauchyMeasure 0 1 := by
      rw [integral_cauchyMeasure_eq 0 one_ne_zero]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp [smul_eq_mul]
    rw [heq, integral_log_one_add_sq_standard_cauchy]
    norm_num
  have hhγ : h γ = 0 := by
    rcases lt_trichotomy γ 1 with hlt | rfl | hgt
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope h (fun _ ↦ 0) hlt
        (hh_cont.mono fun x hx ↦ hγ.trans_le hx.1)
        (fun x hx ↦ hh_deriv x (hγ.trans hx.1) hx.2.ne)
      have hsub : h 1 - h γ = 0 :=
        (div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith)
      linarith
    · exact hh1
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope h (fun _ ↦ 0) hgt
        (hh_cont.mono fun x hx ↦ zero_lt_one.trans_le hx.1)
        (fun x hx ↦ hh_deriv x (zero_lt_one.trans hx.1) hx.1.ne')
      have hsub : h γ - h 1 = 0 :=
        (div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith)
      linarith
  have htrans : ∫ x : ℝ, Real.log (1 + x ^ 2) ∂cauchyMeasure 0 (NNReal.mk γ hγ.le) = I γ := by
    rw [cauchyMeasure_zero_eq_map_mul hγ,
      integral_map (by fun_prop) (aestronglyMeasurable_log_comp (by fun_prop)),
      integral_cauchyMeasure_eq 0 one_ne_zero]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [smul_eq_mul, mul_pow]
  linarith [htrans, show I γ = 2 * Real.log (1 + γ) by linarith [hhγ]]

/-- Integrability of `x ↦ log (1 + ‖k⁻¹ • x‖ ^ 2)` under the central isotropic bivariate Cauchy
distribution `Cauchy₂(0, k² I₂)` with `k > 0`. -/
theorem integrable_log_one_add_norm_sq_bivariateIsoCauchy {k : ℝ} (hk : 0 < k) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + ‖k⁻¹ • x‖ ^ 2))
      (multivariateTMeasure 0 (k ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) := by
  refine (integrable_log_one_add_quad_multivariateCauchy (ι := Fin 2) (by simp)
    (posDef_smul_one_fin2 hk)).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [inner_inv_smul_one_fin2_eq_norm_sq hk x]

/-- Logarithmic moment identity `𝔼[log (1 + ‖k⁻¹ • X‖ ^ 2)] = 2` for `X ~ Cauchy₂(0, k² I₂)`
with `k > 0`. -/
theorem integral_log_one_add_norm_sq_bivariateIsoCauchy {k : ℝ} (hk : 0 < k) :
    ∫ x : EuclideanSpace ℝ (Fin 2), Real.log (1 + ‖k⁻¹ • x‖ ^ 2)
      ∂multivariateTMeasure 0 (k ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 = 2 := by
  have hval := integral_log_one_add_quad_multivariateCauchy (ι := Fin 2) (by simp)
    (posDef_smul_one_fin2 hk)
  have hcongr :
      ∫ x : EuclideanSpace ℝ (Fin 2), Real.log (1 + ‖k⁻¹ • x‖ ^ 2)
        ∂multivariateTMeasure 0 (k ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 =
      ∫ x : EuclideanSpace ℝ (Fin 2),
        Real.log (1 + ⟪x, (k ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin x⟫)
        ∂multivariateTMeasure 0 (k ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [inner_inv_smul_one_fin2_eq_norm_sq hk x]
  rw [hcongr, hval]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [show (1 + (2 : ℝ)) / 2 = 3 / 2 by norm_num, digamma_three_halves_sub_digamma_one_half]

end Papers.arxiv_2201_11383

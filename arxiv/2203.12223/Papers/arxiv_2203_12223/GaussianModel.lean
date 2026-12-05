module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinsong Hu, Xiaoqiang Shi, Youjia Chen,
   Tiesong Zhao, Feng Shu, "Hybrid Relay-Reflecting Intelligent Surface-Aided Covert
   Communications", arXiv:2203.12223 (v2), https://arxiv.org/abs/2203.12223, DOI:
   https://doi.org/10.1051/sands/2023015. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2203_12223.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum
import TauCeti.Probability.Moments.Covariance

/-!
# Proper Complex Gaussian Signal, Noise, and KL Divergence Model

This file connects the covariance matrices and signal/noise vectors in
`Papers.arxiv_2203_12223.SystemModel` to canonical proper circularly-symmetric complex Gaussian
measures and densities (`TauCeti.Probability.properComplexGaussianMeasure` and
`TauCeti.Probability.properComplexGaussianPDF`), formalizing the distributional assumptions in
Sections II-B and II-C (lines 150, 177, and Equation (8)) of Jinsong Hu, Xiaoqiang Shi, Youjia
Chen, Tiesong Zhao, and Feng Shu, *"Hybrid Relay-Reflecting Intelligent Surface-Aided Covert
Communications"*, arXiv:2203.12223 (v2), under standard Lean axioms.

## Main declarations

* `hasLaw_add_properComplexGaussianMeasure`: sum of independent proper complex Gaussian random
  vectors is proper complex Gaussian with summed mean and covariance.
* `klDiv_properComplexGaussianMeasure_same_mean`: closed-form Kullback-Leibler divergence between
  two centered or equal-mean positive-definite proper complex Gaussian distributions.
* `bobNoiseCovScaled`, `bobNoiseMeasure`, `willieNoiseCovScaled`, `willieNoiseMeasure`,
  `willieMeasureH0`, `willieMeasureH1`, `williePdfRealH0`, `williePdfH0`, `williePdfRealH1`, and
  `williePdfH1`: proper complex Gaussian measures and densities for Bob's and Willie's total noise
  and for Willie's binary hypothesis test $\mathcal{H}_0$ vs. $\mathcal{H}_1$ (Equation (8)).
* `hasLaw_bobEffectiveNoise`, `hasLaw_willieEffectiveNoise`, `hasLaw_willieReceivedH0`,
  `hasLaw_willieReceivedH1`, `activeEmbedMatrix`, `activeNoiseExtend`,
  `hasLaw_bobEffectiveNoise_active`, `hasLaw_willieEffectiveNoise_active`, and
  `hasLaw_willieReceivedH1_active`: exact distributional laws derived from independent complex
  Gaussian transmit signal $\mathbf{x} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_{N_a})$ and AWGN
  vectors $\mathbf{n}_r \sim \mathcal{CN}(\mathbf{0}, \sigma_r^2 \mathbf{I}_K)$, $\mathbf{n}_b$,
  $\mathbf{n}_w$.
* `klDiv_willieMeasureH0_willieMeasureH1_fin_one_zero_psi`,
  `klDiv_willieMeasureH0_willieMeasureH1_fin_one_ne_of_active`,
  `klDiv_willieMeasureH0_willieMeasureH1_fin_one_ne_of_active_pos_power`,
  `klDiv_willieMeasureH0_willieMeasureH1_fin_two_ne_passive`,
  `klDiv_willieMeasureH0_willieMeasureH1_fin_two_ne_active`,
  `errata_eq10_klDiv_ne_disproof_fin_one`, and `errata_eq10_klDiv_ne_disproof`: exact equality
  between $L \cdot D_{\mathrm{KL}}(P_{\mathcal{H}_0} \,\|\, P_{\mathcal{H}_1})$ and
  `willieKLDivergence` (Equation (10)) in the single-antenna passive baseline ($N_w = 1$,
  $\mathbf{\Psi} = \mathbf{0}$), boundary diagnostics ($P_a = 0$ active and $K = 0$ passive
  $N_w = 2$), and full standing-hypothesis active separation witnesses and negated-universal
  refutations for both $N_w = 1$ and $N_w = 2$.

## Source correspondence

* Section II-B, line 150: `bobNoiseCovScaled`, `bobNoiseMeasure`, `hasLaw_bobEffectiveNoise`,
  `activeEmbedMatrix`, `activeNoiseExtend`, `hasLaw_bobEffectiveNoise_active`.
* Section II-C, lines 177–183, Equation (8): `willieNoiseCovScaled`, `willieNoiseMeasure`,
  `willieMeasureH0`, `willieMeasureH1`, `williePdfRealH0`, `williePdfH0`, `williePdfRealH1`,
  `williePdfH1`, `willieMeasureH0_eq_withDensity`, `willieMeasureH1_eq_withDensity`,
  `hasLaw_willieEffectiveNoise`, `hasLaw_willieEffectiveNoise_active`,
  `hasLaw_willieReceivedH0`, `hasLaw_willieReceivedH1`, `hasLaw_willieReceivedH1_active`.
* Section II-C, lines 192–196, Equation (10):
  `klDiv_willieMeasureH0_willieMeasureH1_fin_one_zero_psi`,
  `nsmul_klDiv_willieMeasureH0_willieMeasureH1_fin_one_zero_psi`,
  `klDiv_willieMeasureH0_willieMeasureH1_fin_one_ne_of_active`,
  `klDiv_willieMeasureH0_willieMeasureH1_fin_one_ne_of_active_pos_power`,
  `klDiv_willieMeasureH0_willieMeasureH1_fin_two_ne_passive`,
  `klDiv_willieMeasureH0_willieMeasureH1_fin_two_ne_active`,
  `errata_eq10_klDiv_ne_disproof_fin_one`,
  `errata_eq10_klDiv_ne_disproof`.

## Formalization notes

* Section II-C, Equations (8)–(10) (`README.md` Note 9): the scalar SINR-based KL divergence formula
  adopted in Equation (10) coincides with the exact complex Gaussian KL divergence between the
  Equation (8) distributions in the single-antenna passive baseline ($N_w = 1, \mathbf{\Psi} =
  \mathbf{0}$), but differs strictly (a) when active relay noise amplifies the $\mathcal{H}_1$
  variance ($|\mathbf{M}| > 1$), both in the $P_a = 0$ boundary diagnostic
  (`klDiv_willieMeasureH0_willieMeasureH1_fin_one_ne_of_active`) and under all Section II–IV
  standing hypotheses with $P_a > 0$ and joint feasibility
  (`klDiv_willieMeasureH0_willieMeasureH1_fin_one_ne_of_active_pos_power`,
  `errata_eq10_klDiv_ne_disproof_fin_one`), and (b) for multi-antenna wardens ($N_w = 2$), both in
  the $K = 0$ passive-RIS boundary regime
  (`klDiv_willieMeasureH0_willieMeasureH1_fin_two_ne_passive`) and under all active Section II–IV
  standing hypotheses (`klDiv_willieMeasureH0_willieMeasureH1_fin_two_ne_active`,
  `errata_eq10_klDiv_ne_disproof`).
-/

@[expose] public section

namespace Papers.arxiv_2203_12223

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability InformationTheory Matrix Complex
open scoped ComplexOrder ENNReal Matrix

section GeneralComplexGaussian

private theorem ofReal_smul_isPosSemidef {ι : Type*} {c : ℝ}
    (hc : 0 ≤ c) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : ((c : ℂ) • A).PosSemidef :=
  hA.smul (by exact_mod_cast hc)

private theorem trace_realify {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) : A.realify.trace = 2 * A.trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    Matrix.realify_apply_inl_inl, Matrix.realify_apply_inr_inr,
    Complex.re_sum, RCLike.re_to_complex]
  ring

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
  rw [lt_inv_comm₀ (by positivity) (Real.exp_pos _)] at h1
  norm_num at h1
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1

private theorem klDivergenceD01_le_mul_sq {L γ : ℝ} (hL : 0 ≤ L) (hγ : 0 ≤ γ) :
    klDivergenceD01 L γ ≤ L * γ ^ 2 := by
  rw [klDivergenceD01_def]
  have h1 : 0 < 1 + γ := by linarith
  have hlog : Real.log (1 + γ) ≤ γ := by linarith [Real.log_le_sub_one_of_pos h1]
  have hsub : Real.log (1 + γ) - γ / (1 + γ) ≤ γ ^ 2 := by
    have hfrac : γ - γ / (1 + γ) = γ ^ 2 / (1 + γ) := by
      field_simp [h1.ne']
      ring
    have hle : γ ^ 2 / (1 + γ) ≤ γ ^ 2 :=
      div_le_self (sq_nonneg γ) (by linarith)
    linarith
  exact mul_le_mul_of_nonneg_left hsub hL


/-- The sum of two independent proper complex Gaussian random vectors is proper complex Gaussian
with summed mean and covariance. -/
theorem hasLaw_add_properComplexGaussianMeasure {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ι → ℂ} {m₁ m₂ : ι → ℂ}
    {C₁ C₂ : Matrix ι ι ℂ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (properComplexGaussianMeasure m₁ C₁) P)
    (hY : HasLaw Y (properComplexGaussianMeasure m₂ C₂) P)
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) :
    HasLaw (X + Y) (properComplexGaussianMeasure (m₁ + m₂) (C₁ + C₂)) P := by
  let e := complexToRealEuclidean ι
  have heX : HasLaw (e ∘ X) (multivariateGaussian (e m₁) (complexGaussianRealCovariance C₁)) P :=
    hX.complexToRealEuclidean_properComplexGaussianMeasure
  have heY : HasLaw (e ∘ Y) (multivariateGaussian (e m₂) (complexGaussianRealCovariance C₂)) P :=
    hY.complexToRealEuclidean_properComplexGaussianMeasure
  have heXY : IndepFun (e ∘ X) (e ∘ Y) P := hXY.comp e.continuous.measurable e.continuous.measurable
  have hsum : HasLaw (e ∘ X + e ∘ Y) (multivariateGaussian (e m₁ + e m₂)
      (complexGaussianRealCovariance C₁ + complexGaussianRealCovariance C₂)) P := by
    rw [← multivariateGaussian_conv_multivariateGaussian _ _
        ((posSemidef_complexGaussianRealCovariance_iff C₁).2 hC₁)
        ((posSemidef_complexGaussianRealCovariance_iff C₂).2 hC₂)]
    exact heXY.hasLaw_add heX heY
  have hcov : complexGaussianRealCovariance C₁ + complexGaussianRealCovariance C₂ =
      complexGaussianRealCovariance (C₁ + C₂) := by
    simp only [complexGaussianRealCovariance_def, Matrix.realify_add, smul_add]
  have hm : e m₁ + e m₂ = e (m₁ + m₂) := (map_add e m₁ m₂).symm
  have hfn : (e ∘ X) + (e ∘ Y) = e ∘ (X + Y) := by
    funext ω
    exact (map_add e (X ω) (Y ω)).symm
  rw [hfn, hm, hcov] at hsum
  have hback := (hasLaw_map e.symm.continuous.measurable.aemeasurable).comp hsum
  have hcomp : e.symm ∘ (e ∘ (X + Y)) = X + Y := by
    ext ω i; simp [Function.comp_def]
  rw [hcomp, ← properComplexGaussianMeasure_def] at hback
  exact hback

open scoped RealInnerProductSpace in
private theorem integrable_quad_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) (C B : Matrix ι ι ℂ) :
    Integrable (fun z ↦ (star (z - m) ⬝ᵥ B *ᵥ (z - m)).re)
      (properComplexGaussianMeasure m C) := by
  let e := complexToRealEuclidean ι
  have hmap : (properComplexGaussianMeasure m C).map e =
      multivariateGaussian (e m) (complexGaussianRealCovariance C) :=
    map_complexToRealEuclidean_properComplexGaussianMeasure m C
  have hP : MemLp (id : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι)) 2
      ((properComplexGaussianMeasure m C).map e) := by
    rw [hmap]
    exact IsGaussian.memLp_two_id
  have hsub : MemLp (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x - e m) 2
      ((properComplexGaussianMeasure m C).map e) := hP.sub (memLp_const (e m))
  let T : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
    ⟨B.realify.toEuclideanLin, B.realify.toEuclideanLin.continuous_of_finiteDimensional⟩
  have hsq : Integrable (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ ‖T‖ * ‖x - e m‖ ^ 2)
      ((properComplexGaussianMeasure m C).map e) :=
    hsub.norm.integrable_sq.const_mul ‖T‖
  have hint_real : Integrable (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦
      ⟪x - e m, B.realify.toEuclideanLin (x - e m)⟫)
      ((properComplexGaussianMeasure m C).map e) := by
    refine hsq.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
    calc ‖⟪x - e m, B.realify.toEuclideanLin (x - e m)⟫‖
        ≤ ‖x - e m‖ * ‖T (x - e m)‖ := norm_inner_le_norm _ _
      _ ≤ ‖x - e m‖ * (‖T‖ * ‖x - e m‖) :=
          mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ = ‖T‖ * ‖x - e m‖ ^ 2 := by ring
  have hquad : (fun z ↦ (star (z - m) ⬝ᵥ B *ᵥ (z - m)).re) =
      (fun x ↦ ⟪x - e m, B.realify.toEuclideanLin (x - e m)⟫) ∘ e := by
    ext z
    simp only [Function.comp_apply, ← map_sub e z m]
    rw [← TauCeti.complexToRealEuclidean_mulVec, ← TauCeti.inner_complexToRealEuclidean]
  rw [hquad]
  exact hint_real.comp_aemeasurable e.continuous.measurable.aemeasurable

open scoped RealInnerProductSpace in
private theorem integral_quad_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (B : Matrix ι ι ℂ) :
    ∫ z, (star (z - m) ⬝ᵥ B *ᵥ (z - m)).re ∂(properComplexGaussianMeasure m C) =
      (B * C).trace.re := by
  let e := complexToRealEuclidean ι
  let μ := multivariateGaussian (e m) (complexGaussianRealCovariance C)
  have hmap : (properComplexGaussianMeasure m C).map e = μ :=
    map_complexToRealEuclidean_properComplexGaussianMeasure m C
  have hP : MemLp (id : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι)) 2 μ :=
    IsGaussian.memLp_two_id
  have hmean : ∫ y, y ∂μ = e m := integral_id_multivariateGaussian
  have hcov : TauCeti.covMatrix μ = complexGaussianRealCovariance C :=
    covMatrix_multivariateGaussian (e m) ((posSemidef_complexGaussianRealCovariance_iff C).2 hC)
  have hquad : (fun z ↦ (star (z - m) ⬝ᵥ B *ᵥ (z - m)).re) =
      fun z ↦ ⟪e z - e m, B.realify.toEuclideanLin (e z - e m)⟫ := by
    ext z
    rw [← map_sub e z m, ← TauCeti.complexToRealEuclidean_mulVec,
      ← TauCeti.inner_complexToRealEuclidean]
  rw [hquad]
  have hint_eq : (∫ z, ⟪e z - e m, B.realify.toEuclideanLin (e z - e m)⟫
      ∂(properComplexGaussianMeasure m C)) =
      ∫ x, ⟪x - e m, B.realify.toEuclideanLin (x -
        e m)⟫ ∂((properComplexGaussianMeasure m C).map e) := by
    symm
    exact integral_map e.continuous.measurable.aemeasurable (by fun_prop :
      AEStronglyMeasurable (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦
        ⟪x - e m, B.realify.toEuclideanLin (x - e m)⟫) _)
  rw [hint_eq, hmap]
  have heq : (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦
      ⟪x - e m, B.realify.toEuclideanLin (x - e m)⟫) =
      fun x ↦ ⟪B.realify.toEuclideanLin (x - ∫ y, y ∂μ),
        x - ∫ y, y ∂μ⟫ := by
    ext x; rw [hmean, real_inner_comm]
  rw [heq, TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix _ hP B.realify,
    hcov, complexGaussianRealCovariance_def, Matrix.mul_smul, Matrix.trace_smul,
    ← Matrix.realify_mul, trace_realify]
  simp only [smul_eq_mul]
  ring

/-- Exact closed-form Kullback-Leibler divergence between two proper complex Gaussian laws sharing
the same mean and having positive-definite covariance matrices `C₁` and `C₂`. -/
theorem klDiv_properComplexGaussianMeasure_same_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) {C₁ C₂ : Matrix ι ι ℂ} (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) :
    klDiv (properComplexGaussianMeasure m C₁) (properComplexGaussianMeasure m C₂) =
      ENNReal.ofReal
        (Real.log (C₂.det.re / C₁.det.re) - Fintype.card ι + (C₂⁻¹ * C₁).trace.re) := by
  have hvol₁ : properComplexGaussianMeasure m C₁ ≪ volume := by
    rw [properComplexGaussianMeasure_eq_withDensity m hC₁]
    exact withDensity_absolutelyContinuous _ _
  have hvol₂ : properComplexGaussianMeasure m C₂ ≪ volume := by
    rw [properComplexGaussianMeasure_eq_withDensity m hC₂]
    exact withDensity_absolutelyContinuous _ _
  have hac₂ : (volume : Measure (ι → ℂ)) ≪ properComplexGaussianMeasure m C₂ := by
    rw [properComplexGaussianMeasure_eq_withDensity m hC₂, properComplexGaussianPDF_eq_ofReal]
    exact absolutelyContinuous_withDensity_ofReal
      (measurable_properComplexGaussianPDFReal m C₂).aemeasurable
      (.of_forall fun z ↦ properComplexGaussianPDFReal_pos m z hC₂)
  have hac := hvol₁.trans hac₂
  have hd₁ : 0 < C₁.det.re := (Complex.pos_iff.mp hC₁.det_pos).1
  have hd₂ : 0 < C₂.det.re := (Complex.pos_iff.mp hC₂.det_pos).1
  have hllr_vol : llr (properComplexGaussianMeasure m C₁)
    (properComplexGaussianMeasure m C₂) =ᵐ[volume]
      fun z ↦ Real.log (C₂.det.re / C₁.det.re) -
        (star (z - m) ⬝ᵥ C₁⁻¹ *ᵥ (z - m)).re + (star (z - m) ⬝ᵥ C₂⁻¹ *ᵥ (z - m)).re := by
    have hdiv := hac₂.ae_le (Measure.rnDeriv_eq_div hvol₁ hvol₂)
    filter_upwards [hdiv, rnDeriv_properComplexGaussianMeasure m hC₁,
      rnDeriv_properComplexGaussianMeasure m hC₂] with z hz h₁ h₂
    have hp₁ := properComplexGaussianPDFReal_pos m z hC₁
    have hp₂ := properComplexGaussianPDFReal_pos m z hC₂
    rw [llr, hz, h₁, h₂, ENNReal.toReal_div, toReal_properComplexGaussianPDF,
      toReal_properComplexGaussianPDF, Real.log_div hp₁.ne' hp₂.ne',
      properComplexGaussianPDFReal_of_posDef m z hC₁,
      properComplexGaussianPDFReal_of_posDef m z hC₂,
      Real.log_div (Real.exp_pos _).ne' (by positivity),
      Real.log_div (Real.exp_pos _).ne' (by positivity),
      Real.log_exp, Real.log_exp,
      Real.log_mul (by positivity) hd₁.ne', Real.log_mul (by positivity) hd₂.ne',
      Real.log_div hd₂.ne' hd₁.ne']
    ring
  have hllr := hvol₁.ae_le hllr_vol
  have h1 := integrable_quad_properComplexGaussian m C₁ C₁⁻¹
  have h2 := integrable_quad_properComplexGaussian m C₁ C₂⁻¹
  have hint_quad : Integrable (fun z ↦ Real.log (C₂.det.re / C₁.det.re) -
      (star (z - m) ⬝ᵥ C₁⁻¹ *ᵥ (z - m)).re + (star (z - m) ⬝ᵥ C₂⁻¹ *ᵥ (z - m)).re)
      (properComplexGaussianMeasure m C₁) := ((integrable_const _).sub h1).add h2
  have hint_llr : Integrable
      (llr (properComplexGaussianMeasure m C₁) (properComplexGaussianMeasure m C₂))
      (properComplexGaussianMeasure m C₁) := (integrable_congr hllr).mpr hint_quad
  have hne_top :
      klDiv (properComplexGaussianMeasure m C₁) (properComplexGaussianMeasure m C₂) ≠ ∞ :=
    klDiv_ne_top hac hint_llr
  have hinv₁ : C₁⁻¹ * C₁ = 1 :=
    Matrix.nonsing_inv_mul C₁ ((Matrix.isUnit_iff_isUnit_det C₁).mp hC₁.isUnit)
  have hint1 : ∫ z, (star (z - m) ⬝ᵥ C₁⁻¹ *ᵥ (z - m)).re
      ∂(properComplexGaussianMeasure m C₁) = (Fintype.card ι : ℝ) := by
    rw [integral_quad_properComplexGaussian m hC₁.posSemidef C₁⁻¹, hinv₁]
    simp [Matrix.trace_one]
  have hint2 : ∫ z, (star (z - m) ⬝ᵥ C₂⁻¹ *ᵥ (z - m)).re
      ∂(properComplexGaussianMeasure m C₁) = (C₂⁻¹ * C₁).trace.re :=
    integral_quad_properComplexGaussian m hC₁.posSemidef C₂⁻¹
  have htoReal :
      (klDiv (properComplexGaussianMeasure m C₁) (properComplexGaussianMeasure m C₂)).toReal =
        Real.log (C₂.det.re / C₁.det.re) - Fintype.card ι + (C₂⁻¹ * C₁).trace.re := by
    rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr,
      integral_add (f := fun z ↦ Real.log (C₂.det.re / C₁.det.re) -
        (star (z - m) ⬝ᵥ C₁⁻¹ *ᵥ (z - m)).re) ((integrable_const _).sub h1) h2,
      integral_sub (f := fun _ ↦ Real.log (C₂.det.re / C₁.det.re)) (integrable_const _) h1,
      integral_const, probReal_univ, one_smul, hint1, hint2]
  rw [← ENNReal.ofReal_toReal hne_top, htoReal]

end GeneralComplexGaussian

section SystemGaussianModel

variable {N N_a N_b N_w : ℕ}

/-- Scaled noise covariance $\sigma_b^2 \mathbf{R} = \sigma_b^2(\mathbf{I}_{N_b} +
\mathbf{H}_{rb}\mathbf{\Psi}\mathbf{\Psi}^H\mathbf{H}_{rb}^H)$ of Bob's total effective noise
$\mathbf{n}_{bt}$. -/
def bobNoiseCovScaled (σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N_b) (Fin N_b) ℂ :=
  (σ_b_sq : ℂ) • bobNoiseCov H_rb Ψ

theorem bobNoiseCovScaled_def (σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    bobNoiseCovScaled σ_b_sq H_rb Ψ = (σ_b_sq : ℂ) • bobNoiseCov H_rb Ψ := rfl

/-- Scaled noise covariance $\sigma_w^2 \mathbf{M} = \sigma_w^2(\mathbf{I}_{N_w} +
\mathbf{H}_{rw}\mathbf{\Psi}\mathbf{\Psi}^H\mathbf{H}_{rw}^H)$ of Willie's total effective noise
$\mathbf{n}_{wt}$. -/
def willieNoiseCovScaled (σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N_w) (Fin N_w) ℂ :=
  (σ_w_sq : ℂ) • willieNoiseCov H_rw Ψ

theorem willieNoiseCovScaled_def (σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    willieNoiseCovScaled σ_w_sq H_rw Ψ = (σ_w_sq : ℂ) • willieNoiseCov H_rw Ψ := rfl

/-- Proper complex Gaussian law $\mathcal{CN}(\mathbf{0}, \sigma_b^2 \mathbf{R})$ of Bob's total
effective noise $\mathbf{n}_{bt}$ (Section II-B, line 150). -/
noncomputable def bobNoiseMeasure (σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) : Measure (Fin N_b → ℂ) :=
  properComplexGaussianMeasure 0 (bobNoiseCovScaled σ_b_sq H_rb Ψ)

/-- Proper complex Gaussian law $\mathcal{CN}(\mathbf{0}, \sigma_w^2 \mathbf{M})$ of Willie's
total effective noise $\mathbf{n}_{wt}$ (Section II-C, line 177). -/
noncomputable def willieNoiseMeasure (σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) : Measure (Fin N_w → ℂ) :=
  properComplexGaussianMeasure 0 (willieNoiseCovScaled σ_w_sq H_rw Ψ)

/-- Proper complex Gaussian probability law $\mathcal{CN}(\mathbf{0}, \sigma_w^2 \mathbf{I}_{N_w})$
of Willie's observation $\mathbf{y}_w$ under $\mathcal{H}_0$ (Equation (8)). -/
noncomputable def willieMeasureH0 (σ_w_sq : ℝ) : Measure (Fin N_w → ℂ) :=
  properComplexGaussianMeasure 0 (willieCovH0 σ_w_sq)

/-- Proper complex Gaussian probability law $\mathcal{CN}(\mathbf{0}, P_a \mathbf{U}_w +
\sigma_w^2 \mathbf{M})$ of Willie's observation $\mathbf{y}_w$ under $\mathcal{H}_1$
(Equation (8)). -/
noncomputable def willieMeasureH1 (P_a σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) : Measure (Fin N_w → ℂ) :=
  properComplexGaussianMeasure 0 (willieCovH1 P_a σ_w_sq H_rw Θ Ψ H_ar H_aw)

/-- Real probability density function $f(\mathbf{y}_w \mid \mathcal{H}_0)$ of Willie's
observation under $\mathcal{H}_0$ (Equation (8)). -/
noncomputable def williePdfRealH0 (σ_w_sq : ℝ) (y_w : Fin N_w → ℂ) : ℝ :=
  properComplexGaussianPDFReal 0 (willieCovH0 σ_w_sq) y_w

/-- Extended-nonnegative probability density function $f(\mathbf{y}_w \mid \mathcal{H}_0)$
(Equation (8)). -/
noncomputable def williePdfH0 (σ_w_sq : ℝ) (y_w : Fin N_w → ℂ) : ℝ≥0∞ :=
  properComplexGaussianPDF 0 (willieCovH0 σ_w_sq) y_w

/-- Real probability density function $f(\mathbf{y}_w \mid \mathcal{H}_1)$ of Willie's
observation under $\mathcal{H}_1$ (Equation (8)). -/
noncomputable def williePdfRealH1 (P_a σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) (y_w : Fin N_w → ℂ) : ℝ :=
  properComplexGaussianPDFReal 0 (willieCovH1 P_a σ_w_sq H_rw Θ Ψ H_ar H_aw) y_w

/-- Extended-nonnegative probability density function $f(\mathbf{y}_w \mid \mathcal{H}_1)$
(Equation (8)). -/
noncomputable def williePdfH1 (P_a σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) (y_w : Fin N_w → ℂ) : ℝ≥0∞ :=
  properComplexGaussianPDF 0 (willieCovH1 P_a σ_w_sq H_rw Θ Ψ H_ar H_aw) y_w

theorem bobNoiseMeasure_def (σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    bobNoiseMeasure σ_b_sq H_rb Ψ =
      properComplexGaussianMeasure 0 (bobNoiseCovScaled σ_b_sq H_rb Ψ) := rfl

theorem willieNoiseMeasure_def (σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    willieNoiseMeasure σ_w_sq H_rw Ψ =
      properComplexGaussianMeasure 0 (willieNoiseCovScaled σ_w_sq H_rw Ψ) := rfl

theorem willieMeasureH0_def (σ_w_sq : ℝ) :
    willieMeasureH0 (N_w := N_w) σ_w_sq = properComplexGaussianMeasure 0 (willieCovH0 σ_w_sq) := rfl

theorem willieMeasureH1_def (P_a σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    willieMeasureH1 P_a σ_w_sq H_rw Θ Ψ H_ar H_aw =
      properComplexGaussianMeasure 0 (willieCovH1 P_a σ_w_sq H_rw Θ Ψ H_ar H_aw) := rfl

theorem williePdfRealH0_def (σ_w_sq : ℝ) (y_w : Fin N_w → ℂ) :
    williePdfRealH0 σ_w_sq y_w = properComplexGaussianPDFReal 0 (willieCovH0 σ_w_sq) y_w := rfl

theorem williePdfH0_def (σ_w_sq : ℝ) (y_w : Fin N_w → ℂ) :
    williePdfH0 σ_w_sq y_w = properComplexGaussianPDF 0 (willieCovH0 σ_w_sq) y_w := rfl

theorem williePdfRealH1_def (P_a σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) (y_w : Fin N_w → ℂ) :
    williePdfRealH1 P_a σ_w_sq H_rw Θ Ψ H_ar H_aw y_w =
      properComplexGaussianPDFReal 0 (willieCovH1 P_a σ_w_sq H_rw Θ Ψ H_ar H_aw) y_w := rfl

theorem williePdfH1_def (P_a σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) (y_w : Fin N_w → ℂ) :
    williePdfH1 P_a σ_w_sq H_rw Θ Ψ H_ar H_aw y_w =
      properComplexGaussianPDF 0 (willieCovH1 P_a σ_w_sq H_rw Θ Ψ H_ar H_aw) y_w := rfl

/-- Bob's scaled noise covariance $\sigma_b^2 \mathbf{R}$ is positive definite whenever
$\sigma_b^2 > 0$. -/
theorem posDef_bobNoiseCovScaled {σ_b_sq : ℝ} (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    (bobNoiseCovScaled σ_b_sq H_rb Ψ).PosDef :=
  (posDef_bobNoiseCov H_rb Ψ).smul (by exact_mod_cast hσ)

/-- Willie's scaled noise covariance $\sigma_w^2 \mathbf{M}$ is positive definite whenever
$\sigma_w^2 > 0$. -/
theorem posDef_willieNoiseCovScaled {σ_w_sq : ℝ} (hσ : 0 < σ_w_sq)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    (willieNoiseCovScaled σ_w_sq H_rw Ψ).PosDef :=
  (posDef_willieNoiseCov H_rw Ψ).smul (by exact_mod_cast hσ)

/-- Willie's covariance $\sigma_w^2 \mathbf{I}_{N_w}$ under $\mathcal{H}_0$ is positive definite
whenever $\sigma_w^2 > 0$. -/
theorem posDef_willieCovH0 {σ_w_sq : ℝ} (hσ : 0 < σ_w_sq) :
    (willieCovH0 (N_w := N_w) σ_w_sq).PosDef :=
  Matrix.PosDef.one.smul (by exact_mod_cast hσ)

/-- Willie's covariance $P_a \mathbf{U}_w + \sigma_w^2 \mathbf{M}$ under $\mathcal{H}_1$ is
positive definite whenever $P_a \ge 0$ and $\sigma_w^2 > 0$. -/
theorem posDef_willieCovH1 {P_a σ_w_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_w_sq)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    (willieCovH1 P_a σ_w_sq H_rw Θ Ψ H_ar H_aw).PosDef :=
  (posDef_willieNoiseCovScaled hσ H_rw Ψ).posSemidef_add
    (ofReal_smul_isPosSemidef hPa (posSemidef_willieSignalCov H_rw Θ H_ar H_aw))

/-- Willie's distribution under $\mathcal{H}_0$ has Lebesgue density `williePdfH0` whenever
$\sigma_w^2 > 0$. -/
theorem willieMeasureH0_eq_withDensity {σ_w_sq : ℝ} (hσ : 0 < σ_w_sq) :
    willieMeasureH0 (N_w := N_w) σ_w_sq = volume.withDensity (williePdfH0 σ_w_sq) :=
  properComplexGaussianMeasure_eq_withDensity 0 (posDef_willieCovH0 hσ)

/-- Willie's distribution under $\mathcal{H}_1$ has Lebesgue density `williePdfH1` whenever
$P_a \ge 0$ and $\sigma_w^2 > 0$. -/
theorem willieMeasureH1_eq_withDensity {P_a σ_w_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_w_sq)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    willieMeasureH1 P_a σ_w_sq H_rw Θ Ψ H_ar H_aw =
      volume.withDensity (williePdfH1 P_a σ_w_sq H_rw Θ Ψ H_ar H_aw) :=
  properComplexGaussianMeasure_eq_withDensity 0
    (posDef_willieCovH1 hPa hσ H_rw Θ Ψ H_ar H_aw)

/-- If $\mathbf{n}_r \sim \mathcal{CN}(\mathbf{0}, \sigma_b^2 \mathbf{I}_N)$ and
$\mathbf{n}_b \sim \mathcal{CN}(\mathbf{0}, \sigma_b^2 \mathbf{I}_{N_b})$ are independent
($\sigma_b^2 \ge 0$), then Bob's total effective noise
$\mathbf{n}_{bt} = \mathbf{H}_{rb}\mathbf{\Psi}\mathbf{n}_r + \mathbf{n}_b$ follows
$\mathcal{CN}(\mathbf{0}, \sigma_b^2 \mathbf{R})$ (Section II-B, line 150). -/
theorem hasLaw_bobEffectiveNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n_r : Ω → Fin N → ℂ} {n_b : Ω → Fin N_b → ℂ} {σ_b_sq : ℝ} (hσ : 0 ≤ σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ)
    (hindep : IndepFun n_r n_b P)
    (hnr : HasLaw n_r (properComplexGaussianMeasure 0 ((σ_b_sq : ℂ) • 1)) P)
    (hnb : HasLaw n_b (properComplexGaussianMeasure 0 ((σ_b_sq : ℂ) • 1)) P) :
    HasLaw (fun ω ↦ bobEffectiveNoise H_rb Ψ (n_r ω) (n_b ω))
      (bobNoiseMeasure σ_b_sq H_rb Ψ) P := by
  have hpsd_r : ((σ_b_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
    ofReal_smul_isPosSemidef hσ Matrix.PosSemidef.one
  have hpsd_b : ((σ_b_sq : ℂ) • (1 : Matrix (Fin N_b) (Fin N_b) ℂ)).PosSemidef :=
    ofReal_smul_isPosSemidef hσ Matrix.PosSemidef.one
  have hlin := hnr.affine_properComplexGaussianMeasure hpsd_r (H_rb * Ψ) 0
  have hindep_lin : IndepFun (fun ω ↦ (H_rb * Ψ) *ᵥ n_r ω + 0) n_b P :=
    hindep.comp (by fun_prop : Measurable (fun v : Fin N → ℂ ↦ (H_rb * Ψ) *ᵥ v + 0))
      measurable_id
  have hadd := hasLaw_add_properComplexGaussianMeasure hindep_lin hlin hnb
    ((hpsd_r.mul_mul_conjTranspose_same (H_rb * Ψ))) hpsd_b
  have hmean : (H_rb * Ψ) *ᵥ (0 : Fin N → ℂ) + 0 + 0 = (0 : Fin N_b → ℂ) := by
    simp [Matrix.mulVec_zero]
  have hcov : (H_rb * Ψ) * ((σ_b_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * (H_rb * Ψ)ᴴ +
      (σ_b_sq : ℂ) • (1 : Matrix (Fin N_b) (Fin N_b) ℂ) = bobNoiseCovScaled σ_b_sq H_rb Ψ := by
    rw [bobNoiseCovScaled_def, bobNoiseCov_def, smul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, add_comm]
  rw [hmean, hcov] at hadd
  have hfn : ((fun ω ↦ (H_rb * Ψ) *ᵥ n_r ω + 0) + n_b) =
      fun ω ↦ bobEffectiveNoise H_rb Ψ (n_r ω) (n_b ω) := by
    funext ω; simp [bobEffectiveNoise_def]
  rw [hfn, ← bobNoiseMeasure_def] at hadd
  exact hadd

/-- If $\mathbf{n}_r \sim \mathcal{CN}(\mathbf{0}, \sigma_w^2 \mathbf{I}_N)$ and
$\mathbf{n}_w \sim \mathcal{CN}(\mathbf{0}, \sigma_w^2 \mathbf{I}_{N_w})$ are independent
($\sigma_w^2 \ge 0$), then Willie's total effective noise
$\mathbf{n}_{wt} = \mathbf{H}_{rw}\mathbf{\Psi}\mathbf{n}_r + \mathbf{n}_w$ follows
$\mathcal{CN}(\mathbf{0}, \sigma_w^2 \mathbf{M})$ (Section II-C, line 177). -/
theorem hasLaw_willieEffectiveNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n_r : Ω → Fin N → ℂ} {n_w : Ω → Fin N_w → ℂ} {σ_w_sq : ℝ} (hσ : 0 ≤ σ_w_sq)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ)
    (hindep : IndepFun n_r n_w P)
    (hnr : HasLaw n_r (properComplexGaussianMeasure 0 ((σ_w_sq : ℂ) • 1)) P)
    (hnw : HasLaw n_w (properComplexGaussianMeasure 0 ((σ_w_sq : ℂ) • 1)) P) :
    HasLaw (fun ω ↦ willieEffectiveNoise H_rw Ψ (n_r ω) (n_w ω))
      (willieNoiseMeasure σ_w_sq H_rw Ψ) P := by
  have hpsd_r : ((σ_w_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
    ofReal_smul_isPosSemidef hσ Matrix.PosSemidef.one
  have hpsd_w : ((σ_w_sq : ℂ) • (1 : Matrix (Fin N_w) (Fin N_w) ℂ)).PosSemidef :=
    ofReal_smul_isPosSemidef hσ Matrix.PosSemidef.one
  have hlin := hnr.affine_properComplexGaussianMeasure hpsd_r (H_rw * Ψ) 0
  have hindep_lin : IndepFun (fun ω ↦ (H_rw * Ψ) *ᵥ n_r ω + 0) n_w P :=
    hindep.comp (by fun_prop : Measurable (fun v : Fin N → ℂ ↦ (H_rw * Ψ) *ᵥ v + 0))
      measurable_id
  have hadd := hasLaw_add_properComplexGaussianMeasure hindep_lin hlin hnw
    ((hpsd_r.mul_mul_conjTranspose_same (H_rw * Ψ))) hpsd_w
  have hmean : (H_rw * Ψ) *ᵥ (0 : Fin N → ℂ) + 0 + 0 = (0 : Fin N_w → ℂ) := by
    simp [Matrix.mulVec_zero]
  have hcov : (H_rw * Ψ) * ((σ_w_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * (H_rw * Ψ)ᴴ +
      (σ_w_sq : ℂ) • (1 : Matrix (Fin N_w) (Fin N_w) ℂ) = willieNoiseCovScaled σ_w_sq H_rw Ψ := by
    rw [willieNoiseCovScaled_def, willieNoiseCov_def, smul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, add_comm]
  rw [hmean, hcov] at hadd
  have hfn : ((fun ω ↦ (H_rw * Ψ) *ᵥ n_r ω + 0) + n_w) =
      fun ω ↦ willieEffectiveNoise H_rw Ψ (n_r ω) (n_w ω) := by
    funext ω; simp [willieEffectiveNoise_def]
  rw [hfn, ← willieNoiseMeasure_def] at hadd
  exact hadd

/-- Under $\mathcal{H}_0$, if $\mathbf{n}_w \sim \mathcal{CN}(\mathbf{0},
\sigma_w^2 \mathbf{I}_{N_w})$, then Willie's received vector $\mathbf{y}_w = \mathbf{n}_w$
follows `willieMeasureH0` (Equation (8)). -/
theorem hasLaw_willieReceivedH0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n_w : Ω → Fin N_w → ℂ} {σ_w_sq : ℝ}
    (hnw : HasLaw n_w (properComplexGaussianMeasure 0 ((σ_w_sq : ℂ) • 1)) P) :
    HasLaw (fun ω ↦ willieReceivedH0 (n_w ω)) (willieMeasureH0 σ_w_sq) P := by
  simpa [willieReceivedH0_def, willieMeasureH0_def, willieCovH0_def] using hnw

/-- Under $\mathcal{H}_1$, if $\mathbf{x} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_{N_a})$,
$\mathbf{n}_r \sim \mathcal{CN}(\mathbf{0}, \sigma_w^2 \mathbf{I}_N)$, and
$\mathbf{n}_w \sim \mathcal{CN}(\mathbf{0}, \sigma_w^2 \mathbf{I}_{N_w})$ are mutually
independent ($P_a \ge 0$, $\sigma_w^2 \ge 0$), then Willie's received vector $\mathbf{y}_w$
follows `willieMeasureH1` (Equation (8)). -/
theorem hasLaw_willieReceivedH1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : Ω → Fin N_a → ℂ} {n_r : Ω → Fin N → ℂ} {n_w : Ω → Fin N_w → ℂ}
    {P_a σ_w_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 ≤ σ_w_sq)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    (hx_nrw : IndepFun x (fun ω ↦ (n_r ω, n_w ω)) P)
    (hnrw : IndepFun n_r n_w P)
    (hx : HasLaw x (properComplexGaussianMeasure 0 1) P)
    (hnr : HasLaw n_r (properComplexGaussianMeasure 0 ((σ_w_sq : ℂ) • 1)) P)
    (hnw : HasLaw n_w (properComplexGaussianMeasure 0 ((σ_w_sq : ℂ) • 1)) P) :
    HasLaw (fun ω ↦ willieReceivedH1 P_a H_rw Θ Ψ H_ar H_aw (x ω) (n_r ω) (n_w ω))
      (willieMeasureH1 P_a σ_w_sq H_rw Θ Ψ H_ar H_aw) P := by
  let L_sig : Matrix (Fin N_w) (Fin N_a) ℂ :=
    (Real.sqrt P_a : ℂ) • effectiveWillieChannel H_rw Θ H_ar H_aw
  have hsig_law : HasLaw (fun ω ↦ L_sig *ᵥ x ω + 0)
      (properComplexGaussianMeasure (L_sig *ᵥ 0 + 0)
        (L_sig * (1 : Matrix (Fin N_a) (Fin N_a) ℂ) * L_sigᴴ)) P :=
    hx.affine_properComplexGaussianMeasure Matrix.PosSemidef.one L_sig 0
  have hnoise_law : HasLaw (fun ω ↦ willieEffectiveNoise H_rw Ψ (n_r ω) (n_w ω))
      (willieNoiseMeasure σ_w_sq H_rw Ψ) P :=
    hasLaw_willieEffectiveNoise hσ H_rw Ψ hnrw hnr hnw
  have hmeas_sig : Measurable (fun v : Fin N_a → ℂ ↦ L_sig *ᵥ v + 0) := by fun_prop
  have hmeas_noise : Measurable (fun p : (Fin N → ℂ) × (Fin N_w → ℂ) ↦
      willieEffectiveNoise H_rw Ψ p.1 p.2) := by
    rw [show (fun p : (Fin N → ℂ) × (Fin N_w → ℂ) ↦ willieEffectiveNoise H_rw Ψ p.1 p.2) =
      fun p ↦ (H_rw * Ψ) *ᵥ p.1 + p.2 from rfl]
    fun_prop
  have hindep_sn : IndepFun (fun ω ↦ L_sig *ᵥ x ω + 0)
      (fun ω ↦ willieEffectiveNoise H_rw Ψ (n_r ω) (n_w ω)) P :=
    hx_nrw.comp hmeas_sig hmeas_noise
  have hpsd_sig : (L_sig * (1 : Matrix (Fin N_a) (Fin N_a) ℂ) * L_sigᴴ).PosSemidef := by
    rw [Matrix.mul_one]
    exact Matrix.posSemidef_self_mul_conjTranspose L_sig
  have hpsd_noise : (willieNoiseCovScaled σ_w_sq H_rw Ψ).PosSemidef :=
    ofReal_smul_isPosSemidef hσ (posDef_willieNoiseCov H_rw Ψ).posSemidef
  have hadd := hasLaw_add_properComplexGaussianMeasure hindep_sn hsig_law hnoise_law hpsd_sig
    hpsd_noise
  have hmean : L_sig *ᵥ (0 : Fin N_a → ℂ) + 0 + 0 = (0 : Fin N_w → ℂ) := by
    simp [Matrix.mulVec_zero]
  have hcov : L_sig * (1 : Matrix (Fin N_a) (Fin N_a) ℂ) * L_sigᴴ +
      willieNoiseCovScaled σ_w_sq H_rw Ψ = willieCovH1 P_a σ_w_sq H_rw Θ Ψ H_ar H_aw := by
    rw [Matrix.mul_one, show L_sig = (Real.sqrt P_a : ℂ) • effectiveWillieChannel H_rw Θ H_ar H_aw
      from rfl, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hPa,
      ← willieSignalCov_def, willieNoiseCovScaled_def, ← willieCovH1_def]
  have hfn : ((fun ω ↦ L_sig *ᵥ x ω + 0) +
      fun ω ↦ willieEffectiveNoise H_rw Ψ (n_r ω) (n_w ω)) =
      fun ω ↦ willieReceivedH1 P_a H_rw Θ Ψ H_ar H_aw (x ω) (n_r ω) (n_w ω) := by
    funext ω
    simp only [Pi.add_apply, willieReceivedH1_def, L_sig, add_zero, Matrix.smul_mulVec]
  rw [hmean, hcov, hfn, ← willieMeasureH1_def] at hadd
  exact hadd

/-- For a single-antenna warden ($N_w = 1$) and purely passive reflecting surface
($\mathbf{\Psi} = \mathbf{0}$), the exact Kullback-Leibler divergence of Equation (8) coincides
with the per-use adopted formula `willieKLDivergence 1` of Equation (10). -/
theorem klDiv_willieMeasureH0_willieMeasureH1_fin_one_zero_psi {P_a σ_w_sq : ℝ}
    (hPa : 0 ≤ P_a) (hσ : 0 < σ_w_sq) (H_rw : Matrix (Fin 1) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin 1) (Fin N_a) ℂ) :
    klDiv (willieMeasureH0 σ_w_sq) (willieMeasureH1 P_a σ_w_sq H_rw Θ 0 H_ar H_aw) =
      ENNReal.ofReal (willieKLDivergence 1 P_a σ_w_sq H_rw Θ 0 H_ar H_aw) := by
  rw [willieMeasureH0_def, willieMeasureH1_def,
    klDiv_properComplexGaussianMeasure_same_mean 0 (posDef_willieCovH0 hσ)
      (posDef_willieCovH1 hPa hσ H_rw Θ 0 H_ar H_aw)]
  set u : ℝ := (willieSignalCov H_rw Θ H_ar H_aw 0 0).re
  have hu_nonneg : 0 ≤ u := by
    simpa [u, Matrix.det_fin_one] using re_det_willieSignalCov_nonneg H_rw Θ H_ar H_aw
  have hu_eq : willieSignalCov H_rw Θ H_ar H_aw 0 0 = (u : ℂ) := by
    have him := (Complex.conj_eq_iff_im.mp (by
      simpa using congrArg (fun M ↦ M 0 0) (isHermitian_willieSignalCov H_rw Θ H_ar H_aw).eq))
    exact Complex.ext rfl him
  have hM_zero : willieNoiseCov H_rw (0 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    simp [willieNoiseCov_def]
  have hC0_det : (willieCovH0 (N_w := 1) σ_w_sq).det.re = σ_w_sq := by
    rw [willieCovH0_def, Matrix.det_fin_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Complex.ofReal_re]
  have hC1_entry :
      willieCovH1 P_a σ_w_sq H_rw Θ 0 H_ar H_aw 0 0 = ((P_a * u + σ_w_sq : ℝ) : ℂ) := by
    rw [willieCovH1_def, hM_zero]
    simp [hu_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq]
  have hC1_det : (willieCovH1 P_a σ_w_sq H_rw Θ 0 H_ar H_aw).det.re = P_a * u + σ_w_sq := by
    rw [Matrix.det_fin_one, hC1_entry, Complex.ofReal_re]
  have hC1_pos : 0 < P_a * u + σ_w_sq := by positivity
  have hC1_inv : (willieCovH1 P_a σ_w_sq H_rw Θ 0 H_ar H_aw)⁻¹ 0 0 =
      (((P_a * u + σ_w_sq)⁻¹ : ℝ) : ℂ) := by
    have hmul := congrArg (fun M ↦ M 0 0)
      (Matrix.mul_nonsing_inv (willieCovH1 P_a σ_w_sq H_rw Θ 0 H_ar H_aw)
        ((Matrix.isUnit_iff_isUnit_det _).mp
          (posDef_willieCovH1 hPa hσ H_rw Θ 0 H_ar H_aw).isUnit))
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, hC1_entry] at hmul
    rw [Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_right hmul
  have htr : ((willieCovH1 P_a σ_w_sq H_rw Θ 0 H_ar H_aw)⁻¹ *
      willieCovH0 (N_w := 1) σ_w_sq).trace.re = σ_w_sq / (P_a * u + σ_w_sq) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply, hC1_inv,
      willieCovH0_def, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv, mul_comm]
  have hγ : willieSINR P_a σ_w_sq H_rw Θ 0 H_ar H_aw = u * P_a / σ_w_sq := by
    rw [willieSINR_def, hM_zero, Matrix.det_one, Complex.one_re, one_mul,
      Matrix.det_fin_one, hu_eq, Complex.ofReal_re]
  have h1γ : 1 + willieSINR P_a σ_w_sq H_rw Θ 0 H_ar H_aw = (P_a * u + σ_w_sq) / σ_w_sq := by
    rw [hγ]; field_simp [hσ.ne']; ring
  have hdiv : willieSINR P_a σ_w_sq H_rw Θ 0 H_ar H_aw /
      (1 + willieSINR P_a σ_w_sq H_rw Θ 0 H_ar H_aw) = 1 - σ_w_sq / (P_a * u + σ_w_sq) := by
    rw [h1γ, hγ]; field_simp [hσ.ne', hC1_pos.ne']; ring
  rw [hC1_det, hC0_det, htr, Fintype.card_fin, Nat.cast_one, willieKLDivergence_def,
    klDivergenceD01_def, one_mul, hdiv, h1γ]
  ring_nf

/-- Across `L` i.i.d. channel uses in the single-antenna passive baseline ($N_w = 1$,
$\mathbf{\Psi} = \mathbf{0}$), `L • klDiv` equals `ENNReal.ofReal (willieKLDivergence L ...)`. -/
theorem nsmul_klDiv_willieMeasureH0_willieMeasureH1_fin_one_zero_psi (L : ℕ) {P_a σ_w_sq : ℝ}
    (hPa : 0 ≤ P_a) (hσ : 0 < σ_w_sq) (H_rw : Matrix (Fin 1) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin 1) (Fin N_a) ℂ) :
    (L : ℝ≥0∞) * klDiv (willieMeasureH0 σ_w_sq) (willieMeasureH1 P_a σ_w_sq H_rw Θ 0 H_ar H_aw) =
      ENNReal.ofReal (willieKLDivergence (L : ℝ) P_a σ_w_sq H_rw Θ 0 H_ar H_aw) := by
  rw [klDiv_willieMeasureH0_willieMeasureH1_fin_one_zero_psi hPa hσ H_rw Θ H_ar H_aw,
    ← ENNReal.ofReal_natCast L, ← ENNReal.ofReal_mul (Nat.cast_nonneg L), willieKLDivergence_def,
    willieKLDivergence_def, klDivergenceD01_def, klDivergenceD01_def, one_mul]

/-- Zero-power ($P_a = 0$) boundary diagnostic for an active HR-RIS ($K = 1, N = N_a = N_w = 1$):
even with $\mathbb{Q} = \mathrm{univ}$, `HasUnitPassiveModulus`, $[0, 2\pi)$ phases, and nonzero
channels, active relay noise amplifies the $\mathcal{H}_1$ variance ($|\mathbf{M}| > 1$), so
the exact Equation (8) Gaussian KL divergence is strictly positive whereas Equation (10) vanishes.
-/
theorem klDiv_willieMeasureH0_willieMeasureH1_fin_one_ne_of_active :
    ∃ (Q : Finset (Fin 1)) (H_rw H_ar H_aw : Matrix (Fin 1) (Fin 1) ℂ)
      (β : Fin 1 → ℂ) (μ : Fin 1 → ℝ),
      Q = Finset.univ ∧ activeCount Q = 1 ∧
      HasUnitPassiveModulus Q β ∧ (∀ i, μ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      H_rw ≠ 0 ∧ H_ar ≠ 0 ∧ H_aw ≠ 0 ∧
      let Θ := thetaMatrix Q β μ; let Ψ := psiMatrix Q β μ
      willieKLDivergence 1 0 1 H_rw Θ Ψ H_ar H_aw = 0 ∧
      0 < klDiv (willieMeasureH0 1) (willieMeasureH1 0 1 H_rw Θ Ψ H_ar H_aw) := by
  let I1 : Matrix (Fin 1) (Fin 1) ℂ := 1
  let β0 : Fin 1 → ℂ := fun _ ↦ 1
  let μ0 : Fin 1 → ℝ := fun _ ↦ 0
  have hΘ : thetaMatrix (Finset.univ : Finset (Fin 1)) β0 μ0 = I1 := by
    rw [thetaMatrix_def]; dsimp only [I1]; rw [← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i; simp [β0, μ0])
  have hΨ : psiMatrix (Finset.univ : Finset (Fin 1)) β0 μ0 = I1 := by
    rw [psiMatrix_def]; dsimp only [I1]; rw [← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i; simp [β0, μ0])
  refine ⟨Finset.univ, I1, I1, I1, β0, μ0, rfl, by simp [activeCount_def],
    hasUnitPassiveModulus_univ β0, fun _ ↦ ⟨le_rfl, Real.two_pi_pos⟩,
    one_ne_zero, one_ne_zero, one_ne_zero, ?_, ?_⟩
  · rw [hΘ, hΨ]; exact willieKLDivergence_zero_power 1 1 I1 I1 I1 I1 I1
  · rw [hΘ, hΨ]
    rw [willieMeasureH0_def, willieMeasureH1_def,
      klDiv_properComplexGaussianMeasure_same_mean 0 (posDef_willieCovH0 zero_lt_one)
        (posDef_willieCovH1 le_rfl zero_lt_one I1 I1 I1 I1 I1)]
    have hC0 : willieCovH0 (N_w := 1) 1 = I1 := by simp [willieCovH0_def, I1]
    have hC1 : willieCovH1 0 1 I1 I1 I1 I1 I1 = (2 : ℂ) • I1 := by
      rw [willieCovH1_def, Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul,
        willieNoiseCov_def, two_smul]
      simp [I1]
    have hC1_det : ((2 : ℂ) • I1).det.re = 2 := by
      rw [Matrix.det_fin_one]; norm_num
    have hC1_inv : ((2 : ℂ) • I1)⁻¹ = (2⁻¹ : ℂ) • I1 := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
    have htr : (((2 : ℂ) • I1)⁻¹ * I1).trace.re = 1 / 2 := by
      rw [hC1_inv, Matrix.mul_one, Matrix.trace_smul]
      simp only [I1, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one]
      norm_num
    rw [hC0, hC1, Matrix.det_one, Complex.one_re, hC1_det, div_one, htr, Fintype.card_fin,
      Nat.cast_one, ENNReal.ofReal_pos]
    linarith [half_lt_log_two]

/-- Under all Section II–IV standing hypotheses ($N = N_a = N_b = N_w = 1$, $K = 1$, positive
budgets and noise variances $\sigma_b^2 = \sigma_w^2$, `HasUnitPassiveModulus`, $[0, 2\pi)$ phases,
all channels nonzero, $0 < \mathrm{Re}\,\det(\mathbf{U}_w)$, and joint feasibility `IsFeasibleP1` /
`IsFeasibleP1WithRelayBudget`), Equation (10)'s scalar formula `willieKLDivergence` strictly
underestimates the exact Equation (8) Gaussian KL divergence both per channel use ($1$) and across
$L$ channel uses. -/
theorem klDiv_willieMeasureH0_willieMeasureH1_fin_one_ne_of_active_pos_power :
    ∃ (Q : Finset (Fin 1)) (ε P_a P_a_max P_r_max σ_b_sq σ_w_sq : ℝ) (L : ℕ)
      (H_rb H_rw H_ar H_aw : Matrix (Fin 1) (Fin 1) ℂ) (β : Fin 1 → ℂ) (μ : Fin 1 → ℝ),
      activeCount Q = 1 ∧ 0 < ε ∧ 0 < P_a ∧ P_a ≤ P_a_max ∧ 0 < P_r_max ∧ 0 < (L : ℝ) ∧
      0 < σ_b_sq ∧ 0 < σ_w_sq ∧ σ_b_sq = σ_w_sq ∧ HasUnitPassiveModulus Q β ∧
      (∀ i, μ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      H_rb ≠ 0 ∧ H_rw ≠ 0 ∧ H_ar ≠ 0 ∧ H_aw ≠ 0 ∧
      0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re ∧
      IsFeasibleP1 Q ε P_a_max (L : ℝ) σ_w_sq H_rw H_ar H_aw β μ P_a ∧
      IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq
        H_rb H_rw H_ar H_aw β μ P_a ∧
      ENNReal.ofReal (willieKLDivergence 1 P_a σ_w_sq H_rw
        (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw) <
        klDiv (willieMeasureH0 σ_w_sq) (willieMeasureH1 P_a σ_w_sq H_rw
          (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw) ∧
      ENNReal.ofReal (willieKLDivergence (L : ℝ) P_a σ_w_sq H_rw
        (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw) <
        (L : ℝ≥0∞) * klDiv (willieMeasureH0 σ_w_sq) (willieMeasureH1 P_a σ_w_sq H_rw
          (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw) := by
  let I1 : Matrix (Fin 1) (Fin 1) ℂ := 1
  let β0 : Fin 1 → ℂ := fun _ ↦ 1
  let μ0 : Fin 1 → ℝ := fun _ ↦ 0
  have hΘ : thetaMatrix (Finset.univ : Finset (Fin 1)) β0 μ0 = I1 := by
    rw [thetaMatrix_def]; dsimp only [I1]; rw [← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i; simp [β0, μ0])
  have hΨ : psiMatrix (Finset.univ : Finset (Fin 1)) β0 μ0 = I1 := by
    rw [psiMatrix_def]; dsimp only [I1]; rw [← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i; simp [β0, μ0])
  have hU : willieSignalCov I1 I1 I1 I1 = (4 : ℂ) • I1 := by
    rw [willieSignalCov_def, effectiveWillieChannel_def]
    ext i j; fin_cases i; fin_cases j; simp [I1, Matrix.mul_apply]; norm_num
  have hU_det : (willieSignalCov I1 I1 I1 I1).det.re = 4 := by
    rw [hU, Matrix.det_fin_one]; simp [I1]
  have hM : willieNoiseCov I1 I1 = (2 : ℂ) • I1 := by
    rw [willieNoiseCov_def, two_smul]; simp [I1]
  have hM_det : (willieNoiseCov I1 I1).det.re = 2 := by
    rw [hM, Matrix.det_fin_one]; norm_num
  have hγ : willieSINR (1 / 4000) 1 I1 I1 I1 I1 I1 = 1 / 2000 := by
    rw [willieSINR_def, hU_det, hM_det]; norm_num
  have hkl100_le :
      willieKLDivergence (100 : ℝ) (1 / 4000) 1 I1 I1 I1 I1 I1 ≤ 2 * (1 / 100 : ℝ) ^ 2 := by
    rw [willieKLDivergence_def, hγ]
    have hle := klDivergenceD01_le_mul_sq (by norm_num : (0 : ℝ) ≤ 100)
      (by norm_num : (0 : ℝ) ≤ 1 / 2000)
    linarith
  have hkl1_le : willieKLDivergence 1 (1 / 4000) 1 I1 I1 I1 I1 I1 ≤ (1 / 4000000 : ℝ) := by
    rw [willieKLDivergence_def, hγ]
    have hle := klDivergenceD01_le_mul_sq zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2000)
    linarith
  have hβ0 : HasUnitPassiveModulus (Finset.univ : Finset (Fin 1)) β0 :=
    hasUnitPassiveModulus_univ β0
  have hfeas1 : IsFeasibleP1 (Finset.univ : Finset (Fin 1)) (1 / 100) 1 (100 : ℕ) 1
      I1 I1 I1 β0 μ0 (1 / 4000) := by
    refine ⟨?_, hβ0, by norm_num, by norm_num⟩
    rw [hΘ, hΨ]
    simpa using hkl100_le
  have hPr : relayTransmitPower (1 / 4000) 1 I1 I1 ≤ 10 := by
    rw [relayTransmitPower_def]
    simp only [I1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one,
      Complex.add_re, Complex.ofReal_re]
    norm_num
  have hfeas_rb : IsFeasibleP1WithRelayBudget (Finset.univ : Finset (Fin 1)) (1 / 100) 1 10
      (100 : ℕ) 1 1 I1 I1 I1 I1 β0 μ0 (1 / 4000) := by
    refine ⟨hfeas1, ?_⟩
    rw [hΨ]
    exact hPr
  have hC0 : willieCovH0 (N_w := 1) 1 = I1 := by simp [willieCovH0_def, I1]
  have hC1 : willieCovH1 (1 / 4000) 1 I1 I1 I1 I1 I1 = ((2001 / 1000 : ℝ) : ℂ) • I1 := by
    rw [willieCovH1_def, hU, hM]
    ext i j; fin_cases i; fin_cases j
    simp only [I1, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    norm_num
  have hC1_det : (((2001 / 1000 : ℝ) : ℂ) • I1).det.re = 2001 / 1000 := by
    rw [Matrix.det_fin_one, show I1 = 1 from rfl, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Complex.ofReal_re]
  have hC1_inv : (((2001 / 1000 : ℝ) : ℂ) • I1)⁻¹ = ((1000 / 2001 : ℝ) : ℂ) • I1 := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, show I1 * I1 = I1 from Matrix.one_mul 1, smul_smul,
      ← Complex.ofReal_mul]
    norm_num
  have htr : ((((2001 / 1000 : ℝ) : ℂ) • I1)⁻¹ * I1).trace.re = 1000 / 2001 := by
    rw [hC1_inv, Matrix.mul_one, Matrix.trace_smul]
    simp only [I1, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one,
      Complex.ofReal_re]
  have hkl_true :
      klDiv (willieMeasureH0 (N_w := 1) 1) (willieMeasureH1 (1 / 4000) 1 I1 I1 I1 I1 I1) =
        ENNReal.ofReal (Real.log (2001 / 1000) - 1001 / 2001) := by
    rw [willieMeasureH0_def, willieMeasureH1_def,
      klDiv_properComplexGaussianMeasure_same_mean 0 (posDef_willieCovH0 zero_lt_one)
        (posDef_willieCovH1 (by norm_num) zero_lt_one I1 I1 I1 I1 I1),
      hC0, hC1, Matrix.det_one, Complex.one_re, hC1_det, div_one, htr, Fintype.card_fin,
      Nat.cast_one]
    ring_nf
  have hlog2_lt : Real.log 2 < Real.log (2001 / 1000) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have htrue_gt : (1 / 10 : ℝ) < Real.log (2001 / 1000) - 1001 / 2001 := by
    linarith [Real.log_two_gt_d9]
  have hlt1_real : willieKLDivergence 1 (1 / 4000) 1 I1 I1 I1 I1 I1 <
      Real.log (2001 / 1000) - 1001 / 2001 := by linarith
  have hlt1 : ENNReal.ofReal (willieKLDivergence 1 (1 / 4000) 1 I1 I1 I1 I1 I1) <
      klDiv (willieMeasureH0 (N_w := 1) 1) (willieMeasureH1 (1 / 4000) 1 I1 I1 I1 I1 I1) := by
    rw [hkl_true, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    exact hlt1_real
  have hltL : ENNReal.ofReal (willieKLDivergence (100 : ℕ) (1 / 4000) 1 I1 I1 I1 I1 I1) <
      ((100 : ℕ) : ℝ≥0∞) *
        klDiv (willieMeasureH0 (N_w := 1) 1) (willieMeasureH1 (1 / 4000) 1 I1 I1 I1 I1 I1) := by
    rw [hkl_true, ← ENNReal.ofReal_natCast 100, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hmul : willieKLDivergence ((100 : ℕ) : ℝ) (1 / 4000) 1 I1 I1 I1 I1 I1 =
        (100 : ℝ) * willieKLDivergence 1 (1 / 4000) 1 I1 I1 I1 I1 I1 := by
      simp only [willieKLDivergence_def, klDivergenceD01_def, one_mul, Nat.cast_ofNat]
    rw [hmul]
    linarith
  refine ⟨Finset.univ, 1 / 100, 1 / 4000, 1, 10, 1, 1, 100, I1, I1, I1, I1, β0, μ0,
    by simp [activeCount_def], by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    zero_lt_one, zero_lt_one, rfl, hβ0, fun _ ↦ ⟨le_rfl, Real.two_pi_pos⟩,
    one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero,
    by rw [hΘ, hU_det]; norm_num, hfeas1, hfeas_rb, ?_, ?_⟩
  · simpa only [hΘ, hΨ] using hlt1
  · simpa only [hΘ, hΨ] using hltL


/-- Active-element index dimension equals $K = |\mathbb{Q}|$. -/
theorem card_activeElem_eq_activeCount (Q : Finset (Fin N)) :
    Fintype.card {n : Fin N // n ∈ Q} = activeCount Q :=
  Fintype.card_coe Q

/-- Canonical $N \times K$ embedding matrix mapping $K$-dimensional active-element vectors into
$\mathbb{C}^N$. -/
def activeEmbedMatrix (Q : Finset (Fin N)) : Matrix (Fin N) {n : Fin N // n ∈ Q} ℂ :=
  Matrix.of fun i j ↦ if i = j.1 then 1 else 0

/-- Zero-extension of the $K$-dimensional active-element noise vector
$\mathbf{n}_r \in \mathbb{C}^K$ ($K = |\mathbb{Q}|$) to $\mathbb{C}^N$ on passive coordinates
$n \notin \mathbb{Q}$. -/
def activeNoiseExtend (Q : Finset (Fin N)) (n_r : {n : Fin N // n ∈ Q} → ℂ) : Fin N → ℂ :=
  fun i ↦ if hi : i ∈ Q then n_r ⟨i, hi⟩ else 0

theorem activeNoiseExtend_eq_mulVec (Q : Finset (Fin N)) (n_r : {n : Fin N // n ∈ Q} → ℂ) :
    activeNoiseExtend Q n_r = activeEmbedMatrix Q *ᵥ n_r := by
  ext i
  simp only [activeNoiseExtend, Matrix.mulVec, dotProduct, activeEmbedMatrix, Matrix.of_apply,
    ite_mul, one_mul, zero_mul]
  by_cases hi : i ∈ Q
  · simp only [hi, ↓reduceDIte]
    symm
    rw [Finset.sum_eq_single (⟨i, hi⟩ : {n : Fin N // n ∈ Q})]
    · simp
    · intro j _ hj
      have hij : i ≠ j.1 := fun h ↦ hj (Subtype.ext h.symm)
      simp [hij]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hi, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hij : i ≠ j.1 := fun h ↦ hi (h ▸ j.2)
    simp [hij]

private theorem activeEmbedMatrix_mul_conjTranspose (Q : Finset (Fin N)) :
    activeEmbedMatrix Q * (activeEmbedMatrix Q)ᴴ =
      Matrix.diagonal (fun i : Fin N ↦ if i ∈ Q then (1 : ℂ) else 0) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, activeEmbedMatrix, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    by_cases hi : i ∈ Q
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro j _ hj
        have hij : i ≠ j.1 := fun h ↦ hj (Subtype.ext h.symm)
        simp [hij]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hij : i ≠ j.1 := fun h ↦ hi (h ▸ j.2)
        simp [hij]
  · simp only [hik, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j.1
    · have hkj : k ≠ j.1 := fun h ↦ hik (hij.trans h.symm)
      simp [hij, hkj]
    · simp [hij]

private theorem psiMatrix_mul_activeEmbed_mul_conjTranspose (Q : Finset (Fin N))
    (β : Fin N → ℂ) (μ : Fin N → ℝ) :
    (psiMatrix Q β μ * activeEmbedMatrix Q) * (psiMatrix Q β μ * activeEmbedMatrix Q)ᴴ =
      psiMatrix Q β μ * (psiMatrix Q β μ)ᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (activeEmbedMatrix Q),
    activeEmbedMatrix_mul_conjTranspose, psiMatrix_def, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i ↦ by by_cases hi : i ∈ Q <;> simp [hi])

/-- Exact $K$-dimensional active-relay noise law for Bob (Section II-B, line 150): if
$\mathbf{n}_r \sim \mathcal{CN}(\mathbf{0}, \sigma_r^2 \mathbf{I}_K)$ ($K = |\mathbb{Q}|$) and
$\mathbf{n}_b \sim \mathcal{CN}(\mathbf{0}, \sigma_b^2 \mathbf{I}_{N_b})$ are independent with
$\sigma_r^2 = \sigma_b^2 \ge 0$, then Bob's total effective noise
$\mathbf{n}_{bt} = \mathbf{H}_{rb}\mathbf{\Psi}\mathbf{n}_r^{\mathrm{ext}} + \mathbf{n}_b$
follows $\mathcal{CN}(\mathbf{0}, \sigma_b^2 \mathbf{R})$. -/
theorem hasLaw_bobEffectiveNoise_active {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Q : Finset (Fin N)) {n_r : Ω → {n : Fin N // n ∈ Q} → ℂ} {n_b : Ω → Fin N_b → ℂ}
    {σ_r_sq σ_b_sq : ℝ} (hσ : 0 ≤ σ_b_sq) (hσr : σ_r_sq = σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ)
    (hindep : IndepFun n_r n_b P)
    (hnr : HasLaw n_r (properComplexGaussianMeasure 0 ((σ_r_sq : ℂ) • 1)) P)
    (hnb : HasLaw n_b (properComplexGaussianMeasure 0 ((σ_b_sq : ℂ) • 1)) P) :
    HasLaw (fun ω ↦ bobEffectiveNoise H_rb (psiMatrix Q β μ) (activeNoiseExtend Q (n_r ω))
      (n_b ω)) (bobNoiseMeasure σ_b_sq H_rb (psiMatrix Q β μ)) P := by
  subst hσr
  let Ψ := psiMatrix Q β μ
  let L_r : Matrix (Fin N_b) {n : Fin N // n ∈ Q} ℂ := H_rb * Ψ * activeEmbedMatrix Q
  have hpsd_r : ((σ_r_sq : ℂ) • (1 : Matrix {n : Fin N // n ∈ Q}
      {n : Fin N // n ∈ Q} ℂ)).PosSemidef :=
    ofReal_smul_isPosSemidef hσ Matrix.PosSemidef.one
  have hpsd_b : ((σ_r_sq : ℂ) • (1 : Matrix (Fin N_b) (Fin N_b) ℂ)).PosSemidef :=
    ofReal_smul_isPosSemidef hσ Matrix.PosSemidef.one
  have hlin := hnr.affine_properComplexGaussianMeasure hpsd_r L_r 0
  have hindep_lin : IndepFun (fun ω ↦ L_r *ᵥ n_r ω + 0) n_b P :=
    hindep.comp (by fun_prop : Measurable (fun v : {n : Fin N // n ∈ Q} → ℂ ↦ L_r *ᵥ v + 0))
      measurable_id
  have hadd := hasLaw_add_properComplexGaussianMeasure hindep_lin hlin hnb
    (hpsd_r.mul_mul_conjTranspose_same L_r) hpsd_b
  have hmean : L_r *ᵥ (0 : {n : Fin N // n ∈ Q} → ℂ) + 0 + 0 = (0 : Fin N_b → ℂ) := by
    simp [Matrix.mulVec_zero]
  have hL : L_r * L_rᴴ = (H_rb * Ψ) * (H_rb * Ψ)ᴴ := by
    calc L_r * L_rᴴ
        = H_rb * ((Ψ * activeEmbedMatrix Q) * (Ψ * activeEmbedMatrix Q)ᴴ) * H_rbᴴ := by
            simp only [L_r, Matrix.mul_assoc, Matrix.conjTranspose_mul]
      _ = H_rb * (Ψ * Ψᴴ) * H_rbᴴ := by rw [psiMatrix_mul_activeEmbed_mul_conjTranspose]
      _ = (H_rb * Ψ) * (H_rb * Ψ)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hcov : L_r * ((σ_r_sq : ℂ) • (1 : Matrix {n : Fin N // n ∈ Q}
        {n : Fin N // n ∈ Q} ℂ)) * L_rᴴ +
      (σ_r_sq : ℂ) • (1 : Matrix (Fin N_b) (Fin N_b) ℂ) = bobNoiseCovScaled σ_r_sq H_rb Ψ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hL, bobNoiseCovScaled_def,
      bobNoiseCov_def, smul_add, add_comm]
  have hfn : ((fun ω ↦ L_r *ᵥ n_r ω + 0) + n_b) =
      fun ω ↦ bobEffectiveNoise H_rb Ψ (activeNoiseExtend Q (n_r ω)) (n_b ω) := by
    funext ω
    simp only [Pi.add_apply, add_zero, bobEffectiveNoise_def, activeNoiseExtend_eq_mulVec, L_r,
      Matrix.mulVec_mulVec]
  rw [hmean, hcov, hfn, ← bobNoiseMeasure_def] at hadd
  exact hadd

/-- Exact $K$-dimensional active-relay noise law for Willie (Section II-C, line 177): if
$\mathbf{n}_r \sim \mathcal{CN}(\mathbf{0}, \sigma_r^2 \mathbf{I}_K)$ ($K = |\mathbb{Q}|$) and
$\mathbf{n}_w \sim \mathcal{CN}(\mathbf{0}, \sigma_w^2 \mathbf{I}_{N_w})$ are independent with
$\sigma_r^2 = \sigma_w^2 \ge 0$, then Willie's total effective noise
$\mathbf{n}_{wt} = \mathbf{H}_{rw}\mathbf{\Psi}\mathbf{n}_r^{\mathrm{ext}} + \mathbf{n}_w$
follows $\mathcal{CN}(\mathbf{0}, \sigma_w^2 \mathbf{M})$. -/
theorem hasLaw_willieEffectiveNoise_active {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Q : Finset (Fin N)) {n_r : Ω → {n : Fin N // n ∈ Q} → ℂ} {n_w : Ω → Fin N_w → ℂ}
    {σ_r_sq σ_w_sq : ℝ} (hσ : 0 ≤ σ_w_sq) (hσr : σ_r_sq = σ_w_sq)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ)
    (hindep : IndepFun n_r n_w P)
    (hnr : HasLaw n_r (properComplexGaussianMeasure 0 ((σ_r_sq : ℂ) • 1)) P)
    (hnw : HasLaw n_w (properComplexGaussianMeasure 0 ((σ_w_sq : ℂ) • 1)) P) :
    HasLaw (fun ω ↦ willieEffectiveNoise H_rw (psiMatrix Q β μ) (activeNoiseExtend Q (n_r ω))
      (n_w ω)) (willieNoiseMeasure σ_w_sq H_rw (psiMatrix Q β μ)) P := by
  subst hσr
  let Ψ := psiMatrix Q β μ
  let L_r : Matrix (Fin N_w) {n : Fin N // n ∈ Q} ℂ := H_rw * Ψ * activeEmbedMatrix Q
  have hpsd_r : ((σ_r_sq : ℂ) • (1 : Matrix {n : Fin N // n ∈ Q}
      {n : Fin N // n ∈ Q} ℂ)).PosSemidef :=
    ofReal_smul_isPosSemidef hσ Matrix.PosSemidef.one
  have hpsd_w : ((σ_r_sq : ℂ) • (1 : Matrix (Fin N_w) (Fin N_w) ℂ)).PosSemidef :=
    ofReal_smul_isPosSemidef hσ Matrix.PosSemidef.one
  have hlin := hnr.affine_properComplexGaussianMeasure hpsd_r L_r 0
  have hindep_lin : IndepFun (fun ω ↦ L_r *ᵥ n_r ω + 0) n_w P :=
    hindep.comp (by fun_prop : Measurable (fun v : {n : Fin N // n ∈ Q} → ℂ ↦ L_r *ᵥ v + 0))
      measurable_id
  have hadd := hasLaw_add_properComplexGaussianMeasure hindep_lin hlin hnw
    (hpsd_r.mul_mul_conjTranspose_same L_r) hpsd_w
  have hmean : L_r *ᵥ (0 : {n : Fin N // n ∈ Q} → ℂ) + 0 + 0 = (0 : Fin N_w → ℂ) := by
    simp [Matrix.mulVec_zero]
  have hL : L_r * L_rᴴ = (H_rw * Ψ) * (H_rw * Ψ)ᴴ := by
    calc L_r * L_rᴴ
        = H_rw * ((Ψ * activeEmbedMatrix Q) * (Ψ * activeEmbedMatrix Q)ᴴ) * H_rwᴴ := by
            simp only [L_r, Matrix.mul_assoc, Matrix.conjTranspose_mul]
      _ = H_rw * (Ψ * Ψᴴ) * H_rwᴴ := by rw [psiMatrix_mul_activeEmbed_mul_conjTranspose]
      _ = (H_rw * Ψ) * (H_rw * Ψ)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hcov : L_r * ((σ_r_sq : ℂ) • (1 : Matrix {n : Fin N // n ∈ Q}
        {n : Fin N // n ∈ Q} ℂ)) * L_rᴴ +
      (σ_r_sq : ℂ) • (1 : Matrix (Fin N_w) (Fin N_w) ℂ) = willieNoiseCovScaled σ_r_sq H_rw Ψ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hL, willieNoiseCovScaled_def,
      willieNoiseCov_def, smul_add, add_comm]
  have hfn : ((fun ω ↦ L_r *ᵥ n_r ω + 0) + n_w) =
      fun ω ↦ willieEffectiveNoise H_rw Ψ (activeNoiseExtend Q (n_r ω)) (n_w ω) := by
    funext ω
    simp only [Pi.add_apply, add_zero, willieEffectiveNoise_def, activeNoiseExtend_eq_mulVec, L_r,
      Matrix.mulVec_mulVec]
  rw [hmean, hcov, hfn, ← willieNoiseMeasure_def] at hadd
  exact hadd

/-- Under $\mathcal{H}_1$ with $K$-dimensional active relay noise $\mathbf{n}_r \sim
\mathcal{CN}(\mathbf{0}, \sigma_r^2 \mathbf{I}_K)$ ($K = |\mathbb{Q}|$, $\sigma_r^2 =
\sigma_w^2$), Willie's received vector follows `willieMeasureH1` (Equation (8)). -/
theorem hasLaw_willieReceivedH1_active {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Q : Finset (Fin N)) {x : Ω → Fin N_a → ℂ} {n_r : Ω → {n : Fin N // n ∈ Q} → ℂ}
    {n_w : Ω → Fin N_w → ℂ} {P_a σ_r_sq σ_w_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 ≤ σ_w_sq)
    (hσr : σ_r_sq = σ_w_sq) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (β : Fin N → ℂ) (μ : Fin N → ℝ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    (hx_nrw : IndepFun x (fun ω ↦ (n_r ω, n_w ω)) P)
    (hnrw : IndepFun n_r n_w P)
    (hx : HasLaw x (properComplexGaussianMeasure 0 1) P)
    (hnr : HasLaw n_r (properComplexGaussianMeasure 0 ((σ_r_sq : ℂ) • 1)) P)
    (hnw : HasLaw n_w (properComplexGaussianMeasure 0 ((σ_w_sq : ℂ) • 1)) P) :
    HasLaw (fun ω ↦ willieReceivedH1 P_a H_rw (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw
      (x ω) (activeNoiseExtend Q (n_r ω)) (n_w ω))
      (willieMeasureH1 P_a σ_w_sq H_rw (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw) P := by
  let Θ := thetaMatrix Q β μ
  let Ψ := psiMatrix Q β μ
  let L_sig : Matrix (Fin N_w) (Fin N_a) ℂ :=
    (Real.sqrt P_a : ℂ) • effectiveWillieChannel H_rw Θ H_ar H_aw
  have hsig_law : HasLaw (fun ω ↦ L_sig *ᵥ x ω + 0)
      (properComplexGaussianMeasure (L_sig *ᵥ 0 + 0)
        (L_sig * (1 : Matrix (Fin N_a) (Fin N_a) ℂ) * L_sigᴴ)) P :=
    hx.affine_properComplexGaussianMeasure Matrix.PosSemidef.one L_sig 0
  have hnoise_law : HasLaw (fun ω ↦ willieEffectiveNoise H_rw Ψ (activeNoiseExtend Q (n_r ω))
      (n_w ω)) (willieNoiseMeasure σ_w_sq H_rw Ψ) P :=
    hasLaw_willieEffectiveNoise_active Q hσ hσr H_rw β μ hnrw hnr hnw
  have hmeas_sig : Measurable (fun v : Fin N_a → ℂ ↦ L_sig *ᵥ v + 0) := by fun_prop
  have hmeas_noise : Measurable (fun p : ({n : Fin N // n ∈ Q} → ℂ) × (Fin N_w → ℂ) ↦
      willieEffectiveNoise H_rw Ψ (activeNoiseExtend Q p.1) p.2) := by
    rw [show (fun p : ({n : Fin N // n ∈ Q} → ℂ) × (Fin N_w → ℂ) ↦
        willieEffectiveNoise H_rw Ψ (activeNoiseExtend Q p.1) p.2) =
      fun p ↦ (H_rw * Ψ * activeEmbedMatrix Q) *ᵥ p.1 + p.2 from by
        ext p i; simp [willieEffectiveNoise_def, activeNoiseExtend_eq_mulVec, Matrix.mulVec_mulVec]]
    fun_prop
  have hindep_sn : IndepFun (fun ω ↦ L_sig *ᵥ x ω + 0)
      (fun ω ↦ willieEffectiveNoise H_rw Ψ (activeNoiseExtend Q (n_r ω)) (n_w ω)) P :=
    hx_nrw.comp hmeas_sig hmeas_noise
  have hpsd_sig : (L_sig * (1 : Matrix (Fin N_a) (Fin N_a) ℂ) * L_sigᴴ).PosSemidef := by
    rw [Matrix.mul_one]
    exact Matrix.posSemidef_self_mul_conjTranspose L_sig
  have hpsd_noise : (willieNoiseCovScaled σ_w_sq H_rw Ψ).PosSemidef :=
    ofReal_smul_isPosSemidef hσ (posDef_willieNoiseCov H_rw Ψ).posSemidef
  have hadd := hasLaw_add_properComplexGaussianMeasure hindep_sn hsig_law hnoise_law hpsd_sig
    hpsd_noise
  have hmean : L_sig *ᵥ (0 : Fin N_a → ℂ) + 0 + 0 = (0 : Fin N_w → ℂ) := by
    simp [Matrix.mulVec_zero]
  have hcov : L_sig * (1 : Matrix (Fin N_a) (Fin N_a) ℂ) * L_sigᴴ +
      willieNoiseCovScaled σ_w_sq H_rw Ψ = willieCovH1 P_a σ_w_sq H_rw Θ Ψ H_ar H_aw := by
    rw [Matrix.mul_one, show L_sig = (Real.sqrt P_a : ℂ) • effectiveWillieChannel H_rw Θ H_ar H_aw
      from rfl, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hPa,
      ← willieSignalCov_def, willieNoiseCovScaled_def, ← willieCovH1_def]
  have hfn : ((fun ω ↦ L_sig *ᵥ x ω + 0) +
      fun ω ↦ willieEffectiveNoise H_rw Ψ (activeNoiseExtend Q (n_r ω)) (n_w ω)) =
      fun ω ↦ willieReceivedH1 P_a H_rw Θ Ψ H_ar H_aw (x ω) (activeNoiseExtend Q (n_r ω))
        (n_w ω) := by
    funext ω
    simp only [Pi.add_apply, willieReceivedH1_def, L_sig, add_zero, Matrix.smul_mulVec]
  rw [hmean, hcov, hfn, ← willieMeasureH1_def] at hadd
  exact hadd

/-- Passive-RIS ($K = 0$, $\mathbb{Q} = \emptyset$, $\mathbf{\Psi} = \mathbf{0}$) boundary
diagnostic for a multi-antenna warden ($N_w = 2$) at positive transmit power $P_a > 0$: even
with `HasUnitPassiveModulus`, $[0, 2\pi)$ phases, and nonzero channels, the scalar Eq. (10)
formula strictly underestimates the exact Eq. (8) Gaussian KL divergence both when $\mathbf{U}_w$
is full-rank ($\mathbf{U}_w = \mathbf{I}_2$) and when $\mathbf{U}_w$ is singular/rank-1
($|\mathbf{U}_w| = 0$). -/
theorem klDiv_willieMeasureH0_willieMeasureH1_fin_two_ne_passive :
    (∃ (H_rw : Matrix (Fin 2) (Fin 1) ℂ) (H_ar : Matrix (Fin 1) (Fin 2) ℂ)
      (H_aw : Matrix (Fin 2) (Fin 2) ℂ) (β : Fin 1 → ℂ) (μ : Fin 1 → ℝ),
      HasUnitPassiveModulus (∅ : Finset (Fin 1)) β ∧
      (∀ i, μ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      H_rw ≠ 0 ∧ H_ar ≠ 0 ∧ H_aw ≠ 0 ∧
      let Θ := thetaMatrix (∅ : Finset (Fin 1)) β μ
      let Ψ := psiMatrix (∅ : Finset (Fin 1)) β μ
      0 < (willieSignalCov H_rw Θ H_ar H_aw).det.re ∧
      ENNReal.ofReal (willieKLDivergence 1 1 1 H_rw Θ Ψ H_ar H_aw) <
        klDiv (willieMeasureH0 1) (willieMeasureH1 1 1 H_rw Θ Ψ H_ar H_aw)) ∧
    (∃ (H_rw : Matrix (Fin 2) (Fin 1) ℂ) (H_ar : Matrix (Fin 1) (Fin 1) ℂ)
      (H_aw : Matrix (Fin 2) (Fin 1) ℂ) (β : Fin 1 → ℂ) (μ : Fin 1 → ℝ),
      HasUnitPassiveModulus (∅ : Finset (Fin 1)) β ∧
      (∀ i, μ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      H_rw ≠ 0 ∧ H_ar ≠ 0 ∧ H_aw ≠ 0 ∧
      let Θ := thetaMatrix (∅ : Finset (Fin 1)) β μ
      let Ψ := psiMatrix (∅ : Finset (Fin 1)) β μ
      willieSignalCov H_rw Θ H_ar H_aw ≠ 0 ∧
      willieKLDivergence 1 1 1 H_rw Θ Ψ H_ar H_aw = 0 ∧
      0 < klDiv (willieMeasureH0 1) (willieMeasureH1 1 1 H_rw Θ Ψ H_ar H_aw)) := by
  let β0 : Fin 1 → ℂ := fun _ ↦ 1
  let μ0 : Fin 1 → ℝ := fun _ ↦ 0
  have hβ0 : HasUnitPassiveModulus (∅ : Finset (Fin 1)) β0 :=
    hasUnitPassiveModulus_of_norm_eq_one ∅ (fun _ ↦ norm_one)
  have hμ0 : ∀ i : Fin 1, μ0 i ∈ Set.Ico 0 (2 * Real.pi) :=
    fun _ ↦ ⟨le_rfl, Real.two_pi_pos⟩
  have hΘ : thetaMatrix (∅ : Finset (Fin 1)) β0 μ0 = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [thetaMatrix_def, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i; simp [β0, μ0])
  have hΨ : psiMatrix (∅ : Finset (Fin 1)) β0 μ0 = (0 : Matrix (Fin 1) (Fin 1) ℂ) :=
    psiMatrix_empty β0 μ0
  constructor
  · let H_rw : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![0]]
    let H_ar : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0]]
    let H_aw : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![0, (1 : ℂ)]]
    let I2 : Matrix (Fin 2) (Fin 2) ℂ := 1
    have hH_rw : H_rw ≠ 0 := fun h ↦ by
      have := congrArg (fun M ↦ M 0 0) h; simp [H_rw] at this
    have hH_ar : H_ar ≠ 0 := fun h ↦ by
      have := congrArg (fun M ↦ M 0 0) h; simp [H_ar] at this
    have hH_aw : H_aw ≠ 0 := fun h ↦ by
      have := congrArg (fun M ↦ M 1 1) h; simp [H_aw] at this
    have heff : effectiveWillieChannel H_rw 1 H_ar H_aw = I2 := by
      rw [effectiveWillieChannel_def]
      ext i j; fin_cases i <;> fin_cases j <;> simp [H_rw, H_ar, H_aw, I2]
    have hU : willieSignalCov H_rw 1 H_ar H_aw = I2 := by
      rw [willieSignalCov_def, heff]; simp [I2]
    have hM : willieNoiseCov H_rw 0 = I2 := by simp [willieNoiseCov_def, I2]
    refine ⟨H_rw, H_ar, H_aw, β0, μ0, hβ0, hμ0, hH_rw, hH_ar, hH_aw, ?_, ?_⟩
    · rw [hΘ, hU, Matrix.det_one, Complex.one_re]; exact zero_lt_one
    · rw [hΘ, hΨ]
      have hC0 : willieCovH0 (N_w := 2) 1 = I2 := by simp [willieCovH0_def, I2]
      have hC1 : willieCovH1 1 1 H_rw 1 0 H_ar H_aw = (2 : ℂ) • I2 := by
        rw [willieCovH1_def, Complex.ofReal_one, one_smul, hU, hM, one_smul, two_smul]
      have hC1_det : ((2 : ℂ) • I2).det.re = 4 := by
        rw [Matrix.det_smul, Fintype.card_fin, show I2 = 1 from rfl, Matrix.det_one, mul_one]
        norm_num
      have hC1_inv : ((2 : ℂ) • I2)⁻¹ = (2⁻¹ : ℂ) • I2 := by
        apply Matrix.inv_eq_left_inv
        rw [Matrix.smul_mul, Matrix.mul_smul, show I2 * I2 = I2 from Matrix.one_mul 1,
          show I2 = 1 from rfl, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      have htr : (((2 : ℂ) • I2)⁻¹ * I2).trace.re = 1 := by
        rw [hC1_inv, show I2 = 1 from rfl, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin, Nat.cast_two, smul_eq_mul]
        norm_num
      have hkl_true :
          klDiv (willieMeasureH0 (N_w := 2) 1) (willieMeasureH1 1 1 H_rw 1 0 H_ar H_aw) =
            ENNReal.ofReal (Real.log 4 - 1) := by
        rw [willieMeasureH0_def, willieMeasureH1_def,
          klDiv_properComplexGaussianMeasure_same_mean 0 (posDef_willieCovH0 zero_lt_one)
            (posDef_willieCovH1 zero_le_one zero_lt_one _ _ _ _ _),
          hC0, hC1, show I2 = 1 from rfl, Matrix.det_one, Complex.one_re, hC1_det, div_one, htr,
          Fintype.card_fin, Nat.cast_two]
        ring_nf
      have hkl_eq10 : willieKLDivergence 1 1 1 H_rw 1 0 H_ar H_aw = Real.log 2 - 1 / 2 := by
        rw [willieKLDivergence_def, klDivergenceD01_def, willieSINR_def, hU, hM,
          show I2 = 1 from rfl, Matrix.det_one, Complex.one_re]
        norm_num
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [half_lt_log_two]
      rw [hkl_true, hkl_eq10, ENNReal.ofReal_lt_ofReal_iff] <;> linarith
  · let H_rw : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![0]]
    let H_ar : Matrix (Fin 1) (Fin 1) ℂ := 1
    let H_aw : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![0]]
    have hH_rw : H_rw ≠ 0 := fun h ↦ by
      have := congrArg (fun M ↦ M 0 0) h; simp [H_rw] at this
    have hH_aw : H_aw ≠ 0 := fun h ↦ by
      have := congrArg (fun M ↦ M 0 0) h; simp [H_aw] at this
    have hU : willieSignalCov H_rw 1 H_ar H_aw =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (4 : ℂ) else 0) := by
      rw [willieSignalCov_def, effectiveWillieChannel_def]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H_rw, H_ar, H_aw, Matrix.mul_apply]; norm_num
    refine ⟨H_rw, H_ar, H_aw, β0, μ0, hβ0, hμ0, hH_rw, one_ne_zero, hH_aw, ?_, ?_, ?_⟩
    · rw [hΘ, hU]
      intro h0
      have h00 := congrArg (fun M ↦ M 0 0) h0
      norm_num at h00
    · rw [hΘ, hΨ]
      have hU_det : (willieSignalCov H_rw 1 H_ar H_aw).det.re = 0 := by
        rw [hU, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
      rw [willieKLDivergence_def, willieSINR_def, hU_det, zero_mul, zero_div,
        klDivergenceD01_zero]
    · rw [hΘ, hΨ]
      have hC0 : willieCovH0 (N_w := 2) 1 = 1 := by simp [willieCovH0_def]
      let D : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (5 : ℂ) else 1)
      have hC1 : willieCovH1 1 1 H_rw 1 0 H_ar H_aw = D := by
        rw [willieCovH1_def, Complex.ofReal_one, one_smul, one_smul, hU,
          show willieNoiseCov H_rw 0 = 1 by simp [willieNoiseCov_def]]
        ext i j; fin_cases i <;> fin_cases j <;> simp [D]; norm_num
      have hD_det : D.det.re = 5 := by
        rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
      have hD_inv : D⁻¹ = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (5⁻¹ : ℂ) else 1) := by
        apply Matrix.inv_eq_left_inv
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have htr : (D⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace.re = 6 / 5 := by
        rw [Matrix.mul_one, hD_inv]
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq]
        norm_num
      rw [willieMeasureH0_def, willieMeasureH1_def,
        klDiv_properComplexGaussianMeasure_same_mean 0 (posDef_willieCovH0 zero_lt_one)
          (posDef_willieCovH1 zero_le_one zero_lt_one _ _ _ _ _),
        hC0, hC1, Matrix.det_one, Complex.one_re, hD_det, div_one, htr, Fintype.card_fin,
        Nat.cast_two, ENNReal.ofReal_pos]
      have hlog45 : Real.log 4 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [half_lt_log_two]
      linarith

/-- Under all Section II–IV standing hypotheses in the multi-antenna active HR-RIS regime
($N = N_a = N_b = N_w = 2$, $K = 1$, positive budgets and noise variances $\sigma_b^2 = \sigma_w^2$,
`HasUnitPassiveModulus`, $[0, 2\pi)$ phases, all channels nonzero,
$0 < \mathrm{Re}\,\det(\mathbf{U}_w)$, and joint feasibility `IsFeasibleP1` /
`IsFeasibleP1WithRelayBudget`), Equation (10)'s `willieKLDivergence` strictly underestimates the
exact Equation (8) Gaussian KL divergence both per channel use ($1$) and across $L$ channel uses.
-/
theorem klDiv_willieMeasureH0_willieMeasureH1_fin_two_ne_active :
    ∃ (Q : Finset (Fin 2)) (ε P_a P_a_max P_r_max σ_b_sq σ_w_sq : ℝ) (L : ℕ)
      (H_rb H_rw H_ar H_aw : Matrix (Fin 2) (Fin 2) ℂ) (β : Fin 2 → ℂ) (μ : Fin 2 → ℝ),
      activeCount Q = 1 ∧ 0 < ε ∧ 0 < P_a ∧ P_a ≤ P_a_max ∧ 0 < P_r_max ∧ 0 < (L : ℝ) ∧
      0 < σ_b_sq ∧ 0 < σ_w_sq ∧ σ_b_sq = σ_w_sq ∧ HasUnitPassiveModulus Q β ∧
      (∀ i, μ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      H_rb ≠ 0 ∧ H_rw ≠ 0 ∧ H_ar ≠ 0 ∧ H_aw ≠ 0 ∧
      0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re ∧
      IsFeasibleP1 Q ε P_a_max (L : ℝ) σ_w_sq H_rw H_ar H_aw β μ P_a ∧
      IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq
        H_rb H_rw H_ar H_aw β μ P_a ∧
      ENNReal.ofReal (willieKLDivergence 1 P_a σ_w_sq H_rw
        (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw) <
        klDiv (willieMeasureH0 σ_w_sq) (willieMeasureH1 P_a σ_w_sq H_rw
          (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw) ∧
      ENNReal.ofReal (willieKLDivergence (L : ℝ) P_a σ_w_sq H_rw
        (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw) <
        (L : ℝ≥0∞) * klDiv (willieMeasureH0 σ_w_sq) (willieMeasureH1 P_a σ_w_sq H_rw
          (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw) := by
  let Q : Finset (Fin 2) := {0}
  let I2 : Matrix (Fin 2) (Fin 2) ℂ := 1
  let β0 : Fin 2 → ℂ := fun _ ↦ 1
  let μ0 : Fin 2 → ℝ := fun _ ↦ 0
  have hΘ : thetaMatrix Q β0 μ0 = I2 := by
    rw [thetaMatrix_def]; dsimp only [I2]; rw [← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i <;> simp [Q, β0, μ0])
  have hΨ : psiMatrix Q β0 μ0 =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0) := by
    rw [psiMatrix_def]
    exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i <;> simp [Q, β0, μ0])
  have hU : willieSignalCov I2 I2 I2 I2 = (4 : ℂ) • I2 := by
    rw [willieSignalCov_def, effectiveWillieChannel_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [I2, Matrix.mul_apply] <;> norm_num
  have hU_det : (willieSignalCov I2 I2 I2 I2).det.re = 16 := by
    rw [hU, Matrix.det_smul, Fintype.card_fin, show I2 = 1 from rfl, Matrix.det_one, mul_one]
    norm_num
  have hM : willieNoiseCov I2 (psiMatrix Q β0 μ0) =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℂ) else 1) := by
    rw [willieNoiseCov_def, hΨ]
    ext i j; fin_cases i <;> fin_cases j <;> simp [I2]; norm_num
  have hM_det : (willieNoiseCov I2 (psiMatrix Q β0 μ0)).det.re = 2 := by
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hγ : willieSINR (1 / 8000) 1 I2 I2 (psiMatrix Q β0 μ0) I2 I2 = 1 / 1000 := by
    rw [willieSINR_def, hU_det, hM_det]; norm_num
  have hkl100_le :
      willieKLDivergence (100 : ℝ) (1 / 8000) 1 I2 I2 (psiMatrix Q β0 μ0) I2 I2 ≤
        2 * (1 / 100 : ℝ) ^ 2 := by
    rw [willieKLDivergence_def, hγ]
    have hle := klDivergenceD01_le_mul_sq (by norm_num : (0 : ℝ) ≤ 100)
      (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    linarith
  have hkl1_le :
      willieKLDivergence 1 (1 / 8000) 1 I2 I2 (psiMatrix Q β0 μ0) I2 I2 ≤ (1 / 1000000 : ℝ) := by
    rw [willieKLDivergence_def, hγ]
    have hle := klDivergenceD01_le_mul_sq zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    linarith
  have hβ0 : HasUnitPassiveModulus Q β0 :=
    hasUnitPassiveModulus_of_norm_eq_one Q (fun _ ↦ norm_one)
  have hfeas1 : IsFeasibleP1 Q (1 / 100) 1 (100 : ℕ) 1 I2 I2 I2 β0 μ0 (1 / 8000) := by
    refine ⟨?_, hβ0, by norm_num, by norm_num⟩
    rw [hΘ]
    simpa using hkl100_le
  have hPr : relayTransmitPower (1 / 8000) 1 I2 (psiMatrix Q β0 μ0) ≤ 10 := by
    rw [relayTransmitPower_def, hΨ]
    simp only [I2, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_conjTranspose]
    norm_num
  have hfeas_rb : IsFeasibleP1WithRelayBudget Q (1 / 100) 1 10 (100 : ℕ) 1 1
      I2 I2 I2 I2 β0 μ0 (1 / 8000) := ⟨hfeas1, hPr⟩
  let D : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then ((4001 / 2000 : ℝ) : ℂ)
      else ((2001 / 2000 : ℝ) : ℂ))
  have hC0 : willieCovH0 (N_w := 2) 1 = I2 := by simp [willieCovH0_def, I2]
  have hC1 : willieCovH1 (1 / 8000) 1 I2 I2 (psiMatrix Q β0 μ0) I2 I2 = D := by
    rw [willieCovH1_def, hU, hM]
    ext i j; fin_cases i <;> fin_cases j <;> simp [I2, D] <;> norm_num
  have hD_det : D.det.re = (4001 / 2000 : ℝ) * (2001 / 2000 : ℝ) := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hD_inv : D⁻¹ = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then ((2000 / 4001 : ℝ) : ℂ)
      else ((2000 / 2001 : ℝ) : ℂ)) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have htr : (D⁻¹ * I2).trace.re = 2000 / 4001 + 2000 / 2001 := by
    rw [show I2 = 1 from rfl, Matrix.mul_one, hD_inv]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
      Fin.isValue, ↓reduceIte, one_ne_zero, Complex.add_re, Complex.ofReal_re]
  have hkl_true :
      klDiv (willieMeasureH0 (N_w := 2) 1)
        (willieMeasureH1 (1 / 8000) 1 I2 I2 (psiMatrix Q β0 μ0) I2 I2) =
        ENNReal.ofReal (Real.log ((4001 / 2000 : ℝ) * (2001 / 2000 : ℝ)) - 2 +
          2000 / 4001 + 2000 / 2001) := by
    rw [willieMeasureH0_def, willieMeasureH1_def,
      klDiv_properComplexGaussianMeasure_same_mean 0 (posDef_willieCovH0 zero_lt_one)
        (posDef_willieCovH1 (by norm_num) zero_lt_one _ _ _ _ _),
      hC0, hC1, show I2 = 1 from rfl, Matrix.det_one, Complex.one_re, hD_det, div_one, htr,
      Fintype.card_fin, Nat.cast_two]
    ring_nf
  have h1 : 1 - (4000 / 4001 : ℝ) ≤ Real.log (4001 / 4000) := by
    simpa using Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4001 / 4000)
  have h2 : 1 - (2000 / 2001 : ℝ) ≤ Real.log (2001 / 2000) := by
    simpa using Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2001 / 2000)
  have hlog_prod : Real.log ((4001 / 2000 : ℝ) * (2001 / 2000 : ℝ)) =
      Real.log 2 + Real.log (4001 / 4000) + Real.log (2001 / 2000) := by
    rw [Real.log_mul (by norm_num) (by norm_num),
      show (4001 / 2000 : ℝ) = 2 * (4001 / 4000) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have htrue_gt : (1 / 10000 : ℝ) <
      Real.log ((4001 / 2000 : ℝ) * (2001 / 2000 : ℝ)) - 2 + 2000 / 4001 + 2000 / 2001 := by
    linarith [Real.log_two_gt_d9]
  have hlt1_real : willieKLDivergence 1 (1 / 8000) 1 I2 I2 (psiMatrix Q β0 μ0) I2 I2 <
      Real.log ((4001 / 2000 : ℝ) * (2001 / 2000 : ℝ)) - 2 + 2000 / 4001 + 2000 / 2001 := by
    linarith
  have hlt1 : ENNReal.ofReal (willieKLDivergence 1 (1 / 8000) 1 I2 I2 (psiMatrix Q β0 μ0) I2 I2) <
      klDiv (willieMeasureH0 (N_w := 2) 1)
        (willieMeasureH1 (1 / 8000) 1 I2 I2 (psiMatrix Q β0 μ0) I2 I2) := by
    rw [hkl_true, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    exact hlt1_real
  have hltL :
      ENNReal.ofReal (willieKLDivergence (100 : ℕ) (1 / 8000) 1 I2 I2 (psiMatrix Q β0 μ0) I2 I2) <
        ((100 : ℕ) : ℝ≥0∞) * klDiv (willieMeasureH0 (N_w := 2) 1)
          (willieMeasureH1 (1 / 8000) 1 I2 I2 (psiMatrix Q β0 μ0) I2 I2) := by
    rw [hkl_true, ← ENNReal.ofReal_natCast 100, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hmul : willieKLDivergence ((100 : ℕ) : ℝ) (1 / 8000) 1 I2 I2 (psiMatrix Q β0 μ0) I2 I2 =
        (100 : ℝ) * willieKLDivergence 1 (1 / 8000) 1 I2 I2 (psiMatrix Q β0 μ0) I2 I2 := by
      simp only [willieKLDivergence_def, klDivergenceD01_def, one_mul, Nat.cast_ofNat]
    rw [hmul]
    linarith
  refine ⟨Q, 1 / 100, 1 / 8000, 1, 10, 1, 1, 100, I2, I2, I2, I2, β0, μ0,
    by simp [activeCount_def, Q], by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    zero_lt_one, zero_lt_one, rfl, hβ0, fun _ ↦ ⟨le_rfl, Real.two_pi_pos⟩,
    one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero,
    by rw [hΘ, hU_det]; norm_num, hfeas1, hfeas_rb, ?_, ?_⟩
  · simpa only [hΘ] using hlt1
  · simpa only [hΘ] using hltL

/-- Direct negated-universal refutation of Equation (10)'s identification of `willieKLDivergence`
with the $L$-use exact Gaussian KL divergence in the single-antenna active HR-RIS regime
($N = N_a = N_b = N_w = 1, K = 1$) under all Section II standing hypotheses and joint feasibility
`IsFeasibleP1` / `IsFeasibleP1WithRelayBudget`. -/
theorem errata_eq10_klDiv_ne_disproof_fin_one :
    ¬ (∀ (Q : Finset (Fin 1)) (ε P_a P_a_max P_r_max σ_b_sq σ_w_sq : ℝ) (L : ℕ)
        (H_rb H_rw H_ar H_aw : Matrix (Fin 1) (Fin 1) ℂ) (β : Fin 1 → ℂ) (μ : Fin 1 → ℝ),
        activeCount Q = 1 → 0 < ε → 0 < P_a → P_a ≤ P_a_max → 0 < P_r_max →
        0 < (L : ℝ) → 0 < σ_b_sq → 0 < σ_w_sq → σ_b_sq = σ_w_sq →
        HasUnitPassiveModulus Q β → (∀ i : Fin 1, μ i ∈ Set.Ico 0 (2 * Real.pi)) →
        H_rb ≠ 0 → H_rw ≠ 0 → H_ar ≠ 0 → H_aw ≠ 0 →
        0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re →
        IsFeasibleP1 Q ε P_a_max (L : ℝ) σ_w_sq H_rw H_ar H_aw β μ P_a →
        IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq
          H_rb H_rw H_ar H_aw β μ P_a →
        (L : ℝ≥0∞) * klDiv (willieMeasureH0 σ_w_sq)
          (willieMeasureH1 P_a σ_w_sq H_rw (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw) =
          ENNReal.ofReal (willieKLDivergence (L : ℝ) P_a σ_w_sq H_rw
            (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw)) := by
  intro hAll
  rcases klDiv_willieMeasureH0_willieMeasureH1_fin_one_ne_of_active_pos_power with
    ⟨Q, ε, P_a, P_a_max, P_r_max, σ_b_sq, σ_w_sq, L, H_rb, H_rw, H_ar, H_aw, β, μ,
      hcnt, hε, hPa, hPmax, hPr, hL, hσb, hσw, hσeq, hβ, hμ, hrb, hrw, har, haw, hUw,
      hf1, hfrb, _, hlt⟩
  exact hlt.ne' (hAll Q ε P_a P_a_max P_r_max σ_b_sq σ_w_sq L H_rb H_rw H_ar H_aw β μ
    hcnt hε hPa hPmax hPr hL hσb hσw hσeq hβ hμ hrb hrw har haw hUw hf1 hfrb)

/-- Direct negated-universal refutation of Equation (10)'s identification of `willieKLDivergence`
with the $L$-use exact Gaussian KL divergence in the multi-antenna active HR-RIS regime
($N = N_a = N_b = N_w = 2, K = 1$) under all Section II standing hypotheses and joint feasibility
`IsFeasibleP1` / `IsFeasibleP1WithRelayBudget`. -/
theorem errata_eq10_klDiv_ne_disproof :
    ¬ (∀ (Q : Finset (Fin 2)) (ε P_a P_a_max P_r_max σ_b_sq σ_w_sq : ℝ) (L : ℕ)
        (H_rb H_rw H_ar H_aw : Matrix (Fin 2) (Fin 2) ℂ) (β : Fin 2 → ℂ) (μ : Fin 2 → ℝ),
        activeCount Q = 1 → 0 < ε → 0 < P_a → P_a ≤ P_a_max → 0 < P_r_max →
        0 < (L : ℝ) → 0 < σ_b_sq → 0 < σ_w_sq → σ_b_sq = σ_w_sq →
        HasUnitPassiveModulus Q β → (∀ i : Fin 2, μ i ∈ Set.Ico 0 (2 * Real.pi)) →
        H_rb ≠ 0 → H_rw ≠ 0 → H_ar ≠ 0 → H_aw ≠ 0 →
        0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re →
        IsFeasibleP1 Q ε P_a_max (L : ℝ) σ_w_sq H_rw H_ar H_aw β μ P_a →
        IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq
          H_rb H_rw H_ar H_aw β μ P_a →
        (L : ℝ≥0∞) * klDiv (willieMeasureH0 σ_w_sq)
          (willieMeasureH1 P_a σ_w_sq H_rw (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw) =
          ENNReal.ofReal (willieKLDivergence (L : ℝ) P_a σ_w_sq H_rw
            (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw)) := by
  intro hAll
  rcases klDiv_willieMeasureH0_willieMeasureH1_fin_two_ne_active with
    ⟨Q, ε, P_a, P_a_max, P_r_max, σ_b_sq, σ_w_sq, L, H_rb, H_rw, H_ar, H_aw, β, μ,
      hcnt, hε, hPa, hPmax, hPr, hL, hσb, hσw, hσeq, hβ, hμ, hrb, hrw, har, haw, hUw,
      hf1, hfrb, _, hlt⟩
  exact hlt.ne' (hAll Q ε P_a P_a_max P_r_max σ_b_sq σ_w_sq L H_rb H_rw H_ar H_aw β μ
    hcnt hε hPa hPmax hPr hL hσb hσw hσeq hβ hμ hrb hrw har haw hUw hf1 hfrb)

end SystemGaussianModel

end Papers.arxiv_2203_12223


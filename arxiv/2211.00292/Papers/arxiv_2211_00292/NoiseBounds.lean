module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tran, Sansen Wei, Claire Donnat, "The
   Generalized Elastic Net for least squares regression with network-aligned signal and
   correlated design", arXiv:2211.00292 (v2), https://arxiv.org/abs/2211.00292, DOI:
   https://doi.org/10.1109/TSIPN.2025.3617171. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2211_00292.Model

import PaperLib.Probability.Distributions.GaussianSum
import PaperLib.Probability.GaussianCorrelation.Anderson
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.GaussianComparison
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Comparison, Projected Noise Concentration, and Tuning-Parameter Bounds

Formalizes Anderson's Gaussian comparison inequality with convex even
dominance, isotropic noise concentration, projected design-noise concentration, and `ℓ_∞`
dual-noise bounds from
`arXiv:2211.00292v2`.

## Source correspondence

- `arXiv:2211.00292v2`, Appendix A `\label{lem:anderson}`: `anderson_gaussian_comparison`,
  `multivariateGaussian_le_of_sub_posSemidef`,
  `measure_le_of_hasLaw_multivariateGaussian_of_sub_posSemidef`,
  `measureReal_lt_le_of_convex_even_multivariateGaussian`,
  `integral_le_of_convex_even_multivariateGaussian`.
- `arXiv:2211.00292v2`, Appendix A `\label{lem:projection}`:
  `IsGaussianDesignModel.measureReal_norm_noise_gt_le`,
  `integral_norm_proj_stdGaussian_le_sqrt_rank`,
  `IsGaussianDesignModel.probReal_norm_proj_design_noise_le`,
  `IsGaussianDesignModel.probReal_norm_kerProj_design_noise_le`.
- `arXiv:2211.00292v2`, Appendix A `\label{lem:lambda1}`:
  `integral_linftyNorm_pinv_sub_proj_le`,
  `IsGaussianDesignModel.probReal_linftyNorm_pinv_sub_proj_design_noise_le`,
  `IsGaussianDesignModel.probReal_linftyNorm_pinv_design_noise_le`,
  `IsGaussianDesignModel.probReal_scaled_linftyNorm_pinv_sub_proj_design_noise_le`,
  `IsGaussianDesignModel.probReal_scaled_linftyNorm_pinv_design_noise_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_00292

open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise
open Finset Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Anderson's Gaussian Comparison Inequality & Convex Even Dominance -/

private lemma preimage_add_right_eq_neg_vadd {E : Type*} [AddCommGroup E] (C : Set E) (z : E) :
    {x : E | x + z ∈ C} = (-z) +ᵥ C := by
  ext x; refine ⟨fun hx ↦ ⟨x + z, hx, by change -z + (x + z) = x; abel⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩; have h : (-z +ᵥ w) + z = w := by change (-z + w) + z = w; abel
  simpa [h] using hw

/-- **Anderson's Gaussian covariance comparison (law form).** -/
theorem multivariateGaussian_le_of_sub_posSemidef {p : ℕ} {covX covY : Matrix (Fin p) (Fin p) ℝ}
    (hX_psd : covX.PosSemidef) (hdiff_psd : (covY - covX).PosSemidef)
    {C : Set (EuclideanSpace ℝ (Fin p))} (hC_meas : MeasurableSet C) (hC_conv : Convex ℝ C)
    (hC_sym : ∀ x ∈ C, -x ∈ C) :
    multivariateGaussian 0 covY C ≤ multivariateGaussian 0 covX C := by
  let μX := multivariateGaussian 0 covX
  let μD := multivariateGaussian 0 (covY - covX)
  have hsum := (indepFun_prod measurable_id measurable_id).hasLaw_add_multivariateGaussian_zero
    MeasureTheory.measurePreserving_fst.hasLaw MeasureTheory.measurePreserving_snd.hasLaw
    hX_psd hdiff_psd
  rw [add_sub_cancel] at hsum; rw [← hsum.map_eq]
  have hadd : Measurable (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      q.1 + q.2) := measurable_fst.add measurable_snd
  change ((μX.prod μD).map (fun q ↦ q.1 + q.2)) C ≤ μX C
  rw [Measure.map_apply hadd hC_meas, Measure.prod_apply_symm (hadd hC_meas)]
  calc ∫⁻ z, μX {x | x + z ∈ C} ∂μD
      = ∫⁻ z, μX ((-z) +ᵥ C) ∂μD :=
          lintegral_congr fun z ↦ by rw [preimage_add_right_eq_neg_vadd C z]
    _ ≤ ∫⁻ _z, μX C ∂μD := lintegral_mono fun z ↦
          multivariateGaussian_vadd_le_of_convex_symmetric covX hC_meas hC_conv hC_sym (-z)
    _ = μX C := by simp [μD]

/-- **Anderson's Gaussian comparison (`ℝ≥0∞`-measure form).** -/
theorem measure_le_of_hasLaw_multivariateGaussian_of_sub_posSemidef
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ} {covX covY : Matrix (Fin p) (Fin p) ℝ}
    {XVec YVec : Ω → EuclideanSpace ℝ (Fin p)} (hX_psd : covX.PosSemidef)
    (hdiff_psd : (covY - covX).PosSemidef) (hX_law : HasLaw XVec (multivariateGaussian 0 covX) P)
    (hY_law : HasLaw YVec (multivariateGaussian 0 covY) P) {C : Set (EuclideanSpace ℝ (Fin p))}
    (hC_meas : MeasurableSet C) (hC_conv : Convex ℝ C) (hC_sym : ∀ x ∈ C, -x ∈ C) :
    P {ω | YVec ω ∈ C} ≤ P {ω | XVec ω ∈ C} := by
  change P (YVec ⁻¹' C) ≤ P (XVec ⁻¹' C)
  rw [← Measure.map_apply_of_aemeasurable hY_law.aemeasurable hC_meas,
    ← Measure.map_apply_of_aemeasurable hX_law.aemeasurable hC_meas, hY_law.map_eq, hX_law.map_eq]
  exact multivariateGaussian_le_of_sub_posSemidef hX_psd hdiff_psd hC_meas hC_conv hC_sym

/-- **Anderson's Gaussian comparison inequality.** -/
theorem anderson_gaussian_comparison
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ} {covX covY : Matrix (Fin p) (Fin p) ℝ}
    {XVec YVec : Ω → EuclideanSpace ℝ (Fin p)} (hX_psd : covX.PosSemidef)
    (hdiff_psd : (covY - covX).PosSemidef) (hX_law : HasLaw XVec (multivariateGaussian 0 covX) P)
    (hY_law : HasLaw YVec (multivariateGaussian 0 covY) P) {C : Set (EuclideanSpace ℝ (Fin p))}
    (hC_meas : MeasurableSet C) (hC_conv : Convex ℝ C) (hC_sym : ∀ x ∈ C, -x ∈ C) :
    P.real {ω | YVec ω ∈ C} ≤ P.real {ω | XVec ω ∈ C} := by
  have hne : P {ω | XVec ω ∈ C} ≠ ⊤ := by
    change P (XVec ⁻¹' C) ≠ ⊤
    rw [← Measure.map_apply_of_aemeasurable hX_law.aemeasurable hC_meas, hX_law.map_eq]
    exact measure_ne_top _ C
  exact ENNReal.toReal_mono hne (measure_le_of_hasLaw_multivariateGaussian_of_sub_posSemidef
    hX_psd hdiff_psd hX_law hY_law hC_meas hC_conv hC_sym)

private lemma isProbabilityMeasure_of_hasLaw_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ} {covX : Matrix (Fin p) (Fin p) ℝ}
    {XVec : Ω → EuclideanSpace ℝ (Fin p)}
    (hX_law : HasLaw XVec (multivariateGaussian 0 covX) P) : IsProbabilityMeasure P := ⟨by
  have h := Measure.map_apply_of_aemeasurable hX_law.aemeasurable MeasurableSet.univ
  rw [Set.preimage_univ, hX_law.map_eq, measure_univ] at h; exact h.symm⟩

/-- **Strict upper-tail stochastic dominance for continuous convex even functionals.** -/
theorem measureReal_lt_le_of_convex_even_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ} {covX covY : Matrix (Fin p) (Fin p) ℝ}
    {XVec YVec : Ω → EuclideanSpace ℝ (Fin p)} (hX_psd : covX.PosSemidef)
    (hdiff_psd : (covY - covX).PosSemidef) (hX_law : HasLaw XVec (multivariateGaussian 0 covX) P)
    (hY_law : HasLaw YVec (multivariateGaussian 0 covY) P) {q : EuclideanSpace ℝ (Fin p) → ℝ}
    (hq_cont : Continuous q) (hq_conv : ConvexOn ℝ Set.univ q) (hq_even : ∀ x, q (-x) = q x)
    (t : ℝ) : P.real {ω | t < q (XVec ω)} ≤ P.real {ω | t < q (YVec ω)} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_multivariateGaussian hX_law
  let C : Set (EuclideanSpace ℝ (Fin p)) := {x | q x ≤ t}
  have hC_meas : MeasurableSet C := (isClosed_le hq_cont continuous_const).measurableSet
  have hC_conv : Convex ℝ C := fun x hx y hy a b ha hb hab ↦
    (hq_conv.2 trivial trivial ha hb hab).trans <| by
      rw [smul_eq_mul, smul_eq_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  have hsub : P.real (YVec ⁻¹' C) ≤ P.real (XVec ⁻¹' C) := anderson_gaussian_comparison
    hX_psd hdiff_psd hX_law hY_law hC_meas hC_conv fun x hx ↦ by change q (-x) ≤ t; rwa [hq_even x]
  rw [show {ω | t < q (XVec ω)} = (XVec ⁻¹' C)ᶜ by ext ω; simp [C, not_le],
    show {ω | t < q (YVec ω)} = (YVec ⁻¹' C)ᶜ by ext ω; simp [C, not_le],
    probReal_compl_eq_one_sub₀ (hX_law.aemeasurable.nullMeasurable hC_meas),
    probReal_compl_eq_one_sub₀ (hY_law.aemeasurable.nullMeasurable hC_meas)]; linarith

/-- **Expectation dominance for continuous convex even functionals.** -/
theorem integral_le_of_convex_even_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ} {covX covY : Matrix (Fin p) (Fin p) ℝ}
    {XVec YVec : Ω → EuclideanSpace ℝ (Fin p)} (hX_psd : covX.PosSemidef)
    (hdiff_psd : (covY - covX).PosSemidef) (hX_law : HasLaw XVec (multivariateGaussian 0 covX) P)
    (hY_law : HasLaw YVec (multivariateGaussian 0 covY) P) {q : EuclideanSpace ℝ (Fin p) → ℝ}
    (hq_cont : Continuous q) (hq_conv : ConvexOn ℝ Set.univ q) (hq_even : ∀ x, q (-x) = q x)
    (hX_int : Integrable (fun ω ↦ q (XVec ω)) P) (hY_int : Integrable (fun ω ↦ q (YVec ω)) P) :
    ∫ ω, q (XVec ω) ∂P ≤ ∫ ω, q (YVec ω) ∂P := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_multivariateGaussian hX_law
  have hq0_le : ∀ x, q 0 ≤ q x := fun x ↦ by
    have h := hq_conv.2 (Set.mem_univ x) (Set.mem_univ (-x))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 by module,
      smul_eq_mul, smul_eq_mul, hq_even x] at h; linarith
  let gX : Ω → ℝ := fun ω ↦ q (XVec ω) - q 0
  let gY : Ω → ℝ := fun ω ↦ q (YVec ω) - q 0
  have hgX_int : Integrable gX P := hX_int.sub (integrable_const (q 0))
  have hgY_int : Integrable gY P := hY_int.sub (integrable_const (q 0))
  have hgX_nn : ∀ ω, 0 ≤ gX ω := fun ω ↦ sub_nonneg.mpr (hq0_le (XVec ω))
  have hgY_nn : ∀ ω, 0 ≤ gY ω := fun ω ↦ sub_nonneg.mpr (hq0_le (YVec ω))
  have hlin_le : (∫⁻ ω, ENNReal.ofReal (gX ω) ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (gY ω) ∂P := by
    have hmX : AEMeasurable (fun ω ↦ ENNReal.ofReal (gX ω)) P :=
      (hq_cont.sub continuous_const).measurable.ennreal_ofReal.comp_aemeasurable hX_law.aemeasurable
    have hmY : AEMeasurable (fun ω ↦ ENNReal.ofReal (gY ω)) P :=
      (hq_cont.sub continuous_const).measurable.ennreal_ofReal.comp_aemeasurable hY_law.aemeasurable
    have hlayX := TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul P hmX one_pos
    have hlayY := TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul P hmY one_pos
    simp only [ENNReal.rpow_one, ENNReal.ofReal_one, one_mul, sub_self, Real.rpow_zero,
      mul_one] at hlayX hlayY
    rw [hlayX, hlayY]; refine setLIntegral_mono' measurableSet_Ioi fun (t : ℝ) ht ↦ ?_
    have hset (V : Ω → EuclideanSpace ℝ (Fin p)) :
        {ω | ENNReal.ofReal t < ENNReal.ofReal (q (V ω) - q 0)} = {ω | t + q 0 < q (V ω)} := by
      ext ω; simp only [Set.mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt ht)]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    dsimp only [gX, gY]
    rw [hset XVec, hset YVec, ← ENNReal.ofReal_toReal (measure_ne_top P {ω | t + q 0 < q (XVec ω)}),
      ← ENNReal.ofReal_toReal (measure_ne_top P {ω | t + q 0 < q (YVec ω)})]
    exact ENNReal.ofReal_le_ofReal (measureReal_lt_le_of_convex_even_multivariateGaussian
      hX_psd hdiff_psd hX_law hY_law hq_cont hq_conv hq_even (t + q 0))
  have hreal_le : ∫ ω, gX ω ∂P ≤ ∫ ω, gY ω ∂P := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hgX_nn) hgX_int.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hgY_nn) hgY_int.aestronglyMeasurable]
    exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (lintegral_mono fun ω ↦
      le_of_eq (Real.eNorm_eq_ofReal (hgY_nn ω)).symm) hgY_int.hasFiniteIntegral)) hlin_le
  rw [integral_sub hX_int (integrable_const (q 0)),
    integral_sub hY_int (integrable_const (q 0))] at hreal_le; linarith

/-! ### 2. Isotropic Gaussian Noise Norm Tail Bound -/

private lemma sqrt_two_div_exp_half_le_exp_neg_eighth :
    (2 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(1 / 8 : ℝ)) := by
  have h18 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
  have hexp3 : (16 : ℝ) ≤ Real.exp 3 := ((by norm_num : (16 : ℝ) ≤ (9 / 8) ^ 24).trans
    (pow_le_pow_left₀ (by norm_num) h18 24)).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
  have hlog2 : Real.log 2 ≤ 3 / 4 := by
    rw [Real.log_le_iff_le_exp zero_lt_two]
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Real.exp_pos _).le ?_
    rw [← Real.exp_nat_mul, show (4 : ℕ) * (3 / 4 : ℝ) = 3 by norm_num]; norm_num; exact hexp3
  rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma measureReal_sum_sq_ge_two_mul_le_exp (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
      {x : Fin n → ℝ | 2 * (n : ℝ) ≤ ∑ i : Fin n, x i ^ 2} ≤ Real.exp (-(n : ℝ) / 8) := by
  let μp : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let Z : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, (1 : ℝ) * x i ^ 2
  have ht_cond : ∀ _i : Fin n, 2 * (1 / 4 : ℝ) * (1 : ℝ) < 1 := fun _ ↦ by norm_num
  have hint : Integrable (fun x ↦ Real.exp ((1 / 4 : ℝ) * Z x)) μp :=
    (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff
      (fun _ : Fin n ↦ (1 : ℝ)) (1 / 4 : ℝ)).mpr ht_cond
  have hmgf := TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal
    (w := fun _ : Fin n ↦ (1 : ℝ)) (t := (1 / 4 : ℝ)) ht_cond
  have hchern := measure_ge_le_exp_mul_mgf (2 * (n : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 4) hint
  have hbase : (1 - 2 * (1 / 4 : ℝ) * (1 : ℝ)) ^ (-1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (1 - 2 * (1 / 4 : ℝ) * (1 : ℝ)) = (2 : ℝ)⁻¹ by norm_num,
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; norm_num
  have hprod : mgf Z μp (1 / 4 : ℝ) = ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ n := by
    dsimp only [Z, μp]; rw [hmgf, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hbase]
  rw [show {x : Fin n → ℝ | 2 * (n : ℝ) ≤ ∑ i : Fin n, x i ^ 2} =
    {x : Fin n → ℝ | 2 * (n : ℝ) ≤ Z x} by ext x; simp [Z]]
  calc μp.real {x | 2 * (n : ℝ) ≤ Z x}
      ≤ Real.exp (-(1 / 4 : ℝ) * (2 * (n : ℝ))) * mgf Z μp (1 / 4 : ℝ) := hchern
    _ = ((2 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ))) ^ n := by
          rw [hprod, show -(1 / 4 : ℝ) * (2 * (n : ℝ)) = (n : ℕ) * (-(1 / 2 : ℝ)) by ring,
            Real.exp_nat_mul, ← mul_pow, mul_comm]
    _ ≤ (Real.exp (-(1 / 8 : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) sqrt_two_div_exp_half_le_exp_neg_eighth n
    _ = Real.exp (-(n : ℝ) / 8) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Isotropic Gaussian noise norm tail bound (`appendix_proofs.tex:370, 390`).** -/
theorem IsGaussianDesignModel.measureReal_norm_noise_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ} {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ) :
    P.real {ω | σ * Real.sqrt (2 * (n : ℝ)) < ‖ε ω‖} ≤ Real.exp (-(n : ℝ) / 8) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {v | σ * Real.sqrt (2 * (n : ℝ)) < ‖v‖}
  have hS_meas : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hmap_real : P.real {ω | σ * Real.sqrt (2 * (n : ℝ)) < ‖ε ω‖} =
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))).real S := by
    simp only [Measure.real]; change (P (ε ⁻¹' S)).toReal = _
    rw [← Measure.map_apply_of_aemeasurable hModel.hasLaw_noise.aemeasurable hS_meas,
      hModel.hasLaw_noise.map_eq]
  rw [hmap_real]; rcases eq_or_lt_of_le hModel.sigma_nonneg with rfl | hσ_pos
  · have h0S : (0 : EuclideanSpace ℝ (Fin n)) ∉ S := by simp [S]
    simp [TauCeti.Probability.multivariateGaussian_zero_right, h0S, (Real.exp_pos _).le]
  · let μp : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    let φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun x ↦ σ • WithLp.toLp 2 x
    have hlaw_φ : μp.map φ =
        multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      have h1 := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one 0 σ
      simp only [zero_add, smul_zero, multivariateGaussian_zero_one] at h1
      rwa [← map_pi_eq_stdGaussian, Measure.map_map (continuous_const_smul σ).measurable
        (PiLp.continuous_toLp 2 _).measurable] at h1
    rw [← hlaw_φ, map_measureReal_apply (by fun_prop) hS_meas]
    have hsub : φ ⁻¹' S ⊆ {x : Fin n → ℝ | 2 * (n : ℝ) ≤ ∑ i : Fin n, x i ^ 2} := fun x hx ↦ by
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, φ, norm_smul, Real.norm_eq_abs,
        abs_of_pos hσ_pos] at hx
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (lt_of_mul_lt_mul_left hx hσ_pos.le).le 2
      rw [Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2] at hsq
      simpa [Real.norm_eq_abs] using hsq
    exact (measureReal_mono hsub (measure_ne_top μp _)).trans
      (measureReal_sum_sq_ge_two_mul_le_exp n)

/-! ### 3. Projector Rank/Gaussian Norm Bounds & Conditioning Infrastructure -/

private lemma toEuclideanLin_mul_apply {l m p : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma trace_eq_rank_of_isSymm_idempotent {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQs : Q.IsSymm) (hQi : Q * Q = Q) : Q.trace = (Q.rank : ℝ) := by
  classical
  have hH : Q.IsHermitian := hQs
  have heig : ∀ j : Fin p, hH.eigenvalues j = 0 ∨ hH.eigenvalues j = 1 := fun j ↦ by
    let b := hH.eigenvectorBasis j
    have hb : Q.toEuclideanLin b = (hH.eigenvalues j : ℝ) • b := by
      ext k; simpa [Matrix.toLpLin_apply] using congrFun (hH.mulVec_eigenvectorBasis j) k
    have hb2 : Q.toEuclideanLin (Q.toEuclideanLin b) = Q.toEuclideanLin b := by
      rw [← toEuclideanLin_mul_apply, hQi]
    rw [hb, map_smul, hb, smul_smul] at hb2
    have hzero : (hH.eigenvalues j * hH.eigenvalues j - hH.eigenvalues j) • b = 0 := by
      rw [sub_smul, hb2, sub_self]
    have hb_ne : b ≠ 0 := fun h0 ↦ by
      have hn := hH.eigenvectorBasis.orthonormal.1 j; simp [b, h0] at hn
    rcases smul_eq_zero.mp hzero with hscal | hbn
    · exact (mul_eq_zero.mp (show hH.eigenvalues j * (hH.eigenvalues j - 1) = 0 by linarith)).imp
        id sub_eq_zero.mp
    · exact False.elim (hb_ne hbn)
  have hterm : ∀ j : Fin p, hH.eigenvalues j = if hH.eigenvalues j ≠ 0 then 1 else 0 :=
    fun j ↦ by rcases heig j with h0 | h1 <;> simp [*]
  rw [hH.trace_eq_sum_eigenvalues, hH.rank_eq_card_non_zero_eigs]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_subtype]

/-- **Expected Euclidean norm of a symmetric idempotent projection of `stdGaussian`.** -/
theorem integral_norm_proj_stdGaussian_le_sqrt_rank {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQs : Q.IsSymm) (hQi : Q * Q = Q) :
    ∫ g, ‖Q.toEuclideanLin g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin p)) ≤
      Real.sqrt (Q.rank : ℝ) := by
  have hm_toLp : Measurable (WithLp.toLp 2 : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p)) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hf_cont : Continuous (fun g : EuclideanSpace ℝ (Fin p) ↦ ‖Q.toEuclideanLin g‖) :=
    continuous_norm.comp Q.toEuclideanLin.toContinuousLinearMap.continuous
  rw [← map_pi_eq_stdGaussian, integral_map hm_toLp.aemeasurable hf_cont.aestronglyMeasurable]
  exact (TauCeti.Probability.integral_norm_toEuclideanLin_pi_gaussianReal_le_sqrt_trace Q).trans_eq
    (by rw [hQs.eq, hQi, trace_eq_rank_of_isSymm_idempotent hQs hQi])

private lemma hasSubgaussianMGF_inner_stdGaussian {p : ℕ} (u : EuclideanSpace ℝ (Fin p))
    {R : ℝ} (hR : 0 ≤ R) (hu : ‖u‖ ≤ R) :
    HasSubgaussianMGF (fun g : EuclideanSpace ℝ (Fin p) ↦ ⟪u, g⟫_ℝ) (R.toNNReal ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  let L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := innerSL ℝ u
  have hsub := ProbabilityTheory.hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith
    L.lipschitzWith
  simp only [ProbabilityTheory.integral_strongDual_stdGaussian L, sub_zero] at hsub
  have hnorm : ‖L‖₊ ≤ R.toNNReal := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal R hR, innerSL_apply_norm]; exact hu
  exact hsub.mono (pow_le_pow_left' hnorm 2)

private lemma log_two_mul_le_two_mul_log {m : ℕ} (hm : 2 ≤ m) :
    Real.log (2 * (m : ℝ)) ≤ 2 * Real.log (m : ℝ) := by
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact (Real.log_le_log (by positivity) (show 2 * (m : ℝ) ≤ (m : ℝ) ^ 2 by nlinarith)).trans_eq
    (by rw [Real.log_pow]; norm_num)

private lemma log_nonneg_of_le_sq {m p : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p ^ 2) :
    0 ≤ Real.log (p : ℝ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp; · omega
  exact Real.log_nonneg (by exact_mod_cast hp)

private lemma log_le_two_mul_log_of_le_sq {m p : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p ^ 2) :
    Real.log (m : ℝ) ≤ 2 * Real.log (p : ℝ) :=
  (Real.log_le_log (by positivity) (by exact_mod_cast hmp : (m : ℝ) ≤ (p : ℝ) ^ 2)).trans_eq
    (by rw [Real.log_pow]; norm_num)

/-- **Expected `ℓ_∞` dual norm under projected Gaussian noise (`appendix_proofs.tex:283`).** -/
theorem integral_linftyNorm_pinv_sub_proj_le {m p : ℕ} (hm : 2 ≤ m) (hmp : m ≤ p ^ 2)
    (Γ : Matrix (Fin m) (Fin p) ℝ) {covMat Q : Matrix (Fin p) (Fin p) ℝ}
    (hCov : covMat.PosSemidef) (hQs : Q.IsSymm) :
    ∫ h, linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin
        ((1 - Q).toEuclideanLin ((CFC.sqrt covMat).toEuclideanLin h)))
      ∂stdGaussian (EuclideanSpace ℝ (Fin p)) ≤
      2 * Real.sqrt 2 * Real.sqrt (gammaMax covMat) * projInvScalingFactor Γ Q *
        Real.sqrt (Real.log (p : ℝ)) := by
  let S := CFC.sqrt covMat
  have hS_sym : Sᵀ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg covMat)).isHermitian.eq
  have h1Q_sym : (1 - Q)ᵀ = 1 - Q := by rw [Matrix.transpose_sub, Matrix.transpose_one, hQs.eq]
  have hgm_nn : 0 ≤ gammaMax covMat := gammaMax_nonneg_of_posSemidef hCov
  let R : ℝ := Real.sqrt (gammaMax covMat) * projInvScalingFactor Γ Q
  have hρ_nn := projInvScalingFactor_nonneg Γ Q
  have hR_nn : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) hρ_nn
  let u : Fin m → EuclideanSpace ℝ (Fin p) := fun j ↦
    S.toEuclideanLin ((1 - Q).toEuclideanLin (pinvCol Γ j))
  have hu_le : ∀ j : Fin m, ‖u j‖ ≤ R := fun j ↦ by
    refine le_of_pow_le_pow_left₀ two_ne_zero hR_nn ?_
    dsimp only [u, R, S]; rw [norm_cfcSqrt_toEuclideanLin_sq hCov]
    exact ((inner_le_gammaMax_mul_norm_sq hCov.isHermitian _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_proj_pinvCol_le_projInvScalingFactor Γ Q j) 2)
      hgm_nn)).trans_eq (by rw [mul_pow, Real.sq_sqrt hgm_nn])
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hpt : ∀ h : EuclideanSpace ℝ (Fin p),
      linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin ((1 - Q).toEuclideanLin (S.toEuclideanLin h))) =
        Finset.univ.sup' hne (fun j : Fin m ↦ |⟪u j, h⟫_ℝ|) := fun h ↦ by
    rw [linftyNorm_eq_sup' (by omega)]
    exact Finset.sup'_congr hne rfl fun j _ ↦ by
      rw [pinv_transpose_toEuclideanLin_apply, real_inner_comm, inner_toEuclideanLin_left (1 - Q),
        h1Q_sym, inner_toEuclideanLin_left S, hS_sym, real_inner_comm]
  rw [integral_congr_ae (ae_of_all _ hpt)]
  have hpisier := ProbabilityTheory.integral_sup'_abs_le_sqrt_of_hasSubgaussianMGF hne
    (μ := stdGaussian (EuclideanSpace ℝ (Fin p))) (c := R.toNNReal ^ 2)
    (fun j _ ↦ hasSubgaussianMGF_inner_stdGaussian (u j) hR_nn (hu_le j))
  simp only [Finset.card_univ, Fintype.card_fin, NNReal.coe_pow, Real.coe_toNNReal R hR_nn]
    at hpisier
  have hlog1 := log_two_mul_le_two_mul_log hm
  have hlog2 := log_le_two_mul_log_of_le_sq (by omega) hmp
  have hlog_p_nn := log_nonneg_of_le_sq (by omega) hmp
  refine hpisier.trans ((Real.sqrt_le_sqrt (show 2 * R ^ 2 * Real.log (2 * (m : ℝ)) ≤
      8 * R ^ 2 * Real.log (p : ℝ) by nlinarith [sq_nonneg R])).trans_eq ?_)
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]; dsimp only [R]
  rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow 2 (Real.sqrt 2) 2, Real.sq_sqrt zero_le_two,
    Real.sq_sqrt hgm_nn, Real.sq_sqrt hlog_p_nn]; ring

private lemma continuous_transpose_toEuclideanLin_pair {n p : ℕ} :
    Continuous (fun r : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      r.1ᵀ.toEuclideanLin r.2) := by
  have heq : (fun r : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      r.1ᵀ.toEuclideanLin r.2) =
      fun r ↦ WithLp.toLp 2 fun k : Fin p ↦ ∑ i : Fin n, r.1 i k * r.2.ofLp i := by
    funext r; ext k; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]; fun_prop

private lemma measurable_transpose_toEuclideanLin {n p : ℕ} (e : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun M : Matrix (Fin n) (Fin p) ℝ ↦ Mᵀ.toEuclideanLin e) :=
  (continuous_transpose_toEuclideanLin_pair.comp (continuous_id.prodMk continuous_const)).measurable

private lemma map_transpose_toEuclideanLin_matrixNormalMeasure
    {n p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosSemidef)
    (e : EuclideanSpace ℝ (Fin n)) :
    (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 covMat).map
      (fun M : Matrix (Fin n) (Fin p) ℝ ↦ Mᵀ.toEuclideanLin e) =
      multivariateGaussian 0 ((‖e‖ ^ 2) • covMat) := by
  let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ e i
  let f₁ : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin p) (Fin n) ℝ := Matrix.transpose
  let f₂ : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin 1) ℝ :=
    fun N ↦ (1 : Matrix (Fin p) (Fin p) ℝ) * N * B + 0
  let f₃ : Matrix (Fin p) (Fin 1) ℝ → EuclideanSpace ℝ (Fin p) :=
    fun Z ↦ WithLp.toLp 2 fun k ↦ Z k 0
  have hf₁ : Measurable f₁ := by fun_prop
  have hf₂ : Measurable f₂ := (continuous_const.matrix_mul continuous_id
    |>.matrix_mul continuous_const |>.add continuous_const).measurable
  have hf₃ : Measurable f₃ := (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
  have hcomp : (fun M : Matrix (Fin n) (Fin p) ℝ ↦ Mᵀ.toEuclideanLin e) = f₃ ∘ f₂ ∘ f₁ := by
    funext M; ext k
    simp [f₁, f₂, f₃, B, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hB_psd : (Bᵀ * B).PosSemidef := by
    have hEq : Bᵀ * B = Bᴴ * B := rfl; rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self B
  have hB00 : (Bᵀ * B) 0 0 = ‖e‖ ^ 2 := by
    rw [Matrix.mul_apply, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [B, Real.norm_eq_abs, sq]
  rw [hcomp, ← Measure.map_map hf₃ (hf₂.comp hf₁), ← Measure.map_map hf₂ hf₁,
    TauCeti.Probability.map_transpose_matrixNormalMeasure, Matrix.transpose_zero,
    TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure 0 hCov Matrix.PosSemidef.one 1 B 0]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one]
  rw [TauCeti.Probability.map_col_matrixNormalMeasure 0 hCov hB_psd 0, hB00]; congr 1

private lemma IsGaussianDesignModel.probReal_seminorm_design_noise_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ} {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {q : EuclideanSpace ℝ (Fin p) → ℝ} (hq_cont : Continuous q)
    (hq_conv : ConvexOn ℝ Set.univ q) (hq_even : ∀ x, q (-x) = q x) {τ η : ℝ} (hη : 0 ≤ η)
    (hstd : (stdGaussian (EuclideanSpace ℝ (Fin p))).real
      {g | τ < q (Real.sqrt (2 * σ ^ 2 * (n : ℝ) * gammaMax covMat) • g)} ≤ η) :
    1 - η - Real.exp (-(n : ℝ) / 8) ≤ P.real {ω | q ((X ω)ᵀ.toEuclideanLin (ε ω)) ≤ τ} := by
  have : IsProbabilityMeasure P := hModel.isProbability
  let κ : ℝ := 2 * σ ^ 2 * (n : ℝ) * gammaMax covMat
  have hgm_nn : 0 ≤ gammaMax covMat := gammaMax_nonneg_of_posSemidef hModel.posSemidef_cov
  have hκ_nn : 0 ≤ κ := by dsimp only [κ]; positivity
  let μX := TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) 1 covMat
  let μE := multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
  let S_bad : Set (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) :=
    {r | τ < q (r.1ᵀ.toEuclideanLin r.2)}
  let G_E : Set (EuclideanSpace ℝ (Fin n)) := {e | ‖e‖ ≤ σ * Real.sqrt (2 * (n : ℝ))}
  have hS_meas : MeasurableSet S_bad := (isOpen_lt continuous_const
    (hq_cont.comp continuous_transpose_toEuclideanLin_pair)).measurableSet
  have hG_meas : MeasurableSet G_E := (isClosed_le continuous_norm continuous_const).measurableSet
  have hfiber : ∀ e ∈ G_E, μX.real {M | (M, e) ∈ S_bad} ≤ η := fun e he ↦ by
    have he_sq : ‖e‖ ^ 2 ≤ 2 * σ ^ 2 * (n : ℝ) := by
      have hle := pow_le_pow_left₀ (norm_nonneg e) he 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hle; linarith
    have hlaw_e : HasLaw (fun M : Matrix (Fin n) (Fin p) ℝ ↦ Mᵀ.toEuclideanLin e)
        (multivariateGaussian 0 ((‖e‖ ^ 2) • covMat)) μX :=
      ⟨(measurable_transpose_toEuclideanLin e).aemeasurable,
        map_transpose_toEuclideanLin_matrixNormalMeasure hModel.posSemidef_cov e⟩
    have hdiff : (κ • (1 : Matrix (Fin p) (Fin p) ℝ) - (‖e‖ ^ 2) • covMat).PosSemidef := by
      rw [show κ • (1 : Matrix (Fin p) (Fin p) ℝ) - (‖e‖ ^ 2) • covMat =
          ((2 * σ ^ 2 * (n : ℝ) - ‖e‖ ^ 2) * gammaMax covMat) • (1 : Matrix (Fin p) (Fin p) ℝ) +
            (‖e‖ ^ 2) • (gammaMax covMat • (1 : Matrix (Fin p) (Fin p) ℝ) - covMat) by
        dsimp only [κ]; ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring]
      exact (Matrix.PosSemidef.one.smul (mul_nonneg (sub_nonneg.mpr he_sq) hgm_nn)).add
        ((posSemidef_gammaMax_smul_one_sub hModel.posSemidef_cov.isHermitian).smul (sq_nonneg ‖e‖))
    let μG := stdGaussian (EuclideanSpace ℝ (Fin p))
    let YVec : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun g ↦ Real.sqrt κ • g
    have hlaw_Y : HasLaw YVec (multivariateGaussian 0 (κ • (1 : Matrix (Fin p) (Fin p) ℝ))) μG := by
      refine ⟨(continuous_const_smul _).measurable.aemeasurable, ?_⟩
      have h1 := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin p)) Matrix.PosSemidef.one 0 (Real.sqrt κ)
      simpa only [zero_add, smul_zero, multivariateGaussian_zero_one, Real.sq_sqrt hκ_nn] using h1
    have hand := measureReal_lt_le_of_convex_even_multivariateGaussian
      (hModel.posSemidef_cov.smul (sq_nonneg ‖e‖)) hdiff
      (hlaw_e.comp MeasureTheory.measurePreserving_fst.hasLaw)
      (hlaw_Y.comp MeasureTheory.measurePreserving_snd.hasLaw) hq_cont hq_conv hq_even τ
    dsimp only [Function.comp_apply] at hand
    have hL : (μX.prod μG).real {r | τ < q (r.1ᵀ.toEuclideanLin e)} =
        μX.real {M | (M, e) ∈ S_bad} := by
      rw [show {r : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin p) |
          τ < q (r.1ᵀ.toEuclideanLin e)} = {M | (M, e) ∈ S_bad} ×ˢ Set.univ by
        ext ⟨M, g⟩; simp [S_bad], Measure.real, Measure.prod_prod, measure_univ, mul_one]; rfl
    have hR : (μX.prod μG).real {r | τ < q (YVec r.2)} = μG.real {g | τ < q (YVec g)} := by
      rw [show {r : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin p) | τ < q (YVec r.2)} =
          Set.univ ×ˢ {g | τ < q (YVec g)} by ext ⟨M, g⟩; simp,
        Measure.real, Measure.prod_prod, measure_univ, one_mul]; rfl
    rw [hL, hR] at hand; exact hand.trans hstd
  have hprod_map : P.map (fun ω ↦ (X ω, ε ω)) = μX.prod μE := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hModel.hasLaw_design.aemeasurable
      hModel.hasLaw_noise.aemeasurable).mp hModel.indep_design_noise,
      hModel.hasLaw_design.map_eq, hModel.hasLaw_noise.map_eq]
  have hnm_bad : NullMeasurableSet {ω | (X ω, ε ω) ∈ S_bad} P :=
    (hModel.hasLaw_design.aemeasurable.prodMk
      hModel.hasLaw_noise.aemeasurable).nullMeasurable hS_meas
  have hbad_eq : P {ω | (X ω, ε ω) ∈ S_bad} = (μX.prod μE) S_bad := by
    change P ((fun ω ↦ (X ω, ε ω)) ⁻¹' S_bad) = _
    rw [← Measure.map_apply_of_aemeasurable
      (hModel.hasLaw_design.aemeasurable.prodMk hModel.hasLaw_noise.aemeasurable) hS_meas,
      hprod_map]
  have herr_eq : (μX.prod μE) (Set.univ ×ˢ G_Eᶜ) = P {ω | ε ω ∉ G_E} := by
    rw [Measure.prod_prod, measure_univ, one_mul]; dsimp only [μE]
    rw [← hModel.hasLaw_noise.map_eq,
      Measure.map_apply_of_aemeasurable hModel.hasLaw_noise.aemeasurable hG_meas.compl]; rfl
  have hsplit : S_bad ⊆ (S_bad ∩ (Set.univ ×ˢ G_E)) ∪ (Set.univ ×ˢ G_Eᶜ) := fun r hr ↦ by
    by_cases hre : r.2 ∈ G_E; · exact Or.inl ⟨hr, trivial, hre⟩
    exact Or.inr ⟨trivial, hre⟩
  have hlin : (μX.prod μE) (S_bad ∩ (Set.univ ×ˢ G_E)) ≤ ENNReal.ofReal η := by
    rw [Measure.prod_apply_symm (hS_meas.inter (MeasurableSet.univ.prod hG_meas))]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal η) fun e ↦ ?_).trans_eq (by simp [μE])
    by_cases he : e ∈ G_E
    · rw [show (fun M ↦ (M, e)) ⁻¹' (S_bad ∩ (Set.univ ×ˢ G_E)) = {M | (M, e) ∈ S_bad} by
        ext M; simp [he], ← ENNReal.ofReal_toReal (measure_ne_top μX _)]
      exact ENNReal.ofReal_le_ofReal (hfiber e he)
    · rw [show (fun M ↦ (M, e)) ⁻¹' (S_bad ∩ (Set.univ ×ˢ G_E)) = ∅ by ext M; simp [he],
        measure_empty]; exact zero_le
  have htot : P {ω | (X ω, ε ω) ∈ S_bad} ≤ ENNReal.ofReal η + P {ω | ε ω ∉ G_E} := by
    rw [hbad_eq, ← herr_eq]
    exact (measure_mono hsplit).trans ((measure_union_le _ _).trans (add_le_add hlin le_rfl))
  have hreal_bad : P.real {ω | (X ω, ε ω) ∈ S_bad} ≤ η + P.real {ω | ε ω ∉ G_E} := by
    have hle := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, measure_ne_top P _⟩) htot
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top P _),
      ENNReal.toReal_ofReal hη] at hle
  have herr_le : P.real {ω | ε ω ∉ G_E} ≤ Real.exp (-(n : ℝ) / 8) := by
    rw [show {ω | ε ω ∉ G_E} = {ω | σ * Real.sqrt (2 * (n : ℝ)) < ‖ε ω‖} by
      ext ω; simp [G_E, not_le]]; exact hModel.measureReal_norm_noise_gt_le
  rw [show {ω | q ((X ω)ᵀ.toEuclideanLin (ε ω)) ≤ τ} = ({ω | (X ω, ε ω) ∈ S_bad})ᶜ by
    ext ω; simp [S_bad, not_lt], probReal_compl_eq_one_sub₀ hnm_bad]; linarith

/-! ### 4. High-Probability Projected Noise Bound -/

private lemma lipschitzWith_norm_proj {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQs : Q.IsSymm) (hQi : Q * Q = Q) :
    LipschitzWith 1 (fun g : EuclideanSpace ℝ (Fin p) ↦ ‖Q.toEuclideanLin g‖) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact (abs_norm_sub_norm_le _ _).trans
      (by simpa only [map_sub] using norm_proj_toEuclideanLin_le hQs hQi (x - y))

/-- **High-probability projected design-noise bound.** -/
theorem IsGaussianDesignModel.probReal_norm_proj_design_noise_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat Q : Matrix (Fin p) (Fin p) ℝ} {σ δ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    (hQs : Q.IsSymm) (hQi : Q * Q = Q) (hδ : 0 < δ) :
    1 - Real.exp (-(n : ℝ) / 8) - Real.exp (-δ ^ 2 / 2) ≤
      P.real {ω | ‖Q.toEuclideanLin ((X ω)ᵀ.toEuclideanLin (ε ω))‖ ≤
        Real.sqrt (2 * σ ^ 2 * (n : ℝ) * gammaMax covMat) * (Real.sqrt (Q.rank : ℝ) + δ)} := by
  let κ : ℝ := 2 * σ ^ 2 * (n : ℝ) * gammaMax covMat
  have hgm_nn : 0 ≤ gammaMax covMat := gammaMax_nonneg_of_posSemidef hModel.posSemidef_cov
  have hκ_nn : 0 ≤ κ := by dsimp only [κ]; positivity
  let q : EuclideanSpace ℝ (Fin p) → ℝ := fun v ↦ ‖Q.toEuclideanLin v‖
  have hq_cont : Continuous q :=
    continuous_norm.comp Q.toEuclideanLin.toContinuousLinearMap.continuous
  have hq_conv : ConvexOn ℝ Set.univ q := ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    dsimp only [q]; rw [map_add, map_smul, map_smul]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; rfl)⟩
  have hstd : (stdGaussian (EuclideanSpace ℝ (Fin p))).real
      {g | Real.sqrt κ * (Real.sqrt (Q.rank : ℝ) + δ) < q (Real.sqrt κ • g)} ≤
      Real.exp (-δ ^ 2 / 2) := by
    rcases eq_or_lt_of_le hκ_nn with hκ0 | hκ_pos
    · have h0 : Real.sqrt κ = 0 := by rw [← hκ0, Real.sqrt_zero]
      rw [show {g : EuclideanSpace ℝ (Fin p) |
        Real.sqrt κ * (Real.sqrt (Q.rank : ℝ) + δ) < q (Real.sqrt κ • g)} = ∅ by
          ext g; simp [q, h0], measureReal_empty]; exact (Real.exp_pos _).le
    · have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
      have hexp_le := integral_norm_proj_stdGaussian_le_sqrt_rank hQs hQi
      have hsub : {g : EuclideanSpace ℝ (Fin p) |
            Real.sqrt κ * (Real.sqrt (Q.rank : ℝ) + δ) < q (Real.sqrt κ • g)} ⊆
          {g | δ ≤ q g - ∫ y, q y ∂stdGaussian (EuclideanSpace ℝ (Fin p))} := fun g hg ↦ by
        simp only [Set.mem_ofPred_eq, q, map_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos hsqrt_pos] at hg ⊢; linarith [lt_of_mul_lt_mul_left hg hsqrt_pos.le]
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans <| by
        simpa using ProbabilityTheory.measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith
          (lipschitzWith_norm_proj hQs hQi) hδ.le
  linarith [hModel.probReal_seminorm_design_noise_le hq_cont hq_conv
    (fun x ↦ by simp [q]) (Real.exp_pos _).le hstd]

/-- **High-probability bound on `‖kerProj Γ Xᵀ ε‖₂`.** -/
theorem IsGaussianDesignModel.probReal_norm_kerProj_design_noise_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (Γ : Matrix (Fin m) (Fin p) ℝ) {σ δ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ) (hδ : 0 < δ) :
    1 - Real.exp (-(n : ℝ) / 8) - Real.exp (-δ ^ 2 / 2) ≤
      P.real {ω | ‖(kerProj Γ).toEuclideanLin ((X ω)ᵀ.toEuclideanLin (ε ω))‖ ≤
        Real.sqrt (2 * σ ^ 2 * (n : ℝ) * gammaMax covMat) * (Real.sqrt (kerDim Γ : ℝ) + δ)} := by
  simpa only [rank_kerProj_eq_kerDim] using
    hModel.probReal_norm_proj_design_noise_le (isSymm_kerProj Γ) (kerProj_mul_self Γ) hδ

/-! ### 5. High-Probability Choice of `λ₁` -/

/-- **High-probability dual-noise bound for general symmetric `Q`.** -/
theorem IsGaussianDesignModel.probReal_linftyNorm_pinv_sub_proj_design_noise_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat Q : Matrix (Fin p) (Fin p) ℝ}
    (Γ : Matrix (Fin m) (Fin p) ℝ) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    (hQs : Q.IsSymm) (hm : 1 ≤ m) (hmp : m ≤ p ^ 2) :
    1 - 2 / (m : ℝ) - Real.exp (-(n : ℝ) / 8) ≤
      P.real {ω | linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin
          ((1 - Q).toEuclideanLin ((X ω)ᵀ.toEuclideanLin (ε ω)))) ≤
        4 * σ * projInvScalingFactor Γ Q *
          Real.sqrt (gammaMax covMat * (n : ℝ) * Real.log (p : ℝ))} := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hneg : 1 - 2 / ((1 : ℕ) : ℝ) - Real.exp (-(n : ℝ) / 8) ≤ 0 := by
      have hexp := (Real.exp_pos (-(n : ℝ) / 8)).le; norm_num at *; linarith
    exact hneg.trans MeasureTheory.measureReal_nonneg
  · let ρ : ℝ := projInvScalingFactor Γ Q
    have hρ_nn : 0 ≤ ρ := projInvScalingFactor_nonneg Γ Q
    have hgm_nn : 0 ≤ gammaMax covMat := gammaMax_nonneg_of_posSemidef hModel.posSemidef_cov
    have hlog_p_nn := log_nonneg_of_le_sq hm hmp
    let κ : ℝ := 2 * σ ^ 2 * (n : ℝ) * gammaMax covMat
    have hκ_nn : 0 ≤ κ := by dsimp only [κ]; positivity
    let τ : ℝ := 4 * σ * ρ * Real.sqrt (gammaMax covMat * (n : ℝ) * Real.log (p : ℝ))
    have hτ_nn : 0 ≤ τ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hModel.sigma_nonneg)
      hρ_nn) (Real.sqrt_nonneg _)
    let L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      ((Γ.pinv)ᵀ * (1 - Q)).toEuclideanLin.toContinuousLinearMap
    have hL_apply : ∀ v : EuclideanSpace ℝ (Fin p),
        L v = (Γ.pinv)ᵀ.toEuclideanLin ((1 - Q).toEuclideanLin v) :=
      toEuclideanLin_mul_apply (Γ.pinv)ᵀ (1 - Q)
    let q : EuclideanSpace ℝ (Fin p) → ℝ := fun v ↦ linftyNorm (L v)
    have hq_cont : Continuous q := continuous_linftyNorm.comp L.continuous
    have hq_conv : ConvexOn ℝ Set.univ q := ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      dsimp only [q]; rw [map_add, map_smul, map_smul]
      exact (linftyNorm_add_le _ _).trans (by
        rw [linftyNorm_smul, linftyNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]; rfl)⟩
    have hq_even : ∀ x, q (-x) = q x := fun x ↦ by simp [q, map_neg, linftyNorm_neg]
    have h1Q_sym : (1 - Q)ᵀ = 1 - Q := by rw [Matrix.transpose_sub, Matrix.transpose_one, hQs.eq]
    have hstd : (stdGaussian (EuclideanSpace ℝ (Fin p))).real {g | τ < q (Real.sqrt κ • g)} ≤
        2 / (m : ℝ) := by
      rcases eq_or_lt_of_le hκ_nn with hκ0 | hκ_pos
      · have h0 : Real.sqrt κ = 0 := by rw [← hκ0, Real.sqrt_zero]
        rw [show {g : EuclideanSpace ℝ (Fin p) | τ < q (Real.sqrt κ • g)} = ∅ by
          ext g; simp [q, h0, hτ_nn], measureReal_empty]; positivity
      · rcases eq_or_lt_of_le hρ_nn with hρ0 | hρ_pos
        · have hq0 : ∀ g, q g = 0 := fun g ↦
            le_antisymm ((linftyNorm_le_iff le_rfl).mpr fun j ↦ by
              rw [hL_apply, pinv_transpose_toEuclideanLin_apply, real_inner_comm,
                inner_toEuclideanLin_left (1 - Q), h1Q_sym]
              have hj0 : (1 - Q).toEuclideanLin (pinvCol Γ j) = 0 := norm_le_zero_iff.mp
                ((norm_sub_proj_pinvCol_le_projInvScalingFactor Γ Q j).trans hρ0.symm.le)
              rw [hj0, inner_zero_right]; exact abs_zero.le) (linftyNorm_nonneg _)
          rw [show {g : EuclideanSpace ℝ (Fin p) | τ < q (Real.sqrt κ • g)} = ∅ by
            ext g; simp [hq0, hτ_nn], measureReal_empty]; positivity
        · have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
          have hm_log_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
          have hτ_ge : Real.sqrt κ * (2 * ρ * Real.sqrt (Real.log (m : ℝ))) ≤ τ := by
            refine le_of_pow_le_pow_left₀ two_ne_zero hτ_nn ?_
            have hlog := log_le_two_mul_log_of_le_sq hm hmp
            dsimp only [τ, κ]
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hκ_nn, Real.sq_sqrt hm_log_nn,
              mul_pow, Real.sq_sqrt (by positivity)]
            nlinarith [show 0 ≤ 8 * σ ^ 2 * ρ ^ 2 * gammaMax covMat * (n : ℝ) by positivity]
          have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          let u : Fin m → EuclideanSpace ℝ (Fin p) := fun j ↦ (1 - Q).toEuclideanLin (pinvCol Γ j)
          have hqg : ∀ g, q g = Finset.univ.sup' hne (fun j : Fin m ↦ |⟪u j, g⟫_ℝ|) := fun g ↦ by
            dsimp only [q]; rw [hL_apply, linftyNorm_eq_sup' hm]
            exact Finset.sup'_congr hne rfl fun j _ ↦ by
              rw [pinv_transpose_toEuclideanLin_apply, real_inner_comm,
                inner_toEuclideanLin_left (1 - Q), h1Q_sym, real_inner_comm]
          let ε_g : ℝ := 2 * ρ * Real.sqrt (Real.log (m : ℝ))
          have hε_nn : 0 ≤ ε_g := mul_nonneg (mul_nonneg zero_le_two hρ_nn) (Real.sqrt_nonneg _)
          have hsub : {g : EuclideanSpace ℝ (Fin p) | τ < q (Real.sqrt κ • g)} ⊆
              {g | ε_g ≤ Finset.univ.sup' hne (fun j : Fin m ↦ |⟪u j, g⟫_ℝ|)} := fun g hg ↦ by
            simp only [Set.mem_ofPred_eq, q, map_smul, linftyNorm_smul, abs_of_pos hsqrt_pos] at hg
            change ε_g ≤ _; rw [← hqg g]
            exact le_of_mul_le_mul_left (hτ_ge.trans hg.le) hsqrt_pos
          have htail := ProbabilityTheory.measure_sup'_abs_ge_le_of_hasSubgaussianMGF hne
            (μ := stdGaussian (EuclideanSpace ℝ (Fin p))) (c := ρ.toNNReal ^ 2)
            (fun j _ ↦ hasSubgaussianMGF_inner_stdGaussian (u j) hρ_nn
              (norm_sub_proj_pinvCol_le_projInvScalingFactor Γ Q j))
            (pow_pos (Real.toNNReal_pos.mpr hρ_pos) 2) hε_nn
          simp only [Finset.card_univ, Fintype.card_fin, NNReal.coe_pow,
            Real.coe_toNNReal ρ hρ_nn] at htail
          have hm_pos : (0 : ℝ) < m := by positivity
          have hexp_eq : 2 * (m : ℝ) * Real.exp (-ε_g ^ 2 / (2 * ρ ^ 2)) = 2 / (m : ℝ) := by
            have harg : -ε_g ^ 2 / (2 * ρ ^ 2) = -(2 * Real.log (m : ℝ)) := by
              dsimp only [ε_g]; rw [mul_pow, mul_pow, Real.sq_sqrt hm_log_nn]
              field_simp [hρ_pos.ne']
            rw [harg, Real.exp_neg, show (2 : ℝ) * Real.log (m : ℝ) =
              (2 : ℕ) * Real.log (m : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hm_pos]
            field_simp [hm_pos.ne']
          exact (measureReal_mono hsub (measure_ne_top _ _)).trans (htail.trans_eq hexp_eq)
    simpa only [q, hL_apply] using
      hModel.probReal_seminorm_design_noise_le hq_cont hq_conv hq_even (by positivity) hstd

/-- **High-probability dual-noise bound.** -/
theorem IsGaussianDesignModel.probReal_linftyNorm_pinv_design_noise_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {βStar : EuclideanSpace ℝ (Fin p)}
    {covMat : Matrix (Fin p) (Fin p) ℝ} (Γ : Matrix (Fin m) (Fin p) ℝ) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ) (hm : 1 ≤ m) (hmp : m ≤ p ^ 2) :
    1 - 2 / (m : ℝ) - Real.exp (-(n : ℝ) / 8) ≤
      P.real {ω | linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin ((X ω)ᵀ.toEuclideanLin (ε ω))) ≤
        4 * σ * invScalingFactor Γ * Real.sqrt (gammaMax covMat * (n : ℝ) * Real.log (p : ℝ))} := by
  have hid : ∀ v : EuclideanSpace ℝ (Fin p),
      (Γ.pinv)ᵀ.toEuclideanLin ((1 - kerProj Γ).toEuclideanLin v) = (Γ.pinv)ᵀ.toEuclideanLin v :=
    fun v ↦ by rw [← toEuclideanLin_mul_apply, pinv_transpose_mul_one_sub_kerProj]
  simpa only [hid, projInvScalingFactor_kerProj] using
    hModel.probReal_linftyNorm_pinv_sub_proj_design_noise_le Γ (isSymm_kerProj Γ) hm hmp

/-- **Rescaled tuning-parameter `λ₁` bound for general symmetric `Q` (`(8 / n)` form).** -/
theorem IsGaussianDesignModel.probReal_scaled_linftyNorm_pinv_sub_proj_design_noise_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {βStar : EuclideanSpace ℝ (Fin p)}
    {covMat Q : Matrix (Fin p) (Fin p) ℝ} (Γ : Matrix (Fin m) (Fin p) ℝ) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ) (hQs : Q.IsSymm)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hmp : m ≤ p ^ 2) :
    1 - 2 / (m : ℝ) - Real.exp (-(n : ℝ) / 8) ≤
      P.real {ω | (8 / (n : ℝ)) * linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin
          ((1 - Q).toEuclideanLin ((X ω)ᵀ.toEuclideanLin (ε ω)))) ≤
        32 * σ * projInvScalingFactor Γ Q *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))} := by
  have : IsProbabilityMeasure P := hModel.isProbability
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgm_nn : 0 ≤ gammaMax covMat := gammaMax_nonneg_of_posSemidef hModel.posSemidef_cov
  have hlog_nn := log_nonneg_of_le_sq hm hmp
  have hrad : (n : ℝ)⁻¹ * Real.sqrt (gammaMax covMat * (n : ℝ) * Real.log (p : ℝ)) =
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) := by
    rw [← Real.sqrt_sq (inv_nonneg.mpr hn_pos.le), ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hn_pos.ne']
  refine (hModel.probReal_linftyNorm_pinv_sub_proj_design_noise_le Γ hQs hm hmp).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
  exact (mul_le_mul_of_nonneg_left hω (show (0 : ℝ) ≤ 8 / (n : ℝ) by positivity)).trans_eq (by
    rw [show (8 / (n : ℝ)) * (4 * σ * projInvScalingFactor Γ Q *
        Real.sqrt (gammaMax covMat * (n : ℝ) * Real.log (p : ℝ))) =
      32 * σ * projInvScalingFactor Γ Q *
        ((n : ℝ)⁻¹ * Real.sqrt (gammaMax covMat * (n : ℝ) * Real.log (p : ℝ))) by ring, hrad])

/-- **Rescaled tuning-parameter `λ₁` bound (`\label{lem:lambda1}`, `(8 / n)` form).** -/
theorem IsGaussianDesignModel.probReal_scaled_linftyNorm_pinv_design_noise_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {βStar : EuclideanSpace ℝ (Fin p)}
    {covMat : Matrix (Fin p) (Fin p) ℝ} (Γ : Matrix (Fin m) (Fin p) ℝ) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hmp : m ≤ p ^ 2) :
    1 - 2 / (m : ℝ) - Real.exp (-(n : ℝ) / 8) ≤
      P.real {ω | (8 / (n : ℝ)) *
          linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin ((X ω)ᵀ.toEuclideanLin (ε ω))) ≤
        32 * σ * invScalingFactor Γ *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))} := by
  have hid : ∀ v : EuclideanSpace ℝ (Fin p),
      (Γ.pinv)ᵀ.toEuclideanLin ((1 - kerProj Γ).toEuclideanLin v) = (Γ.pinv)ᵀ.toEuclideanLin v :=
    fun v ↦ by rw [← toEuclideanLin_mul_apply, pinv_transpose_mul_one_sub_kerProj]
  simpa only [hid, projInvScalingFactor_kerProj] using
    hModel.probReal_scaled_linftyNorm_pinv_sub_proj_design_noise_le Γ (isSymm_kerProj Γ) hn hm hmp

end Papers.arxiv_2211_00292

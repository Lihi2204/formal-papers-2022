module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Dalle, Léo Baty, Louis Bouvier,
   Axel Parmentier, "Learning with Combinatorial Optimization Layers: a Probabilistic Approach",
   arXiv:2207.13513 (v2), https://arxiv.org/abs/2207.13513. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2207_13513.Defs

import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Additive Gaussian Perturbation Layers and Conjugate Regularizers

Differentiation through additive Gaussian perturbations on `EuclideanSpace ℝ (Fin d)`, Fenchel
conjugate regularization analysis, and almost-everywhere tie-breaking invariance
(`arXiv:2207.13513v2`, , ,
, ,
).
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2207_13513

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators InnerProductSpace NNReal ENNReal

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "μStd(" d ")" => stdGaussian (EuclideanSpace ℝ (Fin d))

/-! ### Multivariate Gaussian shift-differentiation engine -/

private noncomputable def shiftGaussDensity {d : ℕ} (ε : ℝ) (θ : Euc(d)) (u : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, gaussianPDFReal (θ i) (NNReal.mk (ε ^ 2) (sq_nonneg ε)) (u i)
private lemma shiftGaussDensity_nonneg {d : ℕ} (ε : ℝ) (θ : Euc(d)) (u : Fin d → ℝ) :
    0 ≤ shiftGaussDensity ε θ u :=
  Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg (θ i) _ (u i)
private lemma shiftGaussDensity_eq_exp {d : ℕ} (ε : ℝ) (θ : Euc(d)) (u : Fin d → ℝ) :
    shiftGaussDensity ε θ u = (Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ ^ d *
      Real.exp (-‖toLp 2 u - θ‖ ^ 2 / (2 * ε ^ 2)) := by
  have hfac : ∀ i : Fin d, gaussianPDFReal (θ i) (NNReal.mk (ε ^ 2) (sq_nonneg ε)) (u i) =
      (Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ * Real.exp (-(u i - θ i) ^ 2 / (2 * ε ^ 2)) :=
    fun i ↦ by rw [gaussianPDFReal_def]; rfl
  unfold shiftGaussDensity; simp_rw [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]; congr 2; simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib]
  congr 2; rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
private lemma integrable_shiftGaussDensity {d : ℕ} (ε : ℝ) (θ : Euc(d)) :
    Integrable (shiftGaussDensity ε θ) (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) :=
  Integrable.fintype_prod fun i ↦ integrable_gaussianPDFReal (θ i) (NNReal.mk (ε ^ 2) (sq_nonneg ε))
private lemma continuous_shift_euclidean {d : ℕ} (ε : ℝ) (θ : Euc(d)) :
    Continuous (fun z : Euc(d) ↦ θ + ε • z) := continuous_const.add (continuous_id.const_smul ε)
private lemma map_shift_pi_gaussianReal {d : ℕ} {ε : ℝ} (hε : 0 < ε) (θ : Euc(d)) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (fun x i ↦ θ i + ε * x i) =
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).withDensity
        (fun u ↦ ∏ i : Fin d, gaussianPDF (θ i) (NNReal.mk (ε ^ 2) (sq_nonneg ε)) (u i)) := by
  let v : ℝ≥0 := NNReal.mk (ε ^ 2) (sq_nonneg ε)
  have hv : v ≠ 0 := fun h0 ↦ (pow_pos hε 2).ne' (congrArg NNReal.toReal h0)
  have hcoord : ∀ i : Fin d, (gaussianReal 0 1).map (fun t : ℝ ↦ θ i + ε * t) =
      gaussianReal (θ i) v := fun i ↦ by simp [v]
  let _ : ∀ i : Fin d, SigmaFinite ((gaussianReal 0 1).map (fun t : ℝ ↦ θ i + ε * t)) :=
    fun i ↦ by rw [hcoord i]; infer_instance
  have hmeas_aff : ∀ i : Fin d, AEMeasurable (fun t : ℝ ↦ θ i + ε * t) (gaussianReal 0 1) :=
    fun i ↦ ((measurable_const_add (θ i)).comp (measurable_const_mul ε)).aemeasurable
  rw [Measure.pi_map_pi hmeas_aff]; simp_rw [hcoord]
  have hwd : ∀ i, gaussianReal (θ i) v = (volume : Measure ℝ).withDensity (gaussianPDF (θ i) v) :=
    fun i ↦ gaussianReal_of_var_ne_zero (θ i) hv
  let _ : ∀ i : Fin d, SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF (θ i) v)) :=
    fun i ↦ by rw [← hwd i]; infer_instance
  simp_rw [hwd]; exact TauCeti.pi_withDensity _ fun i ↦ measurable_gaussianPDF (θ i) v
private lemma integral_shift_stdGaussian_eq {d : ℕ} {ε : ℝ} (hε : 0 < ε) (θ : Euc(d))
    {ψ : Euc(d) → ℝ} (hψ : Measurable ψ) :
    ∫ z, ψ (θ + ε • z) ∂μStd(d) = ∫ u : Fin d → ℝ, shiftGaussDensity ε θ u * ψ (toLp 2 u)
      ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) := by
  let g : (Fin d → ℝ) → (Fin d → ℝ) := fun x i ↦ θ i + ε * x i
  have hg_meas : Measurable g := Measurable.of_eval fun i ↦
    (measurable_const_add (θ i)).comp ((measurable_const_mul ε).comp (measurable_pi_apply i))
  have htoLp : Measurable (toLp 2 : (Fin d → ℝ) → Euc(d)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hsm₁ : StronglyMeasurable (fun z : Euc(d) ↦ ψ (θ + ε • z)) :=
    (hψ.comp (continuous_shift_euclidean ε θ).measurable).stronglyMeasurable
  have hsm₂ : StronglyMeasurable (fun x : Fin d → ℝ ↦ ψ (toLp 2 x)) :=
    (hψ.comp htoLp).stronglyMeasurable
  rw [← map_pi_eq_stdGaussian, integral_map htoLp.aemeasurable hsm₁.aestronglyMeasurable]
  simp_rw [show ∀ x : Fin d → ℝ, θ + ε • toLp 2 x = toLp 2 (g x) from fun x ↦ by ext i; simp [g]]
  rw [← integral_map hg_meas.aemeasurable hsm₂.aestronglyMeasurable, map_shift_pi_gaussianReal hε θ]
  let ρ : (Fin d → ℝ) → ℝ≥0∞ :=
    fun u ↦ ∏ i : Fin d, gaussianPDF (θ i) (NNReal.mk (ε ^ 2) (sq_nonneg ε)) (u i)
  have hρ_meas : Measurable ρ := Finset.measurable_prod _ fun i _ ↦
    (measurable_gaussianPDF (θ i) _).comp (measurable_pi_apply i)
  rw [integral_withDensity_eq_integral_toReal_smul hρ_meas
    (ae_of_all _ fun _ ↦ ENNReal.prod_lt_top fun _ _ ↦ gaussianPDF_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  have htoReal : (ρ u).toReal = shiftGaussDensity ε θ u := by
    simp only [ρ, shiftGaussDensity, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ toReal_gaussianPDF (u i)
  dsimp only; rw [htoReal, smul_eq_mul]
private noncomputable abbrev shiftGaussFDeriv {d : ℕ} (ε : ℝ) (φ : Euc(d) → ℝ) (θ : Euc(d))
    (u : Fin d → ℝ) : StrongDual ℝ Euc(d) :=
  ((ε ^ 2)⁻¹ * shiftGaussDensity ε θ u * φ (toLp 2 u)) •
    InnerProductSpace.toDual ℝ Euc(d) (toLp 2 u - θ)
private lemma hasFDerivAt_shiftGaussDensity_mul {d : ℕ} {ε : ℝ} (hε : 0 < ε) (u : Fin d → ℝ)
    (y : ℝ) (θ' : Euc(d)) : HasFDerivAt (fun θ ↦ shiftGaussDensity ε θ u * y)
      (((ε ^ 2)⁻¹ * shiftGaussDensity ε θ' u * y) •
        InnerProductSpace.toDual ℝ Euc(d) (toLp 2 u - θ')) θ' := by
  let c : ℝ := (Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ ^ d
  have hfn : ∀ θ, c * Real.exp (-(2 * ε ^ 2)⁻¹ * ‖θ - toLp 2 u‖ ^ 2) = shiftGaussDensity ε θ u :=
    fun θ ↦ by rw [shiftGaussDensity_eq_exp, norm_sub_rev]; dsimp only [c]; congr 2; ring
  have hfn_eq : (fun θ ↦ (c * Real.exp (-(2 * ε ^ 2)⁻¹ * ‖id θ - toLp 2 u‖ ^ 2)) • y) =
      fun θ ↦ shiftGaussDensity ε θ u * y := funext fun θ ↦ by simp only [id_eq, smul_eq_mul, hfn θ]
  have h1 := (((hasFDerivAt_id θ').sub_const (toLp 2 u)).norm_sq.const_mul
    (-(2 * ε ^ 2)⁻¹)).exp.const_mul c |>.smul_const y
  rw [hfn_eq] at h1; refine h1.congr_fderiv ?_; ext h
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    inner_sub_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← hfn θ']; field_simp [pow_ne_zero 2 hε.ne']; ring
private lemma shiftGaussDensity_mul_norm_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) {θ θ' : Euc(d)}
    (hθ' : θ' ∈ Metric.ball θ ε) (u : Fin d → ℝ) : shiftGaussDensity ε θ' u * ‖toLp 2 u - θ'‖ ≤
      ((Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ ^ d / (Real.sqrt (2 * Real.pi * (2 * ε) ^ 2))⁻¹ ^ d *
        (2 * ε * Real.exp (1 / 4))) * shiftGaussDensity (2 * ε) θ u := by
  set r : ℝ := ‖toLp 2 u - θ'‖
  have hball : ‖θ' - θ‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hθ'
  have hr_exp : r * Real.exp (-r ^ 2 / (2 * ε ^ 2)) ≤ 2 * ε * Real.exp (-r ^ 2 / (4 * ε ^ 2)) := by
    have hq : r / (2 * ε) ≤ Real.exp (r ^ 2 / (4 * ε ^ 2)) :=
      (by nlinarith [sq_nonneg (r / (2 * ε) - 1 / 2), show (r / (2 * ε)) ^ 2 = r ^ 2 / (4 * ε ^ 2)
        by ring] : r / (2 * ε) ≤ r ^ 2 / (4 * ε ^ 2) + 1).trans (Real.add_one_le_exp _)
    have hm := mul_le_mul_of_nonneg_right hq
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ε) (Real.exp_nonneg (-r ^ 2 / (2 * ε ^ 2))))
    rwa [show r / (2 * ε) * (2 * ε * Real.exp (-r ^ 2 / (2 * ε ^ 2))) =
        r * Real.exp (-r ^ 2 / (2 * ε ^ 2)) by field_simp [hε.ne'],
      show Real.exp (r ^ 2 / (4 * ε ^ 2)) * (2 * ε * Real.exp (-r ^ 2 / (2 * ε ^ 2))) =
        2 * ε * Real.exp (-r ^ 2 / (4 * ε ^ 2)) by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; field_simp [hε.ne']; ring] at hm
  have hnorm_tri : ‖toLp 2 u - θ‖ ≤ r + ε := by
    have h1 := norm_add_le (toLp 2 u - θ') (θ' - θ)
    rw [show (toLp 2 u - θ') + (θ' - θ) = toLp 2 u - θ by abel] at h1; linarith
  have hsq_tri : ‖toLp 2 u - θ‖ ^ 2 ≤ 2 * r ^ 2 + 2 * ε ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm_tri 2, sq_nonneg (r - ε)]
  have hexp2 : Real.exp (-r ^ 2 / (4 * ε ^ 2)) ≤
      Real.exp (1 / 4) * Real.exp (-‖toLp 2 u - θ‖ ^ 2 / (2 * (2 * ε) ^ 2)) := by
    rw [← Real.exp_add, Real.exp_le_exp, show (2 : ℝ) * (2 * ε) ^ 2 = 8 * ε ^ 2 by ring,
      show (1 : ℝ) / 4 + -‖toLp 2 u - θ‖ ^ 2 / (8 * ε ^ 2) =
        (2 * ε ^ 2 - ‖toLp 2 u - θ‖ ^ 2) / (8 * ε ^ 2) by field_simp [hε.ne']; ring,
      show -r ^ 2 / (4 * ε ^ 2) = (-2 * r ^ 2) / (8 * ε ^ 2) by field_simp [hε.ne']; ring,
      div_le_div_iff_of_pos_right (by positivity)]; linarith
  rw [shiftGaussDensity_eq_exp ε θ' u, shiftGaussDensity_eq_exp (2 * ε) θ u]
  set A₁ : ℝ := (Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ ^ d
  set A₂ : ℝ := (Real.sqrt (2 * Real.pi * (2 * ε) ^ 2))⁻¹ ^ d
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  refine (?_ : A₁ * Real.exp (-r ^ 2 / (2 * ε ^ 2)) * r ≤ A₁ * (2 * ε * (Real.exp (1 / 4) *
    Real.exp (-‖toLp 2 u - θ‖ ^ 2 / (2 * (2 * ε) ^ 2))))).trans_eq (by field_simp [hA₂.ne'])
  exact (by ring : A₁ * Real.exp (-r ^ 2 / (2 * ε ^ 2)) * r =
    A₁ * (r * Real.exp (-r ^ 2 / (2 * ε ^ 2)))).trans_le
    ((mul_le_mul_of_nonneg_left hr_exp hA₁).trans (by gcongr))
private lemma measurable_shiftGaussDensity {d : ℕ} (ε : ℝ) (θ : Euc(d)) :
    Measurable (shiftGaussDensity ε θ) := Finset.measurable_prod _ fun i _ ↦
  (measurable_gaussianPDFReal (θ i) _).comp (measurable_pi_apply i)
private lemma hasFDerivAt_measure_integral_shiftGaussDensity_mul {d : ℕ} (μ : Measure (Fin d → ℝ))
    {ε : ℝ} (hε : 0 < ε) {φ : Euc(d) → ℝ} (hφ_meas : Measurable φ) {B : ℝ} (hφ_bdd : ∀ u, |φ u| ≤ B)
    (θ : Euc(d)) (hInt₁ : Integrable (shiftGaussDensity ε θ) μ)
    (hInt₂ : Integrable (shiftGaussDensity (2 * ε) θ) μ) : Integrable (shiftGaussFDeriv ε φ θ) μ ∧
      HasFDerivAt (fun θ' ↦ ∫ u, shiftGaussDensity ε θ' u * φ (toLp 2 u) ∂μ)
        (∫ u, shiftGaussFDeriv ε φ θ u ∂μ) θ := by
  have htoLp_cont : Continuous (toLp 2 : (Fin d → ℝ) → Euc(d)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)
  have hφ_u : Measurable (fun u : Fin d → ℝ ↦ φ (toLp 2 u)) := hφ_meas.comp htoLp_cont.measurable
  let K : ℝ := (Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ ^ d /
    (Real.sqrt (2 * Real.pi * (2 * ε) ^ 2))⁻¹ ^ d * (2 * ε * Real.exp (1 / 4))
  let C : ℝ := (ε ^ 2)⁻¹ * max B 0 * K
  have h_le : ∀ {θ'}, θ' ∈ Metric.ball θ ε → ∀ u,
      ‖shiftGaussFDeriv ε φ θ' u‖ ≤ C * shiftGaussDensity (2 * ε) θ u := fun {θ'} hθ' u ↦ by
    have h1 := mul_nonneg (inv_nonneg.mpr (sq_nonneg ε)) (shiftGaussDensity_nonneg ε θ' u)
    rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((hφ_bdd _).trans (le_max_left B 0)) h1) (norm_nonneg _)).trans ?_
    rw [show (ε ^ 2)⁻¹ * shiftGaussDensity ε θ' u * max B 0 * ‖toLp 2 u - θ'‖ =
      ((ε ^ 2)⁻¹ * max B 0) * (shiftGaussDensity ε θ' u * ‖toLp 2 u - θ'‖) by ring,
      show C * shiftGaussDensity (2 * ε) θ u =
        ((ε ^ 2)⁻¹ * max B 0) * (K * shiftGaussDensity (2 * ε) θ u) by dsimp [C]; ring]
    exact mul_le_mul_of_nonneg_left (shiftGaussDensity_mul_norm_le hε hθ' u)
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg ε)) (le_max_right B 0))
  have hF_int : Integrable (fun u ↦ shiftGaussDensity ε θ u * φ (toLp 2 u)) μ :=
    (hInt₁.const_mul (max B 0)).mono' (((measurable_shiftGaussDensity ε θ).mul hφ_u
      ).aestronglyMeasurable) (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (shiftGaussDensity_nonneg ε θ u),
          mul_comm (max B 0)]; exact mul_le_mul_of_nonneg_left
          ((hφ_bdd _).trans (le_max_left B 0)) (shiftGaussDensity_nonneg ε θ u))
  have hF'θ_sm : StronglyMeasurable (shiftGaussFDeriv ε φ θ) :=
    ((((measurable_shiftGaussDensity ε θ).const_mul (ε ^ 2)⁻¹).mul hφ_u).stronglyMeasurable).smul
      ((InnerProductSpace.toDual ℝ Euc(d)).continuous.comp
        (htoLp_cont.sub continuous_const)).stronglyMeasurable
  exact ⟨(hInt₂.const_mul C).mono' hF'θ_sm.aestronglyMeasurable
      (ae_of_all _ fun u ↦ h_le (Metric.mem_ball_self hε) u),
    hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F' := shiftGaussFDeriv ε φ)
      (Metric.ball_mem_nhds θ hε) (Eventually.of_forall fun θ' ↦ ((measurable_shiftGaussDensity
        ε θ').mul hφ_u).aestronglyMeasurable) hF_int hF'θ_sm.aestronglyMeasurable
      (ae_of_all _ fun u _ hθ' ↦ h_le hθ' u) (hInt₂.const_mul C)
      (ae_of_all _ fun u θ' _ ↦ hasFDerivAt_shiftGaussDensity_mul hε u (φ (toLp 2 u)) θ')⟩
private lemma integrable_shift_smul_z {d : ℕ} (ε : ℝ) {φ : Euc(d) → ℝ} (hφ_meas : Measurable φ)
    {B : ℝ} (hφ_bdd : ∀ u, |φ u| ≤ B) (θ : Euc(d)) :
    Integrable (fun z ↦ φ (θ + ε • z) • z) μStd(d) :=
  (IsGaussian.integrable_id.norm.const_mul (max B 0)).mono'
    ((hφ_meas.comp (continuous_shift_euclidean ε θ).measurable).stronglyMeasurable.smul
      stronglyMeasurable_id).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hφ_bdd _).trans (le_max_left B 0)) (norm_nonneg z))

/-- Gradient $\nabla_\theta \mathbb{E}[\varphi(\theta + \varepsilon Z)] =
\varepsilon^{-1} \mathbb{E}[\varphi(\theta + \varepsilon Z) Z]$ for bounded measurable $\varphi$. -/
theorem hasGradientAt_integral_shift_stdGaussian {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {φ : Euc(d) → ℝ} (hφ_meas : Measurable φ) {B : ℝ} (hφ_bdd : ∀ u, |φ u| ≤ B) (θ : Euc(d)) :
    HasGradientAt (fun θ' ↦ ∫ z, φ (θ' + ε • z) ∂μStd(d))
      (ε⁻¹ • ∫ z, φ (θ + ε • z) • z ∂μStd(d)) θ := by
  let μPi := Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)
  rw [hasGradientAt_iff_hasFDerivAt, show (fun θ' ↦ ∫ z, φ (θ' + ε • z) ∂μStd(d)) =
    fun θ' ↦ ∫ u, shiftGaussDensity ε θ' u * φ (toLp 2 u) ∂μPi from
    funext fun θ' ↦ integral_shift_stdGaussian_eq hε θ' hφ_meas]
  obtain ⟨hF'_int, hFD⟩ := hasFDerivAt_measure_integral_shiftGaussDensity_mul μPi hε hφ_meas
    hφ_bdd θ (integrable_shiftGaussDensity ε θ) (integrable_shiftGaussDensity (2 * ε) θ)
  refine hFD.congr_fderiv ?_; ext h; rw [ContinuousLinearMap.integral_apply hF'_int h]
  have hψ_meas : Measurable (fun w : Euc(d) ↦ ε⁻¹ * φ w * ⟪ε⁻¹ • (w - θ), h⟫_ℝ) :=
    (hφ_meas.const_mul ε⁻¹).mul (continuous_inner.measurable.comp
      (((continuous_id.sub continuous_const).const_smul ε⁻¹).measurable.prodMk measurable_const))
  have hback := integral_shift_stdGaussian_eq hε θ hψ_meas
  have hLHS : (∫ u, shiftGaussFDeriv ε φ θ u h ∂μPi) = ∫ u, shiftGaussDensity ε θ u *
      (fun w ↦ ε⁻¹ * φ w * ⟪ε⁻¹ • (w - θ), h⟫_ℝ) (toLp 2 u) ∂μPi :=
    integral_congr_ae (ae_of_all _ fun u ↦ by
      simp only [smul_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left,
        RCLike.conj_to_real, smul_eq_mul]; field_simp [hε.ne'])
  refine (hLHS.trans hback.symm).trans ?_; symm
  simp only [InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real]
  have hcomm : ⟪∫ z, φ (θ + ε • z) • z ∂μStd(d), h⟫_ℝ = ∫ z, ⟪φ (θ + ε • z) • z, h⟫_ℝ ∂μStd(d) := by
    rw [real_inner_comm h]
    have hc := ((innerSL ℝ h).integral_comp_comm
      (integrable_shift_smul_z ε hφ_meas hφ_bdd θ)).symm
    simp only [innerSL_apply_apply] at hc; rw [hc]
    exact integral_congr_ae (ae_of_all _ fun z ↦ real_inner_comm _ h)
  rw [hcomm, ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
  rw [add_sub_cancel_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real]; field_simp [hε.ne']

private def stdBasisVec {m : ℕ} (j : Fin m) : Euc(m) := toLp 2 (Pi.single j (1 : ℝ))
private lemma sum_stdBasisVec {m : ℕ} (x : Euc(m)) : ∑ j : Fin m, x j • stdBasisVec j = x := by
  ext i; simp [stdBasisVec, Pi.single_apply]
private lemma abs_apply_le_norm {m : ℕ} (x : Euc(m)) (j : Fin m) : |x j| ≤ ‖x‖ := by
  rw [← abs_of_nonneg (norm_nonneg x), ← sq_le_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact (Finset.single_le_sum (f := fun i : Fin m ↦ (x i) ^ 2) (fun i _ ↦ sq_nonneg _)
    (Finset.mem_univ j)).trans_eq (Finset.sum_congr rfl fun i _ ↦ by simp [sq])
/-- Jacobian $J_\theta \mathbb{E}[\Phi(\theta + \varepsilon Z)] =
\varepsilon^{-1} \mathbb{E}[\Phi(\theta + \varepsilon Z) Z^\top]$ for bounded measurable $\Phi$. -/
theorem hasFDerivAt_integral_shift_stdGaussian {d m : ℕ} {ε : ℝ} (hε : 0 < ε) {Φ : Euc(d) → Euc(m)}
    (hΦ_meas : Measurable Φ) {B : ℝ} (hΦ_bdd : ∀ u, ‖Φ u‖ ≤ B) (θ : Euc(d)) :
    HasFDerivAt (fun θ' ↦ ∫ z, Φ (θ' + ε • z) ∂μStd(d))
      (ε⁻¹ • ∫ z, InnerProductSpace.rankOne ℝ (Φ (θ + ε • z)) z ∂μStd(d)) θ := by
  have hcm : ∀ j : Fin m, Measurable (fun u ↦ Φ u j) := fun j ↦ (measurable_pi_apply j).comp
    ((PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp hΦ_meas)
  have hcb : ∀ j : Fin m, ∀ u, |Φ u j| ≤ B := fun j u ↦ (abs_apply_le_norm (Φ u) j).trans (hΦ_bdd u)
  have hsum_fn : (fun θ' ↦ ∑ j : Fin m, (∫ z, Φ (θ' + ε • z) j ∂μStd(d)) • stdBasisVec j) =
      fun θ' ↦ ∫ z, Φ (θ' + ε • z) ∂μStd(d) := funext fun θ' ↦ by
    have hint_j : ∀ j : Fin m, Integrable (fun z ↦ Φ (θ' + ε • z) j • stdBasisVec j) μStd(d) :=
      fun j ↦ (Integrable.of_bound ((hcm j).comp
        (continuous_shift_euclidean ε θ').measurable).stronglyMeasurable.aestronglyMeasurable B
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hcb j _)).smul_const _
    simp_rw [← integral_smul_const]
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_j j]; simp_rw [sum_stdBasisVec]
  have hFD_sum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ ((hasGradientAt_iff_hasFDerivAt
    |>.mp (hasGradientAt_integral_shift_stdGaussian hε (hcm j) (hcb j) θ)).smul_const
      (stdBasisVec j))
  change HasFDerivAt (fun θ' ↦ ∑ j : Fin m, (∫ z, Φ (θ' + ε • z) j ∂μStd(d)) • stdBasisVec j) _ θ
    at hFD_sum; rw [hsum_fn] at hFD_sum; refine hFD_sum.congr_fderiv ?_
  have hint_j : ∀ j : Fin m, Integrable (fun z ↦ Φ (θ + ε • z) j • z) μStd(d) :=
    fun j ↦ integrable_shift_smul_z ε (hcm j) (hcb j) θ
  have hterm : ∀ j : Fin m, ((InnerProductSpace.toDual ℝ Euc(d)
      (ε⁻¹ • ∫ z, Φ (θ + ε • z) j • z ∂μStd(d))).smulRight (stdBasisVec j)) =
      ε⁻¹ • ∫ z, InnerProductSpace.rankOne ℝ (stdBasisVec j) (Φ (θ + ε • z) j • z) ∂μStd(d) :=
    fun j ↦ by
      have heq : (InnerProductSpace.toDual ℝ Euc(d)
          (ε⁻¹ • ∫ z, Φ (θ + ε • z) j • z ∂μStd(d))).smulRight (stdBasisVec j) =
          InnerProductSpace.rankOne ℝ (stdBasisVec j)
            (ε⁻¹ • ∫ z, Φ (θ + ε • z) j • z ∂μStd(d)) :=
        ContinuousLinearMap.ext fun h ↦ by simp [mul_smul]
      rw [heq, map_smul]; exact congrArg (ε⁻¹ • ·)
        (((InnerProductSpace.rankOne ℝ (stdBasisVec j)).integral_comp_comm (hint_j j)).symm)
  simp_rw [hterm, ← Finset.smul_sum]; congr 1
  rw [← integral_finsetSum Finset.univ fun j _ ↦
    (InnerProductSpace.rankOne ℝ (stdBasisVec j)).integrable_comp (hint_j j)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [sum_apply, InnerProductSpace.rankOne_apply, conj_trivial, inner_smul_left]
  simp_rw [mul_comm _ ⟪z, h⟫_ℝ, mul_smul, ← Finset.smul_sum, sum_stdBasisVec]

/-! ### Simplex, convex-hull, and derivative properties of additive perturbation -/

private lemma integrable_indicator_perturbedAdditive {d : ℕ} (ε : ℝ) {f : Euc(d) → Euc(d)}
    (hf_meas : Measurable f) (v θ : Euc(d)) :
    Integrable (fun z ↦ ({u : Euc(d) | f u = v}).indicator (fun _ ↦ (1 : ℝ)) (θ + ε • z))
      μStd(d) := by
  have hfn : Measurable (fun z : Euc(d) ↦
      ({u : Euc(d) | f u = v}).indicator (fun _ ↦ (1 : ℝ)) (θ + ε • z)) :=
    (measurable_const.indicator (hf_meas (measurableSet_singleton v))).comp
      (continuous_shift_euclidean ε θ).measurable
  refine Integrable.of_bound hfn.stronglyMeasurable.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
  by_cases hz : f (θ + ε • z) = v <;> simp [Set.indicator, hz]

/-- Vertex weights $\widehat{p}_\varepsilon^+(v \mid \theta)$ form a simplex weight on
$\mathcal{V}$. -/
theorem isSimplexWeightOn_perturbedAdditiveProb {d : ℕ} (ε : ℝ) {V : Finset Euc(d)}
    {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hfV : ∀ u, f u ∈ V) (θ : Euc(d)) :
    V.IsSimplexWeightOn (fun v ↦ perturbedAdditiveProb ε f v θ) := by
  rw [Finset.isSimplexWeightOn_iff]; refine ⟨fun v _ ↦ ?_, ?_⟩
  · rw [perturbedAdditiveProb_def]
    exact integral_nonneg fun z ↦ by by_cases hz : f (θ + ε • z) = v <;> simp [Set.indicator, hz]
  · simp_rw [perturbedAdditiveProb_def]
    rw [← integral_finsetSum V (fun v _ ↦ integrable_indicator_perturbedAdditive ε hf_meas v θ),
      show (fun z ↦ ∑ v ∈ V, ({u : Euc(d) | f u = v}).indicator (fun _ ↦ (1 : ℝ)) (θ + ε • z)) =
        fun _ ↦ (1 : ℝ) from funext fun z ↦ by
        rw [Finset.sum_eq_single (f (θ + ε • z))]; · simp [Set.indicator]
        · intro v _ hv; simp [Set.indicator, hv.symm]
        · intro hmem; exact absurd (hfV (θ + ε • z)) hmem,
      integral_const, probReal_univ, one_smul]

/-- Decomposition $\widehat{f}_\varepsilon^+(\theta) = \sum_{v \in \mathcal{V}}
\widehat{p}_\varepsilon^+(v \mid \theta) v$. -/
theorem perturbedAdditiveLayer_eq_probLayerExpectation {d : ℕ} (ε : ℝ) {V : Finset Euc(d)}
    {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hfV : ∀ u, f u ∈ V) (θ : Euc(d)) :
    perturbedAdditiveLayer ε f θ = probLayerExpectation V (perturbedAdditiveProb ε f) θ := by
  rw [perturbedAdditiveLayer_def, probLayerExpectation_def]
  simp_rw [perturbedAdditiveProb_def, ← integral_smul_const]
  rw [← integral_finsetSum V
    (fun v _ ↦ (integrable_indicator_perturbedAdditive ε hf_meas v θ).smul_const v)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only; symm
  rw [Finset.sum_eq_single (f (θ + ε • z))]; · simp [Set.indicator]
  · intro v _ hv; simp [Set.indicator, hv.symm]
  · intro hmem; exact absurd (hfV (θ + ε • z)) hmem

/-- Every output $\widehat{f}_\varepsilon^+(\theta)$ belongs to $\mathrm{conv}(\mathcal{V})$. -/
theorem perturbedAdditiveLayer_mem_convexHull {d : ℕ} (ε : ℝ) {V : Finset Euc(d)}
    {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hfV : ∀ u, f u ∈ V) (θ : Euc(d)) :
    perturbedAdditiveLayer ε f θ ∈ convexHull ℝ (V : Set Euc(d)) := by
  rw [perturbedAdditiveLayer_eq_probLayerExpectation ε hf_meas hfV θ]
  exact probLayerExpectation_mem_convexHull
    (isSimplexWeightOn_perturbedAdditiveProb ε hf_meas hfV θ)

/-- Gradient $\nabla_\theta \widehat{p}_\varepsilon^+(v \mid \theta) =
\varepsilon^{-1} \mathbb{E}[\mathbf{1}_{\{f(\theta + \varepsilon Z) = v\}} Z]$. -/
theorem hasGradientAt_perturbedAdditiveProb {d : ℕ} {ε : ℝ} (hε : 0 < ε) {f : Euc(d) → Euc(d)}
    (hf_meas : Measurable f) (v θ : Euc(d)) : HasGradientAt (perturbedAdditiveProb ε f v)
      (ε⁻¹ • ∫ z, ({u | f u = v}).indicator (fun _ ↦ (1 : ℝ)) (θ + ε • z) • z ∂μStd(d)) θ := by
  rw [funext (perturbedAdditiveProb_def ε f v)]
  exact hasGradientAt_integral_shift_stdGaussian hε
    (measurable_const.indicator (hf_meas (measurableSet_singleton v))) (B := 1)
    (fun u ↦ by by_cases hu : f u = v <;> simp [Set.indicator, hu]) θ

/-- Explicit gradient value of $\widehat{p}_\varepsilon^+(v \mid \theta)$ at $\theta$. -/
theorem gradient_perturbedAdditiveProb {d : ℕ} {ε : ℝ} (hε : 0 < ε) {f : Euc(d) → Euc(d)}
    (hf_meas : Measurable f) (v θ : Euc(d)) : gradient (perturbedAdditiveProb ε f v) θ =
      ε⁻¹ • ∫ z, ({u | f u = v}).indicator (fun _ ↦ (1 : ℝ)) (θ + ε • z) • z ∂μStd(d) :=
  (hasGradientAt_perturbedAdditiveProb hε hf_meas v θ).gradient

/-- Jacobian $J_\theta \widehat{f}_\varepsilon^+(\theta) =
\varepsilon^{-1} \mathbb{E}[f(\theta + \varepsilon Z) Z^\top]$ for bounded measurable $f$. -/
theorem hasFDerivAt_perturbedAdditiveLayer {d : ℕ} {ε : ℝ} (hε : 0 < ε) {f : Euc(d) → Euc(d)}
    (hf_meas : Measurable f) (hf_bdd : ∃ B, ∀ u, ‖f u‖ ≤ B) (θ : Euc(d)) :
    HasFDerivAt (perturbedAdditiveLayer ε f)
      (ε⁻¹ • ∫ z, Optimization.rankOneCLM (f (θ + ε • z)) z ∂μStd(d)) θ := by
  rcases hf_bdd with ⟨B, hB⟩; rw [funext (perturbedAdditiveLayer_def ε f)]
  exact hasFDerivAt_integral_shift_stdGaussian hε hf_meas hB θ

/-- Explicit Fréchet derivative of $\widehat{f}_\varepsilon^+$ for bounded measurable $f$. -/
theorem fderiv_perturbedAdditiveLayer {d : ℕ} {ε : ℝ} (hε : 0 < ε) {f : Euc(d) → Euc(d)}
    (hf_meas : Measurable f) (hf_bdd : ∃ B, ∀ u, ‖f u‖ ≤ B) (θ : Euc(d)) :
    fderiv ℝ (perturbedAdditiveLayer ε f) θ =
      ε⁻¹ • ∫ z, Optimization.rankOneCLM (f (θ + ε • z)) z ∂μStd(d) :=
  (hasFDerivAt_perturbedAdditiveLayer hε hf_meas hf_bdd θ).fderiv

/-- Jacobian of $\widehat{f}_\varepsilon^+$ when $f$ takes values in a finite set $\mathcal{V}$. -/
theorem hasFDerivAt_perturbedAdditiveLayer_of_mem_finset {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hfV : ∀ u, f u ∈ V)
    (θ : Euc(d)) : HasFDerivAt (perturbedAdditiveLayer ε f)
      (ε⁻¹ • ∫ z, Optimization.rankOneCLM (f (θ + ε • z)) z ∂μStd(d)) θ :=
  hasFDerivAt_perturbedAdditiveLayer hε hf_meas
    ⟨V.sup' ⟨f 0, hfV 0⟩ (fun v ↦ ‖v‖), fun u ↦ Finset.le_sup' (fun v ↦ ‖v‖) (hfV u)⟩ θ

/-- Explicit Fréchet derivative of $\widehat{f}_\varepsilon^+$ for $\mathcal{V}$-valued $f$. -/
theorem fderiv_perturbedAdditiveLayer_of_mem_finset {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hfV : ∀ u, f u ∈ V)
    (θ : Euc(d)) :
    fderiv ℝ (perturbedAdditiveLayer ε f) θ =
      ε⁻¹ • ∫ z, Optimization.rankOneCLM (f (θ + ε • z)) z ∂μStd(d) :=
  (hasFDerivAt_perturbedAdditiveLayer_of_mem_finset hε hf_meas hfV θ).fderiv

/-! ### Convexity and domain of the Fenchel conjugate regularizer $\Omega_\varepsilon^+$ -/

private lemma abs_linMaxObj_sub_le {d : ℕ} {V : Finset Euc(d)} (hV : V.Nonempty) (u₁ u₂ : Euc(d)) :
    |linMaxObj V hV u₁ - linMaxObj V hV u₂| ≤ V.sup' hV (fun v ↦ ‖v‖) * ‖u₁ - u₂‖ := by
  have hle : ∀ a b : Euc(d), linMaxObj V hV a - linMaxObj V hV b ≤
      V.sup' hV (fun v ↦ ‖v‖) * ‖a - b‖ := fun a b ↦ by
    rw [sub_le_iff_le_add, linMaxObj_def]; refine Finset.sup'_le hV _ fun v hv ↦ ?_
    have h1 : ⟪a, v⟫_ℝ ≤ ‖a - b‖ * ‖v‖ + linMaxObj V hV b := by
      rw [show ⟪a, v⟫_ℝ = ⟪a - b, v⟫_ℝ + ⟪b, v⟫_ℝ by rw [inner_sub_left, sub_add_cancel]]
      exact add_le_add (real_inner_le_norm (a - b) v) (le_linMaxObj hV hv b)
    rw [mul_comm ‖a - b‖] at h1
    linarith [mul_le_mul_of_nonneg_right (Finset.le_sup' (fun w ↦ ‖w‖) hv) (norm_nonneg (a - b))]
  exact abs_sub_le_iff.mpr ⟨hle u₁ u₂, by simpa [norm_sub_rev] using hle u₂ u₁⟩
private lemma continuous_linMaxObj {d : ℕ} {V : Finset Euc(d)} (hV : V.Nonempty) :
    Continuous (linMaxObj V hV) := (LipschitzWith.of_dist_le_mul (K := NNReal.mk
      (V.sup' hV (fun v ↦ ‖v‖)) ((norm_nonneg hV.choose).trans
        (Finset.le_sup' (fun v ↦ ‖v‖) hV.choose_spec))) fun (u₁ : Euc(d)) u₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm]; exact abs_linMaxObj_sub_le hV u₁ u₂).continuous
private lemma integrable_linMaxObj_shift {d : ℕ} (ε : ℝ) {V : Finset Euc(d)} (hV : V.Nonempty)
    (θ : Euc(d)) : Integrable (fun z ↦ linMaxObj V hV (θ + ε • z)) μStd(d) := by
  let M : ℝ := V.sup' hV (fun v ↦ ‖v‖)
  have hM : 0 ≤ M := (norm_nonneg hV.choose).trans (Finset.le_sup' (fun v ↦ ‖v‖) hV.choose_spec)
  refine ((integrable_const (M * ‖θ‖)).add (IsGaussian.integrable_id.norm.const_mul (M * |ε|))
    ).mono' (((continuous_linMaxObj hV).comp (continuous_shift_euclidean ε θ)
      ).stronglyMeasurable.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  have h1 := abs_linMaxObj_sub_le hV (θ + ε • z) 0
  rw [show linMaxObj V hV 0 = 0 by simp [linMaxObj_def], sub_zero, sub_zero] at h1
  rw [Real.norm_eq_abs]; refine (h1.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hM)).trans_eq
    (by dsimp only [M]; simp only [Pi.add_apply, id_eq, norm_smul, Real.norm_eq_abs]; ring)

/-- Convexity of $F_\varepsilon^+(\theta)$ on $\mathbb{R}^d$. -/
theorem convexOn_perturbedAdditiveMaxObj {d : ℕ} (ε : ℝ) (V : Finset Euc(d)) (hV : V.Nonempty) :
    ConvexOn ℝ Set.univ (perturbedAdditiveMaxObj ε V hV) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [perturbedAdditiveMaxObj_def, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((integrable_linMaxObj_shift ε hV
    θ₁).const_mul a) ((integrable_linMaxObj_shift ε hV θ₂).const_mul b)]
  refine integral_mono (integrable_linMaxObj_shift ε hV (a • θ₁ + b • θ₂))
    (((integrable_linMaxObj_shift ε hV θ₁).const_mul a).add
      ((integrable_linMaxObj_shift ε hV θ₂).const_mul b)) fun z ↦ ?_
  have hcomb : a • θ₁ + b • θ₂ + ε • z = a • (θ₁ + ε • z) + b • (θ₂ + ε • z) := by
    calc a • θ₁ + b • θ₂ + ε • z = a • θ₁ + b • θ₂ + (a + b) • (ε • z) := by rw [hab, one_smul]
      _ = a • (θ₁ + ε • z) + b • (θ₂ + ε • z) := by rw [add_smul, smul_add, smul_add]; abel
  rw [hcomb, linMaxObj_def]; refine Finset.sup'_le hV _ fun v hv ↦ ?_
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_linMaxObj hV hv _) ha)
    (mul_le_mul_of_nonneg_left (le_linMaxObj hV hv _) hb)

/-- The epigraph of $\Omega_\varepsilon^+ = (F_\varepsilon^+)^*$ is convex. -/
theorem convex_epigraph_perturbedAdditiveOmega {d : ℕ} (ε : ℝ) (V : Finset Euc(d))
    (hV : V.Nonempty) :
    Convex ℝ {p : Euc(d) × ℝ | perturbedAdditiveOmega ε V hV p.1 ≤ (p.2 : EReal)} := by
  rw [perturbedAdditiveOmega_def]; exact TauCeti.convex_epigraph_fenchelConjugate (innerₗ Euc(d)) _

/-- The Fenchel conjugate regularizer $\Omega_\varepsilon^+$ never takes the value $-\infty$. -/
theorem perturbedAdditiveOmega_ne_bot {d : ℕ} (ε : ℝ) (V : Finset Euc(d)) (hV : V.Nonempty)
    (μ : Euc(d)) : perturbedAdditiveOmega ε V hV μ ≠ ⊥ := by
  rw [perturbedAdditiveOmega_def]
  exact TauCeti.fenchelConjugate_ne_bot (innerₗ Euc(d)) (x := 0) (EReal.coe_ne_top _) μ

/-- Real-valued convexity of $\Omega_\varepsilon^+$ on $\mathrm{dom}(\Omega_\varepsilon^+)$. -/
theorem convexOn_perturbedAdditiveOmega {d : ℕ} (ε : ℝ) (V : Finset Euc(d)) (hV : V.Nonempty) :
    ConvexOn ℝ (Convex.effectiveDomain (perturbedAdditiveOmega ε V hV))
      (fun μ ↦ (perturbedAdditiveOmega ε V hV μ).toReal) := by
  rw [show Convex.effectiveDomain (perturbedAdditiveOmega ε V hV) =
      {μ | perturbedAdditiveOmega ε V hV μ ≠ ⊤} from
    Set.ext fun μ ↦ by
      simp [Convex.mem_effectiveDomain_iff, perturbedAdditiveOmega_ne_bot ε V hV μ]]
  exact TauCeti.convexOn_toReal (convex_epigraph_perturbedAdditiveOmega ε V hV)
    (perturbedAdditiveOmega_ne_bot ε V hV)

/-- Jensen lower bound $F_\varepsilon^+(\theta) \ge \max_{v \in \mathcal{V}} \langle \theta, v
\rangle$. -/
theorem linMaxObj_le_perturbedAdditiveMaxObj {d : ℕ} (ε : ℝ) (V : Finset Euc(d)) (hV : V.Nonempty)
    (θ : Euc(d)) : linMaxObj V hV θ ≤ perturbedAdditiveMaxObj ε V hV θ := by
  rw [linMaxObj_def]; refine Finset.sup'_le hV _ fun v hv ↦ ?_
  have hlin : (fun z : Euc(d) ↦ ⟪θ + ε • z, v⟫_ℝ) = fun z ↦ ⟪θ, v⟫_ℝ + ε * innerSL ℝ v z :=
    funext fun z ↦ by
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm v z]; rfl
  have hint_d := (IsGaussian.integrable_dual μStd(d) (innerSL ℝ v)).const_mul ε
  have hmean : ∫ z, ⟪θ + ε • z, v⟫_ℝ ∂μStd(d) = ⟪θ, v⟫_ℝ := by
    rw [hlin, integral_add (integrable_const _) hint_d, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_strongDual_stdGaussian, mul_zero, add_zero]
  rw [← hmean, perturbedAdditiveMaxObj_def]
  exact integral_mono (hlin ▸ (integrable_const _).add hint_d)
    (integrable_linMaxObj_shift ε hV θ) fun z ↦ le_linMaxObj hV hv (θ + ε • z)

/-- Inclusion $\mathrm{dom}(\Omega_\varepsilon^+) \subseteq \mathrm{conv}(\mathcal{V})$. -/
theorem effectiveDomain_perturbedAdditiveOmega_subset_convexHull {d : ℕ} (ε : ℝ)
    (V : Finset Euc(d)) (hV : V.Nonempty) :
    Convex.effectiveDomain (perturbedAdditiveOmega ε V hV) ⊆ convexHull ℝ (V : Set Euc(d)) := by
  intro μ hμ; rcases Convex.mem_effectiveDomain_iff.mp hμ with ⟨-, hμ_top⟩
  rw [perturbedAdditiveOmega_def] at hμ_top; by_contra hnotMem
  obtain ⟨L, u, hLu, huμ⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hnotMem
  let θ₀ : Euc(d) := (InnerProductSpace.toDual ℝ Euc(d)).symm L
  have hL_eq : ∀ x, L x = ⟪θ₀, x⟫_ℝ := fun x ↦ by simp [θ₀]
  set α : ℝ := ⟪θ₀, μ⟫_ℝ - u; have hα : 0 < α := sub_pos.mpr (by rwa [← hL_eq μ])
  have hV_le : linMaxObj V hV θ₀ ≤ ⟪θ₀, μ⟫_ℝ - α := by
    rw [linMaxObj_def]; refine Finset.sup'_le hV _ fun v hv ↦ ?_
    have hlt := hLu v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
    rw [hL_eq v] at hlt; linarith [show ⟪θ₀, μ⟫_ℝ - α = u by simp [α]]
  set C : ℝ := ∫ z, linMaxObj V hV (ε • z) ∂μStd(d)
  set Ωμ : ℝ := (perturbedAdditiveOmega ε V hV μ).toReal
  have hray : ∀ t : ℝ, 0 < t → t * α ≤ C + Ωμ := fun t ht ↦ by
    have hint1 : Integrable (fun _ : Euc(d) ↦ t * linMaxObj V hV θ₀) μStd(d) := integrable_const _
    have hint2 : Integrable (fun z ↦ linMaxObj V hV (ε • z)) μStd(d) := by
      simpa using integrable_linMaxObj_shift ε hV 0
    have hF_le : perturbedAdditiveMaxObj ε V hV (t • θ₀) ≤ t * linMaxObj V hV θ₀ + C := by
      rw [perturbedAdditiveMaxObj_def, show t * linMaxObj V hV θ₀ + C =
        ∫ z, (t * linMaxObj V hV θ₀ + linMaxObj V hV (ε • z)) ∂μStd(d) by
        rw [integral_add hint1 hint2, integral_const, probReal_univ, one_smul]]
      refine integral_mono (integrable_linMaxObj_shift ε hV (t • θ₀)) (hint1.add hint2) fun z ↦ ?_
      dsimp only; rw [linMaxObj_def]; refine Finset.sup'_le hV _ fun v hv ↦ ?_
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_linMaxObj hV hv θ₀) ht.le)
        (le_linMaxObj hV hv (ε • z))
    have hFY := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ Euc(d))
      (f := fun θ ↦ (perturbedAdditiveMaxObj ε V hV θ : EReal)) (x := t • θ₀) (y := μ)
      (EReal.coe_ne_top _) hμ_top
    simp only [innerₗ_apply_apply, inner_smul_left, RCLike.conj_to_real, EReal.toReal_coe] at hFY
    have hΩ : (TauCeti.fenchelConjugate (innerₗ Euc(d))
        (fun θ ↦ (perturbedAdditiveMaxObj ε V hV θ : EReal)) μ).toReal = Ωμ := by
      simp [Ωμ, perturbedAdditiveOmega_def]
    linarith [mul_le_mul_of_nonneg_left hV_le ht.le]
  have hcontra := hray ((max 0 (C + Ωμ) + 1) / α)
    (div_pos (by linarith [le_max_left 0 (C + Ωμ)]) hα)
  rw [div_mul_cancel₀ _ hα.ne'] at hcontra; linarith [le_max_right 0 (C + Ωμ)]

/-- Exact characterization $\mathrm{dom}(\Omega_\varepsilon^+) = \mathrm{conv}(\mathcal{V})$. -/
theorem effectiveDomain_perturbedAdditiveOmega_eq_convexHull {d : ℕ} (ε : ℝ) (V : Finset Euc(d))
    (hV : V.Nonempty) :
    Convex.effectiveDomain (perturbedAdditiveOmega ε V hV) = convexHull ℝ (V : Set Euc(d)) := by
  refine Subset.antisymm (effectiveDomain_perturbedAdditiveOmega_subset_convexHull ε V hV)
    fun μ hμ ↦ ?_
  rw [Convex.mem_effectiveDomain_iff]; refine ⟨perturbedAdditiveOmega_ne_bot ε V hV μ, ?_⟩
  have hle : perturbedAdditiveOmega ε V hV μ ≤ (0 : ℝ) := by
    rw [perturbedAdditiveOmega_def]; refine TauCeti.fenchelConjugate_le (innerₗ Euc(d)) fun θ ↦ ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, sub_nonpos]
    refine (?_ : ⟪θ, μ⟫_ℝ ≤ linMaxObj V hV θ).trans (linMaxObj_le_perturbedAdditiveMaxObj ε V hV θ)
    rw [← sSup_inner_convexHull_eq_linMaxObj V hV θ]
    exact le_csSup ((V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image
      (innerSL ℝ θ).continuous).bddAbove ⟨μ, hμ, rfl⟩
  intro htop; rw [htop] at hle; exact absurd hle (by simp)

/-! ### Danskin's gradient theorem and unique regularized maximizer -/

private lemma measure_tie_hyperplane_eq_zero {d : ℕ} {ε : ℝ} (hε : 0 < ε) (θ : Euc(d))
    {v₁ v₂ : Euc(d)} (hne : v₁ ≠ v₂) : μStd(d) {z | ⟪θ + ε • z, v₁ - v₂⟫_ℝ = 0} = 0 := by
  let L : StrongDual ℝ Euc(d) := innerSL ℝ (v₁ - v₂); let c : ℝ := -⟪θ, v₁ - v₂⟫_ℝ / ε
  have hset : {z : Euc(d) | ⟪θ + ε • z, v₁ - v₂⟫_ℝ = 0} = L ⁻¹' {c} := by
    ext z; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, L, c, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, innerSL_apply_apply, real_inner_comm (v₁ - v₂) z]
    exact ⟨fun h ↦ (eq_div_iff hε.ne').mpr (by linarith),
      fun h ↦ by have h' := (eq_div_iff hε.ne').mp h; linarith⟩
  rw [hset, ← Measure.map_apply L.measurable (measurableSet_singleton c)]
  have hv_ne : (Var[id; μStd(d).map L]).toNNReal ≠ 0 := by
    rw [variance_map aemeasurable_id L.measurable.aemeasurable, Function.id_comp,
      variance_dual_stdGaussian L, innerSL_apply_norm]
    intro h0; linarith [sq_pos_of_pos (norm_sub_pos_iff.mpr hne), Real.toNNReal_eq_zero.mp h0]
  rw [IsGaussian.eq_gaussianReal (μStd(d).map L) inferInstance]
  exact @measure_singleton _ _ _ (nullSingletonClass_gaussianReal hv_ne) c

/-- Danskin gradient identity $\nabla_\theta F_\varepsilon^+(\theta) =
\widehat{f}_\varepsilon^+(\theta)$ for every measurable exact maximization oracle $f$. -/
theorem hasGradientAt_perturbedAdditiveMaxObj {d : ℕ} {ε : ℝ} (hε : 0 < ε) {V : Finset Euc(d)}
    (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hf : IsMaxOracle V f)
    (θ : Euc(d)) :
    HasGradientAt (perturbedAdditiveMaxObj ε V hV) (perturbedAdditiveLayer ε f θ) θ := by
  have hf_spec := (isMaxOracle_iff V f).mp hf
  let F : Euc(d) → Euc(d) → ℝ := fun θ' z ↦ linMaxObj V hV (θ' + ε • z)
  let F' : Euc(d) → StrongDual ℝ Euc(d) := fun z ↦ InnerProductSpace.toDual ℝ Euc(d) (f (θ + ε • z))
  let M : ℝ := V.sup' hV (fun v ↦ ‖v‖)
  let S : Set Euc(d) := ⋃ v₁ ∈ V, ⋃ v₂ ∈ V.erase v₁, {z | ⟪θ + ε • z, v₁ - v₂⟫_ℝ = 0}
  have hS_null : μStd(d) S = 0 := by
    refine le_antisymm ((measure_biUnion_finset_le V _).trans
      ((Finset.sum_le_sum fun v₁ _ ↦ measure_biUnion_finset_le (V.erase v₁) _).trans_eq ?_)) zero_le
    exact Finset.sum_eq_zero fun v₁ _ ↦ Finset.sum_eq_zero fun v₂ hv₂ ↦
      measure_tie_hyperplane_eq_zero hε θ (Finset.ne_of_mem_erase hv₂).symm
  have hS_ae : ∀ᵐ z ∂μStd(d), z ∉ S := by rw [ae_iff]; simpa using hS_null
  have h_diff : ∀ᵐ z ∂μStd(d), HasFDerivAt (F · z) (F' z) θ := hS_ae.mono fun z hz ↦ by
    set v₀ := f (θ + ε • z); have hv₀ : v₀ ∈ V := (hf_spec (θ + ε • z)).1
    have hstrict : ∀ v ∈ V.erase v₀, ⟪θ + ε • z, v⟫_ℝ < ⟪θ + ε • z, v₀⟫_ℝ := fun v hv ↦
      lt_of_le_of_ne ((hf_spec (θ + ε • z)).2 v (Finset.mem_of_mem_erase hv)) fun heq ↦ hz
        (mem_biUnion hv₀ (mem_biUnion hv (by rw [mem_ofPred_eq, inner_sub_right]; linarith)))
    have hev_lt : ∀ᶠ θ' in 𝓝 θ, ∀ v ∈ V.erase v₀, ⟪θ' + ε • z, v⟫_ℝ < ⟪θ' + ε • z, v₀⟫_ℝ :=
      (Filter.eventually_all_finset (V.erase v₀)).mpr fun v hv ↦
        (isOpen_lt (Continuous.inner (𝕜 := ℝ) (continuous_id.add continuous_const) continuous_const)
          (Continuous.inner (𝕜 := ℝ) (continuous_id.add continuous_const)
            continuous_const)).mem_nhds (hstrict v hv)
    have hev_eq : (F · z) =ᶠ[𝓝 θ] fun θ' ↦ ⟪θ' + ε • z, v₀⟫_ℝ :=
      hev_lt.mono fun θ' hθ' ↦ le_antisymm (by
        dsimp only [F]; rw [linMaxObj_def]; refine Finset.sup'_le hV _ fun v hv ↦ ?_
        by_cases hvv₀ : v = v₀
        · rw [hvv₀]
        · exact (hθ' v (Finset.mem_erase.mpr ⟨hvv₀, hv⟩)).le) (le_linMaxObj hV hv₀ (θ' + ε • z))
    have hlin : (fun θ' : Euc(d) ↦ ⟪θ' + ε • z, v₀⟫_ℝ) = fun θ' ↦ F' z θ' + ⟪ε • z, v₀⟫_ℝ :=
      funext fun θ' ↦ by simp only [F', v₀, inner_add_left, InnerProductSpace.toDual_apply_apply,
        real_inner_comm (f (θ + ε • z)) θ']
    have hfd0 : HasFDerivAt (fun θ' ↦ F' z θ' + ⟪ε • z, v₀⟫_ℝ) (F' z) θ :=
      (F' z).hasFDerivAt.add_const _
    rw [← hlin] at hfd0; exact hfd0.congr_of_eventuallyEq hev_eq
  have hf_sm : StronglyMeasurable (fun z ↦ f (θ + ε • z)) :=
    (hf_meas.comp (continuous_shift_euclidean ε θ).measurable).stronglyMeasurable
  have hFD := (hasFDerivAt_integral_of_dominated_loc_of_lip' (𝕜 := ℝ) (F := F) (F' := F')
    (bound := fun _ ↦ M) (s := Set.univ) Filter.univ_mem (fun θ' _ ↦ ((continuous_linMaxObj hV
      ).comp (continuous_shift_euclidean ε θ')).stronglyMeasurable.aestronglyMeasurable)
    (integrable_linMaxObj_shift ε hV θ) (((InnerProductSpace.toDual ℝ Euc(d)
      ).continuous.comp_stronglyMeasurable hf_sm).aestronglyMeasurable)
    (ae_of_all _ fun z θ' _ ↦ by
      dsimp only [F, M]; rw [Real.norm_eq_abs, ← add_sub_add_right_eq_sub θ' θ (ε • z)]
      exact abs_linMaxObj_sub_le hV (θ' + ε • z) (θ + ε • z))
    (integrable_const M) h_diff).2
  have hint_f : Integrable (fun z ↦ f (θ + ε • z)) μStd(d) := Integrable.of_bound
    hf_sm.aestronglyMeasurable M (ae_of_all _ fun z ↦
      Finset.le_sup' (fun v ↦ ‖v‖) (hf_spec (θ + ε • z)).1)
  have hcomm : ∫ z, F' z ∂μStd(d) =
      InnerProductSpace.toDual ℝ Euc(d) (∫ z, f (θ + ε • z) ∂μStd(d)) := by
    simpa [F'] using ((InnerProductSpace.toDual ℝ Euc(d)).toContinuousLinearMap.integral_comp_comm
      hint_f)
  rw [hasGradientAt_iff_hasFDerivAt, funext (perturbedAdditiveMaxObj_def ε V hV),
    perturbedAdditiveLayer_def]; exact hFD.congr_fderiv hcomm

/-- Explicit gradient value of $F_\varepsilon^+$ at $\theta$. -/
theorem gradient_perturbedAdditiveMaxObj {d : ℕ} {ε : ℝ} (hε : 0 < ε) {V : Finset Euc(d)}
    (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hf : IsMaxOracle V f)
    (θ : Euc(d)) : gradient (perturbedAdditiveMaxObj ε V hV) θ = perturbedAdditiveLayer ε f θ :=
  (hasGradientAt_perturbedAdditiveMaxObj hε hV hf_meas hf θ).gradient

private lemma eq_of_mem_subdifferential_hasGradientAt {d : ℕ} {g : Euc(d) → ℝ} {θ μ ν : Euc(d)}
    (hg_grad : HasGradientAt g μ θ)
    (hν : ν ∈ TauCeti.subdifferential (innerₗ Euc(d)) (fun x ↦ (g x : EReal)) θ) : ν = μ := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hν; let w : Euc(d) := ν - μ
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (θ + t • w) - g θ)) (𝓝[>] 0) (𝓝 ⟪μ, w⟫_ℝ) := by
    simpa using ((hasGradientAt_iff_hasFDerivAt.mp hg_grad).hasLineDerivAt w
      ).tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪w, ν⟫_ℝ ≤ t⁻¹ • (g (θ + t • w) - g θ) :=
    Filter.mem_of_superset self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
      have hsub := hν (θ + t • w); simp only [innerₗ_apply_apply, add_sub_cancel_left,
        inner_smul_left, RCLike.conj_to_real] at hsub; simp only [smul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_left
        (show t * ⟪w, ν⟫_ℝ ≤ g (θ + t • w) - g θ by linarith) (inv_nonneg.mpr ht.le)
      rwa [inv_mul_cancel_left₀ ht.ne'] at h2
  have hle := le_of_tendsto_of_tendsto tendsto_const_nhds hslope hev
  have hnorm : ‖ν - μ‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right]
    change ⟪w, ν⟫_ℝ - ⟪w, μ⟫_ℝ ≤ 0; linarith [real_inner_comm μ w]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _))))

/-- Subdifferential membership of $\widehat{f}_\varepsilon^+(\theta)$ in
$\partial F_\varepsilon^+(\theta)$. -/
theorem mem_subdifferential_perturbedAdditiveMaxObj {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hf : IsMaxOracle V f) (θ : Euc(d)) :
    perturbedAdditiveLayer ε f θ ∈ TauCeti.subdifferential (innerₗ Euc(d))
      (fun θ' ↦ (perturbedAdditiveMaxObj ε V hV θ' : EReal)) θ := by
  have hg_conv := convexOn_perturbedAdditiveMaxObj ε V hV
  have hg_grad := hasGradientAt_perturbedAdditiveMaxObj hε hV hf_meas hf θ
  set g := perturbedAdditiveMaxObj ε V hV; set μ := perturbedAdditiveLayer ε f θ
  rw [TauCeti.mem_subdifferential_coe_iff]; intro θ'
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (θ + t • (θ' - θ)) - g θ)) (𝓝[>] 0)
      (𝓝 ⟪μ, θ' - θ⟫_ℝ) := by simpa using ((hasGradientAt_iff_hasFDerivAt.mp hg_grad
        ).hasLineDerivAt (θ' - θ)).tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (g (θ + t • (θ' - θ)) - g θ) ≤ g θ' - g θ :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ by
      have hcomb : (1 - t) • θ + t • θ' = θ + t • (θ' - θ) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hconv := @hg_conv.2 θ trivial θ' trivial (1 - t) t
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul, hcomb] at hconv ⊢
      have hmul := mul_le_mul_of_nonneg_left
        (show g (θ + t • (θ' - θ)) - g θ ≤ t * (g θ' - g θ) by linarith) (inv_nonneg.mpr ht.1.le)
      rwa [inv_mul_cancel_left₀ ht.1.ne'] at hmul
  rw [innerₗ_apply_apply]; linarith [le_of_tendsto hslope hev, real_inner_comm μ (θ' - θ)]

/-- Fenchel–Young identity $\langle \theta, \widehat{f}_\varepsilon^+(\theta) \rangle -
\Omega_\varepsilon^+(\widehat{f}_\varepsilon^+(\theta)) = F_\varepsilon^+(\theta)$. -/
theorem regularizedObj_perturbedAdditiveLayer_eq {d : ℕ} {ε : ℝ} (hε : 0 < ε) {V : Finset Euc(d)}
    (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hf : IsMaxOracle V f)
    (θ : Euc(d)) : regularizedObj (perturbedAdditiveOmega ε V hV) θ (perturbedAdditiveLayer ε f θ) =
      perturbedAdditiveMaxObj ε V hV θ := by
  have hFY := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ Euc(d))
    (mem_subdifferential_perturbedAdditiveMaxObj hε hV hf_meas hf θ)
  simp only [EReal.toReal_coe, innerₗ_apply_apply] at hFY
  rw [regularizedObj_def, perturbedAdditiveOmega_def]; linarith

/-- Unique regularized maximizer over $\mathrm{dom}(\Omega_\varepsilon^+)$. -/
theorem isUniqueRegularizedMaximizer_perturbedAdditiveLayer {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hf : IsMaxOracle V f) (θ : Euc(d)) :
    IsUniqueRegularizedMaximizer (perturbedAdditiveOmega ε V hV) θ
      (perturbedAdditiveLayer ε f θ) := by
  set μ := perturbedAdditiveLayer ε f θ
  have hsub := mem_subdifferential_perturbedAdditiveMaxObj hε hV hf_meas hf θ
  have hμ_dom : μ ∈ Convex.effectiveDomain (perturbedAdditiveOmega ε V hV) := by
    rw [Convex.mem_effectiveDomain_iff, perturbedAdditiveOmega_def]
    exact ⟨by rw [← perturbedAdditiveOmega_def]; exact perturbedAdditiveOmega_ne_bot ε V hV μ,
      TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ Euc(d)) hsub⟩
  have hval := regularizedObj_perturbedAdditiveLayer_eq hε hV hf_meas hf θ
  have hmax : ∀ ν ∈ Convex.effectiveDomain (perturbedAdditiveOmega ε V hV),
      regularizedObj (perturbedAdditiveOmega ε V hV) θ ν ≤
        regularizedObj (perturbedAdditiveOmega ε V hV) θ μ := fun ν hν ↦ by
    rcases Convex.mem_effectiveDomain_iff.mp hν with ⟨-, hν_top⟩
    rw [perturbedAdditiveOmega_def] at hν_top
    rw [hval, regularizedObj_def, perturbedAdditiveOmega_def]
    have hFY := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ Euc(d))
      (f := fun θ' ↦ (perturbedAdditiveMaxObj ε V hV θ' : EReal)) (x := θ) (y := ν)
      (EReal.coe_ne_top _) hν_top
    simp only [innerₗ_apply_apply, EReal.toReal_coe] at hFY; linarith
  rw [isUniqueRegularizedMaximizer_iff, isRegularizedMaximizer_iff]
  refine ⟨⟨hμ_dom, hmax⟩, fun ν hν hge ↦ ?_⟩
  rcases Convex.mem_effectiveDomain_iff.mp hν with ⟨hν_bot, hν_top⟩
  have heq_real : regularizedObj (perturbedAdditiveOmega ε V hV) θ ν =
      perturbedAdditiveMaxObj ε V hV θ := le_antisymm (hval ▸ hmax ν hν) (hval ▸ hge)
  rw [regularizedObj_def] at heq_real
  have hsum_ereal : (perturbedAdditiveMaxObj ε V hV θ : EReal) + perturbedAdditiveOmega ε V hV ν =
      (⟪θ, ν⟫_ℝ : EReal) := by
    rw [← EReal.coe_toReal hν_top hν_bot, ← EReal.coe_add,
      show perturbedAdditiveMaxObj ε V hV θ + (perturbedAdditiveOmega ε V hV ν).toReal = ⟪θ, ν⟫_ℝ
        by linarith]
  rw [perturbedAdditiveOmega_def] at hsum_ereal
  exact eq_of_mem_subdifferential_hasGradientAt
    (hasGradientAt_perturbedAdditiveMaxObj hε hV hf_meas hf θ)
    ((TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ Euc(d))).mpr hsum_ereal)

/-- Variational representation over $\mathrm{conv}(\mathcal{V})$ with unique attainment. -/
theorem isUniqueMaximizer_convexHull_perturbedAdditiveLayer {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hf : IsMaxOracle V f) (θ : Euc(d)) :
    perturbedAdditiveLayer ε f θ ∈ convexHull ℝ (V : Set Euc(d)) ∧
      (∀ ν ∈ convexHull ℝ (V : Set Euc(d)), regularizedObj (perturbedAdditiveOmega ε V hV) θ ν ≤
        regularizedObj (perturbedAdditiveOmega ε V hV) θ (perturbedAdditiveLayer ε f θ)) ∧
      ∀ ν ∈ convexHull ℝ (V : Set Euc(d)),
        regularizedObj (perturbedAdditiveOmega ε V hV) θ (perturbedAdditiveLayer ε f θ) ≤
          regularizedObj (perturbedAdditiveOmega ε V hV) θ ν →
          ν = perturbedAdditiveLayer ε f θ := by
  have huniq := isUniqueRegularizedMaximizer_perturbedAdditiveLayer hε hV hf_meas hf θ
  rw [isUniqueRegularizedMaximizer_iff, isRegularizedMaximizer_iff,
    effectiveDomain_perturbedAdditiveOmega_eq_convexHull ε V hV] at huniq
  exact ⟨huniq.1.1, huniq.1.2, huniq.2⟩

private lemma ae_unique_maximizer_shift_stdGaussian {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} {f₁ f₂ : Euc(d) → Euc(d)}
    (hf₁ : IsMaxOracle V f₁) (hf₂ : IsMaxOracle V f₂) (θ : Euc(d)) :
    ∀ᵐ z : Euc(d) ∂μStd(d), f₁ (θ + ε • z) = f₂ (θ + ε • z) := by
  let S : Set Euc(d) := ⋃ v₁ ∈ V, ⋃ v₂ ∈ V.erase v₁, {z | ⟪θ + ε • z, v₁ - v₂⟫_ℝ = 0}
  have hS_null : μStd(d) S = 0 := by
    refine le_antisymm ((measure_biUnion_finset_le V _).trans
      ((Finset.sum_le_sum fun v₁ _ ↦ measure_biUnion_finset_le (V.erase v₁) _).trans_eq ?_)) zero_le
    exact Finset.sum_eq_zero fun v₁ _ ↦ Finset.sum_eq_zero fun v₂ hv₂ ↦
      measure_tie_hyperplane_eq_zero hε θ (Finset.ne_of_mem_erase hv₂).symm
  refine ((ae_iff.mpr (by simpa using hS_null)) : ∀ᵐ z ∂μStd(d), z ∉ S).mono fun z hz ↦ ?_
  by_contra hne
  have h1 := ((isMaxOracle_iff V f₁).mp hf₁ (θ + ε • z))
  have h2 := ((isMaxOracle_iff V f₂).mp hf₂ (θ + ε • z))
  have heq : ⟪θ + ε • z, f₁ (θ + ε • z) - f₂ (θ + ε • z)⟫_ℝ = 0 := by
    rw [inner_sub_right]; linarith [h1.2 _ h2.1, h2.2 _ h1.1]
  exact hz (mem_biUnion h1.1 (mem_biUnion (Finset.mem_erase.mpr ⟨Ne.symm hne, h2.1⟩) heq))

/-- Tie-breaking invariance: any two exact maximization oracles on $\mathcal{V}$ induce the
same additively perturbed layer output $\widehat{f}_\varepsilon^+(\theta)$ for $\varepsilon > 0$.
-/
theorem perturbedAdditiveLayer_eq_of_isMaxOracle {d : ℕ} {ε : ℝ} (hε : 0 < ε) {V : Finset Euc(d)}
    {f₁ f₂ : Euc(d) → Euc(d)} (hf₁ : IsMaxOracle V f₁) (hf₂ : IsMaxOracle V f₂) (θ : Euc(d)) :
    perturbedAdditiveLayer ε f₁ θ = perturbedAdditiveLayer ε f₂ θ := by
  rw [perturbedAdditiveLayer_def, perturbedAdditiveLayer_def]
  exact integral_congr_ae ((ae_unique_maximizer_shift_stdGaussian hε hf₁ hf₂ θ).mono fun z hz ↦
    congrArg id hz)

/-- Tie-breaking invariance of $\widehat{p}_\varepsilon^+(v \mid \theta)$ for $\varepsilon > 0$. -/
theorem perturbedAdditiveProb_eq_of_isMaxOracle {d : ℕ} {ε : ℝ} (hε : 0 < ε) {V : Finset Euc(d)}
    {f₁ f₂ : Euc(d) → Euc(d)} (hf₁ : IsMaxOracle V f₁) (hf₂ : IsMaxOracle V f₂)
    (v θ : Euc(d)) :
    perturbedAdditiveProb ε f₁ v θ = perturbedAdditiveProb ε f₂ v θ := by
  rw [perturbedAdditiveProb_def, perturbedAdditiveProb_def]
  exact integral_congr_ae ((ae_unique_maximizer_shift_stdGaussian hε hf₁ hf₂ θ).mono fun z hz ↦ by
    simp only [Set.indicator, Set.mem_ofPred_eq, hz])

end Papers.arxiv_2207_13513

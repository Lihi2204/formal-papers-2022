module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaswat Mohanty, Christopher B. Cooper, Hui
   Wang, Mengning Liang, Wei Cai, "Computational Approaches to Model X-ray Photon Correlation
   Spectroscopy from Molecular Dynamics", arXiv:2204.13241v2,
   https://arxiv.org/abs/2204.13241, DOI: https://doi.org/10.1088/1361-651X/ac860c. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2204_13241.GaussianSpeckle

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Harmonic Circular Gaussian Witness and Speckle Intensity Laws

This module formalizes the concrete harmonic circularly symmetric complex Gaussian electric-field
witness and coherent / $M$-mode incoherent X-ray speckle intensity laws in
`namespace Papers.arxiv_2204_13241` from `XPCS_paper.tex`:

1. **Harmonic circularly symmetric complex Gaussian process witness**:
   `harmonicCircularGaussianField`,
   `isCircularComplexGaussianProcess_harmonicCircularGaussianField`,
   `integral_norm_sq_harmonicCircularGaussianField`, and
   `exists_isCircularComplexGaussianProcess_pos`.
2. **Coherent exponential and $M$-mode Erlang intensity laws**: rate-one exponential law for
   normalized coherent speckle intensity, `erlangSpeckleDensity`, equality with
   `ProbabilityTheory.gammaPDFReal M M` and `volume.withDensity`, $M$-mode Erlang law
   `ProbabilityTheory.gammaMeasure M M`, Lebesgue `HasPDF` and explicit density
   (`hasPDF_average_expMeasure_erlang`, `pdf_average_expMeasure_erlang`), optical contrast
   `1 / M`, and joint $M$-mode harmonic circular Gaussian witness
   `exists_incoherentModeIntensity_witness`.
-/

public section

namespace Papers.arxiv_2204_13241

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ComplexOrder NNReal ENNReal Topology

/-! ### 1. Harmonic Circularly Symmetric Complex Gaussian Process Witness -/

section HarmonicGaussianWitness

/-- Concrete single-frequency circularly symmetric complex Gaussian electric field
`E(t, (x, y)) = (x + i y) e^{-i ω₀ t}` on `(ℝ × ℝ, N(0, 1) ⊗ N(0, 1))`. -/
noncomputable def harmonicCircularGaussianField (ω₀ : ℝ) (t : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * Complex.exp (-Complex.I * ((ω₀ * t : ℝ) : ℂ))

theorem harmonicCircularGaussianField_def (ω₀ : ℝ) (t : ℝ) :
    harmonicCircularGaussianField ω₀ t =
      fun p : ℝ × ℝ ↦
        ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
          Complex.exp (-Complex.I * ((ω₀ * t : ℝ) : ℂ)) := by
  unfold harmonicCircularGaussianField; rfl

@[simp, grind =]
theorem harmonicCircularGaussianField_apply (ω₀ : ℝ) (t : ℝ) (p : ℝ × ℝ) :
    harmonicCircularGaussianField ω₀ t p =
      ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
        Complex.exp (-Complex.I * ((ω₀ * t : ℝ) : ℂ)) := by
  unfold harmonicCircularGaussianField; rfl

private lemma indepFun_fst_snd_gaussianReal :
    IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let P := (gaussianReal 0 1).prod (gaussianReal 0 1)
  refine (indepFun_iff_map_prod_eq_prod_map_map
    measurable_fst.aemeasurable measurable_snd.aemeasurable).mpr ?_
  change P.map id = (P.map Prod.fst).prod (P.map Prod.snd)
  rw [Measure.map_id, (MeasureTheory.measurePreserving_fst (μ := gaussianReal 0 1)
    (ν := gaussianReal 0 1)).map_eq, (MeasureTheory.measurePreserving_snd
    (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).map_eq]

private lemma hasGaussianLaw_id_prod_gaussianReal :
    HasGaussianLaw (id : ℝ × ℝ → ℝ × ℝ) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  indepFun_fst_snd_gaussianReal.hasGaussianLaw
    (MeasureTheory.measurePreserving_fst
      (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).hasLaw.hasGaussianLaw
    (MeasureTheory.measurePreserving_snd
      (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).hasLaw.hasGaussianLaw

private lemma integral_lin_quad_prod_gaussianReal (a b c d e : ℝ) :
    (∫ p : ℝ × ℝ, a * p.1 + b * p.2
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 0) ∧
    (∫ p : ℝ × ℝ, c * p.1 ^ 2 + d * (p.1 * p.2) + e * p.2 ^ 2
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = c + e) := by
  let P := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hfst := (MeasureTheory.measurePreserving_fst
    (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).hasLaw
  have hsnd := (MeasureTheory.measurePreserving_snd
    (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).hasLaw
  have hm_x : ∫ p : ℝ × ℝ, p.1 ∂P = 0 := by
    simpa using hfst.integral_comp (f := id) measurable_id.aestronglyMeasurable
  have hm_y : ∫ p : ℝ × ℝ, p.2 ∂P = 0 := by
    simpa using hsnd.integral_comp (f := id) measurable_id.aestronglyMeasurable
  have hsq_x : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂P = 1 :=
    (hfst.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)).trans
      (by simp [integral_sq_gaussianReal_zero])
  have hsq_y : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂P = 1 :=
    (hsnd.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)).trans
      (by simp [integral_sq_gaussianReal_zero])
  have hxy : ∫ p : ℝ × ℝ, p.1 * p.2 ∂P = 0 := by
    have hmul := indepFun_fst_snd_gaussianReal.integral_mul_eq_mul_integral
      measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
    change ∫ p : ℝ × ℝ, p.1 * p.2 ∂P = _ at hmul
    rw [hmul, hm_x, hm_y, mul_zero]
  have hx : Integrable (fun p : ℝ × ℝ ↦ p.1) P := hasGaussianLaw_id_prod_gaussianReal.fst.integrable
  have hy : Integrable (fun p : ℝ × ℝ ↦ p.2) P := hasGaussianLaw_id_prod_gaussianReal.snd.integrable
  have hx2 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) P :=
    hasGaussianLaw_id_prod_gaussianReal.fst.memLp_two.integrable_sq
  have hy2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) P :=
    hasGaussianLaw_id_prod_gaussianReal.snd.memLp_two.integrable_sq
  have hxy_int : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) P :=
    hasGaussianLaw_id_prod_gaussianReal.fst.memLp_two.integrable_mul
      hasGaussianLaw_id_prod_gaussianReal.snd.memLp_two
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ c * p.1 ^ 2 + d * (p.1 * p.2)) P :=
    (hx2.const_mul c).add (hxy_int.const_mul d)
  constructor
  · rw [integral_add (hx.const_mul a) (hy.const_mul b),
      integral_const_mul, integral_const_mul, hm_x, hm_y, mul_zero, mul_zero, add_zero]
  · rw [integral_add hint1 (hy2.const_mul e), integral_add (hx2.const_mul c) (hxy_int.const_mul d),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hsq_x, hxy, hsq_y, mul_one, mul_zero, add_zero, mul_one]

private lemma map_rot_prod_gaussianReal (θ : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦
          (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let P := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let U : ℝ × ℝ → ℝ := fun p ↦ Real.cos θ * p.1 - Real.sin θ * p.2
  let V : ℝ × ℝ → ℝ := fun p ↦ Real.sin θ * p.1 + Real.cos θ * p.2
  let LU := Real.cos θ • ContinuousLinearMap.fst ℝ ℝ ℝ -
    Real.sin θ • ContinuousLinearMap.snd ℝ ℝ ℝ
  let LV := Real.sin θ • ContinuousLinearMap.fst ℝ ℝ ℝ +
    Real.cos θ • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hUV : HasGaussianLaw (fun p : ℝ × ℝ ↦ (U p, V p)) P :=
    hasGaussianLaw_id_prod_gaussianReal.map_fun (LU.prod LV)
  have hm_U : ∫ p : ℝ × ℝ, U p ∂P = 0 := by
    simpa [U, sub_eq_add_neg, neg_mul] using
      (integral_lin_quad_prod_gaussianReal (Real.cos θ) (-Real.sin θ) 0 0 0).1
  have hm_V : ∫ p : ℝ × ℝ, V p ∂P = 0 := by
    simpa [V] using (integral_lin_quad_prod_gaussianReal (Real.sin θ) (Real.cos θ) 0 0 0).1
  have hvar_U : Var[U; P] = 1 := by
    rw [variance_eq_sub hUV.fst.memLp_two]
    change (∫ p : ℝ × ℝ, (U p) ^ 2 ∂P) - (∫ p : ℝ × ℝ, U p ∂P) ^ 2 = 1
    have hsq : ∫ p : ℝ × ℝ, (U p) ^ 2 ∂P = 1 := by
      have h := (integral_lin_quad_prod_gaussianReal 0 0
        (Real.cos θ ^ 2) (-2 * Real.cos θ * Real.sin θ) (Real.sin θ ^ 2)).2
      have heq : (fun p : ℝ × ℝ ↦ (U p) ^ 2) = fun p ↦
          Real.cos θ ^ 2 * p.1 ^ 2 + (-2 * Real.cos θ * Real.sin θ) * (p.1 * p.2) +
            Real.sin θ ^ 2 * p.2 ^ 2 := by ext p; dsimp only [U]; ring
      rw [heq, h, Real.cos_sq_add_sin_sq]
    rw [hsq, hm_U]; norm_num
  have hvar_V : Var[V; P] = 1 := by
    rw [variance_eq_sub hUV.snd.memLp_two]
    change (∫ p : ℝ × ℝ, (V p) ^ 2 ∂P) - (∫ p : ℝ × ℝ, V p ∂P) ^ 2 = 1
    have hsq : ∫ p : ℝ × ℝ, (V p) ^ 2 ∂P = 1 := by
      have h := (integral_lin_quad_prod_gaussianReal 0 0
        (Real.sin θ ^ 2) (2 * Real.sin θ * Real.cos θ) (Real.cos θ ^ 2)).2
      have heq : (fun p : ℝ × ℝ ↦ (V p) ^ 2) = fun p ↦
          Real.sin θ ^ 2 * p.1 ^ 2 + (2 * Real.sin θ * Real.cos θ) * (p.1 * p.2) +
            Real.cos θ ^ 2 * p.2 ^ 2 := by ext p; dsimp only [V]; ring
      rw [heq, h, Real.sin_sq_add_cos_sq]
    rw [hsq, hm_V]; norm_num
  have hcov_UV : cov[U, V; P] = 0 := by
    rw [covariance_eq_sub hUV.fst.memLp_two hUV.snd.memLp_two]
    change (∫ p : ℝ × ℝ, U p * V p ∂P) - (∫ p : ℝ × ℝ, U p ∂P) * (∫ p : ℝ × ℝ, V p ∂P) = 0
    have hmul : ∫ p : ℝ × ℝ, U p * V p ∂P = 0 := by
      have h := (integral_lin_quad_prod_gaussianReal 0 0
        (Real.cos θ * Real.sin θ) (Real.cos θ ^ 2 - Real.sin θ ^ 2)
        (-(Real.sin θ * Real.cos θ))).2
      have heq : (fun p : ℝ × ℝ ↦ U p * V p) = fun p ↦
          (Real.cos θ * Real.sin θ) * p.1 ^ 2 +
            (Real.cos θ ^ 2 - Real.sin θ ^ 2) * (p.1 * p.2) +
            (-(Real.sin θ * Real.cos θ)) * p.2 ^ 2 := by ext p; dsimp only [U, V]; ring
      rw [heq, h]; ring
    rw [hmul, hm_U, hm_V]; ring
  have hlaw_U : HasLaw U (gaussianReal 0 1) P :=
    ⟨hUV.fst.aemeasurable, by simpa [hm_U, hvar_U] using hUV.fst.map_eq_gaussianReal⟩
  have hlaw_V : HasLaw V (gaussianReal 0 1) P :=
    ⟨hUV.snd.aemeasurable, by simpa [hm_V, hvar_V] using hUV.snd.map_eq_gaussianReal⟩
  exact ((hUV.indepFun_of_covariance_eq_zero hcov_UV).hasLaw_prod hlaw_U hlaw_V).map_eq

/-- `harmonicCircularGaussianField ω₀` is a centered circularly symmetric complex Gaussian
process under `(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
theorem isCircularComplexGaussianProcess_harmonicCircularGaussianField (ω₀ : ℝ) :
    IsCircularComplexGaussianProcess (harmonicCircularGaussianField ω₀)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let P := (gaussianReal 0 1).prod (gaussianReal 0 1)
  rw [isCircularComplexGaussianProcess_iff]
  refine ⟨⟨fun I ↦ ?_⟩, fun t ↦ ?_, fun I θ ↦ ?_⟩
  · let L : ℝ × ℝ →L[ℝ] I → ℂ :=
      { toFun p t := ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
          Complex.exp (-Complex.I * ((ω₀ * (t : ℝ) : ℝ) : ℂ))
        map_add' p q := by ext t; simp; ring
        map_smul' c p := by ext t; simp; ring
        cont := by fun_prop }
    have hL : (fun p : ℝ × ℝ ↦ fun t : I ↦ harmonicCircularGaussianField ω₀ t p) = L := by
      ext p t; simp [L, harmonicCircularGaussianField_apply]
    change HasGaussianLaw (fun p : ℝ × ℝ ↦ fun t : I ↦ harmonicCircularGaussianField ω₀ t p) P
    rw [hL]
    exact hasGaussianLaw_id_prod_gaussianReal.map_fun L
  · have hm_x : ∫ p : ℝ × ℝ, p.1 ∂P = 0 := by
      simpa using (integral_lin_quad_prod_gaussianReal 1 0 0 0 0).1
    have hm_y : ∫ p : ℝ × ℝ, p.2 ∂P = 0 := by
      simpa using (integral_lin_quad_prod_gaussianReal 0 1 0 0 0).1
    simp only [harmonicCircularGaussianField_apply]
    rw [integral_mul_const, integral_add hasGaussianLaw_id_prod_gaussianReal.fst.integrable.ofReal
      (hasGaussianLaw_id_prod_gaussianReal.snd.integrable.ofReal.const_mul _),
      integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, hm_x, hm_y]
    simp
  · let rot : ℝ × ℝ → ℝ × ℝ := fun p ↦
      (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)
    let F : ℝ × ℝ → I → ℂ := fun p t ↦ harmonicCircularGaussianField ω₀ t p
    have hF_meas : Measurable F := by
      simp only [F, harmonicCircularGaussianField_apply]; fun_prop
    have hcomp_eq : (fun p : ℝ × ℝ ↦ fun t : I ↦ Complex.exp (Complex.I * (θ : ℂ)) *
        harmonicCircularGaussianField ω₀ t p) = F ∘ rot := by
      ext p t
      simp only [Function.comp_apply, F, rot, harmonicCircularGaussianField_apply, ← mul_assoc]
      congr 1
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
      apply Complex.ext
      · simp [Complex.ofReal_cos, Complex.ofReal_sin]
      · simp [Complex.ofReal_cos, Complex.ofReal_sin]; ring
    rw [hcomp_eq]
    refine ⟨(hF_meas.comp (by fun_prop : Measurable rot)).aemeasurable, ?_⟩
    rw [← Measure.map_map hF_meas (by fun_prop : Measurable rot), map_rot_prod_gaussianReal θ]

/-- At every time `t`, the mean intensity of `harmonicCircularGaussianField ω₀` under
`(gaussianReal 0 1).prod (gaussianReal 0 1)` equals `2`. -/
theorem integral_norm_sq_harmonicCircularGaussianField (ω₀ t : ℝ) :
    ∫ p, ‖harmonicCircularGaussianField ω₀ t p‖ ^ 2
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 2 := by
  have hnorm : (fun p : ℝ × ℝ ↦ ‖harmonicCircularGaussianField ω₀ t p‖ ^ 2) =
      fun p ↦ 1 * p.1 ^ 2 + 0 * (p.1 * p.2) + 1 * p.2 ^ 2 := by
    ext p
    simp only [harmonicCircularGaussianField_apply, norm_mul, mul_pow]
    have hexp_norm : ‖Complex.exp (-Complex.I * ((ω₀ * t : ℝ) : ℂ))‖ = 1 := by
      have hcomm : -Complex.I * ((ω₀ * t : ℝ) : ℂ) = (-(ω₀ * t) : ℝ) * Complex.I := by
        push_cast; ring
      rw [hcomm, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, one_pow, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  rw [hnorm, (integral_lin_quad_prod_gaussianReal 0 0 1 0 1).2]
  norm_num

/-- Non-vacuity witness: there exists a probability space `(Ω, P)` and a stationary centered
circularly symmetric complex Gaussian process `E` with strictly positive mean intensity. -/
theorem exists_isCircularComplexGaussianProcess_pos :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (E : ℝ → Ω → ℂ),
      IsProbabilityMeasure P ∧
      IsCircularComplexGaussianProcess E P ∧
      (∀ t : ℝ, ∫ ω, ‖E t ω‖ ^ 2 ∂P = ∫ ω, ‖E 0 ω‖ ^ 2 ∂P) ∧
      0 < ∫ ω, ‖E 0 ω‖ ^ 2 ∂P :=
  ⟨ℝ × ℝ, inferInstance, (gaussianReal 0 1).prod (gaussianReal 0 1),
    harmonicCircularGaussianField 1, inferInstance,
    isCircularComplexGaussianProcess_harmonicCircularGaussianField 1,
    fun t ↦ by
      rw [integral_norm_sq_harmonicCircularGaussianField,
        integral_norm_sq_harmonicCircularGaussianField],
    by rw [integral_norm_sq_harmonicCircularGaussianField]; norm_num⟩

end HarmonicGaussianWitness

/-! ### 2. Coherent Exponential and $M$-Mode Erlang Speckle Intensity Laws -/

section SpeckleIntensityLaws

private def complexReImEquiv : ℂ ≃ᵐ ℝ × ℝ where
  toFun z := (z.re, z.im)
  invFun p := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  left_inv := Complex.re_add_im
  right_inv p := by ext <;> simp
  measurable_toFun := Complex.continuous_re.measurable.prodMk Complex.continuous_im.measurable
  measurable_invFun := Continuous.measurable
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))

private lemma diagonal_ofReal_posSemidef {ι : Type*} [DecidableEq ι]
    {v : ℝ} (hv : 0 ≤ v) :
    (Matrix.diagonal fun _ : ι ↦ (v : ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro _
  rw [Complex.nonneg_iff]
  exact ⟨hv, rfl⟩

private lemma map_re_im_circularComplexGaussianMeasure {v : ℝ} (hv : 0 ≤ v) :
    (circularComplexGaussianMeasure v).map complexReImEquiv =
      (gaussianReal 0 (v / 2).toNNReal).prod (gaussianReal 0 (v / 2).toNNReal) := by
  have hreim := TauCeti.Probability.map_re_im_sub_eval_properComplexGaussianMeasure
    (0 : Unit → ℂ) (diagonal_ofReal_posSemidef hv) ()
  rw [circularComplexGaussianMeasure_def, Measure.map_map complexReImEquiv.measurable (by fun_prop)]
  simpa [complexReImEquiv, Function.comp_def] using hreim

/-- **Circular Complex Gaussian Normalized Intensity Law**: if `Z` has distribution
`circularComplexGaussianMeasure v` with `0 < v`, then `‖Z‖ ^ 2 / v` has law
`ProbabilityTheory.expMeasure 1`. -/
theorem hasLaw_norm_sq_div_of_circularComplexGaussianMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : ℝ} (hv : 0 < v) {Z : Ω → ℂ}
    (hZ : HasLaw Z (circularComplexGaussianMeasure v) P) :
    HasLaw (fun ω ↦ ‖Z ω‖ ^ 2 / v) (expMeasure 1) P := by
  have hmap := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Unit → ℂ) (diagonal_ofReal_posSemidef hv.le) ()
  have hcirc_norm : (circularComplexGaussianMeasure v).map (fun z : ℂ ↦ ‖z‖ ^ 2) =
      (expMeasure 1).map (fun x : ℝ ↦ v * x) := by
    rw [circularComplexGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def] using hmap
  have hcirc_div : (circularComplexGaussianMeasure v).map (fun z : ℂ ↦ ‖z‖ ^ 2 / v) =
      expMeasure 1 := by
    have hcomp : (fun z : ℂ ↦ ‖z‖ ^ 2 / v) =
        (fun x : ℝ ↦ x / v) ∘ (fun z : ℂ ↦ ‖z‖ ^ 2) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hcirc_norm,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : ((fun x : ℝ ↦ x / v) ∘ fun x : ℝ ↦ v * x) = id := by
      ext x; simp [mul_div_cancel_left₀ x hv.ne']
    rw [hid, Measure.map_id]
  exact (HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2 / v).aemeasurable
    hcirc_div).fun_comp hZ

/-- **Coherent Single-Mode Exponential Speckle Law**: if `X, Y` are independent centered real
Gaussian quadratures of nonzero variance `v`, then the normalized speckle intensity
`(X² + Y²) / (2 v)` has law `ProbabilityTheory.expMeasure 1`. -/
theorem hasLaw_normalizedGaussianIntensity_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : NNReal} (hv : v ≠ 0) {X Y : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 v) P) (hY : HasLaw Y (gaussianReal 0 v) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ ((X ω) ^ 2 + (Y ω) ^ 2) / (2 * (v : ℝ))) (expMeasure 1) P := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure_iff.mpr inferInstance
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) ((gaussianReal 0 v).prod (gaussianReal 0 v)) P :=
    hXY.hasLaw_prod hX hY
  have hreim : (circularComplexGaussianMeasure (2 * (v : ℝ))).map complexReImEquiv =
      (gaussianReal 0 v).prod (gaussianReal 0 v) := by
    simpa [complexReImEquiv, mul_div_cancel_left₀ _ two_ne_zero, Real.toNNReal_coe] using
      map_re_im_circularComplexGaussianMeasure (by positivity : 0 ≤ 2 * (v : ℝ))
  let Z : Ω → ℂ := fun ω ↦ complexReImEquiv.symm (X ω, Y ω)
  have hZ : HasLaw Z (circularComplexGaussianMeasure (2 * (v : ℝ))) P := by
    have hinv : (circularComplexGaussianMeasure (2 * (v : ℝ))) =
        ((gaussianReal 0 v).prod (gaussianReal 0 v)).map complexReImEquiv.symm := by
      rw [← hreim, Measure.map_map complexReImEquiv.symm.measurable complexReImEquiv.measurable]
      simp [Function.comp_def]
    exact (HasLaw.mk complexReImEquiv.symm.measurable.aemeasurable hinv.symm).comp hprod
  have hnorm : (fun ω ↦ ((X ω) ^ 2 + (Y ω) ^ 2) / (2 * (v : ℝ))) =
      fun ω ↦ ‖Z ω‖ ^ 2 / (2 * (v : ℝ)) := by
    ext ω
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Z, complexReImEquiv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  rw [hnorm]
  exact hasLaw_norm_sq_div_of_circularComplexGaussianMeasure (by positivity) hZ

/-- On `[0, ∞)`, the unit-rate exponential probability density `exponentialPDFReal 1 x` equals
`exp(-x)`. -/
@[simp]
theorem exponentialPDFReal_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    exponentialPDFReal 1 x = Real.exp (-x) := by
  rw [exponentialPDFReal, TauCeti.Probability.gammaPDFReal_of_nonneg hx]
  simp

/-- The normalized coherent single-mode speckle intensity has unit mean. -/
theorem integral_normalizedGaussianIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : NNReal} (hv : v ≠ 0) {X Y : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 v) P) (hY : HasLaw Y (gaussianReal 0 v) P)
    (hXY : IndepFun X Y P) :
    ∫ ω, ((X ω) ^ 2 + (Y ω) ^ 2) / (2 * (v : ℝ)) ∂P = 1 := by
  have hlaw := hasLaw_normalizedGaussianIntensity_expMeasure hv hX hY hXY
  simpa using (hlaw.integral_comp (f := id) measurable_id.aestronglyMeasurable).trans
    (TauCeti.Probability.integral_id_expMeasure one_pos)

/-- The normalized coherent single-mode speckle intensity has second raw moment `2`. -/
theorem integral_sq_normalizedGaussianIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : NNReal} (hv : v ≠ 0) {X Y : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 v) P) (hY : HasLaw Y (gaussianReal 0 v) P)
    (hXY : IndepFun X Y P) :
    ∫ ω, (((X ω) ^ 2 + (Y ω) ^ 2) / (2 * (v : ℝ))) ^ 2 ∂P = 2 := by
  have hlaw := hasLaw_normalizedGaussianIntensity_expMeasure hv hX hY hXY
  have hcomp := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  simpa using hcomp.trans (TauCeti.Probability.integral_sq_expMeasure one_pos)

/-- **Coherent Single-Mode Speckle Contrast**: the optical contrast
`(𝔼[κ²] - 𝔼[κ]²) / 𝔼[κ]²` of normalized coherent speckle intensity equals `1`. -/
theorem contrast_normalizedGaussianIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : NNReal} (hv : v ≠ 0) {X Y : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 v) P) (hY : HasLaw Y (gaussianReal 0 v) P)
    (hXY : IndepFun X Y P) :
    (∫ ω, (((X ω) ^ 2 + (Y ω) ^ 2) / (2 * (v : ℝ))) ^ 2 ∂P -
        (∫ ω, ((X ω) ^ 2 + (Y ω) ^ 2) / (2 * (v : ℝ)) ∂P) ^ 2) /
      (∫ ω, ((X ω) ^ 2 + (Y ω) ^ 2) / (2 * (v : ℝ)) ∂P) ^ 2 = 1 := by
  rw [integral_sq_normalizedGaussianIntensity hv hX hY hXY,
    integral_normalizedGaussianIntensity hv hX hY hXY]
  norm_num

/-- **$M$-Mode Erlang Speckle Density**: probability density function
`P_M(x) = M^M x^{M-1} / (M-1)! * exp(-x M)` for `0 ≤ x` and `0` for `x < 0`. -/
noncomputable def erlangSpeckleDensity (M : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    (M : ℝ) ^ M * x ^ (M - 1) / ((M - 1).factorial : ℝ) * Real.exp (-x * (M : ℝ))
  else 0

theorem erlangSpeckleDensity_def (M : ℕ) (x : ℝ) :
    erlangSpeckleDensity M x =
      if 0 ≤ x then
        (M : ℝ) ^ M * x ^ (M - 1) / ((M - 1).factorial : ℝ) * Real.exp (-x * (M : ℝ))
      else 0 := by
  unfold erlangSpeckleDensity; rfl

@[simp, grind =]
theorem erlangSpeckleDensity_of_nonneg {M : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    erlangSpeckleDensity M x =
      (M : ℝ) ^ M * x ^ (M - 1) / ((M - 1).factorial : ℝ) * Real.exp (-x * (M : ℝ)) := by
  rw [erlangSpeckleDensity_def]
  split_ifs
  rfl

@[simp, grind =]
theorem erlangSpeckleDensity_of_neg {M : ℕ} {x : ℝ} (hx : x < 0) :
    erlangSpeckleDensity M x = 0 := by
  rw [erlangSpeckleDensity_def]
  split_ifs with h
  · exact absurd hx (not_lt.mpr h)
  · rfl

/-- For `M > 0`, the Erlang speckle density `erlangSpeckleDensity M` coincides identically with
`ProbabilityTheory.gammaPDFReal M M`. -/
theorem erlangSpeckleDensity_eq_gammaPDFReal {M : ℕ} (hM : 0 < M) (x : ℝ) :
    erlangSpeckleDensity M x = gammaPDFReal (M : ℝ) (M : ℝ) x := by
  by_cases hx : 0 ≤ x
  · rw [erlangSpeckleDensity_of_nonneg hx, TauCeti.Probability.gammaPDFReal_of_nonneg hx]
    have hM_eq : (M : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hM, Nat.cast_one, sub_add_cancel]
    have hGamma : Real.Gamma (M : ℝ) = ((M - 1).factorial : ℝ) := by
      rw [hM_eq, Real.Gamma_nat_eq_factorial]
    have hxpow : x ^ ((M : ℝ) - 1) = x ^ (M - 1) := by
      rw [← Nat.cast_one, ← Nat.cast_sub hM, Real.rpow_natCast]
    have hMpow : (M : ℝ) ^ (M : ℝ) = (M : ℝ) ^ M := Real.rpow_natCast (M : ℝ) M
    have hexp : -x * (M : ℝ) = -((M : ℝ) * x) := by ring
    rw [hGamma, hxpow, hMpow, hexp]
    ring
  · rw [erlangSpeckleDensity_of_neg (lt_of_not_ge hx), gammaPDFReal]
    split_ifs
    rfl

/-- For `M > 0`, `ProbabilityTheory.gammaMeasure M M` has Lebesgue density
`ENNReal.ofReal (erlangSpeckleDensity M x)`. -/
theorem gammaMeasure_eq_withDensity_erlangSpeckleDensity {M : ℕ} (hM : 0 < M) :
    gammaMeasure (M : ℝ) (M : ℝ) =
      volume.withDensity fun x ↦ ENNReal.ofReal (erlangSpeckleDensity M x) := by
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal (M : ℝ) (M : ℝ)]
  simp_rw [erlangSpeckleDensity_eq_gammaPDFReal hM]

/-- The sum of `M > 0` mutually independent unit-rate exponential speckle intensities has law
`ProbabilityTheory.gammaMeasure M 1`. -/
theorem hasLaw_sum_expMeasure_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} (hM : 0 < M) {κ : Fin M → Ω → ℝ}
    (hindep : iIndepFun κ P) (hlaw : ∀ m : Fin M, HasLaw (κ m) (expMeasure 1) P) :
    HasLaw (fun ω ↦ ∑ m : Fin M, κ m ω) (gammaMeasure (M : ℝ) 1) P := by
  have hs : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hsum := hindep.hasLaw_sum_gammaMeasure (s := Finset.univ) (a := fun _ : Fin M ↦ (1 : ℝ))
    one_pos hs (fun _ _ ↦ one_pos) (fun m _ ↦ hlaw m)
  simpa using hsum

/-- **$M$-Mode Incoherent Erlang Speckle Law**: the sample average
`(1 / M) * ∑ m, κ m` of `M > 0` mutually independent unit-rate exponential speckle intensities
has law `ProbabilityTheory.gammaMeasure M M` (with density `erlangSpeckleDensity M`). -/
theorem hasLaw_average_expMeasure_erlang {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} (hM : 0 < M) {κ : Fin M → Ω → ℝ}
    (hindep : iIndepFun κ P) (hlaw : ∀ m : Fin M, HasLaw (κ m) (expMeasure 1) P) :
    HasLaw (fun ω ↦ (1 / (M : ℝ)) * ∑ m : Fin M, κ m ω) (gammaMeasure (M : ℝ) (M : ℝ)) P := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsum := hasLaw_sum_expMeasure_gammaMeasure hM hindep hlaw
  have hmap : (gammaMeasure (M : ℝ) 1).map ((1 / (M : ℝ)) * ·) =
      gammaMeasure (M : ℝ) (M : ℝ) := by
    rw [TauCeti.Probability.gammaMeasure_map_const_mul (one_div_pos.mpr hM_pos)]
    congr 1
    field_simp [hM_pos.ne']
  exact (HasLaw.mk (measurable_const_mul (1 / (M : ℝ))).aemeasurable hmap).fun_comp hsum

/-- For `M > 0`, the sample average `(1 / M) * ∑ m, κ m` of mutually independent unit-rate
exponential speckle intensities admits a Lebesgue probability density (`HasPDF`). -/
theorem hasPDF_average_expMeasure_erlang {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} (hM : 0 < M) {κ : Fin M → Ω → ℝ}
    (hindep : iIndepFun κ P) (hlaw : ∀ m : Fin M, HasLaw (κ m) (expMeasure 1) P) :
    HasPDF (fun ω ↦ (1 / (M : ℝ)) * ∑ m : Fin M, κ m ω) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_gammaMeasure
    (hasLaw_average_expMeasure_erlang hM hindep hlaw)

/-- For `M > 0`, the Lebesgue probability density of `(1 / M) * ∑ m, κ m` agrees almost
everywhere with `ENNReal.ofReal (erlangSpeckleDensity M x)`. -/
theorem pdf_average_expMeasure_erlang {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} (hM : 0 < M) {κ : Fin M → Ω → ℝ}
    (hindep : iIndepFun κ P) (hlaw : ∀ m : Fin M, HasLaw (κ m) (expMeasure 1) P) :
    pdf (fun ω ↦ (1 / (M : ℝ)) * ∑ m : Fin M, κ m ω) P volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (erlangSpeckleDensity M x) := by
  have hpdf := TauCeti.Probability.pdf_eq_gammaPDF_of_hasLaw_gammaMeasure
    (hasLaw_average_expMeasure_erlang hM hindep hlaw)
  refine hpdf.trans (ae_of_all volume fun x ↦ ?_)
  dsimp only
  rw [gammaPDF, ← erlangSpeckleDensity_eq_gammaPDFReal hM x]

/-- The `M`-mode averaged Erlang speckle intensity has unit mean. -/
theorem integral_average_expMeasure_erlang {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} (hM : 0 < M) {κ : Fin M → Ω → ℝ}
    (hindep : iIndepFun κ P) (hlaw : ∀ m : Fin M, HasLaw (κ m) (expMeasure 1) P) :
    ∫ ω, (1 / (M : ℝ)) * (∑ m : Fin M, κ m ω) ∂P = 1 := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have havg := hasLaw_average_expMeasure_erlang hM hindep hlaw
  have hcomp := havg.integral_comp (f := id) measurable_id.aestronglyMeasurable
  simpa [TauCeti.Probability.integral_id_gammaMeasure hM_pos hM_pos, div_self hM_pos.ne']
    using hcomp

/-- The `M`-mode averaged Erlang speckle intensity has variance `1 / M`. -/
theorem variance_average_expMeasure_erlang {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} (hM : 0 < M) {κ : Fin M → Ω → ℝ}
    (hindep : iIndepFun κ P) (hlaw : ∀ m : Fin M, HasLaw (κ m) (expMeasure 1) P) :
    ∫ ω, ((1 / (M : ℝ)) * ∑ m : Fin M, κ m ω) ^ 2 ∂P -
      (∫ ω, (1 / (M : ℝ)) * ∑ m : Fin M, κ m ω ∂P) ^ 2 = 1 / (M : ℝ) := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have havg := hasLaw_average_expMeasure_erlang hM hindep hlaw
  have hsq := (havg.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)).trans
    (TauCeti.Probability.integral_sq_gammaMeasure hM_pos hM_pos)
  change ∫ ω, ((1 / (M : ℝ)) * ∑ m : Fin M, κ m ω) ^ 2 ∂P = _ at hsq
  rw [hsq, integral_average_expMeasure_erlang hM hindep hlaw]
  field_simp [hM_pos.ne']
  ring

/-- **$M$-Mode Erlang Optical Contrast**: the optical contrast
of the `M`-mode averaged Erlang speckle intensity equals `1 / M`. -/
theorem contrast_average_expMeasure_erlang {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} (hM : 0 < M) {κ : Fin M → Ω → ℝ}
    (hindep : iIndepFun κ P) (hlaw : ∀ m : Fin M, HasLaw (κ m) (expMeasure 1) P) :
    (∫ ω, ((1 / (M : ℝ)) * ∑ m : Fin M, κ m ω) ^ 2 ∂P -
        (∫ ω, (1 / (M : ℝ)) * ∑ m : Fin M, κ m ω ∂P) ^ 2) /
      (∫ ω, (1 / (M : ℝ)) * ∑ m : Fin M, κ m ω ∂P) ^ 2 = 1 / (M : ℝ) := by
  rw [variance_average_expMeasure_erlang hM hindep hlaw,
    integral_average_expMeasure_erlang hM hindep hlaw]
  norm_num

private lemma isCircularComplexGaussianProcess_comp_measurePreserving
    {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀} {E : ℝ → Ω₀ → ℂ} {φ : Ω → Ω₀}
    (hmp : MeasurePreserving φ P P₀)
    (hE : IsCircularComplexGaussianProcess E P₀) :
    IsCircularComplexGaussianProcess (fun t ω ↦ E t (φ ω)) P := by
  rw [isCircularComplexGaussianProcess_iff] at hE ⊢
  rcases hE with ⟨hGP, hmean, hrot⟩
  refine ⟨⟨fun I ↦ ?_⟩, fun t ↦ ?_, fun I θ ↦ ?_⟩
  · have hG := hGP.hasGaussianLaw I
    have hlaw0 : HasLaw (fun ω ↦ I.restrict fun x ↦ E x (φ ω))
        (P₀.map fun ω₀ ↦ I.restrict fun x ↦ E x ω₀) P :=
      (HasLaw.mk hG.aemeasurable rfl).comp hmp.hasLaw
    exact ⟨hlaw0.aemeasurable, by rw [hlaw0.map_eq]; exact hG.isGaussian_map⟩
  · have hev : AEStronglyMeasurable (E t) (P.map φ) := by
      rw [hmp.map_eq]
      exact (hGP.hasGaussianLaw_eval t).aemeasurable.aestronglyMeasurable
    exact (integral_map hmp.aemeasurable hev).symm.trans (by rw [hmp.map_eq]; exact hmean t)
  · have hG := hGP.hasGaussianLaw I
    have hlaw0 : HasLaw (fun ω (t : I) ↦ E t (φ ω)) (P₀.map fun ω₀ (t : I) ↦ E t ω₀) P :=
      (HasLaw.mk hG.aemeasurable rfl).comp hmp.hasLaw
    rw [hlaw0.map_eq]
    exact (hrot I θ).comp hmp.hasLaw

private lemma continuous_harmonicCircularGaussianField (ω₀ t : ℝ) :
    Continuous (harmonicCircularGaussianField ω₀ t) := by
  have heq : harmonicCircularGaussianField ω₀ t = fun p : ℝ × ℝ ↦
      ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
        Complex.exp (-Complex.I * ((ω₀ * t : ℝ) : ℂ)) := by
    ext p; exact harmonicCircularGaussianField_apply ω₀ t p
  rw [heq]; fun_prop

/-- **Joint $M$-Mode Harmonic Circular Gaussian Witness**: for every `M > 0` and frequency `ω₀`,
the product space `(Fin M → ℝ × ℝ, Measure.pi (fun _ ↦ N(0, 1) ⊗ N(0, 1)))` with independent mode
fields `E m t ω = harmonicCircularGaussianField ω₀ t (ω m)` simultaneously satisfies all
hypotheses of `siegert_relation_incoherentModeIntensity`, `contrast_zero_incoherentModeIntensity`,
and `hasLaw_average_expMeasure_erlang`. -/
theorem exists_incoherentModeIntensity_witness {M : ℕ} (hM : 0 < M) (ω₀ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (E : Fin M → ℝ → Ω → ℂ),
      IsProbabilityMeasure P ∧ Nontrivial Ω ∧
      (∀ m : Fin M, IsCircularComplexGaussianProcess (E m) P) ∧
      (∀ t τ : ℝ, iIndepFun (fun m ω ↦ (E m t ω, E m (t + τ) ω)) P) ∧
      (∀ (m : Fin M) (s : ℝ), ∫ ω, ‖E m s ω‖ ^ 2 ∂P = 2) ∧
      (∀ (m : Fin M) (t τ : ℝ),
        (∫ ω, E m t ω * starRingEnd ℂ (E m (t + τ) ω) ∂P) / (2 : ℂ) =
          Complex.exp (Complex.I * ((ω₀ * τ : ℝ) : ℂ))) ∧
      (∀ t : ℝ,
        HasLaw (fun ω ↦ (1 / (M : ℝ)) * ∑ m : Fin M, ‖E m t ω‖ ^ 2 / 2)
          (gammaMeasure (M : ℝ) (M : ℝ)) P) ∧
      (∀ t τ : ℝ,
        (∫ ω, incoherentModeIntensity E t ω * incoherentModeIntensity E (t + τ) ω ∂P) /
            (∫ ω, incoherentModeIntensity E t ω ∂P) ^ 2 =
          1 + (1 / (M : ℝ)) * ‖Complex.exp (Complex.I * ((ω₀ * τ : ℝ) : ℂ))‖ ^ 2) ∧
      (∀ t : ℝ,
        (∫ ω, (incoherentModeIntensity E t ω) ^ 2 ∂P) /
            (∫ ω, incoherentModeIntensity E t ω ∂P) ^ 2 - 1 = 1 / (M : ℝ)) := by
  let μ₀ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let Ω : Type := Fin M → ℝ × ℝ
  let P : Measure Ω := Measure.pi (fun _ : Fin M ↦ μ₀)
  let E : Fin M → ℝ → Ω → ℂ := fun m t ω ↦ harmonicCircularGaussianField ω₀ t (ω m)
  have hprob : IsProbabilityMeasure P := inferInstance
  have hnt : Nontrivial Ω :=
    ⟨⟨fun _ ↦ (0, 0), fun _ ↦ (1, 0), fun h ↦ by simpa using congrFun h ⟨0, hM⟩⟩⟩
  have hmp : ∀ m : Fin M, MeasurePreserving (Function.eval m) P μ₀ :=
    fun m ↦ measurePreserving_eval (fun _ : Fin M ↦ μ₀) m
  have hE : ∀ m : Fin M, IsCircularComplexGaussianProcess (E m) P := fun m ↦
    isCircularComplexGaussianProcess_comp_measurePreserving (hmp m)
      (isCircularComplexGaussianProcess_harmonicCircularGaussianField ω₀)
  have hindep : ∀ t τ : ℝ, iIndepFun (fun m ω ↦ (E m t ω, E m (t + τ) ω)) P := fun t τ ↦
    iIndepFun_pi (X := fun (_ : Fin M) (p : ℝ × ℝ) ↦
      (harmonicCircularGaussianField ω₀ t p, harmonicCircularGaussianField ω₀ (t + τ) p))
      (fun _ ↦ ((continuous_harmonicCircularGaussianField ω₀ t).prodMk
        (continuous_harmonicCircularGaussianField ω₀ (t + τ))).measurable.aemeasurable)
  have hmean : ∀ (m : Fin M) (s : ℝ), ∫ ω, ‖E m s ω‖ ^ 2 ∂P = 2 := by
    intro m s
    have hcont : Continuous (fun p : ℝ × ℝ ↦ ‖harmonicCircularGaussianField ω₀ s p‖ ^ 2) :=
      (continuous_harmonicCircularGaussianField ω₀ s).norm.pow 2
    rw [← integral_map (hmp m).aemeasurable hcont.aestronglyMeasurable, (hmp m).map_eq,
      integral_norm_sq_harmonicCircularGaussianField ω₀ s]
  have hcorr : ∀ (m : Fin M) (t τ : ℝ),
      (∫ ω, E m t ω * starRingEnd ℂ (E m (t + τ) ω) ∂P) / (2 : ℂ) =
        Complex.exp (Complex.I * ((ω₀ * τ : ℝ) : ℂ)) := by
    intro m t τ
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        harmonicCircularGaussianField ω₀ t p *
          starRingEnd ℂ (harmonicCircularGaussianField ω₀ (t + τ) p)) :=
      (continuous_harmonicCircularGaussianField ω₀ t).mul
        (Complex.continuous_conj.comp (continuous_harmonicCircularGaussianField ω₀ (t + τ)))
    rw [← integral_map (hmp m).aemeasurable hcont.aestronglyMeasurable, (hmp m).map_eq]
    have hexp_eq : (fun p : ℝ × ℝ ↦
        harmonicCircularGaussianField ω₀ t p *
          starRingEnd ℂ (harmonicCircularGaussianField ω₀ (t + τ) p)) =
        fun p : ℝ × ℝ ↦ ((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ω₀ * τ : ℝ) : ℂ)) := by
      ext p
      simp only [harmonicCircularGaussianField_apply, map_mul, map_add, Complex.conj_ofReal,
        Complex.conj_I, ← Complex.exp_conj, map_neg, neg_mul, neg_neg]
      have hexp : Complex.exp (-(Complex.I * ((ω₀ * t : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((ω₀ * (t + τ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((ω₀ * τ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc (((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
            Complex.exp (-(Complex.I * ((ω₀ * t : ℝ) : ℂ)))) *
            (((p.1 : ℂ) + -(Complex.I * (p.2 : ℂ))) *
              Complex.exp (Complex.I * ((ω₀ * (t + τ) : ℝ) : ℂ)))
          = (((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * ((p.1 : ℂ) + -Complex.I * (p.2 : ℂ))) *
              (Complex.exp (-(Complex.I * ((ω₀ * t : ℝ) : ℂ))) *
                Complex.exp (Complex.I * ((ω₀ * (t + τ) : ℝ) : ℂ))) := by ring
        _ = ((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((ω₀ * τ : ℝ) : ℂ)) := by
            rw [hexp]
            congr 1
            push_cast
            calc ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * ((p.1 : ℂ) + -Complex.I * (p.2 : ℂ))
                = (p.1 : ℂ) ^ 2 - (Complex.I * Complex.I) * (p.2 : ℂ) ^ 2 := by ring
              _ = (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 := by simp
    rw [hexp_eq, integral_mul_const, integral_complex_ofReal]
    have hquad : ∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) ∂μ₀ = 2 := by
      have heq : (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) =
          fun p ↦ 1 * p.1 ^ 2 + 0 * (p.1 * p.2) + 1 * p.2 ^ 2 := by ext p; ring
      rw [heq, (integral_lin_quad_prod_gaussianReal 0 0 1 0 1).2]
      norm_num
    rw [hquad]
    norm_num
  have herlang : ∀ t : ℝ,
      HasLaw (fun ω ↦ (1 / (M : ℝ)) * ∑ m : Fin M, ‖E m t ω‖ ^ 2 / 2)
        (gammaMeasure (M : ℝ) (M : ℝ)) P := by
    intro t
    have hbase : HasLaw (fun p : ℝ × ℝ ↦ ‖harmonicCircularGaussianField ω₀ t p‖ ^ 2 / 2)
        (expMeasure 1) μ₀ := by
      have hnorm_law := hasLaw_normalizedGaussianIntensity_expMeasure one_ne_zero
        (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).hasLaw
        (measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).hasLaw
        indepFun_fst_snd_gaussianReal
      have heq : (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) / (2 * ((1 : NNReal) : ℝ))) =
          fun p : ℝ × ℝ ↦ ‖harmonicCircularGaussianField ω₀ t p‖ ^ 2 / 2 := by
        ext p
        simp only [harmonicCircularGaussianField_apply, norm_mul, mul_pow]
        have hexp_norm : ‖Complex.exp (-Complex.I * ((ω₀ * t : ℝ) : ℂ))‖ = 1 := by
          have hcomm : -Complex.I * ((ω₀ * t : ℝ) : ℂ) = (-(ω₀ * t) : ℝ) * Complex.I := by
            push_cast; ring
          rw [hcomm, Complex.norm_exp_ofReal_mul_I]
        rw [hexp_norm, one_pow, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        ring
      rwa [heq] at hnorm_law
    have hind_κ : iIndepFun (fun (m : Fin M) (ω : Ω) ↦ ‖E m t ω‖ ^ 2 / 2) P :=
      iIndepFun_pi (X := fun (_ : Fin M) (p : ℝ × ℝ) ↦
        ‖harmonicCircularGaussianField ω₀ t p‖ ^ 2 / 2)
        (fun _ ↦ ((continuous_harmonicCircularGaussianField ω₀ t).norm.pow 2 |>.div_const
          2).measurable.aemeasurable)
    have hlaw_κ : ∀ m : Fin M,
        HasLaw (fun ω : Ω ↦ ‖E m t ω‖ ^ 2 / 2) (expMeasure 1) P := fun m ↦
      hbase.comp (hmp m).hasLaw
    exact hasLaw_average_expMeasure_erlang hM hind_κ hlaw_κ
  exact ⟨Ω, inferInstance, P, E, hprob, hnt, hE, hindep, hmean, hcorr, herlang,
    fun t τ ↦ siegert_relation_incoherentModeIntensity hM hE (hindep t τ) zero_lt_two hmean
      (fun m ↦ hcorr m t τ),
    fun t ↦ contrast_zero_incoherentModeIntensity hM hE
      ((hindep t 0).comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)) zero_lt_two hmean⟩

end SpeckleIntensityLaws

end Papers.arxiv_2204_13241

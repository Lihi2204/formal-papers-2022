module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Anand, Chandra R. Murthy, Ribhu
   Chopra, "Impact of Mobility on Downlink Cell-Free Massive MIMO Systems", arXiv:2209.02777
   (v1), https://arxiv.org/abs/2209.02777. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.WickComplex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Standard Circularly Symmetric Complex Normal Distribution and Modes

This module develops standard circularly symmetric complex normal random variables
$\mathcal{CN}(0, 1)$, multi-mode complex Gaussian vectors extracted from independent real standard
normals, and complex Wick/Isserlis moment formulas up to fourth order.

## Main declarations

- **Standard complex normal law & modes**: `stdComplexNormal`, `stdComplexNormal_def`,
  `instIsProbabilityMeasureStdComplexNormal`, `complexStdMode`, `complexStdMode_def`,
  `complexStdMode_apply`, `hasLaw_complexStdMode`, `iIndepFun_complexStdMode`.
- **Complex linear forms & Wick moments**: `complexCircForm`, `complexCircForm_def`,
  `complexCircForm_apply`, `complexConjForm`, `complexConjForm_def`, `complexConjForm_apply`,
  `integrable_complexCircForm`, `integrable_complexConjForm`,
  `integrable_complexCircForm_mul_complexCircForm`,
  `integrable_complexConjForm_mul_complexConjForm`,
  `integrable_complexCircForm_mul_complexConjForm`, `integrable_complexCircForm_quad_mul`,
  `integral_complexCircForm`, `integral_complexConjForm`,
  `integral_complexCircForm_mul_complexCircForm`,
  `integral_complexConjForm_mul_complexConjForm`, `integral_complexCircForm_mul_complexConjForm`,
  `integral_complexCircForm_quad_mul`.

## Source correspondence

- `main.tex`:
  - Section II: standard circularly symmetric complex normal
    channel and noise model $\mathcal{CN}(0, 1)$.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2209_02777

/-! ### 1. Standard Circularly Symmetric Complex Normal Distribution and Modes -/

section StdComplexNormal

/-- The standard circularly symmetric complex normal distribution $\mathcal{CN}(0, 1)$ on `ℂ`,
having independent real and imaginary parts each distributed as $\mathcal{N}(0, 1/2)$. -/
noncomputable def stdComplexNormal : Measure ℂ :=
  ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))).map
    Complex.measurableEquivRealProd.symm

/-- Definitional unfolding of `stdComplexNormal`. -/
theorem stdComplexNormal_def :
    stdComplexNormal =
      ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))).map
        Complex.measurableEquivRealProd.symm := rfl

/-- `stdComplexNormal` is a probability measure on `ℂ`. -/
instance instIsProbabilityMeasureStdComplexNormal : IsProbabilityMeasure stdComplexNormal := by
  rw [stdComplexNormal_def]; infer_instance

lemma map_measurableEquiv_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun b ↦ f (e.symm b)) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [MeasurableEquiv.map_apply, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs),
    ← lintegral_indicator hs]
  erw [lintegral_map ((hf.comp e.symm.measurable).indicator hs) e.measurable]
  congr 1; ext a; by_cases ha : e a ∈ s <;> simp [ha]

lemma stdComplexNormal_eq_withDensity :
    stdComplexNormal =
      volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal (π⁻¹ * Real.exp (-‖z‖ ^ 2))) := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  rw [stdComplexNormal_def, gaussianReal_of_var_ne_zero 0 hv,
    prod_withDensity (measurable_gaussianPDF 0 (1 / 2)) (measurable_gaussianPDF 0 (1 / 2)),
    ← Measure.volume_eq_prod,
    map_measurableEquiv_withDensity Complex.measurableEquivRealProd.symm volume
      (f := fun z : ℝ × ℝ ↦ gaussianPDF 0 (1 / 2) z.1 * gaussianPDF 0 (1 / 2) z.2) (by fun_prop),
    Complex.volume_preserving_equiv_real_prod.symm.map_eq]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [MeasurableEquiv.symm_symm, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]; congr 1
  simp only [gaussianPDFReal_def, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, sub_zero]
  have hmul : 2 * π * (1 / 2 : ℝ) = π := by ring
  have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  change (Real.sqrt (2 * π * (1 / 2)))⁻¹ * Real.exp (-z.re ^ 2 / (2 * (1 / 2))) *
      ((Real.sqrt (2 * π * (1 / 2)))⁻¹ * Real.exp (-z.im ^ 2 / (2 * (1 / 2)))) =
    π⁻¹ * Real.exp (-‖z‖ ^ 2)
  rw [hmul, h2, div_one, div_one, ← mul_assoc,
    mul_comm ((Real.sqrt π)⁻¹ * Real.exp (-z.re ^ 2)) (Real.sqrt π)⁻¹,
    ← mul_assoc, ← mul_inv, Real.mul_self_sqrt Real.pi_pos.le, mul_assoc, ← Real.exp_add]
  congr 2; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = v := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simpa only [integral_id_gaussianReal, sub_zero] using hvar

private lemma integrable_sq_gaussianReal (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := by
  simpa [Real.norm_eq_abs] using
    (memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by simp)).integrable_norm_pow (by norm_num)

lemma memLp_id_stdComplexNormal : MemLp (id : ℂ → ℂ) 2 stdComplexNormal := by
  rw [stdComplexNormal_def]
  refine (memLp_map_measure_iff aestronglyMeasurable_id
    Complex.measurableEquivRealProd.symm.measurable.aemeasurable).2 ?_
  change MemLp (Complex.measurableEquivRealProd.symm : ℝ × ℝ → ℂ) 2
    ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0)))
  rw [memLp_two_iff_integrable_sq_norm
    Complex.measurableEquivRealProd.symm.measurable.aestronglyMeasurable]
  have hnorm : (fun p : ℝ × ℝ ↦ ‖Complex.measurableEquivRealProd.symm p‖ ^ 2) =
      fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 := by
    ext p; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.measurableEquivRealProd_symm_apply, sq]
  rw [hnorm]
  exact ((integrable_sq_gaussianReal (1 / 2)).comp_fst
    (ν := gaussianReal 0 (1 / 2 : ℝ≥0))).add
    ((integrable_sq_gaussianReal (1 / 2)).comp_snd (μ := gaussianReal 0 (1 / 2 : ℝ≥0)))

lemma integral_id_stdComplexNormal : ∫ z : ℂ, z ∂stdComplexNormal = 0 := by
  change ∫ z : ℂ, id z ∂stdComplexNormal = 0
  rw [stdComplexNormal_def,
    integral_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable
      aestronglyMeasurable_id]
  dsimp only [id_eq]
  let μ₁ := gaussianReal 0 (1 / 2 : ℝ≥0)
  have hint : Integrable (fun p : ℝ × ℝ ↦ Complex.measurableEquivRealProd.symm p) (μ₁.prod μ₁) :=
    (integrable_map_measure aestronglyMeasurable_id
      Complex.measurableEquivRealProd.symm.measurable.aemeasurable).mp
      (stdComplexNormal_def ▸ memLp_id_stdComplexNormal.integrable one_le_two)
  have hid : Integrable (fun y : ℝ ↦ y) μ₁ := (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hofReal_int : ∫ y : ℝ, (y : ℂ) ∂μ₁ = 0 := by
    rw [show (fun y : ℝ ↦ (y : ℂ)) = fun y : ℝ ↦ Complex.ofRealCLM y from rfl,
      Complex.ofRealCLM.integral_comp_comm hid, integral_id_gaussianReal, map_zero]
  have hy : Integrable (fun y : ℝ ↦ (y : ℂ)) μ₁ := Complex.ofRealCLM.integrable_comp hid
  have hinner : ∀ x : ℝ, ∫ y : ℝ, Complex.measurableEquivRealProd.symm (x, y) ∂μ₁ = (x : ℂ) := by
    intro x
    have heq : (fun y : ℝ ↦ Complex.measurableEquivRealProd.symm (x, y)) =
        fun y : ℝ ↦ (x : ℂ) + Complex.I * (y : ℂ) := by
      ext y; apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
    rw [heq, integral_add (integrable_const _) (hy.const_mul Complex.I), integral_const,
      probReal_univ, Complex.real_smul, Complex.ofReal_one, one_mul, integral_const_mul,
      hofReal_int, mul_zero, add_zero]
  rw [integral_prod _ hint]; simp_rw [hinner]; exact hofReal_int

lemma integral_norm_sq_stdComplexNormal : ∫ z : ℂ, ‖z‖ ^ 2 ∂stdComplexNormal = 1 := by
  rw [stdComplexNormal_def,
    integral_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable (by fun_prop)]
  let μ₁ := gaussianReal 0 (1 / 2 : ℝ≥0)
  have heq : (fun p : ℝ × ℝ ↦ ‖Complex.measurableEquivRealProd.symm p‖ ^ 2) =
      fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 := by
    ext p; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.measurableEquivRealProd_symm_apply, sq]
  have hint : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) (μ₁.prod μ₁) :=
    ((integrable_sq_gaussianReal (1 / 2)).comp_fst (ν := μ₁)).add
      ((integrable_sq_gaussianReal (1 / 2)).comp_snd (μ := μ₁))
  rw [heq, integral_prod _ hint]
  have hinner : ∀ x : ℝ, ∫ y : ℝ, (x ^ 2 + y ^ 2) ∂μ₁ = x ^ 2 + 1 / 2 := fun x ↦ by
    rw [integral_add (integrable_const _) (integrable_sq_gaussianReal (1 / 2)),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_sq_gaussianReal_zero]; norm_num
  simp_rw [hinner]
  rw [integral_add (integrable_sq_gaussianReal (1 / 2)) (integrable_const _),
    integral_sq_gaussianReal_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]; norm_num

/-- The `i`-th standard circularly symmetric complex normal mode extracted from `N * 2` independent
real standard normal coordinates `g : Fin (N * 2) → ℝ`:
`(1 / √2) * (g_{(i, 0)} + I * g_{(i, 1)})`. -/
noncomputable def complexStdMode (N : ℕ) (i : Fin N) (g : Fin (N * 2) → ℝ) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    ((g (finProdFinEquiv (i, 0)) : ℂ) + Complex.I * (g (finProdFinEquiv (i, 1)) : ℂ))

/-- Definitional unfolding of `complexStdMode`. -/
theorem complexStdMode_def (N : ℕ) (i : Fin N) :
    complexStdMode N i = fun g : Fin (N * 2) → ℝ ↦
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((g (finProdFinEquiv (i, 0)) : ℂ) + Complex.I * (g (finProdFinEquiv (i, 1)) : ℂ)) := rfl

/-- Evaluation of `complexStdMode` on a real Gaussian vector. -/
@[simp, grind =]
theorem complexStdMode_apply (N : ℕ) (i : Fin N) (g : Fin (N * 2) → ℝ) :
    complexStdMode N i g =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((g (finProdFinEquiv (i, 0)) : ℂ) + Complex.I * (g (finProdFinEquiv (i, 1)) : ℂ)) := rfl

@[fun_prop]
private lemma measurable_complexStdMode (N : ℕ) (i : Fin N) : Measurable (complexStdMode N i) := by
  simp only [complexStdMode_def]; fun_prop

private lemma measurePreserving_curry_pi {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace X] (μ : ι → κ → Measure X) [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.curry ι κ X)
      (Measure.pi fun p : ι × κ ↦ μ p.1 p.2)
      (Measure.pi fun i : ι ↦ Measure.pi fun j : κ ↦ μ i j) := by
  refine MeasurePreserving.symm _ ⟨(MeasurableEquiv.curry ι κ X).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s _ ↦ ?_).symm; rw [MeasurableEquiv.map_apply]
  have hpre : (MeasurableEquiv.curry ι κ X).symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : ι ↦ Set.univ.pi (fun j : κ ↦ s (i, j))) := by
    ext f; simp [Prod.forall]
  rw [hpre, Measure.pi_pi]; simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : ι × κ ↦ μ p.1 p.2 (s p))).symm

private lemma measurePreserving_mode2 :
    MeasurePreserving
      (fun u : Fin 2 → ℝ ↦
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((u 0 : ℂ) + Complex.I * (u 1 : ℂ)))
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) stdComplexNormal := by
  have h1 := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal 0 1)
  have hscale : MeasurePreserving (fun x : ℝ ↦ (1 / Real.sqrt 2) * x)
      (gaussianReal 0 1) (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.eq; norm_num
  have h3 : MeasurePreserving Complex.measurableEquivRealProd.symm
      ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))) stdComplexNormal :=
    ⟨Complex.measurableEquivRealProd.symm.measurable, rfl⟩
  refine (h3.comp ((hscale.prod hscale).comp h1)).congr (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  apply Complex.ext
  · simp only [Function.comp_apply, MeasurableEquiv.piFinTwo_apply, Prod.map_apply,
      Complex.measurableEquivRealProd_symm_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.add_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero,
      sub_zero, add_zero]
  · simp only [Function.comp_apply, MeasurableEquiv.piFinTwo_apply, Prod.map_apply,
      Complex.measurableEquivRealProd_symm_apply, Complex.mul_im, Complex.ofReal_re,
      Complex.add_im, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, one_mul,
      zero_add, add_zero]

private lemma measurePreserving_complexStdMode (N : ℕ) :
    MeasurePreserving (fun (g : Fin (N * 2) → ℝ) (i : Fin N) ↦ complexStdMode N i g)
      (stdRealGaussianPi (N * 2)) (Measure.pi fun _ : Fin N ↦ stdComplexNormal) := by
  rw [stdRealGaussianPi_def]
  have h1 := (measurePreserving_piCongrLeft (fun _ : Fin (N * 2) ↦ gaussianReal 0 1)
    finProdFinEquiv).symm
  have h2 := measurePreserving_curry_pi (fun (_ : Fin N) (_ : Fin 2) ↦ gaussianReal 0 1)
  have h3 := measurePreserving_pi (fun _ : Fin N ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
    (fun _ : Fin N ↦ stdComplexNormal) (fun _ : Fin N ↦ measurePreserving_mode2)
  refine (h3.comp (h2.comp h1)).congr (by fun_prop) (ae_of_all _ fun g ↦ ?_); ext i; rfl

/-- Each coordinate mode `complexStdMode N i` has law `stdComplexNormal` under
`stdRealGaussianPi (N * 2)`. -/
theorem hasLaw_complexStdMode (N : ℕ) (i : Fin N) :
    HasLaw (complexStdMode N i) stdComplexNormal (stdRealGaussianPi (N * 2)) :=
  ((measurePreserving_eval (fun _ : Fin N ↦ stdComplexNormal) i).comp
    (measurePreserving_complexStdMode N)).hasLaw

/-- The family of complex modes `(complexStdMode N i)_{i : Fin N}` is mutually independent under
`stdRealGaussianPi (N * 2)`. -/
theorem iIndepFun_complexStdMode (N : ℕ) :
    iIndepFun (complexStdMode N) (stdRealGaussianPi (N * 2)) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hasLaw_complexStdMode N i).aemeasurable,
    (measurePreserving_complexStdMode N).map_eq]
  simp_rw [(hasLaw_complexStdMode N _).map_eq]

end StdComplexNormal

/-! ### 2. Complex Linear Forms and Wick Moment Identities -/

section ComplexWick

/-- Complex linear functional `g ↦ ∑ i, a i * complexStdMode N i g` of standard complex modes. -/
noncomputable def complexCircForm {N : ℕ} (a : Fin N → ℂ) (g : Fin (N * 2) → ℝ) : ℂ :=
  ∑ i : Fin N, a i * complexStdMode N i g

/-- Definitional unfolding of `complexCircForm`. -/
theorem complexCircForm_def {N : ℕ} (a : Fin N → ℂ) :
    complexCircForm a = fun g : Fin (N * 2) → ℝ ↦ ∑ i : Fin N, a i * complexStdMode N i g := rfl

/-- Evaluation of `complexCircForm` on a real Gaussian vector. -/
@[simp, grind =]
theorem complexCircForm_apply {N : ℕ} (a : Fin N → ℂ) (g : Fin (N * 2) → ℝ) :
    complexCircForm a g = ∑ i : Fin N, a i * complexStdMode N i g := rfl

/-- Conjugate complex linear functional `g ↦ ∑ i, b i * starRingEnd ℂ (complexStdMode N i g)`. -/
noncomputable def complexConjForm {N : ℕ} (b : Fin N → ℂ) (g : Fin (N * 2) → ℝ) : ℂ :=
  ∑ i : Fin N, b i * starRingEnd ℂ (complexStdMode N i g)

/-- Definitional unfolding of `complexConjForm`. -/
theorem complexConjForm_def {N : ℕ} (b : Fin N → ℂ) :
    complexConjForm b =
      fun g : Fin (N * 2) → ℝ ↦ ∑ i : Fin N, b i * starRingEnd ℂ (complexStdMode N i g) := rfl

/-- Evaluation of `complexConjForm` on a real Gaussian vector. -/
@[simp, grind =]
theorem complexConjForm_apply {N : ℕ} (b : Fin N → ℂ) (g : Fin (N * 2) → ℝ) :
    complexConjForm b g = ∑ i : Fin N, b i * starRingEnd ℂ (complexStdMode N i g) := rfl

private noncomputable def circRealCoeffs {N : ℕ} (a : Fin N → ℂ) (k : Fin (N * 2)) : ℂ :=
  let p := finProdFinEquiv.symm k
  if p.2 = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) * a p.1
  else ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I * a p.1

private noncomputable def conjRealCoeffs {N : ℕ} (b : Fin N → ℂ) (k : Fin (N * 2)) : ℂ :=
  let p := finProdFinEquiv.symm k
  if p.2 = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) * b p.1
  else -(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I * b p.1)

private lemma complexCircForm_eq_sum {N : ℕ} (a : Fin N → ℂ) (g : Fin (N * 2) → ℝ) :
    complexCircForm a g = ∑ k : Fin (N * 2), circRealCoeffs a k * (g k : ℂ) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [complexCircForm_apply, complexStdMode_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fin.sum_univ_two]; simp [circRealCoeffs]; ring

private lemma complexConjForm_eq_sum {N : ℕ} (b : Fin N → ℂ) (g : Fin (N * 2) → ℝ) :
    complexConjForm b g = ∑ k : Fin (N * 2), conjRealCoeffs b k * (g k : ℂ) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [complexConjForm_apply, complexStdMode_apply, map_mul, map_add,
    Complex.conj_ofReal, Complex.conj_I]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fin.sum_univ_two]; simp [conjRealCoeffs]; ring

private lemma inv_sqrt_two_complex_sq : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma finTwo_one_ne_zero : ((1 : Fin 2) = 0) = False := by decide

private lemma sum_circRealCoeffs_mul {N : ℕ} (a₁ a₂ : Fin N → ℂ) :
    ∑ k : Fin (N * 2), circRealCoeffs a₁ k * circRealCoeffs a₂ k = 0 := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Fin.sum_univ_two]
  simp only [circRealCoeffs, Equiv.symm_apply_apply, ↓reduceIte, Fin.isValue, finTwo_one_ne_zero,
    one_div]
  ring_nf; rw [Complex.I_sq]; ring

private lemma sum_conjRealCoeffs_mul {N : ℕ} (b₁ b₂ : Fin N → ℂ) :
    ∑ k : Fin (N * 2), conjRealCoeffs b₁ k * conjRealCoeffs b₂ k = 0 := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Fin.sum_univ_two]
  simp only [conjRealCoeffs, Equiv.symm_apply_apply, ↓reduceIte, Fin.isValue, finTwo_one_ne_zero,
    one_div]
  ring_nf; rw [Complex.I_sq]; ring

private lemma sum_circRealCoeffs_mul_conjRealCoeffs {N : ℕ} (a b : Fin N → ℂ) :
    ∑ k : Fin (N * 2), circRealCoeffs a k * conjRealCoeffs b k = ∑ i : Fin N, a i * b i := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fin.sum_univ_two]
  simp only [circRealCoeffs, conjRealCoeffs, Equiv.symm_apply_apply, ↓reduceIte, Fin.isValue,
    finTwo_one_ne_zero, one_div]
  ring_nf; rw [Complex.I_sq, inv_sqrt_two_complex_sq]; ring

/-- Any finite product of circular and conjugate complex linear forms is integrable under
`stdRealGaussianPi (N * 2)`. -/
theorem integrable_prod_complexCircForm_mul_prod_complexConjForm {N p q : ℕ}
    (a : Fin p → Fin N → ℂ) (b : Fin q → Fin N → ℂ) :
    Integrable
      (fun g : Fin (N * 2) → ℝ ↦
        (∏ i : Fin p, complexCircForm (a i) g) * (∏ j : Fin q, complexConjForm (b j) g))
      (stdRealGaussianPi (N * 2)) := by
  let c : Fin (p + q) → Fin (N * 2) → ℂ :=
    Fin.addCases (fun i ↦ circRealCoeffs (a i)) (fun j ↦ conjRealCoeffs (b j))
  refine (integrable_prod_linForm_stdRealGaussianPi c).congr (ae_of_all _ fun g ↦ ?_)
  simp only [linForm_apply, Fin.prod_univ_add, c, Fin.addCases_left, Fin.addCases_right]
  simp_rw [← complexCircForm_eq_sum, ← complexConjForm_eq_sum]

/-- Every circular complex linear form `complexCircForm a` is integrable under
`stdRealGaussianPi (N * 2)`. -/
theorem integrable_complexCircForm {N : ℕ} (a : Fin N → ℂ) :
    Integrable (complexCircForm a) (stdRealGaussianPi (N * 2)) := by
  simpa only [Fin.prod_univ_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one] using
    integrable_prod_complexCircForm_mul_prod_complexConjForm (p := 1) (q := 0) (fun _ ↦ a) Fin.elim0

/-- Every conjugate complex linear form `complexConjForm b` is integrable under
`stdRealGaussianPi (N * 2)`. -/
theorem integrable_complexConjForm {N : ℕ} (b : Fin N → ℂ) :
    Integrable (complexConjForm b) (stdRealGaussianPi (N * 2)) := by
  simpa only [Fin.prod_univ_one, Finset.univ_eq_empty, Finset.prod_empty, one_mul] using
    integrable_prod_complexCircForm_mul_prod_complexConjForm (p := 0) (q := 1) Fin.elim0 (fun _ ↦ b)

/-- The product of two circular complex linear forms is integrable under
`stdRealGaussianPi (N * 2)`. -/
theorem integrable_complexCircForm_mul_complexCircForm {N : ℕ} (a₁ a₂ : Fin N → ℂ) :
    Integrable (fun g ↦ complexCircForm a₁ g * complexCircForm a₂ g)
      (stdRealGaussianPi (N * 2)) := by
  simpa only [Fin.prod_univ_two, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
    integrable_prod_complexCircForm_mul_prod_complexConjForm (p := 2) (q := 0) ![a₁, a₂] Fin.elim0

/-- The product of two conjugate complex linear forms is integrable under
`stdRealGaussianPi (N * 2)`. -/
theorem integrable_complexConjForm_mul_complexConjForm {N : ℕ} (b₁ b₂ : Fin N → ℂ) :
    Integrable (fun g ↦ complexConjForm b₁ g * complexConjForm b₂ g)
      (stdRealGaussianPi (N * 2)) := by
  simpa only [Fin.prod_univ_two, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
    integrable_prod_complexCircForm_mul_prod_complexConjForm (p := 0) (q := 2) Fin.elim0 ![b₁, b₂]

/-- The product of a circular and a conjugate complex linear form is integrable under
`stdRealGaussianPi (N * 2)`. -/
theorem integrable_complexCircForm_mul_complexConjForm {N : ℕ} (a b : Fin N → ℂ) :
    Integrable (fun g ↦ complexCircForm a g * complexConjForm b g)
      (stdRealGaussianPi (N * 2)) := by
  simpa only [Fin.prod_univ_one] using
    integrable_prod_complexCircForm_mul_prod_complexConjForm
      (p := 1) (q := 1) (fun _ ↦ a) (fun _ ↦ b)

/-- The fourth-order mixed product of two circular and two conjugate complex linear forms is
integrable under `stdRealGaussianPi (N * 2)`. -/
theorem integrable_complexCircForm_quad_mul {N : ℕ} (a₁ a₂ b₁ b₂ : Fin N → ℂ) :
    Integrable (fun g ↦ complexCircForm a₁ g * complexCircForm a₂ g *
        complexConjForm b₁ g * complexConjForm b₂ g) (stdRealGaussianPi (N * 2)) := by
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_assoc] using
    integrable_prod_complexCircForm_mul_prod_complexConjForm (p := 2) (q := 2) ![a₁, a₂] ![b₁, b₂]

/-- The expectation of any circular complex linear form under `stdRealGaussianPi (N * 2)` is `0`.
-/
theorem integral_complexCircForm {N : ℕ} (a : Fin N → ℂ) :
    ∫ g : Fin (N * 2) → ℝ, complexCircForm a g ∂(stdRealGaussianPi (N * 2)) = 0 := by
  simpa [linForm_apply, ← complexCircForm_eq_sum] using
    integral_prod_linForm_stdRealGaussianPi_of_odd (E := 0) (r := N * 2) (fun _ ↦ circRealCoeffs a)

/-- The expectation of any conjugate complex linear form under `stdRealGaussianPi (N * 2)` is `0`.
-/
theorem integral_complexConjForm {N : ℕ} (b : Fin N → ℂ) :
    ∫ g : Fin (N * 2) → ℝ, complexConjForm b g ∂(stdRealGaussianPi (N * 2)) = 0 := by
  simpa [linForm_apply, ← complexConjForm_eq_sum] using
    integral_prod_linForm_stdRealGaussianPi_of_odd (E := 0) (r := N * 2) (fun _ ↦ conjRealCoeffs b)

/-- **Circularity (vanishing pseudo-covariance)**: the expectation of the product of two circular
complex linear forms under `stdRealGaussianPi (N * 2)` is `0`. -/
theorem integral_complexCircForm_mul_complexCircForm {N : ℕ} (a₁ a₂ : Fin N → ℂ) :
    ∫ g : Fin (N * 2) → ℝ, complexCircForm a₁ g * complexCircForm a₂ g
      ∂(stdRealGaussianPi (N * 2)) = 0 := by
  simpa [Fin.prod_univ_two, ← complexCircForm_eq_sum] using
    integral_mul_prod_linForm_eq_zero_of_card_ne (r := N * 2)
      (fun i : Fin 2 ↦ circRealCoeffs (![a₁, a₂] i)) (fun j : Fin 0 ↦ Fin.elim0 j)
      (fun _ _ ↦ sum_circRealCoeffs_mul _ _) (fun j _ ↦ Fin.elim0 j)
      Finset.univ Finset.univ (by decide)

/-- **Conjugate circularity**: the expectation of the product of two conjugate complex linear
forms under `stdRealGaussianPi (N * 2)` is `0`. -/
theorem integral_complexConjForm_mul_complexConjForm {N : ℕ} (b₁ b₂ : Fin N → ℂ) :
    ∫ g : Fin (N * 2) → ℝ, complexConjForm b₁ g * complexConjForm b₂ g
      ∂(stdRealGaussianPi (N * 2)) = 0 := by
  simpa [Fin.prod_univ_two, ← complexConjForm_eq_sum] using
    integral_mul_prod_linForm_eq_zero_of_card_ne (r := N * 2)
      (fun i : Fin 0 ↦ Fin.elim0 i) (fun j : Fin 2 ↦ conjRealCoeffs (![b₁, b₂] j))
      (fun i _ ↦ Fin.elim0 i) (fun _ _ ↦ sum_conjRealCoeffs_mul _ _)
      Finset.univ Finset.univ (by decide)

/-- **Second-order complex Gaussian covariance**: the expectation of
`complexCircForm a g * complexConjForm b g` under `stdRealGaussianPi (N * 2)` equals
`∑ i, a i * b i`. -/
theorem integral_complexCircForm_mul_complexConjForm {N : ℕ} (a b : Fin N → ℂ) :
    ∫ g : Fin (N * 2) → ℝ, complexCircForm a g * complexConjForm b g
      ∂(stdRealGaussianPi (N * 2)) = ∑ i : Fin N, a i * b i := by
  let B : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ∑ i : Fin N, a i * b i
  have h := integral_mul_prod_linForm_eq_permanent (r := N * 2)
    (fun _ : Fin 1 ↦ circRealCoeffs a) (fun _ : Fin 1 ↦ conjRealCoeffs b)
    (fun _ _ ↦ sum_circRealCoeffs_mul a a) (fun _ _ ↦ sum_conjRealCoeffs_mul b b)
    B (fun _ _ ↦ (sum_circRealCoeffs_mul_conjRealCoeffs a b).symm)
    Finset.univ Finset.univ (Equiv.refl _)
  simpa [← complexCircForm_eq_sum, ← complexConjForm_eq_sum, Matrix.permanent, B] using h

/-- **Fourth-order complex Wick / Isserlis identity**: for any coefficient vectors
`a₁ a₂ b₁ b₂ : Fin N → ℂ`, the expectation of
`complexCircForm a₁ g * complexCircForm a₂ g * complexConjForm b₁ g * complexConjForm b₂ g`
under `stdRealGaussianPi (N * 2)` equals
`(∑ i, a₁ i * b₁ i) * (∑ i, a₂ i * b₂ i) + (∑ i, a₁ i * b₂ i) * (∑ i, a₂ i * b₁ i)`. -/
theorem integral_complexCircForm_quad_mul {N : ℕ} (a₁ a₂ b₁ b₂ : Fin N → ℂ) :
    ∫ g : Fin (N * 2) → ℝ,
        complexCircForm a₁ g * complexCircForm a₂ g *
          complexConjForm b₁ g * complexConjForm b₂ g
      ∂(stdRealGaussianPi (N * 2)) =
      (∑ i : Fin N, a₁ i * b₁ i) * (∑ i : Fin N, a₂ i * b₂ i) +
        (∑ i : Fin N, a₁ i * b₂ i) * (∑ i : Fin N, a₂ i * b₁ i) := by
  let A : Fin 2 → Fin N → ℂ := ![a₁, a₂]
  let C : Fin 2 → Fin N → ℂ := ![b₁, b₂]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun u v ↦ ∑ i : Fin N, A u i * C v i
  have h := integral_mul_prod_linForm_eq_permanent (r := N * 2)
    (fun u : Fin 2 ↦ circRealCoeffs (A u)) (fun v : Fin 2 ↦ conjRealCoeffs (C v))
    (fun u u' ↦ sum_circRealCoeffs_mul (A u) (A u'))
    (fun v v' ↦ sum_conjRealCoeffs_mul (C v) (C v'))
    B (fun u v ↦ (sum_circRealCoeffs_mul_conjRealCoeffs (A u) (C v)).symm)
    Finset.univ Finset.univ (Equiv.refl _)
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hperm2 : B.permanent =
      (∑ i : Fin N, a₁ i * b₁ i) * (∑ i : Fin N, a₂ i * b₂ i) +
        (∑ i : Fin N, a₁ i * b₂ i) * (∑ i : Fin N, a₂ i * b₁ i) := by
    rw [Matrix.permanent, huniv, Finset.sum_pair (by decide)]
    simp only [Fin.isValue, Equiv.Perm.coe_one, id_eq, Fin.prod_univ_two, Matrix.of_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, B, A, C, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  let e : (Finset.univ : Finset (Fin 2)) ≃ Fin 2 :=
    ⟨fun i ↦ i.1, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsub : (Matrix.of fun u : (Finset.univ : Finset (Fin 2)) ↦
      fun v : (Finset.univ : Finset (Fin 2)) ↦ B u.1 v.1).permanent = B.permanent := by
    refine Fintype.sum_bijective (Equiv.permCongr e) (Equiv.permCongr e).bijective _ _ fun σ ↦ ?_
    simp only [Matrix.of_apply]
    refine (Fintype.prod_equiv e (fun u ↦ B (σ u).1 u.1)
      (fun v ↦ B ((Equiv.permCongr e σ) v) (e.symm v).1) fun u ↦ ?_).symm
    simp [e]
  simp only [Equiv.refl_apply] at h; rw [hsub, hperm2] at h
  simpa [Fin.prod_univ_two, mul_assoc, ← complexCircForm_eq_sum, ← complexConjForm_eq_sum,
    A, C] using h

end ComplexWick

end Papers.arxiv_2209_02777

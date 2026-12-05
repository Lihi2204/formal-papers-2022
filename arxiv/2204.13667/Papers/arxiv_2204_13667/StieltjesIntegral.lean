module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, "On weak convergence of
   quasi-infinitely divisible laws", arXiv:2204.13667 (v1), https://arxiv.org/abs/2204.13667,
   DOI: https://doi.org/10.2140/pjm.2023.322.341. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2204_13667.Defs
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Lebesgue–Stieltjes Integrals, Fourier–Stieltjes Transforms, and Convergence Modes

Lebesgue–Stieltjes integration against functions in $\mathbf{V}$, Fubini swap identities,
Fourier–Stieltjes transforms (including uniqueness in $\mathbf{V}$), weak convergence
$G_n \xrightarrow{w} G$, basic convergence $G_n \Rightarrow G$, relative compactness of
distribution function sequences, and `ProbabilityMeasure` bridges for `arXiv:2204.13667v1`
(Sections 1–3).

## Main declarations

* `Papers.arxiv_2204_13667.stieltjesIntegralReal`, `Papers.arxiv_2204_13667.stieltjesIntegral`,
  `Papers.arxiv_2204_13667.stieltjesSetIntegral`,
  `Papers.arxiv_2204_13667.integral_stieltjesIntegral_swap`,
  `Papers.arxiv_2204_13667.stieltjesIntegral_stieltjesSetIntegral_swap`.
* `Papers.arxiv_2204_13667.fourierStieltjes`,
  `Papers.arxiv_2204_13667.IsRightContBVZeroAtBot.eq_of_fourierStieltjes_eq`.
* `Papers.arxiv_2204_13667.WeaklyConvergesBV`, `Papers.arxiv_2204_13667.ConvergesBasically`,
  `Papers.arxiv_2204_13667.IsRelativelyCompactCdfSeq`,
  `Papers.arxiv_2204_13667.cdfProbabilityMeasure`.

## Source correspondence

* `arXiv:2204.13667v1`, Section 1 (`\label{def_weakconv}`, `main.tex`
  lines 124–135): `WeaklyConvergesBV`, `weaklyConvergesBV_iff_tendsto_probabilityMeasure`,
  `weaklyConvergesBV_iff_forall_continuousAt_tendsto`, `weaklyConvergesBV_of_tendsto_on_dense`.
* `arXiv:2204.13667v1`, Section 2 (`main.tex` lines 151–156, 231–234, 479):
  `ConvergesBasically`, `fourierStieltjes`, `IsRightContBVZeroAtBot.eq_of_fourierStieltjes_eq`.
* `arXiv:2204.13667v1`, Section 3 (`main.tex` lines 356–357):
  `IsRelativelyCompactCdfSeq`, `WeaklyConvergesBV.isRelativelyCompactCdfSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_13667

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Lebesgue–Stieltjes integration and Fubini swap theorems -/

section StieltjesIntegral

variable {G G₁ G₂ F h h₁ h₂ : ℝ → ℝ} {φ φ₁ φ₂ : ℝ → ℂ}

/-- Real Lebesgue–Stieltjes integral `∫ h(x) dG(x)` via Jordan decomposition. -/
noncomputable def stieltjesIntegralReal (G : ℝ → ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ x, h x ∂(signedStieltjesMeasure G).toJordanDecomposition.posPart -
    ∫ x, h x ∂(signedStieltjesMeasure G).toJordanDecomposition.negPart

theorem stieltjesIntegralReal_def (G : ℝ → ℝ) (h : ℝ → ℝ) : stieltjesIntegralReal G h =
    ∫ x, h x ∂(signedStieltjesMeasure G).toJordanDecomposition.posPart -
      ∫ x, h x ∂(signedStieltjesMeasure G).toJordanDecomposition.negPart := (rfl)

/-- Complex Lebesgue–Stieltjes integral `∫ φ(x) dG(x)` via Jordan decomposition. -/
noncomputable def stieltjesIntegral (G : ℝ → ℝ) (φ : ℝ → ℂ) : ℂ :=
  ∫ x, φ x ∂(signedStieltjesMeasure G).toJordanDecomposition.posPart -
    ∫ x, φ x ∂(signedStieltjesMeasure G).toJordanDecomposition.negPart

theorem stieltjesIntegral_def (G : ℝ → ℝ) (φ : ℝ → ℂ) : stieltjesIntegral G φ =
    ∫ x, φ x ∂(signedStieltjesMeasure G).toJordanDecomposition.posPart -
      ∫ x, φ x ∂(signedStieltjesMeasure G).toJordanDecomposition.negPart := (rfl)

/-- Complex Lebesgue–Stieltjes integral `∫_A φ(x) dG(x)` restricted to `A ⊆ ℝ`. -/
noncomputable def stieltjesSetIntegral (G : ℝ → ℝ) (A : Set ℝ) (φ : ℝ → ℂ) : ℂ :=
  ∫ x in A, φ x ∂(signedStieltjesMeasure G).toJordanDecomposition.posPart -
    ∫ x in A, φ x ∂(signedStieltjesMeasure G).toJordanDecomposition.negPart

theorem stieltjesSetIntegral_def (G : ℝ → ℝ) (A : Set ℝ) (φ : ℝ → ℂ) : stieltjesSetIntegral G A φ =
    ∫ x in A, φ x ∂(signedStieltjesMeasure G).toJordanDecomposition.posPart -
      ∫ x in A, φ x ∂(signedStieltjesMeasure G).toJordanDecomposition.negPart := (rfl)

/-- Integrability against `signedStieltjesMeasure G` via its Jordan positive and negative parts. -/
theorem integrable_signedStieltjesMeasure_iff {V : Type*} [NormedAddCommGroup V] {f : ℝ → V} :
    (signedStieltjesMeasure G).Integrable f ↔
      Integrable f (signedStieltjesMeasure G).toJordanDecomposition.posPart ∧
        Integrable f (signedStieltjesMeasure G).toJordanDecomposition.negPart := by
  rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation,
    SignedMeasure.totalVariation, integrable_add_measure]

/-- Bounded `AEStronglyMeasurable` functions are integrable against `signedStieltjesMeasure G`. -/
theorem integrable_signedStieltjesMeasure_of_bound {V : Type*} [NormedAddCommGroup V] (G : ℝ → ℝ)
    {f : ℝ → V} (hf : AEStronglyMeasurable f (signedStieltjesMeasure G).variation) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C) : (signedStieltjesMeasure G).Integrable f :=
  Integrable.of_bound hf C (Eventually.of_forall hC)

/-- Continuous bounded functions on `ℝ` are integrable against `signedStieltjesMeasure G`. -/
theorem integrable_signedStieltjesMeasure_of_continuous_bounded {V : Type*} [NormedAddCommGroup V]
    (G : ℝ → ℝ) {f : ℝ → V} (hcont : Continuous f) (hbdd : Bornology.IsBounded (Set.range f)) :
    (signedStieltjesMeasure G).Integrable f := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : V)).mp hbdd
  exact integrable_signedStieltjesMeasure_of_bound G hcont.aestronglyMeasurable C fun x ↦ by
    simpa using hC (Set.mem_range_self x)

/-- Bridge from `stieltjesIntegralReal` to `VectorMeasure.integral` via scalar multiplication. -/
theorem stieltjesIntegralReal_eq_vectorMeasure_integral
    (hh : (signedStieltjesMeasure G).Integrable h) : stieltjesIntegralReal G h =
      ∫ᵛ x, h x ∂[ContinuousLinearMap.mul ℝ ℝ; signedStieltjesMeasure G] :=
  (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hh).symm

/-- Bridge from `stieltjesIntegral` to `VectorMeasure.integral` for complex integrands. -/
theorem stieltjesIntegral_eq_vectorMeasure_integral
    (hφ : (signedStieltjesMeasure G).Integrable φ) :
    stieltjesIntegral G φ = ∫ᵛ x, φ x ∂<•signedStieltjesMeasure G := by
  obtain ⟨hpos, hneg⟩ := integrable_signedStieltjesMeasure_iff.mp hφ
  conv_rhs => rw [← (signedStieltjesMeasure G).toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure,
    VectorMeasure.integral_sub_vectorMeasure (by simpa [VectorMeasure.Integrable] using hpos)
      (by simpa [VectorMeasure.Integrable] using hneg),
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
    stieltjesIntegral_def]

private lemma toJordanDecomposition_toSignedMeasure_eq (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toJordanDecomposition = ⟨μ, 0, Measure.MutuallySingular.zero_right⟩ :=
  SignedMeasure.toJordanDecomposition_eq <| by
    ext s hs; simp [JordanDecomposition.toSignedMeasure, hs]

@[simp, grind =]
theorem stieltjesIntegralReal_zero_left (h : ℝ → ℝ) :
    stieltjesIntegralReal (0 : ℝ → ℝ) h = 0 := by
  have h0 : (0 : SignedMeasure ℝ) = (0 : Measure ℝ).toSignedMeasure := by ext s hs; simp
  rw [stieltjesIntegralReal_def, signedStieltjesMeasure_zero, h0,
    toJordanDecomposition_toSignedMeasure_eq]; simp

@[simp, grind =]
theorem stieltjesIntegral_zero_left (φ : ℝ → ℂ) :
    stieltjesIntegral (0 : ℝ → ℝ) φ = 0 := by
  have h0 : (0 : SignedMeasure ℝ) = (0 : Measure ℝ).toSignedMeasure := by ext s hs; simp
  rw [stieltjesIntegral_def, signedStieltjesMeasure_zero, h0,
    toJordanDecomposition_toSignedMeasure_eq]; simp

local instance instIsProbabilityMeasureCdfToStieltjesIntegral {F : ℝ → ℝ} (hF : IsCdf F) :
    IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure

/-- Monotone specialization of `stieltjesIntegralReal` to Bochner integration. -/
theorem stieltjesIntegralReal_eq_integral_of_monotone (hG : IsRightContBVZeroAtBot G)
    (hmono : Monotone G) (h : ℝ → ℝ) :
    stieltjesIntegralReal G h = ∫ x, h x ∂(hG.toStieltjesFunction hmono).measure := by
  rw [stieltjesIntegralReal_def, signedStieltjesMeasure_eq_stieltjesMeasure_of_monotone hG hmono,
    toJordanDecomposition_toSignedMeasure_eq]; simp

/-- Monotone specialization of `stieltjesIntegral` to Bochner integration. -/
theorem stieltjesIntegral_eq_integral_of_monotone (hG : IsRightContBVZeroAtBot G)
    (hmono : Monotone G) (φ : ℝ → ℂ) :
    stieltjesIntegral G φ = ∫ x, φ x ∂(hG.toStieltjesFunction hmono).measure := by
  rw [stieltjesIntegral_def, signedStieltjesMeasure_eq_stieltjesMeasure_of_monotone hG hmono,
    toJordanDecomposition_toSignedMeasure_eq]; simp

/-- CDF specialization of `stieltjesIntegralReal` to Bochner integration. -/
theorem stieltjesIntegralReal_eq_integral_of_isCdf (hF : IsCdf F) (h : ℝ → ℝ) :
    stieltjesIntegralReal F h = ∫ x, h x ∂hF.toStieltjesFunction.measure := by
  rw [stieltjesIntegralReal_def, signedStieltjesMeasure_of_isCdf hF,
    toJordanDecomposition_toSignedMeasure_eq]; simp

/-- CDF specialization of `stieltjesIntegral` to Bochner integration. -/
theorem stieltjesIntegral_eq_integral_of_isCdf (hF : IsCdf F) (φ : ℝ → ℂ) :
    stieltjesIntegral F φ = ∫ x, φ x ∂hF.toStieltjesFunction.measure := by
  rw [stieltjesIntegral_def, signedStieltjesMeasure_of_isCdf hF,
    toJordanDecomposition_toSignedMeasure_eq]; simp

/-- Integrating against `stepCdf a` evaluates a measurable real integrand at `a`. -/
theorem stieltjesIntegralReal_stepCdf {a : ℝ} {h : ℝ → ℝ} (hh : Measurable h) :
    stieltjesIntegralReal (stepCdf a) h = h a := by
  rw [stieltjesIntegralReal_def, signedStieltjesMeasure_stepCdf,
    toJordanDecomposition_toSignedMeasure_eq]
  simp [integral_dirac' _ a hh.stronglyMeasurable]

/-- Integrating against `stepCdf a` evaluates a measurable complex integrand at `a`. -/
theorem stieltjesIntegral_stepCdf {a : ℝ} {φ : ℝ → ℂ} (hφ : Measurable φ) :
    stieltjesIntegral (stepCdf a) φ = φ a := by
  rw [stieltjesIntegral_def, signedStieltjesMeasure_stepCdf,
    toJordanDecomposition_toSignedMeasure_eq]
  simp [integral_dirac' _ a hφ.stronglyMeasurable]

/-- Compatibility of `stieltjesIntegral` with the coercion `ℝ → ℂ`. -/
theorem stieltjesIntegral_ofReal (G : ℝ → ℝ) (h : ℝ → ℝ) :
    stieltjesIntegral G (fun x ↦ (h x : ℂ)) = (stieltjesIntegralReal G h : ℂ) := by
  simp [stieltjesIntegral_def, stieltjesIntegralReal_def, integral_complex_ofReal]

/-- Integrating the complex constant `1` against `G` in `IsRightContBVZeroAtBot` gives
`(limAtTop G : ℂ)`. -/
theorem stieltjesIntegral_one (hG : IsRightContBVZeroAtBot G) :
    stieltjesIntegral G (fun _ ↦ 1) = (limAtTop G : ℂ) := by
  rw [stieltjesIntegral_def, integral_const, integral_const, Complex.real_smul, mul_one,
    Complex.real_smul, mul_one, ← Complex.ofReal_sub,
    ← (signedStieltjesMeasure G).apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ,
    signedStieltjesMeasure_univ hG]

/-- Integrating the constant `1` against `G` in `IsRightContBVZeroAtBot` gives `limAtTop G`. -/
theorem stieltjesIntegralReal_one (hG : IsRightContBVZeroAtBot G) :
    stieltjesIntegralReal G (fun _ ↦ 1) = limAtTop G :=
  Complex.ofReal_inj.mp (by simpa [← stieltjesIntegral_ofReal] using stieltjesIntegral_one hG)

/-- Real part of `stieltjesIntegral G φ` for integrable `φ`. -/
theorem re_stieltjesIntegral (hφ : (signedStieltjesMeasure G).Integrable φ) :
    (stieltjesIntegral G φ).re = stieltjesIntegralReal G (fun x ↦ (φ x).re) := by
  obtain ⟨hp, hn⟩ := integrable_signedStieltjesMeasure_iff.mp hφ
  rw [stieltjesIntegral_def, stieltjesIntegralReal_def, Complex.sub_re]
  simp only [← RCLike.re_eq_complex_re, ← integral_re hp, ← integral_re hn]

/-- Imaginary part of `stieltjesIntegral G φ` for integrable `φ`. -/
theorem im_stieltjesIntegral (hφ : (signedStieltjesMeasure G).Integrable φ) :
    (stieltjesIntegral G φ).im = stieltjesIntegralReal G (fun x ↦ (φ x).im) := by
  obtain ⟨hp, hn⟩ := integrable_signedStieltjesMeasure_iff.mp hφ
  rw [stieltjesIntegral_def, stieltjesIntegralReal_def, Complex.sub_im]
  simp only [← RCLike.im_eq_complex_im, ← integral_im hp, ← integral_im hn]

/-- Reconstruction of `stieltjesIntegral G φ` from real and imaginary parts. -/
theorem stieltjesIntegral_eq_re_add_I_mul_im (hφ : (signedStieltjesMeasure G).Integrable φ) :
    stieltjesIntegral G φ = (stieltjesIntegralReal G (fun x ↦ (φ x).re) : ℂ) +
      Complex.I * (stieltjesIntegralReal G (fun x ↦ (φ x).im) : ℂ) := by
  rw [← re_stieltjesIntegral hφ, ← im_stieltjesIntegral hφ, mul_comm Complex.I, Complex.re_add_im]

/-- Scalar homogeneity in the integrand of `stieltjesIntegralReal`. -/
theorem stieltjesIntegralReal_const_mul (G : ℝ → ℝ) (c : ℝ) (h : ℝ → ℝ) :
    stieltjesIntegralReal G (fun x ↦ c * h x) = c * stieltjesIntegralReal G h := by
  simp only [stieltjesIntegralReal_def, integral_const_mul]; ring

/-- Complex scalar homogeneity in the integrand of `stieltjesIntegral`. -/
theorem stieltjesIntegral_const_mul (G : ℝ → ℝ) (c : ℂ) (φ : ℝ → ℂ) :
    stieltjesIntegral G (fun x ↦ c * φ x) = c * stieltjesIntegral G φ := by
  simp only [stieltjesIntegral_def, integral_const_mul]; ring

/-- Additivity of `stieltjesIntegral` in the integrand. -/
theorem stieltjesIntegral_add (hφ₁ : (signedStieltjesMeasure G).Integrable φ₁)
    (hφ₂ : (signedStieltjesMeasure G).Integrable φ₂) :
    stieltjesIntegral G (φ₁ + φ₂) = stieltjesIntegral G φ₁ + stieltjesIntegral G φ₂ := by
  rcases integrable_signedStieltjesMeasure_iff.mp hφ₁ with ⟨hp₁, hn₁⟩
  rcases integrable_signedStieltjesMeasure_iff.mp hφ₂ with ⟨hp₂, hn₂⟩
  simp only [stieltjesIntegral_def, Pi.add_apply, integral_add hp₁ hp₂, integral_add hn₁ hn₂]; ring

/-- Subtractivity of `stieltjesIntegral` in the integrand. -/
theorem stieltjesIntegral_sub (hφ₁ : (signedStieltjesMeasure G).Integrable φ₁)
    (hφ₂ : (signedStieltjesMeasure G).Integrable φ₂) :
    stieltjesIntegral G (φ₁ - φ₂) = stieltjesIntegral G φ₁ - stieltjesIntegral G φ₂ := by
  rcases integrable_signedStieltjesMeasure_iff.mp hφ₁ with ⟨hp₁, hn₁⟩
  rcases integrable_signedStieltjesMeasure_iff.mp hφ₂ with ⟨hp₂, hn₂⟩
  simp only [stieltjesIntegral_def, Pi.sub_apply, integral_sub hp₁ hp₂, integral_sub hn₁ hn₂]; ring

/-- Additivity of `stieltjesIntegralReal` in the integrand. -/
theorem stieltjesIntegralReal_add (hh₁ : (signedStieltjesMeasure G).Integrable h₁)
    (hh₂ : (signedStieltjesMeasure G).Integrable h₂) :
    stieltjesIntegralReal G (h₁ + h₂) = stieltjesIntegralReal G h₁ + stieltjesIntegralReal G h₂ :=
  Complex.ofReal_inj.mp (by simpa [Pi.add_def, ← Complex.ofReal_add, stieltjesIntegral_ofReal]
    using stieltjesIntegral_add (Integrable.ofReal hh₁) (Integrable.ofReal hh₂))

/-- Subtractivity of `stieltjesIntegralReal` in the integrand. -/
theorem stieltjesIntegralReal_sub (hh₁ : (signedStieltjesMeasure G).Integrable h₁)
    (hh₂ : (signedStieltjesMeasure G).Integrable h₂) :
    stieltjesIntegralReal G (h₁ - h₂) = stieltjesIntegralReal G h₁ - stieltjesIntegralReal G h₂ :=
  Complex.ofReal_inj.mp (by simpa [Pi.sub_def, ← Complex.ofReal_sub, stieltjesIntegral_ofReal]
    using stieltjesIntegral_sub (Integrable.ofReal hh₁) (Integrable.ofReal hh₂))

/-- Subtractivity of `stieltjesSetIntegral` in the integrand. -/
theorem stieltjesSetIntegral_sub (A : Set ℝ) (hφ₁ : (signedStieltjesMeasure G).Integrable φ₁)
    (hφ₂ : (signedStieltjesMeasure G).Integrable φ₂) :
    stieltjesSetIntegral G A (φ₁ - φ₂) =
      stieltjesSetIntegral G A φ₁ - stieltjesSetIntegral G A φ₂ := by
  rcases integrable_signedStieltjesMeasure_iff.mp hφ₁ with ⟨hp₁, hn₁⟩
  rcases integrable_signedStieltjesMeasure_iff.mp hφ₂ with ⟨hp₂, hn₂⟩
  simp only [stieltjesSetIntegral_def, Pi.sub_apply,
    integral_sub hp₁.integrableOn hp₂.integrableOn, integral_sub hn₁.integrableOn hn₂.integrableOn]
  ring

/-- Additivity of `stieltjesIntegral` in the integrator `G`. -/
theorem stieltjesIntegral_add_left (h₁ : IsRightContBVZeroAtBot G₁)
    (h₂ : IsRightContBVZeroAtBot G₂) (hφ₁ : (signedStieltjesMeasure G₁).Integrable φ)
    (hφ₂ : (signedStieltjesMeasure G₂).Integrable φ) :
    stieltjesIntegral (G₁ + G₂) φ = stieltjesIntegral G₁ φ + stieltjesIntegral G₂ φ := by
  rw [stieltjesIntegral_eq_vectorMeasure_integral
      ((signedStieltjesMeasure_add h₁ h₂).symm ▸ hφ₁.add_vectorMeasure hφ₂),
    stieltjesIntegral_eq_vectorMeasure_integral hφ₁,
    stieltjesIntegral_eq_vectorMeasure_integral hφ₂, signedStieltjesMeasure_add h₁ h₂,
    VectorMeasure.integral_add_vectorMeasure hφ₁ hφ₂]

/-- Subtractivity of `stieltjesIntegral` in the integrator `G`. -/
theorem stieltjesIntegral_sub_left (h₁ : IsRightContBVZeroAtBot G₁)
    (h₂ : IsRightContBVZeroAtBot G₂) (hφ₁ : (signedStieltjesMeasure G₁).Integrable φ)
    (hφ₂ : (signedStieltjesMeasure G₂).Integrable φ) :
    stieltjesIntegral (G₁ - G₂) φ = stieltjesIntegral G₁ φ - stieltjesIntegral G₂ φ := by
  rw [stieltjesIntegral_eq_vectorMeasure_integral
      ((signedStieltjesMeasure_sub h₁ h₂).symm ▸ hφ₁.sub_vectorMeasure hφ₂),
    stieltjesIntegral_eq_vectorMeasure_integral hφ₁,
    stieltjesIntegral_eq_vectorMeasure_integral hφ₂, signedStieltjesMeasure_sub h₁ h₂,
    VectorMeasure.integral_sub_vectorMeasure hφ₁ hφ₂]

/-- Scalar homogeneity of `stieltjesIntegral` in the integrator `G`. -/
theorem stieltjesIntegral_const_mul_left (hG : IsRightContBVZeroAtBot G) (c : ℝ)
    (hφ : (signedStieltjesMeasure G).Integrable φ) :
    stieltjesIntegral (fun x ↦ c * G x) φ = (c : ℂ) * stieltjesIntegral G φ := by
  rw [stieltjesIntegral_eq_vectorMeasure_integral
      ((signedStieltjesMeasure_const_mul hG c).symm ▸ hφ.smul_vectorMeasure c),
    stieltjesIntegral_eq_vectorMeasure_integral hφ, signedStieltjesMeasure_const_mul hG c,
    VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul]

/-- Additivity of `stieltjesIntegralReal` in the integrator `G`. -/
theorem stieltjesIntegralReal_add_left (h₁ : IsRightContBVZeroAtBot G₁)
    (h₂ : IsRightContBVZeroAtBot G₂) (hh₁ : (signedStieltjesMeasure G₁).Integrable h)
    (hh₂ : (signedStieltjesMeasure G₂).Integrable h) :
    stieltjesIntegralReal (G₁ + G₂) h =
      stieltjesIntegralReal G₁ h + stieltjesIntegralReal G₂ h :=
  Complex.ofReal_inj.mp (by simpa [stieltjesIntegral_ofReal] using
    stieltjesIntegral_add_left h₁ h₂ (Integrable.ofReal hh₁) (Integrable.ofReal hh₂))

/-- Subtractivity of `stieltjesIntegralReal` in the integrator `G`. -/
theorem stieltjesIntegralReal_sub_left (h₁ : IsRightContBVZeroAtBot G₁)
    (h₂ : IsRightContBVZeroAtBot G₂) (hh₁ : (signedStieltjesMeasure G₁).Integrable h)
    (hh₂ : (signedStieltjesMeasure G₂).Integrable h) :
    stieltjesIntegralReal (G₁ - G₂) h =
      stieltjesIntegralReal G₁ h - stieltjesIntegralReal G₂ h :=
  Complex.ofReal_inj.mp (by simpa [stieltjesIntegral_ofReal] using
    stieltjesIntegral_sub_left h₁ h₂ (Integrable.ofReal hh₁) (Integrable.ofReal hh₂))

/-- Scalar homogeneity of `stieltjesIntegralReal` in the integrator `G`. -/
theorem stieltjesIntegralReal_const_mul_left (hG : IsRightContBVZeroAtBot G) (c : ℝ)
    (hh : (signedStieltjesMeasure G).Integrable h) :
    stieltjesIntegralReal (fun x ↦ c * G x) h = c * stieltjesIntegralReal G h :=
  Complex.ofReal_inj.mp (by simpa [stieltjesIntegral_ofReal] using
    stieltjesIntegral_const_mul_left hG c (Integrable.ofReal hh))

/-- Additivity of `stieltjesSetIntegral` in the integrator `G` over a measurable set `A`. -/
theorem stieltjesSetIntegral_add_left (h₁ : IsRightContBVZeroAtBot G₁)
    (h₂ : IsRightContBVZeroAtBot G₂) {A : Set ℝ} (hA : MeasurableSet A)
    (hφ₁ : (signedStieltjesMeasure G₁).Integrable φ)
    (hφ₂ : (signedStieltjesMeasure G₂).Integrable φ) :
    stieltjesSetIntegral (G₁ + G₂) A φ =
      stieltjesSetIntegral G₁ A φ + stieltjesSetIntegral G₂ A φ := by
  have hind (W : ℝ → ℝ) : stieltjesSetIntegral W A φ = stieltjesIntegral W (A.indicator φ) := by
    simp [stieltjesSetIntegral_def, stieltjesIntegral_def, integral_indicator hA]
  rw [hind, hind, hind]
  exact stieltjesIntegral_add_left h₁ h₂ (hφ₁.indicator hA) (hφ₂.indicator hA)

/-- Variation norm bound `‖∫ φ dG‖ ≤ ∫ ‖φ‖ d|μ_G|` for integrable `φ`. -/
theorem norm_stieltjesIntegral_le_variation (hφ : (signedStieltjesMeasure G).Integrable φ) :
    ‖stieltjesIntegral G φ‖ ≤ ∫ x, ‖φ x‖ ∂(signedStieltjesMeasure G).variation := by
  obtain ⟨hp, hn⟩ := integrable_signedStieltjesMeasure_iff.mp hφ
  rw [stieltjesIntegral_def, ← SignedMeasure.totalVariation_eq_variation,
    SignedMeasure.totalVariation, integral_add_measure hp.norm hn.norm]
  exact (norm_sub_le _ _).trans (add_le_add (norm_integral_le_integral_norm _)
    (norm_integral_le_integral_norm _))

/-- Uniform norm bound `‖∫ φ dG‖ ≤ C * totalVariationReal G` on `IsRightContBVZeroAtBot`. -/
theorem norm_stieltjesIntegral_le_mul_totalVariationReal (hG : IsRightContBVZeroAtBot G) {C : ℝ}
    (hC : ∀ x, ‖φ x‖ ≤ C) : ‖stieltjesIntegral G φ‖ ≤ C * totalVariationReal G := by
  rw [stieltjesIntegral_def, ← variationReal_signedStieltjesMeasure_univ hG,
    ← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation,
    measureReal_add_apply, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add
    (norm_integral_le_of_norm_le_const (Eventually.of_forall hC))
    (norm_integral_le_of_norm_le_const (Eventually.of_forall hC)))

/-- Uniform set-integral norm bound `‖∫_A φ dG‖ ≤ C * totalVariationReal G` on
`IsRightContBVZeroAtBot`. -/
theorem norm_stieltjesSetIntegral_le_mul_totalVariationReal (hG : IsRightContBVZeroAtBot G)
    {A : Set ℝ} {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ x ∈ A, ‖φ x‖ ≤ C) :
    ‖stieltjesSetIntegral G A φ‖ ≤ C * totalVariationReal G := by
  have hb (μ : Measure ℝ) [IsFiniteMeasure μ] : ‖∫ x in A, φ x ∂μ‖ ≤ C * μ.real Set.univ :=
    (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ A) hC).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)) hC₀)
  rw [stieltjesSetIntegral_def, ← variationReal_signedStieltjesMeasure_univ hG,
    ← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation,
    measureReal_add_apply, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))

/-- Fubini swap between a Bochner integral against an `SFinite` measure `ν` and
`stieltjesIntegral G`. -/
theorem integral_stieltjesIntegral_swap {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [SFinite ν] (G : ℝ → ℝ) {Φ : α → ℝ → ℂ}
    (hpos : Integrable (Function.uncurry Φ)
      (ν.prod (signedStieltjesMeasure G).toJordanDecomposition.posPart))
    (hneg : Integrable (Function.uncurry Φ)
      (ν.prod (signedStieltjesMeasure G).toJordanDecomposition.negPart)) :
    ∫ s, stieltjesIntegral G (fun x ↦ Φ s x) ∂ν =
      stieltjesIntegral G (fun x ↦ ∫ s, Φ s x ∂ν) := by
  simp only [stieltjesIntegral_def]
  let μp := (signedStieltjesMeasure G).toJordanDecomposition.posPart
  let μn := (signedStieltjesMeasure G).toJordanDecomposition.negPart
  have hp : Integrable (fun s ↦ ∫ x, Φ s x ∂μp) ν := hpos.integral_prod_left
  have hn : Integrable (fun s ↦ ∫ x, Φ s x ∂μn) ν := hneg.integral_prod_left
  rw [integral_sub hp hn, integral_integral_swap hpos, integral_integral_swap hneg]

/-- Fubini swap between `stieltjesIntegral G` and `stieltjesSetIntegral W A` for a jointly
continuous and bounded kernel `Φ : ℝ → ℝ → ℂ`. -/
theorem stieltjesIntegral_stieltjesSetIntegral_swap (G W : ℝ → ℝ) (A : Set ℝ) {Φ : ℝ → ℝ → ℂ}
    (hcont : Continuous (Function.uncurry Φ))
    (hbdd : Bornology.IsBounded (Set.range (Function.uncurry Φ))) :
    stieltjesIntegral G (fun x ↦ stieltjesSetIntegral W A (fun s ↦ Φ s x)) =
      stieltjesSetIntegral W A (fun s ↦ stieltjesIntegral G (fun x ↦ Φ s x)) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℂ)).mp hbdd
  have hp (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
      Integrable (Function.uncurry Φ) (μ₁.prod μ₂) :=
    Integrable.of_bound hcont.aestronglyMeasurable C (Eventually.of_forall fun p ↦ by
      simpa using hC (Set.mem_range_self p))
  have hi (ν : Measure ℝ) [IsFiniteMeasure ν] :
      (signedStieltjesMeasure G).Integrable (fun x ↦ ∫ s, Φ s x ∂ν) :=
    integrable_signedStieltjesMeasure_iff.mpr
      ⟨(hp ν _).integral_prod_right, (hp ν _).integral_prod_right⟩
  let νp := (signedStieltjesMeasure W).toJordanDecomposition.posPart.restrict A
  let νn := (signedStieltjesMeasure W).toJordanDecomposition.negPart.restrict A
  rw [stieltjesSetIntegral_def, integral_stieltjesIntegral_swap νp G (hp νp _) (hp νp _),
    integral_stieltjesIntegral_swap νn G (hp νn _) (hp νn _),
    ← stieltjesIntegral_sub (hi νp) (hi νn)]; rfl

end StieltjesIntegral

/-! ### Fourier–Stieltjes transform and uniqueness in $\mathbf{V}$ -/

section FourierStieltjesBasic

variable {G G₁ G₂ : ℝ → ℝ}

/-- The Fourier–Stieltjes transform `g(t) = ∫ e^{itx} dG(x)`. -/
noncomputable def fourierStieltjes (G : ℝ → ℝ) (t : ℝ) : ℂ :=
  stieltjesIntegral G (fun x ↦ Complex.exp (↑t * ↑x * Complex.I))

theorem fourierStieltjes_def (G : ℝ → ℝ) (t : ℝ) :
    fourierStieltjes G t = stieltjesIntegral G (fun x ↦ Complex.exp (↑t * ↑x * Complex.I)) :=
  (rfl)

/-- Decomposition of `fourierStieltjes G t` as the difference of characteristic functions of the
Jordan positive and negative parts of `signedStieltjesMeasure G`. -/
theorem fourierStieltjes_eq_charFun_sub (G : ℝ → ℝ) (t : ℝ) :
    fourierStieltjes G t =
      MeasureTheory.charFun (signedStieltjesMeasure G).toJordanDecomposition.posPart t -
        MeasureTheory.charFun (signedStieltjesMeasure G).toJordanDecomposition.negPart t := by
  simp [fourierStieltjes_def, stieltjesIntegral_def, charFun_apply_real]

@[simp, grind =]
theorem fourierStieltjes_zero_left (t : ℝ) : fourierStieltjes (0 : ℝ → ℝ) t = 0 := by
  simp [fourierStieltjes_def]

/-- Evaluation `fourierStieltjes G 0 = limAtTop G` for `G` in `IsRightContBVZeroAtBot`. -/
theorem fourierStieltjes_zero (hG : IsRightContBVZeroAtBot G) :
    fourierStieltjes G 0 = (limAtTop G : ℂ) := by
  simpa [fourierStieltjes_def] using stieltjesIntegral_one hG

/-- Evaluation `fourierStieltjes (stepCdf a) t = exp (t * a * I)`. -/
@[simp, grind =]
theorem fourierStieltjes_stepCdf (a t : ℝ) :
    fourierStieltjes (stepCdf a) t = Complex.exp (↑t * ↑a * Complex.I) :=
  stieltjesIntegral_stepCdf (Continuous.measurable (by fun_prop))

/-- Continuity of `fourierStieltjes G` on `ℝ` for every `G : ℝ → ℝ`. -/
@[fun_prop]
theorem continuous_fourierStieltjes (G : ℝ → ℝ) : Continuous (fourierStieltjes G) := by
  rw [show fourierStieltjes G = fun t ↦
      MeasureTheory.charFun (signedStieltjesMeasure G).toJordanDecomposition.posPart t -
        MeasureTheory.charFun (signedStieltjesMeasure G).toJordanDecomposition.negPart t
    from funext (fourierStieltjes_eq_charFun_sub G)]
  exact (MeasureTheory.continuous_charFun).sub (MeasureTheory.continuous_charFun)

/-- Uniform bound `‖fourierStieltjes G t‖ ≤ totalVariationReal G` on `IsRightContBVZeroAtBot`. -/
theorem norm_fourierStieltjes_le_totalVariationReal (hG : IsRightContBVZeroAtBot G) (t : ℝ) :
    ‖fourierStieltjes G t‖ ≤ totalVariationReal G := by
  rw [fourierStieltjes_def]
  simpa [one_mul] using norm_stieltjesIntegral_le_mul_totalVariationReal hG (C := 1) fun x ↦ by
    simpa [Complex.ofReal_mul] using (Complex.norm_exp_ofReal_mul_I (t * x)).le

private lemma integrable_exp_fourier (G : ℝ → ℝ) (t : ℝ) :
    (signedStieltjesMeasure G).Integrable (fun x : ℝ ↦ Complex.exp (↑t * ↑x * Complex.I)) :=
  integrable_signedStieltjesMeasure_of_bound G (Continuous.aestronglyMeasurable (by fun_prop)) 1
    fun x ↦ by simpa [Complex.ofReal_mul] using (Complex.norm_exp_ofReal_mul_I (t * x)).le

/-- Additivity of `fourierStieltjes` on `IsRightContBVZeroAtBot`. -/
theorem fourierStieltjes_add (h₁ : IsRightContBVZeroAtBot G₁) (h₂ : IsRightContBVZeroAtBot G₂)
    (t : ℝ) : fourierStieltjes (G₁ + G₂) t = fourierStieltjes G₁ t + fourierStieltjes G₂ t :=
  stieltjesIntegral_add_left h₁ h₂ (integrable_exp_fourier G₁ t) (integrable_exp_fourier G₂ t)

/-- Subtractivity of `fourierStieltjes` on `IsRightContBVZeroAtBot`. -/
theorem fourierStieltjes_sub (h₁ : IsRightContBVZeroAtBot G₁) (h₂ : IsRightContBVZeroAtBot G₂)
    (t : ℝ) : fourierStieltjes (G₁ - G₂) t = fourierStieltjes G₁ t - fourierStieltjes G₂ t :=
  stieltjesIntegral_sub_left h₁ h₂ (integrable_exp_fourier G₁ t) (integrable_exp_fourier G₂ t)

/-- Scalar homogeneity of `fourierStieltjes` on `IsRightContBVZeroAtBot`. -/
theorem fourierStieltjes_const_mul (hG : IsRightContBVZeroAtBot G) (c t : ℝ) :
    fourierStieltjes (fun x ↦ c * G x) t = (c : ℂ) * fourierStieltjes G t :=
  stieltjesIntegral_const_mul_left hG c (integrable_exp_fourier G t)

/-- Uniqueness of the Fourier–Stieltjes transform in $\mathbf{V}$: if two
functions in `IsRightContBVZeroAtBot` have identical Fourier–Stieltjes transforms everywhere on
`ℝ`, they are equal. -/
theorem IsRightContBVZeroAtBot.eq_of_fourierStieltjes_eq (h₁ : IsRightContBVZeroAtBot G₁)
    (h₂ : IsRightContBVZeroAtBot G₂) (h : ∀ t : ℝ, fourierStieltjes G₁ t = fourierStieltjes G₂ t) :
    G₁ = G₂ := by
  let μ₁p := (signedStieltjesMeasure G₁).toJordanDecomposition.posPart
  let μ₁n := (signedStieltjesMeasure G₁).toJordanDecomposition.negPart
  let μ₂p := (signedStieltjesMeasure G₂).toJordanDecomposition.posPart
  let μ₂n := (signedStieltjesMeasure G₂).toJordanDecomposition.negPart
  have hchar_add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : ℝ) :
      MeasureTheory.charFun (μ + ν) t = MeasureTheory.charFun μ t + MeasureTheory.charFun ν t := by
    have hint (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
        Integrable (fun x : ℝ ↦ Complex.exp (↑t * ↑x * Complex.I)) ρ :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
        (Eventually.of_forall fun x ↦ by
          simpa [Complex.ofReal_mul] using (Complex.norm_exp_ofReal_mul_I (t * x)).le)
    simp [charFun_apply_real, integral_add_measure (hint μ) (hint ν)]
  have heq_meas : μ₁p + μ₂n = μ₂p + μ₁n := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have ht := h t
    rw [fourierStieltjes_eq_charFun_sub, fourierStieltjes_eq_charFun_sub] at ht
    rw [hchar_add, hchar_add]; linear_combination ht
  funext x
  rw [← signedStieltjesMeasure_Iic h₁ x, ← signedStieltjesMeasure_Iic h₂ x,
    (signedStieltjesMeasure G₁).apply_eq_posPart_real_sub_negPart_real measurableSet_Iic,
    (signedStieltjesMeasure G₂).apply_eq_posPart_real_sub_negPart_real measurableSet_Iic]
  have hadd_real (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      (μ + ν).real (Set.Iic x) = μ.real (Set.Iic x) + ν.real (Set.Iic x) := by
    simp [measureReal_def, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have hx : (μ₁p + μ₂n).real (Set.Iic x) = (μ₂p + μ₁n).real (Set.Iic x) :=
    congr_arg (fun ρ : Measure ℝ ↦ ρ.real (Set.Iic x)) heq_meas
  rw [hadd_real, hadd_real] at hx; linarith

end FourierStieltjesBasic

/-! ### Weak convergence, basic convergence, relative compactness, and CDF bridges -/

section Convergence

variable {G_seq F_seq : ℕ → ℝ → ℝ} {G F : ℝ → ℝ}

/-- Weak convergence `G_seq xrightarrow{w} G` in $\mathbf{V}$ against bounded continuous real test
functions. -/
def WeaklyConvergesBV (G_seq : ℕ → ℝ → ℝ) (G : ℝ → ℝ) : Prop :=
  (∀ n, IsRightContBVZeroAtBot (G_seq n)) ∧ IsRightContBVZeroAtBot G ∧
    ∀ h : ℝ → ℝ, Continuous h → Bornology.IsBounded (Set.range h) →
      Filter.Tendsto (fun n ↦ stieltjesIntegralReal (G_seq n) h) Filter.atTop
        (nhds (stieltjesIntegralReal G h))

theorem weaklyConvergesBV_def (G_seq : ℕ → ℝ → ℝ) (G : ℝ → ℝ) :
    WeaklyConvergesBV G_seq G ↔
      (∀ n, IsRightContBVZeroAtBot (G_seq n)) ∧ IsRightContBVZeroAtBot G ∧
        ∀ h : ℝ → ℝ, Continuous h → Bornology.IsBounded (Set.range h) →
          Filter.Tendsto (fun n ↦ stieltjesIntegralReal (G_seq n) h) Filter.atTop
            (nhds (stieltjesIntegralReal G h)) := Iff.rfl

/-- Characterization of `WeaklyConvergesBV` via bounded continuous complex test functions. -/
theorem weaklyConvergesBV_iff_complex :
    WeaklyConvergesBV G_seq G ↔
      (∀ n, IsRightContBVZeroAtBot (G_seq n)) ∧ IsRightContBVZeroAtBot G ∧
        ∀ φ : ℝ → ℂ, Continuous φ → Bornology.IsBounded (Set.range φ) →
          Filter.Tendsto (fun n ↦ stieltjesIntegral (G_seq n) φ) Filter.atTop
            (nhds (stieltjesIntegral G φ)) := by
  refine ⟨fun ⟨hGn, hG, hw⟩ ↦ ⟨hGn, hG, fun φ hφ_cont hφ_bdd ↦ ?_⟩,
    fun ⟨hGn, hG, hw⟩ ↦ ⟨hGn, hG, fun h hh_cont hh_bdd ↦ ?_⟩⟩
  · have hre := (Complex.continuous_ofReal.tendsto _).comp
      (hw _ (Complex.continuous_re.comp hφ_cont)
        (Set.range_comp Complex.reCLM φ ▸ Complex.reCLM.lipschitzWith.isBounded_image hφ_bdd))
    have him := ((Complex.continuous_ofReal.tendsto _).comp
      (hw _ (Complex.continuous_im.comp hφ_cont)
        (Set.range_comp Complex.imCLM φ ▸
          Complex.imCLM.lipschitzWith.isBounded_image hφ_bdd))).const_mul Complex.I
    simpa only [Function.comp_def, ← stieltjesIntegral_eq_re_add_I_mul_im
      (integrable_signedStieltjesMeasure_of_continuous_bounded _ hφ_cont hφ_bdd)] using hre.add him
  · have hc := (Complex.continuous_re.tendsto _).comp
      (hw (fun x ↦ (h x : ℂ)) (Complex.continuous_ofReal.comp hh_cont)
        (Set.range_comp Complex.ofRealCLM h ▸
          Complex.ofRealCLM.lipschitzWith.isBounded_image hh_bdd))
    simpa only [Function.comp_def, stieltjesIntegral_ofReal, Complex.ofReal_re] using hc

/-- Characterization of `WeaklyConvergesBV` via bundled `BoundedContinuousFunction` (`ℝ →ᵇ ℝ`). -/
theorem weaklyConvergesBV_iff_bcf :
    WeaklyConvergesBV G_seq G ↔
      (∀ n, IsRightContBVZeroAtBot (G_seq n)) ∧ IsRightContBVZeroAtBot G ∧
        ∀ f : ℝ →ᵇ ℝ, Filter.Tendsto (fun n ↦ stieltjesIntegralReal (G_seq n) f) Filter.atTop
          (nhds (stieltjesIntegralReal G f)) := by
  refine ⟨fun ⟨hGn, hG, hw⟩ ↦ ⟨hGn, hG, fun f ↦ hw f f.continuous f.isBounded_range⟩, ?_⟩
  rintro ⟨hGn, hG, hw⟩; refine ⟨hGn, hG, fun h hh_cont hh_bdd ↦ ?_⟩
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hh_bdd
  exact hw (BoundedContinuousFunction.ofNormedAddCommGroup h hh_cont C fun x ↦ by
    simpa using hC (Set.mem_range_self x))

/-- Subsequence stability of `WeaklyConvergesBV`. -/
theorem WeaklyConvergesBV.subseq (h : WeaklyConvergesBV G_seq G) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    WeaklyConvergesBV (fun k ↦ G_seq (φ k)) G :=
  ⟨fun k ↦ h.1 (φ k), h.2.1, fun f hf hfb ↦ (h.2.2 f hf hfb).comp hφ.tendsto_atTop⟩

/-- Weak convergence in $\mathbf{V}$ implies pointwise convergence of Fourier–Stieltjes transforms.
-/
theorem WeaklyConvergesBV.tendsto_fourierStieltjes (h : WeaklyConvergesBV G_seq G) (t : ℝ) :
    Filter.Tendsto (fun n ↦ fourierStieltjes (G_seq n) t) Filter.atTop
      (nhds (fourierStieltjes G t)) := by
  refine (weaklyConvergesBV_iff_complex.mp h).2.2 _ (by fun_prop) ?_
  refine Metric.isBounded_iff_subset_closedBall (c := (0 : ℂ)).mpr ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa [Complex.ofReal_mul] using (Complex.norm_exp_ofReal_mul_I (t * x)).le

/-- Weak convergence in $\mathbf{V}$ implies convergence of the `+∞` limits `limAtTop`. -/
theorem WeaklyConvergesBV.tendsto_limAtTop (h : WeaklyConvergesBV G_seq G) :
    Filter.Tendsto (fun n ↦ limAtTop (G_seq n)) Filter.atTop (nhds (limAtTop G)) := by
  have hb : Bornology.IsBounded (Set.range fun _ : ℝ ↦ (1 : ℝ)) :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mpr ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩
  simpa only [fun n ↦ stieltjesIntegralReal_one (h.1 n), stieltjesIntegralReal_one h.2.1] using
    h.2.2 (fun _ ↦ 1) continuous_const hb

/-- Khartov's basic convergence `G_seq ⇒ G` in $\mathbf{V}$: every subsequence admits a further
subsequence whose increments converge outside an at most countable set. -/
def ConvergesBasically (G_seq : ℕ → ℝ → ℝ) (G : ℝ → ℝ) : Prop :=
  (∀ n, IsRightContBVZeroAtBot (G_seq n)) ∧ IsRightContBVZeroAtBot G ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ D : Set ℝ, D.Countable ∧
      ∀ x₁ ∉ D, ∀ x₂ ∉ D, Filter.Tendsto (fun k ↦ G_seq (φ (ψ k)) x₂ - G_seq (φ (ψ k)) x₁)
        Filter.atTop (nhds (G x₂ - G x₁))

theorem convergesBasically_def (G_seq : ℕ → ℝ → ℝ) (G : ℝ → ℝ) :
    ConvergesBasically G_seq G ↔
      (∀ n, IsRightContBVZeroAtBot (G_seq n)) ∧ IsRightContBVZeroAtBot G ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ D : Set ℝ, D.Countable ∧
          ∀ x₁ ∉ D, ∀ x₂ ∉ D, Filter.Tendsto (fun k ↦ G_seq (φ (ψ k)) x₂ - G_seq (φ (ψ k)) x₁)
            Filter.atTop (nhds (G x₂ - G x₁)) := Iff.rfl

/-- Subsequence stability of `ConvergesBasically`. -/
theorem ConvergesBasically.subseq (h : ConvergesBasically G_seq G) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : ConvergesBasically (fun k ↦ G_seq (φ k)) G :=
  ⟨fun k ↦ h.1 (φ k), h.2.1, fun θ hθ ↦ h.2.2 (φ ∘ θ) (hφ.comp hθ)⟩

/-- Uniqueness of basic limits in $\mathbf{V}$: if `G_seq ⇒ G₁` and
`G_seq ⇒ G₂`, then `G₁ = G₂`. -/
theorem ConvergesBasically.unique {G₁ G₂ : ℝ → ℝ} (h₁ : ConvergesBasically G_seq G₁)
    (h₂ : ConvergesBasically G_seq G₂) : G₁ = G₂ := by
  obtain ⟨ψ₁, hψ₁, D₁, hD₁, hlim₁⟩ := h₁.2.2 id strictMono_id
  obtain ⟨ψ₂, hψ₂, D₂, hD₂, hlim₂⟩ := h₂.2.2 ψ₁ hψ₁
  have hD : (D₁ ∪ D₂).Countable := hD₁.union hD₂
  have hdiff : ∀ x₁ ∉ D₁ ∪ D₂, ∀ x₂ ∉ D₁ ∪ D₂, G₁ x₂ - G₁ x₁ = G₂ x₂ - G₂ x₁ :=
    fun x₁ hx₁ x₂ hx₂ ↦ tendsto_nhds_unique
      ((hlim₁ x₁ (fun h ↦ hx₁ (Or.inl h)) x₂ (fun h ↦ hx₂ (Or.inl h))).comp hψ₂.tendsto_atTop)
      (hlim₂ x₁ (fun h ↦ hx₁ (Or.inr h)) x₂ (fun h ↦ hx₂ (Or.inr h)))
  refine h₁.2.1.eq_of_countable_compl h₂.2.1 hD fun x₂ hx₂ ↦ ?_
  have hne : (Filter.atBot ⊓ Filter.principal (D₁ ∪ D₂)ᶜ).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    obtain ⟨B, hB⟩ := Filter.mem_atBot_sets.mp hU
    have hopen : IsOpen (Set.Iio B) := isOpen_Iio
    obtain ⟨y, hyI, hyD⟩ := (Set.Countable.dense_compl ℝ hD).inter_open_nonempty
      (Set.Iio B) hopen ⟨B - 1, Set.mem_Iio.mpr (by linarith)⟩
    exact ⟨y, hB y (le_of_lt hyI), hyD⟩
  have ht₁ : Tendsto (fun x₁ ↦ G₁ x₂ - G₁ x₁)
      (Filter.atBot ⊓ Filter.principal (D₁ ∪ D₂)ᶜ) (nhds (G₁ x₂ - 0)) :=
    (tendsto_const_nhds.sub h₁.2.1.3).mono_left inf_le_left
  have ht₂ : Tendsto (fun x₁ ↦ G₂ x₂ - G₂ x₁)
      (Filter.atBot ⊓ Filter.principal (D₁ ∪ D₂)ᶜ) (nhds (G₂ x₂ - 0)) :=
    (tendsto_const_nhds.sub h₂.2.1.3).mono_left inf_le_left
  have heq : (fun x₁ ↦ G₁ x₂ - G₁ x₁) =ᶠ[Filter.atBot ⊓ Filter.principal (D₁ ∪ D₂)ᶜ]
      (fun x₁ ↦ G₂ x₂ - G₂ x₁) :=
    Filter.eventually_inf_principal.mpr (Eventually.of_forall fun x₁ hx₁ ↦ hdiff x₁ hx₁ x₂ hx₂)
  linarith [tendsto_nhds_unique (ht₁.congr' heq) ht₂]

/-- Relative compactness of a sequence of cumulative distribution functions under weak
convergence. -/
def IsRelativelyCompactCdfSeq (F_seq : ℕ → ℝ → ℝ) : Prop :=
  (∀ n, IsCdf (F_seq n)) ∧ ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∃ F : ℝ → ℝ, IsCdf F ∧ WeaklyConvergesBV (fun k ↦ F_seq (φ (ψ k))) F

theorem isRelativelyCompactCdfSeq_def (F_seq : ℕ → ℝ → ℝ) :
    IsRelativelyCompactCdfSeq F_seq ↔
      (∀ n, IsCdf (F_seq n)) ∧ ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ F : ℝ → ℝ, IsCdf F ∧ WeaklyConvergesBV (fun k ↦ F_seq (φ (ψ k))) F := Iff.rfl

/-- Every weakly convergent sequence of cumulative distribution functions is relatively compact. -/
theorem WeaklyConvergesBV.isRelativelyCompactCdfSeq (hFn : ∀ n, IsCdf (F_seq n)) (hF : IsCdf F)
    (hw : WeaklyConvergesBV F_seq F) : IsRelativelyCompactCdfSeq F_seq :=
  ⟨hFn, fun _ hφ ↦ ⟨id, strictMono_id, F, hF, hw.subseq hφ⟩⟩

/-- Bundled `ProbabilityMeasure ℝ` induced by `hF : IsCdf F`. -/
noncomputable def cdfProbabilityMeasure {F : ℝ → ℝ} (hF : IsCdf F) :
    MeasureTheory.ProbabilityMeasure ℝ :=
  ⟨hF.toStieltjesFunction.measure, hF.isProbabilityMeasure_measure⟩

theorem cdfProbabilityMeasure_def {F : ℝ → ℝ} (hF : IsCdf F) : cdfProbabilityMeasure hF =
    ⟨hF.toStieltjesFunction.measure, hF.isProbabilityMeasure_measure⟩ := (rfl)

@[simp, grind =]
theorem coe_cdfProbabilityMeasure {F : ℝ → ℝ} (hF : IsCdf F) :
    (cdfProbabilityMeasure hF : Measure ℝ) = hF.toStieltjesFunction.measure := (rfl)

/-- Equivalence between `WeaklyConvergesBV F_seq F` and weak convergence in `ProbabilityMeasure ℝ`.
-/
theorem weaklyConvergesBV_iff_tendsto_probabilityMeasure (hFn : ∀ n, IsCdf (F_seq n))
    (hF : IsCdf F) : WeaklyConvergesBV F_seq F ↔
      Filter.Tendsto (fun n ↦ cdfProbabilityMeasure (hFn n)) Filter.atTop
        (nhds (cdfProbabilityMeasure hF)) := by
  rw [weaklyConvergesBV_iff_bcf, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  simp only [isRightContBVZeroAtBot_of_isCdf (hFn _), forall_const,
    isRightContBVZeroAtBot_of_isCdf hF, true_and,
    stieltjesIntegralReal_eq_integral_of_isCdf, coe_cdfProbabilityMeasure]

/-- Helly–Bray characterization of `WeaklyConvergesBV` for cumulative distribution functions via
continuity points of `F`. -/
theorem weaklyConvergesBV_iff_forall_continuousAt_tendsto (hFn : ∀ n, IsCdf (F_seq n))
    (hF : IsCdf F) : WeaklyConvergesBV F_seq F ↔
      ∀ x : ℝ, ContinuousAt F x → Filter.Tendsto (fun n ↦ F_seq n x) Filter.atTop (nhds (F x)) := by
  rw [weaklyConvergesBV_iff_tendsto_probabilityMeasure hFn hF,
    ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf]
  simp only [coe_cdfProbabilityMeasure, IsCdf.cdf_measure]

/-- Pointwise convergence of cumulative distribution functions on a dense set implies
`WeaklyConvergesBV F_seq F`. -/
theorem weaklyConvergesBV_of_tendsto_on_dense (hFn : ∀ n, IsCdf (F_seq n)) (hF : IsCdf F)
    {S : Set ℝ} (hS : Dense S)
    (hlim : ∀ x ∈ S, Filter.Tendsto (fun n ↦ F_seq n x) Filter.atTop (nhds (F x))) :
    WeaklyConvergesBV F_seq F := by
  rw [weaklyConvergesBV_iff_tendsto_probabilityMeasure hFn hF]
  refine ProbabilityMeasure.tendsto_of_tendsto_cdf_of_dense hS fun x hx ↦ ?_
  simpa only [coe_cdfProbabilityMeasure, IsCdf.cdf_measure] using hlim x hx

/-- Subsequence-of-subsequence criterion for `WeaklyConvergesBV` of cumulative distribution
functions. -/
theorem weaklyConvergesBV_of_subseq_of_subseq (hFn : ∀ n, IsCdf (F_seq n)) (hF : IsCdf F)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      WeaklyConvergesBV (fun k ↦ F_seq (φ (ψ k))) F) :
    WeaklyConvergesBV F_seq F := by
  rw [weaklyConvergesBV_iff_tendsto_probabilityMeasure hFn hF]
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨θ, _, hnsθ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, _, hw⟩ := hsub (ns ∘ θ) hnsθ
  exact ⟨θ ∘ ψ,
    (weaklyConvergesBV_iff_tendsto_probabilityMeasure (fun k ↦ hFn (ns (θ (ψ k)))) hF).mp hw⟩

end Convergence

end Papers.arxiv_2204_13667

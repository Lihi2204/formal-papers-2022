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

public import PaperLib.Probability.Distributions.CircularGaussian
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Papers.arxiv_2204_13241.Defs

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Complex Gaussian Speckle Statistics and Siegert Relations

This module formalizes Gaussian fourth-moment identities, circularly symmetric complex Gaussian
electric-field processes, and single-mode / $M$-mode Siegert relations in
`namespace Papers.arxiv_2204_13241` from `XPCS_paper.tex`:

1. **Gaussian fourth-moment Isserlis identities**: real and complex bivariate Wick/Isserlis
   fourth-moment formulas on `ProbabilityTheory.HasGaussianLaw`.
2. **Circularly symmetric complex Gaussian processes and Siegert relations**:
   `IsCircularComplexGaussianProcess`, vanishing pseudo-covariance, marginal law identification
   with `ProbabilityTheory.circularComplexGaussianMeasure`, and single-mode and $M$-mode Siegert
   relations (`incoherentModeIntensity`, optical contrast `β₀ = 1 / M`).
-/

public section

namespace Papers.arxiv_2204_13241

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ComplexOrder NNReal ENNReal Topology

/-! ### 1. Gaussian 4th-Moment and Isserlis Identities -/

section GaussianMoments

/-- The second raw moment of `ProbabilityTheory.gaussianReal 0 v` equals `(v : ℝ)`. -/
@[simp]
theorem integral_sq_gaussianReal_zero (v : NNReal) :
    ∫ x, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 v) = (v : ℝ) := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v

/-- The fourth raw moment of `ProbabilityTheory.gaussianReal 0 v` equals `3 * (v : ℝ) ^ 2`. -/
@[simp]
theorem integral_pow_four_gaussianReal_zero (v : NNReal) :
    ∫ x, x ^ 4 ∂(ProbabilityTheory.gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v

private lemma integrable_pow_four_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X P) :
    Integrable (fun ω ↦ (X ω) ^ 4) P := by
  have hint := (hX.memLp (by simp : (4 : ℝ≥0∞) ≠ ⊤)).integrable_norm_pow (by decide : (4 : ℕ) ≠ 0)
  refine hint.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs]
  calc |X ω| ^ 4 = (|X ω| ^ 2) ^ 2 := by ring
    _ = ((X ω) ^ 2) ^ 2 := by rw [sq_abs]
    _ = (X ω) ^ 4 := by ring

private lemma integral_pow_four_of_hasGaussianLaw_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X P) (hX₀ : ∫ ω, X ω ∂P = 0) :
    ∫ ω, (X ω) ^ 4 ∂P = 3 * (∫ ω, (X ω) ^ 2 ∂P) ^ 2 := by
  have hmap := hX.map_eq_gaussianReal
  rw [hX₀] at hmap
  have hsq : ∫ ω, (X ω) ^ 2 ∂P = (Var[X; P].toNNReal : ℝ) := by
    rw [← integral_map hX.aemeasurable (f := fun x : ℝ ↦ x ^ 2) (by fun_prop),
      hmap, integral_sq_gaussianReal_zero]
  have hfour : ∫ ω, (X ω) ^ 4 ∂P = 3 * (Var[X; P].toNNReal : ℝ) ^ 2 := by
    rw [← integral_map hX.aemeasurable (f := fun x : ℝ ↦ x ^ 4) (by fun_prop),
      hmap, integral_pow_four_gaussianReal_zero]
  rw [hfour, hsq]

private lemma integral_add_pm_sq_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A B : Ω → ℝ} (hAB : HasGaussianLaw (fun ω ↦ (A ω, B ω)) P) :
    (∫ ω, (A ω + B ω) ^ 2 ∂P =
      (∫ ω, (A ω) ^ 2 ∂P) + 2 * (∫ ω, A ω * B ω ∂P) + ∫ ω, (B ω) ^ 2 ∂P) ∧
    (∫ ω, (A ω - B ω) ^ 2 ∂P =
      (∫ ω, (A ω) ^ 2 ∂P) - 2 * (∫ ω, A ω * B ω ∂P) + ∫ ω, (B ω) ^ 2 ∂P) := by
  have hA2 : Integrable (fun ω ↦ (A ω) ^ 2) P := hAB.fst.memLp_two.integrable_sq
  have hB2 : Integrable (fun ω ↦ (B ω) ^ 2) P := hAB.snd.memLp_two.integrable_sq
  have hABm : Integrable (fun ω ↦ A ω * B ω) P := hAB.fst.memLp_two.integrable_mul hAB.snd.memLp_two
  have h1 : Integrable (fun ω ↦ (A ω) ^ 2 + 2 * (A ω * B ω)) P := hA2.add (hABm.const_mul 2)
  have h2 : Integrable (fun ω ↦ (A ω) ^ 2 - 2 * (A ω * B ω)) P := hA2.sub (hABm.const_mul 2)
  constructor
  · have hexp : (fun ω ↦ (A ω + B ω) ^ 2) =
        fun ω ↦ ((A ω) ^ 2 + 2 * (A ω * B ω)) + (B ω) ^ 2 := by ext ω; ring
    rw [hexp, integral_add h1 hB2, integral_add hA2 (hABm.const_mul 2), integral_const_mul]
  · have hexp : (fun ω ↦ (A ω - B ω) ^ 2) =
        fun ω ↦ ((A ω) ^ 2 - 2 * (A ω * B ω)) + (B ω) ^ 2 := by ext ω; ring
    rw [hexp, integral_add h2 hB2, integral_sub hA2 (hABm.const_mul 2), integral_const_mul]

/-- **Real Bivariate Fourth-Moment Isserlis Identity**: for a centered bivariate real Gaussian
pair `(A, B)` under `P`, `𝔼[A² B²] = 𝔼[A²] 𝔼[B²] + 2 (𝔼[A B])²`. -/
theorem integral_sq_mul_sq_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A B : Ω → ℝ}
    (hAB : HasGaussianLaw (fun ω ↦ (A ω, B ω)) P)
    (hA : ∫ ω, A ω ∂P = 0) (hB : ∫ ω, B ω ∂P = 0) :
    ∫ ω, (A ω) ^ 2 * (B ω) ^ 2 ∂P =
      (∫ ω, (A ω) ^ 2 ∂P) * (∫ ω, (B ω) ^ 2 ∂P) + 2 * (∫ ω, A ω * B ω ∂P) ^ 2 := by
  have hAg := hAB.fst
  have hBg := hAB.snd
  have hAddg := hAB.fun_add
  have hSubg := hAB.fun_sub
  have hAdd₀ : ∫ ω, (A ω + B ω) ∂P = 0 := by
    rw [integral_add hAg.integrable hBg.integrable, hA, hB, add_zero]
  have hSub₀ : ∫ ω, (A ω - B ω) ∂P = 0 := by
    rw [integral_sub hAg.integrable hBg.integrable, hA, hB, sub_zero]
  have hintA4 := integrable_pow_four_of_hasGaussianLaw hAg
  have hintB4 := integrable_pow_four_of_hasGaussianLaw hBg
  have hintAdd4 := integrable_pow_four_of_hasGaussianLaw hAddg
  have hintSub4 := integrable_pow_four_of_hasGaussianLaw hSubg
  have hintL : Integrable (fun ω ↦ (A ω + B ω) ^ 4 + (A ω - B ω) ^ 4) P :=
    hintAdd4.add hintSub4
  have hintR : Integrable (fun ω ↦ 2 * (A ω) ^ 4 + 2 * (B ω) ^ 4) P :=
    (hintA4.const_mul 2).add (hintB4.const_mul 2)
  have hpol : (fun ω ↦ (A ω) ^ 2 * (B ω) ^ 2) =
      fun ω ↦ (1 / 12 : ℝ) * (((A ω + B ω) ^ 4 + (A ω - B ω) ^ 4) -
        (2 * (A ω) ^ 4 + 2 * (B ω) ^ 4)) := by ext ω; ring
  rw [hpol, integral_const_mul, integral_sub hintL hintR,
    integral_add hintAdd4 hintSub4, integral_add (hintA4.const_mul 2) (hintB4.const_mul 2),
    integral_const_mul, integral_const_mul,
    integral_pow_four_of_hasGaussianLaw_zero hAddg hAdd₀,
    integral_pow_four_of_hasGaussianLaw_zero hSubg hSub₀,
    integral_pow_four_of_hasGaussianLaw_zero hAg hA,
    integral_pow_four_of_hasGaussianLaw_zero hBg hB,
    (integral_add_pm_sq_of_hasGaussianLaw hAB).1,
    (integral_add_pm_sq_of_hasGaussianLaw hAB).2]
  ring

private lemma integrable_sq_mul_sq_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A B : Ω → ℝ} (hAB : HasGaussianLaw (fun ω ↦ (A ω, B ω)) P) :
    Integrable (fun ω ↦ (A ω) ^ 2 * (B ω) ^ 2) P := by
  have hpol : (fun ω ↦ (A ω) ^ 2 * (B ω) ^ 2) =
      fun ω ↦ (1 / 12 : ℝ) * (((A ω + B ω) ^ 4 + (A ω - B ω) ^ 4) -
        (2 * (A ω) ^ 4 + 2 * (B ω) ^ 4)) := by ext ω; ring
  rw [hpol]
  exact (((integrable_pow_four_of_hasGaussianLaw hAB.fun_add).add
    (integrable_pow_four_of_hasGaussianLaw hAB.fun_sub)).sub
    (((integrable_pow_four_of_hasGaussianLaw hAB.fst).const_mul 2).add
      ((integrable_pow_four_of_hasGaussianLaw hAB.snd).const_mul 2))).const_mul _

private lemma integrable_norm_sq_of_hasGaussianLaw_complex {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℂ} (hZ : HasGaussianLaw Z P) :
    Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P :=
  hZ.memLp_two.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)

private lemma integrable_norm_sq_mul_norm_sq_of_hasGaussianLaw_complex {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z₁ Z₂ : Ω → ℂ}
    (hZ : HasGaussianLaw (fun ω ↦ (Z₁ ω, Z₂ ω)) P) :
    Integrable (fun ω ↦ ‖Z₁ ω‖ ^ 2 * ‖Z₂ ω‖ ^ 2) P := by
  let LX₁ := Complex.reCLM.comp (.fst ℝ ℂ ℂ)
  let LY₁ := Complex.imCLM.comp (.fst ℝ ℂ ℂ)
  let LX₂ := Complex.reCLM.comp (.snd ℝ ℂ ℂ)
  let LY₂ := Complex.imCLM.comp (.snd ℝ ℂ ℂ)
  have hi := ((integrable_sq_mul_sq_of_hasGaussianLaw (hZ.map_fun (LX₁.prod LX₂))).add
    (integrable_sq_mul_sq_of_hasGaussianLaw (hZ.map_fun (LX₁.prod LY₂)))).add
    ((integrable_sq_mul_sq_of_hasGaussianLaw (hZ.map_fun (LY₁.prod LX₂))).add
    (integrable_sq_mul_sq_of_hasGaussianLaw (hZ.map_fun (LY₁.prod LY₂))))
  refine hi.congr (ae_of_all _ fun ω ↦ ?_)
  change (Z₁ ω).re ^ 2 * (Z₂ ω).re ^ 2 + (Z₁ ω).re ^ 2 * (Z₂ ω).im ^ 2 +
    ((Z₁ ω).im ^ 2 * (Z₂ ω).re ^ 2 + (Z₁ ω).im ^ 2 * (Z₂ ω).im ^ 2) = ‖Z₁ ω‖ ^ 2 * ‖Z₂ ω‖ ^ 2
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  ring

private lemma re_im_integral_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℂ} (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    (∫ ω, A ω * B ω ∂P).re =
      (∫ ω, (A ω).re * (B ω).re ∂P) - ∫ ω, (A ω).im * (B ω).im ∂P ∧
    (∫ ω, A ω * B ω ∂P).im =
      (∫ ω, (A ω).im * (B ω).re ∂P) + ∫ ω, (A ω).re * (B ω).im ∂P := by
  have hint : Integrable (fun ω ↦ A ω * B ω) P := hA.integrable_mul hB
  have hmrr : Integrable (fun ω ↦ (A ω).re * (B ω).re) P :=
    (hA.continuousLinearMap_comp Complex.reCLM).integrable_mul
      (hB.continuousLinearMap_comp Complex.reCLM)
  have hmii : Integrable (fun ω ↦ (A ω).im * (B ω).im) P :=
    (hA.continuousLinearMap_comp Complex.imCLM).integrable_mul
      (hB.continuousLinearMap_comp Complex.imCLM)
  have hmir : Integrable (fun ω ↦ (A ω).im * (B ω).re) P :=
    (hA.continuousLinearMap_comp Complex.imCLM).integrable_mul
      (hB.continuousLinearMap_comp Complex.reCLM)
  have hmri : Integrable (fun ω ↦ (A ω).re * (B ω).im) P :=
    (hA.continuousLinearMap_comp Complex.reCLM).integrable_mul
      (hB.continuousLinearMap_comp Complex.imCLM)
  constructor
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    have heq : (fun ω ↦ Complex.reCLM (A ω * B ω)) =
        fun ω ↦ (A ω).re * (B ω).re - (A ω).im * (B ω).im := by ext ω; simp [Complex.mul_re]
    rw [heq, integral_sub hmrr hmii]
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    have heq : (fun ω ↦ Complex.imCLM (A ω * B ω)) =
        fun ω ↦ (A ω).im * (B ω).re + (A ω).re * (B ω).im := by
      ext ω; simp [Complex.mul_im]; ring
    rw [heq, integral_add hmir hmri]

/-- **Complex Bivariate Fourth-Moment Isserlis / Wick Identity**: for a centered jointly Gaussian
complex pair `(Z₁, Z₂)` under `P` (not necessarily circularly symmetric),
`𝔼[‖Z₁‖² ‖Z₂‖²] = 𝔼[‖Z₁‖²] 𝔼[‖Z₂‖²] + ‖𝔼[Z₁ Z̄₂]‖² + ‖𝔼[Z₁ Z₂]‖²`. -/
theorem integral_norm_sq_mul_norm_sq_of_hasGaussianLaw_complex {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z₁ Z₂ : Ω → ℂ}
    (hZ : HasGaussianLaw (fun ω ↦ (Z₁ ω, Z₂ ω)) P)
    (hZ₁ : ∫ ω, Z₁ ω ∂P = 0) (hZ₂ : ∫ ω, Z₂ ω ∂P = 0) :
    ∫ ω, ‖Z₁ ω‖ ^ 2 * ‖Z₂ ω‖ ^ 2 ∂P =
      (∫ ω, ‖Z₁ ω‖ ^ 2 ∂P) * (∫ ω, ‖Z₂ ω‖ ^ 2 ∂P) +
        ‖∫ ω, Z₁ ω * starRingEnd ℂ (Z₂ ω) ∂P‖ ^ 2 +
        ‖∫ ω, Z₁ ω * Z₂ ω ∂P‖ ^ 2 := by
  let LX₁ := Complex.reCLM.comp (.fst ℝ ℂ ℂ)
  let LY₁ := Complex.imCLM.comp (.fst ℝ ℂ ℂ)
  let LX₂ := Complex.reCLM.comp (.snd ℝ ℂ ℂ)
  let LY₂ := Complex.imCLM.comp (.snd ℝ ℂ ℂ)
  have hX₁₀ : ∫ ω, (Z₁ ω).re ∂P = 0 := by
    simpa [hZ₁] using Complex.reCLM.integral_comp_comm hZ.fst.integrable
  have hY₁₀ : ∫ ω, (Z₁ ω).im ∂P = 0 := by
    simpa [hZ₁] using Complex.imCLM.integral_comp_comm hZ.fst.integrable
  have hX₂₀ : ∫ ω, (Z₂ ω).re ∂P = 0 := by
    simpa [hZ₂] using Complex.reCLM.integral_comp_comm hZ.snd.integrable
  have hY₂₀ : ∫ ω, (Z₂ ω).im ∂P = 0 := by
    simpa [hZ₂] using Complex.imCLM.integral_comp_comm hZ.snd.integrable
  have h11 : HasGaussianLaw (fun ω ↦ ((Z₁ ω).re, (Z₂ ω).re)) P := hZ.map_fun (LX₁.prod LX₂)
  have h12 : HasGaussianLaw (fun ω ↦ ((Z₁ ω).re, (Z₂ ω).im)) P := hZ.map_fun (LX₁.prod LY₂)
  have h21 : HasGaussianLaw (fun ω ↦ ((Z₁ ω).im, (Z₂ ω).re)) P := hZ.map_fun (LY₁.prod LX₂)
  have h22 : HasGaussianLaw (fun ω ↦ ((Z₁ ω).im, (Z₂ ω).im)) P := hZ.map_fun (LY₁.prod LY₂)
  have hint11 : Integrable (fun ω ↦ (Z₁ ω).re ^ 2 * (Z₂ ω).re ^ 2) P :=
    integrable_sq_mul_sq_of_hasGaussianLaw h11
  have hint12 : Integrable (fun ω ↦ (Z₁ ω).re ^ 2 * (Z₂ ω).im ^ 2) P :=
    integrable_sq_mul_sq_of_hasGaussianLaw h12
  have hint21 : Integrable (fun ω ↦ (Z₁ ω).im ^ 2 * (Z₂ ω).re ^ 2) P :=
    integrable_sq_mul_sq_of_hasGaussianLaw h21
  have hint22 : Integrable (fun ω ↦ (Z₁ ω).im ^ 2 * (Z₂ ω).im ^ 2) P :=
    integrable_sq_mul_sq_of_hasGaussianLaw h22
  have hint1 : Integrable (fun ω ↦ (Z₁ ω).re ^ 2 * (Z₂ ω).re ^ 2 +
      (Z₁ ω).re ^ 2 * (Z₂ ω).im ^ 2) P := hint11.add hint12
  have hint2 : Integrable (fun ω ↦ (Z₁ ω).im ^ 2 * (Z₂ ω).re ^ 2 +
      (Z₁ ω).im ^ 2 * (Z₂ ω).im ^ 2) P := hint21.add hint22
  have hlhs : (fun ω ↦ ‖Z₁ ω‖ ^ 2 * ‖Z₂ ω‖ ^ 2) =
      fun ω ↦ (((Z₁ ω).re ^ 2 * (Z₂ ω).re ^ 2 + (Z₁ ω).re ^ 2 * (Z₂ ω).im ^ 2) +
        ((Z₁ ω).im ^ 2 * (Z₂ ω).re ^ 2 + (Z₁ ω).im ^ 2 * (Z₂ ω).im ^ 2)) := by
    ext ω; rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]; ring
  rw [hlhs, integral_add hint1 hint2, integral_add hint11 hint12, integral_add hint21 hint22,
    integral_sq_mul_sq_of_hasGaussianLaw h11 hX₁₀ hX₂₀,
    integral_sq_mul_sq_of_hasGaussianLaw h12 hX₁₀ hY₂₀,
    integral_sq_mul_sq_of_hasGaussianLaw h21 hY₁₀ hX₂₀,
    integral_sq_mul_sq_of_hasGaussianLaw h22 hY₁₀ hY₂₀]
  have hintN1 : ∫ ω, ‖Z₁ ω‖ ^ 2 ∂P = (∫ ω, (Z₁ ω).re ^ 2 ∂P) + ∫ ω, (Z₁ ω).im ^ 2 ∂P := by
    have heq : (fun ω ↦ ‖Z₁ ω‖ ^ 2) = fun ω ↦ (Z₁ ω).re ^ 2 + (Z₁ ω).im ^ 2 := by
      ext ω; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq, integral_add h11.fst.memLp_two.integrable_sq h21.fst.memLp_two.integrable_sq]
  have hintN2 : ∫ ω, ‖Z₂ ω‖ ^ 2 ∂P = (∫ ω, (Z₂ ω).re ^ 2 ∂P) + ∫ ω, (Z₂ ω).im ^ 2 ∂P := by
    have heq : (fun ω ↦ ‖Z₂ ω‖ ^ 2) = fun ω ↦ (Z₂ ω).re ^ 2 + (Z₂ ω).im ^ 2 := by
      ext ω; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq, integral_add h11.snd.memLp_two.integrable_sq h12.snd.memLp_two.integrable_sq]
  have hconj : (∫ ω, Z₁ ω * starRingEnd ℂ (Z₂ ω) ∂P).re =
      (∫ ω, (Z₁ ω).re * (Z₂ ω).re ∂P) + ∫ ω, (Z₁ ω).im * (Z₂ ω).im ∂P ∧
    (∫ ω, Z₁ ω * starRingEnd ℂ (Z₂ ω) ∂P).im =
      (∫ ω, (Z₁ ω).im * (Z₂ ω).re ∂P) - ∫ ω, (Z₁ ω).re * (Z₂ ω).im ∂P := by
    have h0 := re_im_integral_mul hZ.fst.memLp_two
      (hZ.snd.map_fun Complex.conjCLE.toContinuousLinearMap).memLp_two
    simpa [mul_neg, integral_neg, sub_eq_add_neg] using h0
  have hprod := re_im_integral_mul hZ.fst.memLp_two hZ.snd.memLp_two
  rw [hintN1, hintN2, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, hconj.1, hconj.2, hprod.1, hprod.2]
  ring

end GaussianMoments

/-! ### 2. Centered Circularly Symmetric Complex Gaussian Process and Siegert Relation -/

section CircularComplexGaussianProcess

/-- A complex-valued stochastic process `E : ℝ → Ω → ℂ` is a **centered circularly symmetric
complex Gaussian process** under `P` if it is a Gaussian process, has zero mean at every time `t`,
and its finite-dimensional distributions are invariant under global $U(1)$ phase rotations
`e^{i θ}`. -/
def IsCircularComplexGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    (E : ℝ → Ω → ℂ) (P : Measure Ω) : Prop :=
  IsGaussianProcess E P ∧
  (∀ t : ℝ, ∫ ω, E t ω ∂P = 0) ∧
  (∀ (I : Finset ℝ) (θ : ℝ),
    HasLaw (fun ω (t : I) ↦ Complex.exp (Complex.I * θ) * E t ω)
      (P.map (fun ω (t : I) ↦ E t ω)) P)

theorem isCircularComplexGaussianProcess_def {Ω : Type*} [MeasurableSpace Ω]
    (E : ℝ → Ω → ℂ) (P : Measure Ω) :
    IsCircularComplexGaussianProcess E P =
      (IsGaussianProcess E P ∧
      (∀ t : ℝ, ∫ ω, E t ω ∂P = 0) ∧
      (∀ (I : Finset ℝ) (θ : ℝ),
        HasLaw (fun ω (t : I) ↦ Complex.exp (Complex.I * θ) * E t ω)
          (P.map (fun ω (t : I) ↦ E t ω)) P)) := by
  unfold IsCircularComplexGaussianProcess; rfl

@[simp, grind =]
theorem isCircularComplexGaussianProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    (E : ℝ → Ω → ℂ) (P : Measure Ω) :
    IsCircularComplexGaussianProcess E P ↔
      IsGaussianProcess E P ∧
      (∀ t : ℝ, ∫ ω, E t ω ∂P = 0) ∧
      (∀ (I : Finset ℝ) (θ : ℝ),
        HasLaw (fun ω (t : I) ↦ Complex.exp (Complex.I * θ) * E t ω)
          (P.map (fun ω (t : I) ↦ E t ω)) P) := by
  unfold IsCircularComplexGaussianProcess; exact Iff.rfl

/-- $U(1)$ phase invariance at `θ = π / 2` forces the bilinear pseudo-covariance `𝔼[E(s) E(t)]`
of a centered circularly symmetric complex Gaussian process to vanish identically. -/
theorem integral_mul_eq_zero_of_isCircularComplexGaussianProcess
    {Ω : Type*} [MeasurableSpace Ω] {E : ℝ → Ω → ℂ} {P : Measure Ω}
    (hE : IsCircularComplexGaussianProcess E P) (s t : ℝ) :
    ∫ ω, E s ω * E t ω ∂P = 0 := by
  classical
  rcases (isCircularComplexGaussianProcess_iff E P).mp hE with ⟨hGP, _, hrot⟩
  let I : Finset ℝ := {s, t}
  have hlaw := hrot I (Real.pi / 2)
  have hmeas : AEMeasurable (fun ω (u : I) ↦ E u ω) P := (hGP.hasGaussianLaw I).aemeasurable
  let f : (I → ℂ) → ℂ := fun z ↦ z ⟨s, by simp [I]⟩ * z ⟨t, by simp [I]⟩
  have hf_cont : Continuous f := by fun_prop
  have hcomp := hlaw.integral_comp hf_cont.aestronglyMeasurable
  rw [integral_map hmeas hf_cont.aestronglyMeasurable] at hcomp
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    have hcomm : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast; ring
    rw [hcomm, Complex.exp_pi_div_two_mul_I]
  have hlhs : (fun ω ↦ f (fun u : I ↦
      Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * E u ω)) =
      fun ω ↦ -(E s ω * E t ω) := by
    ext ω
    simp only [f, hexp]
    calc (Complex.I * E s ω) * (Complex.I * E t ω)
        = (Complex.I * Complex.I) * (E s ω * E t ω) := by ring
      _ = -(E s ω * E t ω) := by simp
  change ∫ ω, f (fun u : I ↦ Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * E u ω) ∂P =
    ∫ ω, E s ω * E t ω ∂P at hcomp
  rw [hlhs, integral_neg] at hcomp
  apply Complex.ext
  · have hre := congrArg Complex.re hcomp
    simp only [Complex.neg_re, Complex.zero_re] at hre ⊢; linarith
  · have him := congrArg Complex.im hcomp
    simp only [Complex.neg_im, Complex.zero_im] at him ⊢; linarith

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

/-- **Marginal Law Bridge**: at every time `t`, a centered circularly symmetric complex Gaussian
process `E` has marginal distribution `circularComplexGaussianMeasure (∫ ω, ‖E t ω‖ ^ 2 ∂P)`. -/
theorem hasLaw_eval_circularComplexGaussianMeasure_of_isCircularComplexGaussianProcess
    {Ω : Type*} [MeasurableSpace Ω] {E : ℝ → Ω → ℂ} {P : Measure Ω}
    (hE : IsCircularComplexGaussianProcess E P) (t : ℝ) :
    HasLaw (E t) (circularComplexGaussianMeasure (∫ ω, ‖E t ω‖ ^ 2 ∂P)) P := by
  rcases (isCircularComplexGaussianProcess_iff E P).mp hE with ⟨hGP, hmean, _⟩
  let v : ℝ := ∫ ω, ‖E t ω‖ ^ 2 ∂P
  have hv_nonneg : 0 ≤ v := integral_nonneg fun ω ↦ sq_nonneg ‖E t ω‖
  have hEt : HasGaussianLaw (E t) P := hGP.hasGaussianLaw_eval t
  let _ : IsProbabilityMeasure P := hEt.isProbabilityMeasure
  let X : Ω → ℝ := fun ω ↦ (E t ω).re
  let Y : Ω → ℝ := fun ω ↦ (E t ω).im
  have hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P :=
    hEt.map_fun (Complex.reCLM.prod Complex.imCLM)
  have hX : HasGaussianLaw X P := hXY.fst
  have hY : HasGaussianLaw Y P := hXY.snd
  have hX₀ : ∫ ω, X ω ∂P = 0 := by
    simpa [X, hmean t] using Complex.reCLM.integral_comp_comm hEt.integrable
  have hY₀ : ∫ ω, Y ω ∂P = 0 := by
    simpa [Y, hmean t] using Complex.imCLM.integral_comp_comm hEt.integrable
  have hint_prod : Integrable (fun ω ↦ E t ω * E t ω) P :=
    hEt.memLp_two.integrable_mul hEt.memLp_two
  have hintX2 : Integrable (fun ω ↦ X ω ^ 2) P := hX.memLp_two.integrable_sq
  have hintY2 : Integrable (fun ω ↦ Y ω ^ 2) P := hY.memLp_two.integrable_sq
  have hpseudo := integral_mul_eq_zero_of_isCircularComplexGaussianProcess hE t t
  have hre_sq : ∫ ω, X ω ^ 2 ∂P = ∫ ω, Y ω ^ 2 ∂P := by
    have hre := Complex.reCLM.integral_comp_comm hint_prod
    have heq : (fun ω ↦ Complex.reCLM (E t ω * E t ω)) = fun ω ↦ X ω ^ 2 - Y ω ^ 2 := by
      ext ω; simp [X, Y, Complex.mul_re, sq]
    rw [hpseudo, map_zero, heq, integral_sub hintX2 hintY2] at hre
    linarith
  have him_prod : ∫ ω, X ω * Y ω ∂P = 0 := by
    have him := Complex.imCLM.integral_comp_comm hint_prod
    have heq : (fun ω ↦ Complex.imCLM (E t ω * E t ω)) = fun ω ↦ 2 * (X ω * Y ω) := by
      ext ω; simp [X, Y, Complex.mul_im]; ring
    rw [hpseudo, map_zero, heq, integral_const_mul] at him
    linarith
  have hv_split : ∫ ω, X ω ^ 2 ∂P = v / 2 ∧ ∫ ω, Y ω ^ 2 ∂P = v / 2 := by
    have hnorm : (fun ω ↦ ‖E t ω‖ ^ 2) = fun ω ↦ X ω ^ 2 + Y ω ^ 2 := by
      ext ω; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [X, Y, sq]
    have hv_eq : v = (∫ ω, X ω ^ 2 ∂P) + ∫ ω, Y ω ^ 2 ∂P := by
      dsimp only [v]; rw [hnorm, integral_add hintX2 hintY2]
    constructor <;> linarith
  have hvarX : Var[X; P] = v / 2 := by
    rw [variance_eq_sub hX.memLp_two]
    change (∫ ω, X ω ^ 2 ∂P) - (∫ ω, X ω ∂P) ^ 2 = v / 2
    rw [hv_split.1, hX₀]; ring
  have hvarY : Var[Y; P] = v / 2 := by
    rw [variance_eq_sub hY.memLp_two]
    change (∫ ω, Y ω ^ 2 ∂P) - (∫ ω, Y ω ∂P) ^ 2 = v / 2
    rw [hv_split.2, hY₀]; ring
  have hcovXY : cov[X, Y; P] = 0 := by
    rw [covariance_eq_sub hX.memLp_two hY.memLp_two]
    change (∫ ω, X ω * Y ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) = 0
    rw [him_prod, hX₀, hY₀]; ring
  have hlawX : HasLaw X (gaussianReal 0 (v / 2).toNNReal) P :=
    ⟨hX.aemeasurable, by simpa [hX₀, hvarX] using hX.map_eq_gaussianReal⟩
  have hlawY : HasLaw Y (gaussianReal 0 (v / 2).toNNReal) P :=
    ⟨hY.aemeasurable, by simpa [hY₀, hvarY] using hY.map_eq_gaussianReal⟩
  have hprod := (hXY.indepFun_of_covariance_eq_zero hcovXY).hasLaw_prod hlawX hlawY
  refine ⟨hEt.aemeasurable, complexReImEquiv.map_measurableEquiv_injective ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable
    complexReImEquiv.measurable.aemeasurable hEt.aemeasurable]
  exact hprod.map_eq.trans (map_re_im_circularComplexGaussianMeasure hv_nonneg).symm

/-- **Exact Fourth-Moment Intensity Identity**: for a centered circularly symmetric complex
Gaussian process `E`, `𝔼[‖E(s)‖² ‖E(t)‖²] = 𝔼[‖E(s)‖²] 𝔼[‖E(t)‖²] + ‖𝔼[E(s) Ē(t)]‖²`. -/
theorem integral_intensity_mul_of_isCircularComplexGaussianProcess
    {Ω : Type*} [MeasurableSpace Ω] {E : ℝ → Ω → ℂ} {P : Measure Ω}
    (hE : IsCircularComplexGaussianProcess E P) (s t : ℝ) :
    ∫ ω, ‖E s ω‖ ^ 2 * ‖E t ω‖ ^ 2 ∂P =
      (∫ ω, ‖E s ω‖ ^ 2 ∂P) * (∫ ω, ‖E t ω‖ ^ 2 ∂P) +
        ‖∫ ω, E s ω * starRingEnd ℂ (E t ω) ∂P‖ ^ 2 := by
  rcases (isCircularComplexGaussianProcess_iff E P).mp hE with ⟨hGP, hmean, _⟩
  rw [integral_norm_sq_mul_norm_sq_of_hasGaussianLaw_complex
    (hGP.hasGaussianLaw_prodMk (s := s) (t := t)) (hmean s) (hmean t),
    integral_mul_eq_zero_of_isCircularComplexGaussianProcess hE s t, norm_zero,
    zero_pow two_ne_zero, add_zero]

private lemma integral_mul_conj_self_eq_ofReal_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℂ} :
    ∫ ω, Z ω * starRingEnd ℂ (Z ω) ∂P = ((∫ ω, ‖Z ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
  have heq : (fun ω ↦ Z ω * starRingEnd ℂ (Z ω)) = fun ω ↦ ((‖Z ω‖ ^ 2 : ℝ) : ℂ) := by
    ext ω; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [heq, integral_complex_ofReal]

/-- **Single-Mode Coherent Zero-Lag Intensity Autocorrelation**: for a second-order stationary
centered circularly symmetric complex Gaussian process with positive mean intensity, the
zero-lag normalized intensity autocorrelation `g₂(0)` equals `2`. -/
theorem siegert_g2_zero_of_isCircularComplexGaussianProcess
    {Ω : Type*} [MeasurableSpace Ω] {E : ℝ → Ω → ℂ} {P : Measure Ω}
    (hE : IsCircularComplexGaussianProcess E P)
    (hstat : ∀ t : ℝ, ∫ ω, ‖E t ω‖ ^ 2 ∂P = ∫ ω, ‖E 0 ω‖ ^ 2 ∂P)
    (hpos : 0 < ∫ ω, ‖E 0 ω‖ ^ 2 ∂P) (t : ℝ) :
    (∫ ω, ‖E t ω‖ ^ 2 * ‖E t ω‖ ^ 2 ∂P) / (∫ ω, ‖E t ω‖ ^ 2 ∂P) ^ 2 = 2 := by
  have ht_pos : 0 < ∫ ω, ‖E t ω‖ ^ 2 ∂P := by rwa [hstat t]
  rw [integral_intensity_mul_of_isCircularComplexGaussianProcess hE t t,
    integral_mul_conj_self_eq_ofReal_norm_sq, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  field_simp [ht_pos.ne']
  ring

/-- **Single-Mode Coherent Optical Contrast**: under a fully coherent single-mode stationary
circularly symmetric complex Gaussian electric field with positive mean intensity, the zero-lag
optical contrast `β₀ = g₂(0) - 1` equals `1`. -/
theorem siegert_contrast_zero_of_isCircularComplexGaussianProcess
    {Ω : Type*} [MeasurableSpace Ω] {E : ℝ → Ω → ℂ} {P : Measure Ω}
    (hE : IsCircularComplexGaussianProcess E P)
    (hstat : ∀ t : ℝ, ∫ ω, ‖E t ω‖ ^ 2 ∂P = ∫ ω, ‖E 0 ω‖ ^ 2 ∂P)
    (hpos : 0 < ∫ ω, ‖E 0 ω‖ ^ 2 ∂P) (t : ℝ) :
    (∫ ω, ‖E t ω‖ ^ 2 * ‖E t ω‖ ^ 2 ∂P) / (∫ ω, ‖E t ω‖ ^ 2 ∂P) ^ 2 - 1 = 1 := by
  rw [siegert_g2_zero_of_isCircularComplexGaussianProcess hE hstat hpos t]
  norm_num

/-- **Single-Mode Coherent Siegert Relation**: for a second-order stationary
centered circularly symmetric complex Gaussian process with positive mean intensity,
`𝔼[‖E(t)‖² ‖E(t + τ)‖²] / 𝔼[‖E(t)‖²]² = 1 + ‖𝔼[E(t) Ē(t + τ)] / 𝔼[‖E(t)‖²]‖²`. -/
theorem siegert_relation_of_isCircularComplexGaussianProcess
    {Ω : Type*} [MeasurableSpace Ω] {E : ℝ → Ω → ℂ} {P : Measure Ω}
    (hE : IsCircularComplexGaussianProcess E P)
    (hstat : ∀ t : ℝ, ∫ ω, ‖E t ω‖ ^ 2 ∂P = ∫ ω, ‖E 0 ω‖ ^ 2 ∂P)
    (hpos : 0 < ∫ ω, ‖E 0 ω‖ ^ 2 ∂P) (t τ : ℝ) :
    (∫ ω, ‖E t ω‖ ^ 2 * ‖E (t + τ) ω‖ ^ 2 ∂P) / (∫ ω, ‖E t ω‖ ^ 2 ∂P) ^ 2 =
      1 + ‖(∫ ω, E t ω * starRingEnd ℂ (E (t + τ) ω) ∂P) /
        ((∫ ω, ‖E t ω‖ ^ 2 ∂P : ℝ) : ℂ)‖ ^ 2 := by
  have ht_pos : 0 < ∫ ω, ‖E t ω‖ ^ 2 ∂P := by rwa [hstat t]
  have htau_eq : ∫ ω, ‖E (t + τ) ω‖ ^ 2 ∂P = ∫ ω, ‖E t ω‖ ^ 2 ∂P := by
    rw [hstat (t + τ), hstat t]
  rw [integral_intensity_mul_of_isCircularComplexGaussianProcess hE t (t + τ), htau_eq,
    norm_div, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, div_pow]
  field_simp [ht_pos.ne']

/-- Total scattered intensity `∑ m : Fin M, ‖E m s ω‖ ^ 2` obtained by incoherently superimposing
`M` scattering modes at time `s`. -/
noncomputable def incoherentModeIntensity {Ω : Type*} {M : ℕ}
    (E : Fin M → ℝ → Ω → ℂ) (s : ℝ) (ω : Ω) : ℝ :=
  ∑ m : Fin M, ‖E m s ω‖ ^ 2

theorem incoherentModeIntensity_def {Ω : Type*} {M : ℕ}
    (E : Fin M → ℝ → Ω → ℂ) (s : ℝ) :
    incoherentModeIntensity E s = fun ω ↦ ∑ m : Fin M, ‖E m s ω‖ ^ 2 := by
  unfold incoherentModeIntensity; rfl

@[simp, grind =]
theorem incoherentModeIntensity_apply {Ω : Type*} {M : ℕ}
    (E : Fin M → ℝ → Ω → ℂ) (s : ℝ) (ω : Ω) :
    incoherentModeIntensity E s ω = ∑ m : Fin M, ‖E m s ω‖ ^ 2 := by
  unfold incoherentModeIntensity; rfl

/-- Mean total intensity of `M` incoherently superimposed circularly symmetric complex Gaussian
modes of common mean intensity `μ`. -/
theorem integral_incoherentModeIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {E : Fin M → ℝ → Ω → ℂ} {μ : ℝ}
    (hE : ∀ m : Fin M, IsCircularComplexGaussianProcess (E m) P)
    (hmean : ∀ (m : Fin M) (s : ℝ), ∫ ω, ‖E m s ω‖ ^ 2 ∂P = μ) (t : ℝ) :
    ∫ ω, incoherentModeIntensity E t ω ∂P = (M : ℝ) * μ := by
  simp only [incoherentModeIntensity_apply]
  rw [integral_finsetSum Finset.univ fun m _ ↦ integrable_norm_sq_of_hasGaussianLaw_complex
    (((isCircularComplexGaussianProcess_iff (E m) P).mp (hE m)).1.hasGaussianLaw_eval t)]
  simp [hmean]

/-- **$M$-Mode Incoherent Superposition Siegert Relation**: for `M > 0` mutually independent
centered circularly symmetric complex Gaussian modes of common positive mean intensity `μ` and
normalized field correlation `F_hat`, the total incoherent intensity has normalized
autocorrelation `1 + (1 / M) * ‖F_hat‖ ^ 2`. -/
theorem siegert_relation_incoherentModeIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {E : Fin M → ℝ → Ω → ℂ} {μ : ℝ} {t τ : ℝ} {F_hat : ℂ}
    (hM : 0 < M)
    (hE : ∀ m : Fin M, IsCircularComplexGaussianProcess (E m) P)
    (hindep : iIndepFun (fun m ω ↦ (E m t ω, E m (t + τ) ω)) P)
    (hμ : 0 < μ)
    (hmean : ∀ (m : Fin M) (s : ℝ), ∫ ω, ‖E m s ω‖ ^ 2 ∂P = μ)
    (hcorr : ∀ m : Fin M,
      (∫ ω, E m t ω * starRingEnd ℂ (E m (t + τ) ω) ∂P) / (μ : ℂ) = F_hat) :
    (∫ ω, incoherentModeIntensity E t ω * incoherentModeIntensity E (t + τ) ω ∂P) /
        (∫ ω, incoherentModeIntensity E t ω ∂P) ^ 2 =
      1 + (1 / (M : ℝ)) * ‖F_hat‖ ^ 2 := by
  have hGP : ∀ m : Fin M, IsGaussianProcess (E m) P :=
    fun m ↦ ((isCircularComplexGaussianProcess_iff (E m) P).mp (hE m)).1
  have hind_norm : ∀ {m n : Fin M}, m ≠ n →
      IndepFun (fun ω ↦ ‖E m t ω‖ ^ 2) (fun ω ↦ ‖E n (t + τ) ω‖ ^ 2) P :=
    fun hmn ↦ (hindep.indepFun hmn).comp
      (show Measurable fun p : ℂ × ℂ ↦ ‖p.1‖ ^ 2 by fun_prop)
      (show Measurable fun p : ℂ × ℂ ↦ ‖p.2‖ ^ 2 by fun_prop)
  have hpair_int : ∀ m n : Fin M,
      Integrable (fun ω ↦ ‖E m t ω‖ ^ 2 * ‖E n (t + τ) ω‖ ^ 2) P := by
    intro m n
    by_cases hmn : m = n
    · subst hmn
      exact integrable_norm_sq_mul_norm_sq_of_hasGaussianLaw_complex
        ((hGP m).hasGaussianLaw_prodMk (s := t) (t := t + τ))
    · exact (hind_norm hmn).integrable_mul
        (integrable_norm_sq_of_hasGaussianLaw_complex ((hGP m).hasGaussianLaw_eval t))
        (integrable_norm_sq_of_hasGaussianLaw_complex ((hGP n).hasGaussianLaw_eval (t + τ)))
  have hpair_val : ∀ m n : Fin M,
      ∫ ω, ‖E m t ω‖ ^ 2 * ‖E n (t + τ) ω‖ ^ 2 ∂P =
        μ ^ 2 + (if m = n then μ ^ 2 * ‖F_hat‖ ^ 2 else 0) := by
    intro m n
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte]
      rw [integral_intensity_mul_of_isCircularComplexGaussianProcess (hE m) t (t + τ),
        hmean m t, hmean m (t + τ)]
      have hc : ∫ ω, E m t ω * starRingEnd ℂ (E m (t + τ) ω) ∂P = F_hat * (μ : ℂ) :=
        (div_eq_iff (Complex.ofReal_ne_zero.mpr hμ.ne')).mp (hcorr m)
      rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ.le]
      ring
    · simp only [hmn, ↓reduceIte, add_zero]
      have hmul := (hind_norm hmn).integral_mul_eq_mul_integral
        (((hGP m).aemeasurable t).norm.pow_const 2).aestronglyMeasurable
        (((hGP n).aemeasurable (t + τ)).norm.pow_const 2).aestronglyMeasurable
      change ∫ ω, ‖E m t ω‖ ^ 2 * ‖E n (t + τ) ω‖ ^ 2 ∂P = _ at hmul
      rw [hmul, hmean m t, hmean n (t + τ), sq]
  have hexpand : (fun ω ↦ incoherentModeIntensity E t ω * incoherentModeIntensity E (t + τ) ω) =
      fun ω ↦ ∑ m : Fin M, ∑ n : Fin M, ‖E m t ω‖ ^ 2 * ‖E n (t + τ) ω‖ ^ 2 := by
    ext ω; simp [incoherentModeIntensity_apply, Finset.sum_mul_sum]
  have hnum : ∫ ω, incoherentModeIntensity E t ω * incoherentModeIntensity E (t + τ) ω ∂P =
      (M : ℝ) ^ 2 * μ ^ 2 + (M : ℝ) * (μ ^ 2 * ‖F_hat‖ ^ 2) := by
    rw [hexpand, integral_finsetSum Finset.univ fun m _ ↦
      integrable_finsetSum Finset.univ fun n _ ↦ hpair_int m n]
    have hinner : ∀ m : Fin M,
        (∫ ω, (∑ n : Fin M, ‖E m t ω‖ ^ 2 * ‖E n (t + τ) ω‖ ^ 2) ∂P) =
          (M : ℝ) * μ ^ 2 + μ ^ 2 * ‖F_hat‖ ^ 2 := by
      intro m
      rw [integral_finsetSum Finset.univ fun n _ ↦ hpair_int m n]
      simp_rw [hpair_val]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_eq_single m (fun _ _ h ↦ ite_eq_right fun h0 ↦ h h0.symm)
          (fun h ↦ absurd (Finset.mem_univ m) h)]
      simp
    rw [Finset.sum_congr rfl fun m _ ↦ hinner m, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [hnum, integral_incoherentModeIntensity hE hmean t]
  field_simp [hM_ne, hμ.ne']

/-- **$M$-Mode Incoherent Optical Contrast**: at zero lag (`τ = 0`), the optical
contrast of `M > 0` mutually independent circularly symmetric complex Gaussian modes with
common positive mean intensity `μ` equals `1 / M`. -/
theorem contrast_zero_incoherentModeIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {E : Fin M → ℝ → Ω → ℂ} {μ : ℝ} {t : ℝ}
    (hM : 0 < M)
    (hE : ∀ m : Fin M, IsCircularComplexGaussianProcess (E m) P)
    (hindep : iIndepFun (fun m ω ↦ E m t ω) P)
    (hμ : 0 < μ)
    (hmean : ∀ (m : Fin M) (s : ℝ), ∫ ω, ‖E m s ω‖ ^ 2 ∂P = μ) :
    (∫ ω, (incoherentModeIntensity E t ω) ^ 2 ∂P) /
        (∫ ω, incoherentModeIntensity E t ω ∂P) ^ 2 - 1 = 1 / (M : ℝ) := by
  have hindep_pair : iIndepFun (fun m ω ↦ (E m t ω, E m (t + 0) ω)) P := by
    simpa [add_zero, Function.comp_def] using
      hindep.comp (fun _ : Fin M ↦ fun z : ℂ ↦ (z, z)) (fun _ ↦ measurable_id.prodMk measurable_id)
  have hcorr_one : ∀ m : Fin M,
      (∫ ω, E m t ω * starRingEnd ℂ (E m (t + 0) ω) ∂P) / (μ : ℂ) = (1 : ℂ) := by
    intro m
    rw [add_zero, integral_mul_conj_self_eq_ofReal_norm_sq, hmean m t,
      div_self (Complex.ofReal_ne_zero.mpr hμ.ne')]
  have hsieg := siegert_relation_incoherentModeIntensity hM hE hindep_pair hμ hmean hcorr_one
  simp only [add_zero, norm_one, one_pow, mul_one, ← sq] at hsieg
  linarith

/-- **$M$-Mode Siegert Relation in Terms of Zero-Lag Optical Contrast**: writes the prefactor
`1 / M` in `siegert_relation_incoherentModeIntensity` as the zero-lag optical contrast
`(𝔼[I(t)²] - 𝔼[I(t)]²) / 𝔼[I(t)]²`. -/
theorem siegert_relation_incoherentModeIntensity_eq_contrast_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {E : Fin M → ℝ → Ω → ℂ} {μ : ℝ} {t τ : ℝ} {F_hat : ℂ}
    (hM : 0 < M)
    (hE : ∀ m : Fin M, IsCircularComplexGaussianProcess (E m) P)
    (hindep : iIndepFun (fun m ω ↦ (E m t ω, E m (t + τ) ω)) P)
    (hμ : 0 < μ)
    (hmean : ∀ (m : Fin M) (s : ℝ), ∫ ω, ‖E m s ω‖ ^ 2 ∂P = μ)
    (hcorr : ∀ m : Fin M,
      (∫ ω, E m t ω * starRingEnd ℂ (E m (t + τ) ω) ∂P) / (μ : ℂ) = F_hat) :
    (∫ ω, incoherentModeIntensity E t ω * incoherentModeIntensity E (t + τ) ω ∂P) /
        (∫ ω, incoherentModeIntensity E t ω ∂P) ^ 2 =
      1 + ((∫ ω, (incoherentModeIntensity E t ω) ^ 2 ∂P -
          (∫ ω, incoherentModeIntensity E t ω ∂P) ^ 2) /
        (∫ ω, incoherentModeIntensity E t ω ∂P) ^ 2) * ‖F_hat‖ ^ 2 := by
  have hindep₀ : iIndepFun (fun m ω ↦ E m t ω) P :=
    hindep.comp (fun _ : Fin M ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hβ := contrast_zero_incoherentModeIntensity hM hE hindep₀ hμ hmean
  have hmean_ne : ∫ ω, incoherentModeIntensity E t ω ∂P ≠ 0 := by
    rw [integral_incoherentModeIntensity hE hmean t]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') hμ.ne'
  have hβ' : (∫ ω, (incoherentModeIntensity E t ω) ^ 2 ∂P -
      (∫ ω, incoherentModeIntensity E t ω ∂P) ^ 2) /
      (∫ ω, incoherentModeIntensity E t ω ∂P) ^ 2 = 1 / (M : ℝ) := by
    rw [sub_div, div_self (pow_ne_zero 2 hmean_ne), hβ]
  rw [hβ', siegert_relation_incoherentModeIntensity hM hE hindep hμ hmean hcorr]

end CircularComplexGaussianProcess

end Papers.arxiv_2204_13241

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Millard, Mark Chiew, Jared Tanner,
   Aaron T. Hess, Boris Mailhe, "Tuning-free multi-coil compressed sensing MRI with Parallel
   Variable Density Approximate Message Passing (P-VDAMP)", arXiv:2203.04180 (v3),
   https://arxiv.org/abs/2203.04180. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Complex Stein's Unbiased Risk Estimate (cSURE)

Formalizes the complex coordinate-wise divergence operator, the complex Stein's Unbiased Risk
Estimate (cSURE), and the proof that cSURE is an unbiased estimator of the squared error
`‖f(r; Θ) - w_0‖_2^2` under independent circularly symmetric complex Gaussian noise
`r = w_0 + CN(0, Diag(τ))`.

## Main declarations

- `complexDivCoord`: coordinate-wise Wirtinger divergence
  `∂_i f(r) = (1/2) (∂ Re[f_i(r)] / ∂ Re[r_i] + ∂ Im[f_i(r)] / ∂ Im[r_i])`.
- `cSURE`: complex Stein's Unbiased Risk Estimate
  `‖f(r) - r‖_2^2 + ∑_i τ_i (2 ∂_i f(r) - 1)`.
- `complexGaussian1D`: circularly symmetric 1D complex Gaussian distribution `CN(0, t)`.
- `complexGaussianMeasure`: multi-coordinate complex Gaussian product measure `CN(0, Diag(τ))`.
- `complexGaussian_stein_1d`: 1D complex Gaussian Stein integration-by-parts identity.
- `cSURE_unbiased`: unbiasedness of `cSURE` for `‖f(r) - w_0‖_2^2` under `r = w_0 + CN(0, Diag(τ))`.

## Source correspondence

Corresponds to Section II-B (`sec:param_tuning_with_SURE`, equations (5)–(7)) of
`manuscript.tex` (`arXiv:2203.04180v3`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_04180

open MeasureTheory ProbabilityTheory

section ComplexSURE

variable {ι : Type*}

private lemma integrable_add_fun {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {f g : Ω → E}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω + g ω) μ :=
  hf.add hg

private lemma integrable_sub_fun {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {f g : Ω → E}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω - g ω) μ :=
  hf.sub hg

private lemma integral_add_fun {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {f g : Ω → E}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ ω, (f ω + g ω) ∂μ) = (∫ ω, f ω ∂μ) + ∫ ω, g ω ∂μ :=
  integral_add hf hg

private lemma integral_sub_fun {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {f g : Ω → E}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ ω, (f ω - g ω) ∂μ) = (∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ :=
  integral_sub hf hg

private lemma deriv_fun_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {f' g' : E} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    deriv (fun t ↦ f t - g t) x = f' - g' :=
  (hf.sub hg).deriv

/-- Coordinate-wise complex divergence
`∂_i f(r) = (1/2) (∂ Re[f_i(r)] / ∂ Re[r_i] + ∂ Im[f_i(r)] / ∂ Im[r_i])`. -/
noncomputable def complexDivCoord [DecidableEq ι] (f : (ι → ℂ) → (ι → ℂ)) (i : ι)
    (r : ι → ℂ) : ℝ :=
  (1 / 2 : ℝ) *
    (deriv (fun x : ℝ ↦ (f (Function.update r i ⟨x, (r i).im⟩) i).re) (r i).re +
     deriv (fun y : ℝ ↦ (f (Function.update r i ⟨(r i).re, y⟩) i).im) (r i).im)

lemma complexDivCoord_def [DecidableEq ι] (f : (ι → ℂ) → (ι → ℂ)) (i : ι) (r : ι → ℂ) :
    complexDivCoord f i r =
      (1 / 2 : ℝ) *
        (deriv (fun x : ℝ ↦ (f (Function.update r i ⟨x, (r i).im⟩) i).re) (r i).re +
         deriv (fun y : ℝ ↦ (f (Function.update r i ⟨(r i).re, y⟩) i).im) (r i).im) :=
  rfl

/-- Complex Stein's Unbiased Risk Estimate
`cSURE(f(r); τ) = ∑_i ‖f_i(r) - r_i‖^2 + ∑_i τ_i (2 ∂_i f(r) - 1)`. -/
noncomputable def cSURE [Fintype ι] [DecidableEq ι] (f : (ι → ℂ) → (ι → ℂ)) (τ : ι → ℝ)
    (r : ι → ℂ) : ℝ :=
  (∑ i, ‖f r i - r i‖ ^ 2) + ∑ i, τ i * (2 * complexDivCoord f i r - 1)

lemma cSURE_def [Fintype ι] [DecidableEq ι] (f : (ι → ℂ) → (ι → ℂ)) (τ : ι → ℝ) (r : ι → ℂ) :
    cSURE f τ r = (∑ i, ‖f r i - r i‖ ^ 2) + ∑ i, τ i * (2 * complexDivCoord f i r - 1) :=
  rfl

/-- Circularly symmetric 1D complex Gaussian distribution `CN(0, t)` modeled on `ℝ × ℝ` as the
product of independent real and imaginary components `N(0, t/2) × N(0, t/2)`. -/
noncomputable def complexGaussian1D (t : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 (Real.toNNReal (t / 2))).prod (gaussianReal 0 (Real.toNNReal (t / 2)))

instance (t : ℝ) : IsProbabilityMeasure (complexGaussian1D t) := by
  unfold complexGaussian1D
  infer_instance

/-- Circularly symmetric multi-coordinate complex Gaussian product measure `CN(0, Diag(τ))` on
`ι → ℝ × ℝ`. -/
noncomputable def complexGaussianMeasure [Fintype ι] (τ : ι → ℝ) : Measure (ι → ℝ × ℝ) :=
  Measure.pi fun i ↦ complexGaussian1D (τ i)

/-- Convert real-imaginary pairs `η : ι → ℝ × ℝ` to a complex noise vector `ι → ℂ`. -/
def pairVecToComplex (η : ι → ℝ × ℝ) : ι → ℂ :=
  fun i ↦ ⟨(η i).1, (η i).2⟩

@[simp]
lemma pairVecToComplex_apply (η : ι → ℝ × ℝ) (i : ι) :
    pairVecToComplex η i = ⟨(η i).1, (η i).2⟩ :=
  rfl

private lemma complex_normSq_sub_noise (a b : ℂ) (x y : ℝ) :
    ‖a - (b - ⟨x, y⟩)‖ ^ 2 =
      ‖a - b‖ ^ 2 + (x ^ 2 + y ^ 2) +
        2 * (((a - b).re) * x + ((a - b).im) * y) := by
  have h1 : ‖a - (b - ⟨x, y⟩)‖ ^ 2 =
      (a.re - (b.re - x)) ^ 2 + (a.im - (b.im - y)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  have h2 : ‖a - b‖ ^ 2 = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  rw [h1, h2]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

/-- 1D complex Gaussian Stein identity: for `z = (x, y) ~ CN(0, t)` (`0 ≤ t`) and `h : ℂ → ℂ`,
`𝔼[‖h(w + z) - w‖^2] = 𝔼[‖h(w + z) - (w + z)‖^2 + t * (∂_x Re h(w + z) + ∂_y Im h(w + z) - 1)]`. -/
theorem complexGaussian_stein_1d {t : ℝ} (ht : 0 ≤ t) (w : ℂ) (h : ℂ → ℂ)
    (hdiff_re : ∀ y : ℝ, Differentiable ℝ fun x : ℝ ↦ (h (w + ⟨x, y⟩)).re)
    (hdiff_im : ∀ x : ℝ, Differentiable ℝ fun y : ℝ ↦ (h (w + ⟨x, y⟩)).im)
    (hint_sq : Integrable (fun z : ℝ × ℝ ↦ ‖h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)‖ ^ 2)
      (complexGaussian1D t))
    (hint_xmul : ∀ y : ℝ, Integrable
      (fun x : ℝ ↦ x * ((h (w + ⟨x, y⟩) - (w + ⟨x, y⟩)).re))
      (gaussianReal 0 (Real.toNNReal (t / 2))))
    (hint_ymul : ∀ x : ℝ, Integrable
      (fun y : ℝ ↦ y * ((h (w + ⟨x, y⟩) - (w + ⟨x, y⟩)).im))
      (gaussianReal 0 (Real.toNNReal (t / 2))))
    (hint_dx : ∀ y : ℝ, Integrable
      (deriv fun x : ℝ ↦ (h (w + ⟨x, y⟩)).re)
      (gaussianReal 0 (Real.toNNReal (t / 2))))
    (hint_dy : ∀ x : ℝ, Integrable
      (deriv fun y : ℝ ↦ (h (w + ⟨x, y⟩)).im)
      (gaussianReal 0 (Real.toNNReal (t / 2))))
    (hint_prod_x : Integrable
      (fun z : ℝ × ℝ ↦ z.1 * ((h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).re))
      (complexGaussian1D t))
    (hint_prod_y : Integrable
      (fun z : ℝ × ℝ ↦ z.2 * ((h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).im))
      (complexGaussian1D t))
    (hint_prod_dx : Integrable
      (fun z : ℝ × ℝ ↦ deriv (fun x : ℝ ↦ (h (w + ⟨x, z.2⟩)).re) z.1)
      (complexGaussian1D t))
    (hint_prod_dy : Integrable
      (fun z : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ (h (w + ⟨z.1, y⟩)).im) z.2)
      (complexGaussian1D t)) :
    (∫ z : ℝ × ℝ, ‖h (w + ⟨z.1, z.2⟩) - w‖ ^ 2 ∂(complexGaussian1D t)) =
      ∫ z : ℝ × ℝ, (‖h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)‖ ^ 2 +
        t * ((deriv (fun x : ℝ ↦ (h (w + ⟨x, z.2⟩)).re) z.1 +
              deriv (fun y : ℝ ↦ (h (w + ⟨z.1, y⟩)).im) z.2) - 1)) ∂(complexGaussian1D t) := by
  set γ := gaussianReal 0 (Real.toNNReal (t / 2))
  have hγ : complexGaussian1D t = γ.prod γ := rfl
  rw [hγ] at hint_sq hint_prod_x hint_prod_y hint_prod_dx hint_prod_dy ⊢
  have hv : ((Real.toNNReal (t / 2) : NNReal) : ℝ) = t / 2 :=
    Real.coe_toNNReal (t / 2) (by linarith)
  have hx_stein : ∀ y : ℝ,
      (∫ x : ℝ, x * ((h (w + ⟨x, y⟩) - (w + ⟨x, y⟩)).re) ∂γ) =
        (t / 2) * ∫ x : ℝ, (deriv (fun x' : ℝ ↦ (h (w + ⟨x', y⟩)).re) x - 1) ∂γ := by
    intro y
    have hfn : Differentiable ℝ (fun x : ℝ ↦ (h (w + ⟨x, y⟩) - (w + ⟨x, y⟩)).re) := by
      have hsub : (fun x : ℝ ↦ (h (w + ⟨x, y⟩) - (w + ⟨x, y⟩)).re) =
          fun x : ℝ ↦ (h (w + ⟨x, y⟩)).re - (w.re + x) := by
        ext x
        simp
      rw [hsub]
      exact (hdiff_re y).sub ((differentiable_const _).add differentiable_id)
    have hderiv : ∀ x : ℝ,
        deriv (fun x' : ℝ ↦ (h (w + ⟨x', y⟩) - (w + ⟨x', y⟩)).re) x =
          deriv (fun x' : ℝ ↦ (h (w + ⟨x', y⟩)).re) x - 1 := by
      intro x
      have hsub : (fun x' : ℝ ↦ (h (w + ⟨x', y⟩) - (w + ⟨x', y⟩)).re) =
          fun x' : ℝ ↦ (h (w + ⟨x', y⟩)).re - (w.re + x') := by
        ext x'
        simp
      have hd1 : HasDerivAt (fun x' : ℝ ↦ (h (w + ⟨x', y⟩)).re)
          (deriv (fun x' : ℝ ↦ (h (w + ⟨x', y⟩)).re) x) x :=
        (hdiff_re y x).hasDerivAt
      have hd2 : HasDerivAt (fun x' : ℝ ↦ w.re + x') 1 x :=
        (hasDerivAt_id x).const_add w.re
      rw [hsub, deriv_fun_sub hd1 hd2]
    have hxf' : Integrable (fun x : ℝ ↦ (x - 0) * ((h (w + ⟨x, y⟩) - (w + ⟨x, y⟩)).re)) γ := by
      simpa using hint_xmul y
    have hdf' : Integrable (deriv fun x : ℝ ↦ (h (w + ⟨x, y⟩) - (w + ⟨x, y⟩)).re) γ := by
      rw [funext hderiv]
      exact integrable_sub_fun (hint_dx y) (integrable_const 1)
    have hibp := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
      0 (Real.toNNReal (t / 2)) (fun x : ℝ ↦ (h (w + ⟨x, y⟩) - (w + ⟨x, y⟩)).re) hfn hxf' hdf'
    simp_rw [hderiv] at hibp
    simpa [hv] using hibp
  have hy_stein : ∀ x : ℝ,
      (∫ y : ℝ, y * ((h (w + ⟨x, y⟩) - (w + ⟨x, y⟩)).im) ∂γ) =
        (t / 2) * ∫ y : ℝ, (deriv (fun y' : ℝ ↦ (h (w + ⟨x, y'⟩)).im) y - 1) ∂γ := by
    intro x
    have hfn : Differentiable ℝ (fun y : ℝ ↦ (h (w + ⟨x, y⟩) - (w + ⟨x, y⟩)).im) := by
      have hsub : (fun y : ℝ ↦ (h (w + ⟨x, y⟩) - (w + ⟨x, y⟩)).im) =
          fun y : ℝ ↦ (h (w + ⟨x, y⟩)).im - (w.im + y) := by
        ext y
        simp
      rw [hsub]
      exact (hdiff_im x).sub ((differentiable_const _).add differentiable_id)
    have hderiv : ∀ y : ℝ,
        deriv (fun y' : ℝ ↦ (h (w + ⟨x, y'⟩) - (w + ⟨x, y'⟩)).im) y =
          deriv (fun y' : ℝ ↦ (h (w + ⟨x, y'⟩)).im) y - 1 := by
      intro y
      have hsub : (fun y' : ℝ ↦ (h (w + ⟨x, y'⟩) - (w + ⟨x, y'⟩)).im) =
          fun y' : ℝ ↦ (h (w + ⟨x, y'⟩)).im - (w.im + y') := by
        ext y'
        simp
      have hd1 : HasDerivAt (fun y' : ℝ ↦ (h (w + ⟨x, y'⟩)).im)
          (deriv (fun y' : ℝ ↦ (h (w + ⟨x, y'⟩)).im) y) y :=
        (hdiff_im x y).hasDerivAt
      have hd2 : HasDerivAt (fun y' : ℝ ↦ w.im + y') 1 y :=
        (hasDerivAt_id y).const_add w.im
      rw [hsub, deriv_fun_sub hd1 hd2]
    have hyf' : Integrable (fun y : ℝ ↦ (y - 0) * ((h (w + ⟨x, y⟩) - (w + ⟨x, y⟩)).im)) γ := by
      simpa using hint_ymul x
    have hdf' : Integrable (deriv fun y : ℝ ↦ (h (w + ⟨x, y⟩) - (w + ⟨x, y⟩)).im) γ := by
      rw [funext hderiv]
      exact integrable_sub_fun (hint_dy x) (integrable_const 1)
    have hibp := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
      0 (Real.toNNReal (t / 2)) (fun y : ℝ ↦ (h (w + ⟨x, y⟩) - (w + ⟨x, y⟩)).im) hfn hyf' hdf'
    simp_rw [hderiv] at hibp
    simpa [hv] using hibp
  have hx_prod :
      (∫ z : ℝ × ℝ, z.1 * ((h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).re) ∂(γ.prod γ)) =
        (t / 2) *
          ∫ z : ℝ × ℝ, (deriv (fun x' : ℝ ↦ (h (w + ⟨x', z.2⟩)).re) z.1 - 1) ∂(γ.prod γ) := by
    rw [integral_prod_symm _ hint_prod_x,
      integral_prod_symm _ (integrable_sub_fun hint_prod_dx (integrable_const 1))]
    simp_rw [hx_stein]
    rw [integral_const_mul]
  have hy_prod :
      (∫ z : ℝ × ℝ, z.2 * ((h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).im) ∂(γ.prod γ)) =
        (t / 2) *
          ∫ z : ℝ × ℝ, (deriv (fun y' : ℝ ↦ (h (w + ⟨z.1, y'⟩)).im) z.2 - 1) ∂(γ.prod γ) := by
    rw [integral_prod _ hint_prod_y,
      integral_prod _ (integrable_sub_fun hint_prod_dy (integrable_const 1))]
    simp_rw [hy_stein]
    rw [integral_const_mul]
  have h1_sq : Integrable (fun x : ℝ ↦ x ^ 2) γ :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
      (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := Real.toNNReal (t / 2)) 2)
  have hint_x2 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (γ.prod γ) := h1_sq.comp_fst (ν := γ)
  have hint_y2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (γ.prod γ) := h1_sq.comp_snd (μ := γ)
  have hint_z2 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) (γ.prod γ) :=
    integrable_add_fun hint_x2 hint_y2
  have hsq_x : (∫ z : ℝ × ℝ, z.1 ^ 2 ∂(γ.prod γ)) = t / 2 := by
    rw [integral_prod _ hint_x2]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul]
    rw [TauCeti.Probability.integral_sq_gaussianReal, hv]
    ring
  have hsq_y : (∫ z : ℝ × ℝ, z.2 ^ 2 ∂(γ.prod γ)) = t / 2 := by
    rw [integral_prod _ hint_y2]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul]
    rw [TauCeti.Probability.integral_sq_gaussianReal, hv]
    ring
  have hexpand : ∀ z : ℝ × ℝ,
      ‖h (w + ⟨z.1, z.2⟩) - w‖ ^ 2 =
        ‖h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)‖ ^ 2 + (z.1 ^ 2 + z.2 ^ 2) +
          2 * ((h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).re * z.1 +
               (h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).im * z.2) := by
    intro z
    have hsub : h (w + ⟨z.1, z.2⟩) - w =
        h (w + ⟨z.1, z.2⟩) - ((w + ⟨z.1, z.2⟩) - ⟨z.1, z.2⟩) := by
      ring_nf
    rw [hsub]
    exact complex_normSq_sub_noise _ _ z.1 z.2
  have hint_cross : Integrable
      (fun z : ℝ × ℝ ↦ 2 * ((h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).re * z.1 +
        (h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).im * z.2)) (γ.prod γ) := by
    have hrew : (fun z : ℝ × ℝ ↦ 2 * ((h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).re * z.1 +
        (h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).im * z.2)) =
        fun z : ℝ × ℝ ↦ 2 * (z.1 * (h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).re +
          z.2 * (h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).im) := by
      ext z
      ring
    rw [hrew]
    exact (integrable_add_fun hint_prod_x hint_prod_y).const_mul 2
  simp_rw [hexpand]
  rw [integral_add_fun (integrable_add_fun hint_sq hint_z2) hint_cross,
    integral_add_fun hint_sq hint_z2,
    integral_add_fun hint_x2 hint_y2,
    hsq_x, hsq_y]
  have hcross_val :
      (∫ z : ℝ × ℝ, 2 * ((h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).re * z.1 +
        (h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).im * z.2) ∂(γ.prod γ)) =
      2 * ((t / 2) *
            ∫ z : ℝ × ℝ, (deriv (fun x' : ℝ ↦ (h (w + ⟨x', z.2⟩)).re) z.1 - 1) ∂(γ.prod γ) +
           (t / 2) *
            ∫ z : ℝ × ℝ, (deriv (fun y' : ℝ ↦ (h (w + ⟨z.1, y'⟩)).im) z.2 - 1) ∂(γ.prod γ)) := by
    have hrew : (fun z : ℝ × ℝ ↦ 2 * ((h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).re * z.1 +
        (h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).im * z.2)) =
        fun z : ℝ × ℝ ↦ 2 * (z.1 * (h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).re +
          z.2 * (h (w + ⟨z.1, z.2⟩) - (w + ⟨z.1, z.2⟩)).im) := by
      ext z
      ring
    rw [hrew, integral_const_mul, integral_add_fun hint_prod_x hint_prod_y, hx_prod, hy_prod]
  rw [hcross_val]
  have hint_rhs2 : Integrable
      (fun z : ℝ × ℝ ↦ t * ((deriv (fun x : ℝ ↦ (h (w + ⟨x, z.2⟩)).re) z.1 +
        deriv (fun y : ℝ ↦ (h (w + ⟨z.1, y⟩)).im) z.2) - 1)) (γ.prod γ) :=
    (integrable_sub_fun (integrable_add_fun hint_prod_dx hint_prod_dy)
      (integrable_const 1)).const_mul t
  rw [integral_add_fun hint_sq hint_rhs2, integral_const_mul,
    integral_sub_fun (integrable_add_fun hint_prod_dx hint_prod_dy) (integrable_const 1),
    integral_add_fun hint_prod_dx hint_prod_dy, integral_const,
    integral_sub_fun hint_prod_dx (integrable_const 1),
    integral_sub_fun hint_prod_dy (integrable_const 1),
    integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
  ring

private lemma integrable_finset_sum_real {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) {f : β → α → ℝ}
    (hf : ∀ b ∈ s, Integrable (f b) μ) :
    Integrable (fun x ↦ ∑ b ∈ s, f b x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
      simp_rw [Finset.sum_insert hb]
      exact integrable_add_fun (hf b (Finset.mem_insert_self b s))
        (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma integral_finset_sum_real {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) {f : β → α → ℝ}
    (hf : ∀ b ∈ s, Integrable (f b) μ) :
    (∫ x, ∑ b ∈ s, f b x ∂μ) = ∑ b ∈ s, ∫ x, f b x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
      simp_rw [Finset.sum_insert hb]
      rw [integral_add_fun (hf b (Finset.mem_insert_self b s))
        (integrable_finset_sum_real s fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)),
        ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)]

private lemma pi_coord_integral_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (ν k)] (i : ι)
    (gErr gRes : (ι → ℝ × ℝ) → ℝ)
    (hint_err : Integrable gErr (Measure.pi ν))
    (hint_res : Integrable gRes (Measure.pi ν))
    (hcoord : ∀ η : ι → ℝ × ℝ,
      (∫ z : ℝ × ℝ, gErr (Function.update η i z) ∂(ν i)) =
      ∫ z : ℝ × ℝ, gRes (Function.update η i z) ∂(ν i)) :
    (∫ η : ι → ℝ × ℝ, gErr η ∂(Measure.pi ν)) =
      ∫ η : ι → ℝ × ℝ, gRes η ∂(Measure.pi ν) := by
  have hmp := TauCeti.measurePreserving_update_prod_pi ν i
  have hint_err_q : Integrable
      (fun q : (ι → ℝ × ℝ) × (ℝ × ℝ) ↦ gErr (Function.update q.1 i q.2))
      ((Measure.pi ν).prod (ν i)) :=
    (hmp.integrable_comp hint_err.aestronglyMeasurable).mpr hint_err
  have hint_res_q : Integrable
      (fun q : (ι → ℝ × ℝ) × (ℝ × ℝ) ↦ gRes (Function.update q.1 i q.2))
      ((Measure.pi ν).prod (ν i)) :=
    (hmp.integrable_comp hint_res.aestronglyMeasurable).mpr hint_res
  have hL : (∫ η : ι → ℝ × ℝ, gErr η ∂(Measure.pi ν)) =
      ∫ q : (ι → ℝ × ℝ) × (ℝ × ℝ), gErr (Function.update q.1 i q.2)
        ∂((Measure.pi ν).prod (ν i)) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hint_err.aestronglyMeasurable)
  have hR : (∫ η : ι → ℝ × ℝ, gRes η ∂(Measure.pi ν)) =
      ∫ q : (ι → ℝ × ℝ) × (ℝ × ℝ), gRes (Function.update q.1 i q.2)
        ∂((Measure.pi ν).prod (ν i)) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hint_res.aestronglyMeasurable)
  rw [hL, hR, integral_prod _ hint_err_q, integral_prod _ hint_res_q]
  exact integral_congr_ae (ae_of_all _ hcoord)

private lemma deriv_sub_const_eval (φ : ℝ → ℝ) (a x : ℝ) :
    deriv (fun t ↦ φ (t - a)) (a + x) = deriv φ x := by
  by_cases hφ : DifferentiableAt ℝ φ x
  · have hsub : HasDerivAt (fun t : ℝ ↦ t - a) 1 (a + x) :=
      (hasDerivAt_id (a + x)).sub_const a
    have hφ' : HasDerivAt φ (deriv φ (a + x - a)) (a + x - a) := by
      simpa [add_sub_cancel_left] using hφ.hasDerivAt
    have hderiv := (hφ'.comp (a + x) hsub).deriv
    rw [Function.comp_def, add_sub_cancel_left, mul_one] at hderiv
    exact hderiv
  · have hnot : ¬ DifferentiableAt ℝ (fun t ↦ φ (t - a)) (a + x) := by
      intro hdiff
      have hadd : DifferentiableAt ℝ (fun t : ℝ ↦ t + a) x :=
        differentiableAt_id.add_const a
      have hdiff' : DifferentiableAt ℝ (fun t ↦ φ (t - a)) (x + a) := by
        simpa [add_comm] using hdiff
      have hcomp := hdiff'.comp x hadd
      have heq : ((fun t ↦ φ (t - a)) ∘ fun t : ℝ ↦ t + a) = φ := by
        ext t
        simp [add_sub_cancel_right]
      rw [heq] at hcomp
      exact hφ hcomp
    rw [deriv_zero_of_not_differentiableAt hφ, deriv_zero_of_not_differentiableAt hnot]

private lemma complexDivCoord_update_add_eq [DecidableEq ι] (f : (ι → ℂ) → (ι → ℂ))
    (i : ι) (r₀ : ι → ℂ) (w : ℂ) (z : ℝ × ℝ) :
    2 * complexDivCoord f i (Function.update r₀ i (w + ⟨z.1, z.2⟩)) =
      deriv (fun u : ℝ ↦ (f (Function.update r₀ i (w + ⟨u, z.2⟩)) i).re) z.1 +
        deriv (fun v : ℝ ↦ (f (Function.update r₀ i (w + ⟨z.1, v⟩)) i).im) z.2 := by
  set r' := Function.update r₀ i (w + ⟨z.1, z.2⟩)
  have hri_re : (r' i).re = w.re + z.1 := by simp [r']
  have hri_im : (r' i).im = w.im + z.2 := by simp [r']
  have hre_fn : (fun t : ℝ ↦ (f (Function.update r' i ⟨t, w.im + z.2⟩) i).re) =
      fun t : ℝ ↦ (f (Function.update r₀ i (w + ⟨t - w.re, z.2⟩)) i).re := by
    ext t
    have hupd : Function.update r' i ⟨t, w.im + z.2⟩ =
        Function.update r₀ i (w + ⟨t - w.re, z.2⟩) := by
      rw [Function.update_idem]
      congr 1
      exact Complex.ext (by simp) (by simp)
    rw [hupd]
  have him_fn : (fun t : ℝ ↦ (f (Function.update r' i ⟨w.re + z.1, t⟩) i).im) =
      fun t : ℝ ↦ (f (Function.update r₀ i (w + ⟨z.1, t - w.im⟩)) i).im := by
    ext t
    have hupd : Function.update r' i ⟨w.re + z.1, t⟩ =
        Function.update r₀ i (w + ⟨z.1, t - w.im⟩) := by
      rw [Function.update_idem]
      congr 1
      exact Complex.ext (by simp) (by simp)
    rw [hupd]
  rw [complexDivCoord_def, hri_re, hri_im, hre_fn, him_fn,
    deriv_sub_const_eval (fun u : ℝ ↦ (f (Function.update r₀ i (w + ⟨u, z.2⟩)) i).re) w.re z.1,
    deriv_sub_const_eval (fun v : ℝ ↦ (f (Function.update r₀ i (w + ⟨z.1, v⟩)) i).im) w.im z.2]
  ring

/-- Multi-coordinate complex SURE unbiasedness (Section II-B, equation (7)): for `r = w_0 + η`
with `η ~ CN(0, Diag(τ))` (`0 ≤ τ_i`), `𝔼[‖f(r) - w_0‖_2^2] = 𝔼[cSURE(f(r); τ)]` whenever each
coordinate slice `z ↦ f_i(r_{-i}, w_{0,i} + z)` satisfies the 1D Stein differentiability and
integrability conditions. -/
theorem cSURE_unbiased [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → (ι → ℂ)) {τ : ι → ℝ} (hτ : ∀ i, 0 ≤ τ i) (w₀ : ι → ℂ)
    (hint_err : ∀ i, Integrable
      (fun η : ι → ℝ × ℝ ↦ ‖f (fun k ↦ w₀ k + pairVecToComplex η k) i - w₀ i‖ ^ 2)
      (complexGaussianMeasure τ))
    (hint_res : ∀ i, Integrable
      (fun η : ι → ℝ × ℝ ↦
        ‖f (fun k ↦ w₀ k + pairVecToComplex η k) i -
          (w₀ i + pairVecToComplex η i)‖ ^ 2)
      (complexGaussianMeasure τ))
    (hint_div : ∀ i, Integrable
      (fun η : ι → ℝ × ℝ ↦ τ i * (2 * complexDivCoord f i
        (fun k ↦ w₀ k + pairVecToComplex η k) - 1))
      (complexGaussianMeasure τ))
    (hdiff_re : ∀ (i : ι) (η : ι → ℝ × ℝ) (y : ℝ), Differentiable ℝ fun x : ℝ ↦
      (f (Function.update (fun k ↦ w₀ k + pairVecToComplex η k) i (w₀ i + ⟨x, y⟩)) i).re)
    (hdiff_im : ∀ (i : ι) (η : ι → ℝ × ℝ) (x : ℝ), Differentiable ℝ fun y : ℝ ↦
      (f (Function.update (fun k ↦ w₀ k + pairVecToComplex η k) i (w₀ i + ⟨x, y⟩)) i).im)
    (hint_slice_sq : ∀ (i : ι) (η : ι → ℝ × ℝ), Integrable
      (fun z : ℝ × ℝ ↦
        ‖f (Function.update (fun k ↦ w₀ k + pairVecToComplex η k) i (w₀ i + ⟨z.1, z.2⟩)) i -
          (w₀ i + ⟨z.1, z.2⟩)‖ ^ 2)
      (complexGaussian1D (τ i)))
    (hint_slice_xmul : ∀ (i : ι) (η : ι → ℝ × ℝ) (y : ℝ), Integrable
      (fun x : ℝ ↦ x *
        ((f (Function.update (fun k ↦ w₀ k + pairVecToComplex η k) i (w₀ i + ⟨x, y⟩)) i -
          (w₀ i + ⟨x, y⟩)).re))
      (gaussianReal 0 (Real.toNNReal (τ i / 2))))
    (hint_slice_ymul : ∀ (i : ι) (η : ι → ℝ × ℝ) (x : ℝ), Integrable
      (fun y : ℝ ↦ y *
        ((f (Function.update (fun k ↦ w₀ k + pairVecToComplex η k) i (w₀ i + ⟨x, y⟩)) i -
          (w₀ i + ⟨x, y⟩)).im))
      (gaussianReal 0 (Real.toNNReal (τ i / 2))))
    (hint_slice_dx : ∀ (i : ι) (η : ι → ℝ × ℝ) (y : ℝ), Integrable
      (deriv fun x : ℝ ↦
        (f (Function.update (fun k ↦ w₀ k + pairVecToComplex η k) i (w₀ i + ⟨x, y⟩)) i).re)
      (gaussianReal 0 (Real.toNNReal (τ i / 2))))
    (hint_slice_dy : ∀ (i : ι) (η : ι → ℝ × ℝ) (x : ℝ), Integrable
      (deriv fun y : ℝ ↦
        (f (Function.update (fun k ↦ w₀ k + pairVecToComplex η k) i (w₀ i + ⟨x, y⟩)) i).im)
      (gaussianReal 0 (Real.toNNReal (τ i / 2))))
    (hint_slice_prod_x : ∀ (i : ι) (η : ι → ℝ × ℝ), Integrable
      (fun z : ℝ × ℝ ↦ z.1 *
        ((f (Function.update (fun k ↦ w₀ k + pairVecToComplex η k) i (w₀ i + ⟨z.1, z.2⟩)) i -
          (w₀ i + ⟨z.1, z.2⟩)).re))
      (complexGaussian1D (τ i)))
    (hint_slice_prod_y : ∀ (i : ι) (η : ι → ℝ × ℝ), Integrable
      (fun z : ℝ × ℝ ↦ z.2 *
        ((f (Function.update (fun k ↦ w₀ k + pairVecToComplex η k) i (w₀ i + ⟨z.1, z.2⟩)) i -
          (w₀ i + ⟨z.1, z.2⟩)).im))
      (complexGaussian1D (τ i)))
    (hint_slice_prod_dx : ∀ (i : ι) (η : ι → ℝ × ℝ), Integrable
      (fun z : ℝ × ℝ ↦ deriv (fun x : ℝ ↦
        (f (Function.update (fun k ↦ w₀ k + pairVecToComplex η k) i (w₀ i + ⟨x, z.2⟩)) i).re) z.1)
      (complexGaussian1D (τ i)))
    (hint_slice_prod_dy : ∀ (i : ι) (η : ι → ℝ × ℝ), Integrable
      (fun z : ℝ × ℝ ↦ deriv (fun y : ℝ ↦
        (f (Function.update (fun k ↦ w₀ k + pairVecToComplex η k) i (w₀ i + ⟨z.1, y⟩)) i).im) z.2)
      (complexGaussian1D (τ i))) :
    (∫ η : ι → ℝ × ℝ,
      ∑ i, ‖f (fun k ↦ w₀ k + pairVecToComplex η k) i - w₀ i‖ ^ 2
      ∂(complexGaussianMeasure τ)) =
    ∫ η : ι → ℝ × ℝ,
      cSURE f τ (fun k ↦ w₀ k + pairVecToComplex η k)
      ∂(complexGaussianMeasure τ) := by
  have hcoord_eq : ∀ i : ι,
      (∫ η : ι → ℝ × ℝ,
        ‖f (fun k ↦ w₀ k + pairVecToComplex η k) i - w₀ i‖ ^ 2
        ∂(complexGaussianMeasure τ)) =
      ∫ η : ι → ℝ × ℝ,
        (‖f (fun k ↦ w₀ k + pairVecToComplex η k) i -
            (w₀ i + pairVecToComplex η i)‖ ^ 2 +
          τ i * (2 * complexDivCoord f i (fun k ↦ w₀ k + pairVecToComplex η k) - 1))
        ∂(complexGaussianMeasure τ) := by
    intro i
    refine pi_coord_integral_eq (fun k ↦ complexGaussian1D (τ k)) i _ _
      (hint_err i) (integrable_add_fun (hint_res i) (hint_div i)) fun η ↦ ?_
    set r₀ : ι → ℂ := fun k ↦ w₀ k + pairVecToComplex η k
    set hSlice : ℂ → ℂ := fun zc ↦ f (Function.update r₀ i zc) i
    have hupd : ∀ z : ℝ × ℝ,
        (fun k ↦ w₀ k + pairVecToComplex (Function.update η i z) k) =
        Function.update r₀ i (w₀ i + ⟨z.1, z.2⟩) := by
      intro z
      ext k
      by_cases hk : k = i
      · subst hk
        simp [r₀]
      · simp [r₀, hk]
    have hz_i : ∀ z : ℝ × ℝ,
        pairVecToComplex (Function.update η i z) i = ⟨z.1, z.2⟩ := by
      intro z
      simp
    simp_rw [hupd, hz_i]
    have hstein := complexGaussian_stein_1d (hτ i) (w₀ i) hSlice
      (hdiff_re i η) (hdiff_im i η) (hint_slice_sq i η)
      (hint_slice_xmul i η) (hint_slice_ymul i η)
      (hint_slice_dx i η) (hint_slice_dy i η)
      (hint_slice_prod_x i η) (hint_slice_prod_y i η)
      (hint_slice_prod_dx i η) (hint_slice_prod_dy i η)
    simpa [hSlice, complexDivCoord_update_add_eq f i r₀ (w₀ i)] using hstein
  simp_rw [cSURE_def]
  rw [integral_finset_sum_real _ fun i _ ↦ hint_err i,
    integral_add_fun
      (integrable_finset_sum_real _ fun i _ ↦ hint_res i)
      (integrable_finset_sum_real _ fun i _ ↦ hint_div i),
    integral_finset_sum_real _ fun i _ ↦ hint_res i,
    integral_finset_sum_real _ fun i _ ↦ hint_div i,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcoord_eq i, integral_add_fun (hint_res i) (hint_div i)]

end ComplexSURE

end Papers.arxiv_2203_04180

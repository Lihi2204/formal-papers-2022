module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Millard, Mark Chiew, Jared Tanner,
   Aaron T. Hess, Boris Mailhe, "Tuning-free multi-coil compressed sensing MRI with Parallel
   Variable Density Approximate Message Passing (P-VDAMP)", arXiv:2203.04180 (v1),
   https://arxiv.org/abs/2203.04180. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2203_04180.Model

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration

/-!
# Multi-Coil Wavelet-Domain Aliasing Variance and Unbiasedness (Claims 1 & 2)

Formalizes the Bernoulli sampling second-moment identities, single-location multi-coil k-space
perturbation covariance, Claim 1 (wavelet-domain aliasing error variance under the coil-spectral
approximation `Ψ̂_j^c ≈ ξ_{c,j} Ψ̂_j`), Claim 2 (unbiasedness of the empirical multi-coil error
estimator `τ_j`), and a concrete counterexample documenting the complex conjugation omission on
`ξ_j` in equation (13) of the Appendix.

## Main declarations

- `bernoulli_centered_sq_integral`: `𝔼[(m_i / p_i - 1)^2] = (1 - p_i) / p_i` for Bernoulli `m_i`.
- `bernoulli_sq_div_integral`: `𝔼[(m_i / p_i)^2] = 1 / p_i` for Bernoulli `m_i`.
- `aliasingResidual_cov_entry`: single-location covariance `𝔼[q_{c,i} q̄_{c',i}]`.
- `claim1_surrogate_aliasing_variance_conj`: exact conjugate-corrected variance identity for
  Claim 1 (`𝔼[|∑_{c,i} Ψ̂_{ji} q_{c,i} ξ_{c,j}|^2] = oracleAliasingVar ... ξ̄_j`).
- `claim1_surrogate_aliasing_variance_real`: verbatim Claim 1 identity when `ξ_{c,j} ∈ ℝ`.
- `claim1_wavelet_aliasing_variance_conj` / `claim1_wavelet_aliasing_variance_real`: end-to-end
  wavelet aliasing variance `𝔼[|r_{0,j} - w_{0,j}|^2]` under `Ψ̂_j^c = ξ_{c,j} Ψ̂_j`.
- `claim1_complex_xi_counterexample`: concrete `N_c = 2` counterexample showing that without
  conjugating `ξ_j`, equation (13) yields `0 ≠ 4` for complex `ξ_j = (1, i)`.
- `claim2_aliasingModel_unbiased`: unbiasedness `𝔼[τ_j] = oracleAliasingVar ... ξ_j` (Claim 2).

## Source correspondence

Corresponds to Appendix Claim 1 (`eqn:tau_expr_y0`, lines 367–397) and Claim 2 (`clm:imp_samp`,
`eqn:tau_expr`, lines 405–416) of `manuscript.tex`
(`arXiv:2203.04180v1`).

## Formalization Notes

In `manuscript.tex` lines 377–386, the proof of Claim 1 expands
`|∑_c ξ_{c,j} q_{c,i}|^2` as `|ξ_j^H q_i|^2 = ξ_j^H (q_i q_i^H) ξ_j` with `[ξ_j]_c = ξ_{c,j}`,
omitting the complex conjugate on `ξ_{c,j}` (`|∑_c ξ_{c,j} q_{c,i}|^2 = ξ̄_j^H (q_i q_i^H) ξ̄_j`).
`claim1_surrogate_aliasing_variance_conj` proves the exact identity with `ξ̄_j`,
`claim1_surrogate_aliasing_variance_real` recovers equation (13) verbatim when `ξ_{c,j} ∈ ℝ`,
and `claim1_complex_xi_counterexample` exhibits an explicit complex-valued counterexample.
-/

@[expose] public section

namespace Papers.arxiv_2203_04180

open MeasureTheory
open scoped Matrix ComplexConjugate

universe u v

private lemma integrable_add_fun {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {f g : Ω → E}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω + g ω) μ :=
  hf.add hg

private lemma integral_add_fun {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {f g : Ω → E}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ ω, (f ω + g ω) ∂μ) = (∫ ω, f ω ∂μ) + ∫ ω, g ω ∂μ :=
  integral_add hf hg

private lemma bernoulli_pow_two_eq {Ω : Type*} {m : Ω → ℝ}
    (hm01 : ∀ ω, m ω = 0 ∨ m ω = 1) (ω : Ω) :
    m ω ^ 2 = m ω := by
  rcases hm01 ω with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma bernoulli_complex_pow_two {Ω : Type*} {m : Ω → ℝ}
    (hm01 : ∀ ω, m ω = 0 ∨ m ω = 1) (ω : Ω) :
    (m ω : ℂ) * (m ω : ℂ) = (m ω : ℂ) := by
  rcases hm01 ω with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma bernoulli_complex_pow_three {Ω : Type*} {m : Ω → ℝ}
    (hm01 : ∀ ω, m ω = 0 ∨ m ω = 1) (ω : Ω) :
    (m ω : ℂ) * (m ω : ℂ) * (m ω : ℂ) = (m ω : ℂ) := by
  rcases hm01 ω with h0 | h1
  · simp [h0]
  · simp [h1]

section BernoulliMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For a `{0, 1}`-valued Bernoulli random variable `m` with `𝔼[m] = p ≠ 0`,
`𝔼[(m / p - 1)^2] = (1 - p) / p`. -/
theorem bernoulli_centered_sq_integral [IsProbabilityMeasure μ]
    {m : Ω → ℝ} (hm01 : ∀ ω, m ω = 0 ∨ m ω = 1)
    (hm_int : Integrable m μ) {p : ℝ} (hp : p ≠ 0) (hm_mean : ∫ ω, m ω ∂μ = p) :
    (∫ ω, (m ω / p - 1) ^ 2 ∂μ) = (1 - p) / p := by
  have hexp : (fun ω ↦ (m ω / p - 1) ^ 2) =
      fun ω ↦ ((1 / p ^ 2 - 2 / p) * m ω + 1) := by
    ext ω
    have h2 : m ω ^ 2 = m ω := bernoulli_pow_two_eq hm01 ω
    calc
      (m ω / p - 1) ^ 2 = m ω ^ 2 / p ^ 2 - 2 * (m ω / p) + 1 := by ring
      _ = m ω / p ^ 2 - 2 * (m ω / p) + 1 := by rw [h2]
      _ = (1 / p ^ 2 - 2 / p) * m ω + 1 := by ring
  rw [hexp, integral_add_fun (hm_int.const_mul _) (integrable_const 1),
    integral_const_mul, hm_mean, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
  field_simp [hp]
  ring

/-- For a `{0, 1}`-valued Bernoulli random variable `m` with `𝔼[m] = p ≠ 0`,
`𝔼[(m / p)^2] = 1 / p`. -/
theorem bernoulli_sq_div_integral {m : Ω → ℝ} (hm01 : ∀ ω, m ω = 0 ∨ m ω = 1)
    {p : ℝ} (hp : p ≠ 0) (hm_mean : ∫ ω, m ω ∂μ = p) :
    (∫ ω, (m ω / p) ^ 2 ∂μ) = 1 / p := by
  have hexp : (fun ω ↦ (m ω / p) ^ 2) = fun ω ↦ (1 / p ^ 2) * m ω := by
    ext ω
    have h2 : m ω ^ 2 = m ω := bernoulli_pow_two_eq hm01 ω
    calc
      (m ω / p) ^ 2 = m ω ^ 2 / p ^ 2 := by ring
      _ = m ω / p ^ 2 := by rw [h2]
      _ = (1 / p ^ 2) * m ω := by ring
  rw [hexp, integral_const_mul, hm_mean]
  field_simp [hp]

/-- For a `{0, 1}`-valued Bernoulli random variable `m` with `𝔼[m] = p ≠ 0`,
`𝔼[(m / p - 1) * (m / p)] = (1 - p) / p`. -/
theorem bernoulli_centered_mul_div_integral {m : Ω → ℝ} (hm01 : ∀ ω, m ω = 0 ∨ m ω = 1)
    {p : ℝ} (hp : p ≠ 0) (hm_mean : ∫ ω, m ω ∂μ = p) :
    (∫ ω, (m ω / p - 1) * (m ω / p) ∂μ) = (1 - p) / p := by
  have hexp : (fun ω ↦ (m ω / p - 1) * (m ω / p)) =
      fun ω ↦ ((1 - p) / p ^ 2) * m ω := by
    ext ω
    have h2 : m ω ^ 2 = m ω := bernoulli_pow_two_eq hm01 ω
    calc
      (m ω / p - 1) * (m ω / p) = m ω ^ 2 / p ^ 2 - m ω / p := by ring
      _ = m ω / p ^ 2 - m ω / p := by rw [h2]
      _ = ((1 - p) / p ^ 2) * m ω := by field_simp [hp]
  rw [hexp, integral_const_mul, hm_mean]
  field_simp [hp]

end BernoulliMoments

section Claims

variable {ι : Type u} {κ : Type v}

private lemma integrable_finset_sum_complex {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset α) {f : α → Ω → ℂ}
    (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s hb ih =>
      simp_rw [Finset.sum_insert hb]
      exact integrable_add_fun (hf a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_complex {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset α) {f : α → Ω → ℂ}
    (hf : ∀ a ∈ s, Integrable (f a) μ) :
    (∫ ω, ∑ a ∈ s, f a ω ∂μ) = ∑ a ∈ s, ∫ ω, f a ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s hb ih =>
      simp_rw [Finset.sum_insert hb]
      rw [integral_add_fun (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_complex s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
        ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma complex_normSq_cast' (z : ℂ) : (‖z‖ ^ 2 : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma aliasingResidual_mul_star_expand (p m : ι → ℝ) (y₀ ε : κ → ι → ℂ)
    (c c' : κ) (i : ι) :
    aliasingResidual p m y₀ ε c i * star (aliasingResidual p m y₀ ε c' i) =
      (y₀ c i * star (y₀ c' i)) * ((((m i / p i - 1) ^ 2 : ℝ) : ℂ)) +
      y₀ c i * ((((m i / p i - 1) * (m i / p i) : ℝ) : ℂ) * star (ε c' i)) +
      star (y₀ c' i) * ((((m i / p i - 1) * (m i / p i) : ℝ) : ℂ) * ε c i) +
      (((m i / p i) ^ 2 : ℝ) : ℂ) * (ε c i * star (ε c' i)) := by
  simp [aliasingResidual_def]
  ring

private lemma bernoulli_cross_factor_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : Ω → ℝ}
    (hm01 : ∀ ω, m ω = 0 ∨ m ω = 1) (hm_int : Integrable m μ) (p : ℝ) :
    Integrable (fun ω ↦ (((m ω / p - 1) * (m ω / p) : ℝ) : ℂ)) μ := by
  have hreal : Integrable (fun ω ↦ (m ω / p - 1) * (m ω / p)) μ := by
    have hrew : (fun ω ↦ (m ω / p - 1) * (m ω / p)) =
        fun ω ↦ ((1 / p ^ 2 - 1 / p) * m ω) := by
      ext ω
      have h2 : m ω ^ 2 = m ω := bernoulli_pow_two_eq hm01 ω
      calc
        (m ω / p - 1) * (m ω / p) = m ω ^ 2 / p ^ 2 - m ω / p := by ring
        _ = m ω / p ^ 2 - m ω / p := by rw [h2]
        _ = (1 / p ^ 2 - 1 / p) * m ω := by ring
    rw [hrew]
    exact hm_int.const_mul _
  exact Complex.ofRealCLM.integrable_comp hreal

private lemma bernoulli_sq_factor_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : Ω → ℝ}
    (hm01 : ∀ ω, m ω = 0 ∨ m ω = 1) (hm_int : Integrable m μ) (p : ℝ) :
    Integrable (fun ω ↦ (((m ω / p) ^ 2 : ℝ) : ℂ)) μ := by
  have hreal : Integrable (fun ω ↦ (m ω / p) ^ 2) μ := by
    have hrew : (fun ω ↦ (m ω / p) ^ 2) = fun ω ↦ (1 / p ^ 2) * m ω := by
      ext ω
      have h2 : m ω ^ 2 = m ω := bernoulli_pow_two_eq hm01 ω
      calc
        (m ω / p) ^ 2 = m ω ^ 2 / p ^ 2 := by ring
        _ = m ω / p ^ 2 := by rw [h2]
        _ = (1 / p ^ 2) * m ω := by ring
    rw [hrew]
    exact hm_int.const_mul _
  exact Complex.ofRealCLM.integrable_comp hreal

private lemma aliasingResidual_mul_star_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ι → ℝ} {m : Ω → ι → ℝ} {ε : Ω → κ → ι → ℂ}
    (hm01 : ∀ ω i, m ω i = 0 ∨ m ω i = 1)
    (hm_int : ∀ i, Integrable (fun ω ↦ m ω i) μ)
    (hε_int : ∀ c i, Integrable (fun ω ↦ ε ω c i) μ)
    (hεε_int : ∀ c c' i, Integrable (fun ω ↦ ε ω c i * star (ε ω c' i)) μ)
    (hindep_ε : ∀ c i, ProbabilityTheory.IndepFun (fun ω ↦ m ω i) (fun ω ↦ ε ω c i) μ)
    (hindep_εε : ∀ c c' i,
      ProbabilityTheory.IndepFun (fun ω ↦ m ω i) (fun ω ↦ ε ω c i * star (ε ω c' i)) μ)
    (y₀ : κ → ι → ℂ) (c c' : κ) (i : ι) :
    Integrable (fun ω ↦ aliasingResidual p (m ω) y₀ (ε ω) c i *
      star (aliasingResidual p (m ω) y₀ (ε ω) c' i)) μ := by
  have hreal_int : Integrable (fun ω ↦ (m ω i / p i - 1) ^ 2) μ := by
    have hrew : (fun ω ↦ (m ω i / p i - 1) ^ 2) =
        fun ω ↦ ((1 / p i ^ 2 - 2 / p i) * m ω i + 1) := by
      ext ω
      have h2 : m ω i ^ 2 = m ω i := bernoulli_pow_two_eq (fun ω' ↦ hm01 ω' i) ω
      calc
        (m ω i / p i - 1) ^ 2 = m ω i ^ 2 / p i ^ 2 - 2 * (m ω i / p i) + 1 := by ring
        _ = m ω i / p i ^ 2 - 2 * (m ω i / p i) + 1 := by rw [h2]
        _ = (1 / p i ^ 2 - 2 / p i) * m ω i + 1 := by ring
    rw [hrew]
    exact integrable_add_fun ((hm_int i).const_mul _) (integrable_const 1)
  have hint_a : Integrable
      (fun ω ↦ (y₀ c i * star (y₀ c' i)) * ((((m ω i / p i - 1) ^ 2 : ℝ) : ℂ))) μ :=
    (Complex.ofRealCLM.integrable_comp hreal_int).const_mul (y₀ c i * star (y₀ c' i))
  have hcross_factor := bernoulli_cross_factor_integrable (fun ω ↦ hm01 ω i) (hm_int i) (p i)
  have hsq_factor := bernoulli_sq_factor_integrable (fun ω ↦ hm01 ω i) (hm_int i) (p i)
  let φ : ℝ → ℂ := fun t ↦ (((t / p i - 1) * (t / p i) : ℝ) : ℂ)
  let ψ : ℝ → ℂ := fun t ↦ (((t / p i) ^ 2 : ℝ) : ℂ)
  have hindep1 : ProbabilityTheory.IndepFun
      (fun ω ↦ (((m ω i / p i - 1) * (m ω i / p i) : ℝ) : ℂ))
      (fun ω ↦ star (ε ω c' i)) μ :=
    (hindep_ε c' i).comp (by fun_prop : Measurable φ) continuous_star.measurable
  have hindep2 : ProbabilityTheory.IndepFun
      (fun ω ↦ (((m ω i / p i - 1) * (m ω i / p i) : ℝ) : ℂ))
      (fun ω ↦ ε ω c i) μ :=
    (hindep_ε c i).comp (by fun_prop : Measurable φ) measurable_id
  have hindep3 : ProbabilityTheory.IndepFun
      (fun ω ↦ (((m ω i / p i) ^ 2 : ℝ) : ℂ))
      (fun ω ↦ ε ω c i * star (ε ω c' i)) μ :=
    (hindep_εε c c' i).comp (by fun_prop : Measurable ψ) measurable_id
  have hstar_int : Integrable (fun ω ↦ star (ε ω c' i)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (hε_int c' i)
  have hint_b : Integrable
      (fun ω ↦ y₀ c i * ((((m ω i / p i - 1) * (m ω i / p i) : ℝ) : ℂ) * star (ε ω c' i))) μ :=
    (hindep1.integrable_mul hcross_factor hstar_int).const_mul (y₀ c i)
  have hint_c : Integrable
      (fun ω ↦ star (y₀ c' i) * ((((m ω i / p i - 1) * (m ω i / p i) : ℝ) : ℂ) * ε ω c i)) μ :=
    (hindep2.integrable_mul hcross_factor (hε_int c i)).const_mul (star (y₀ c' i))
  have hint_d : Integrable
      (fun ω ↦ (((m ω i / p i) ^ 2 : ℝ) : ℂ) * (ε ω c i * star (ε ω c' i))) μ :=
    hindep3.integrable_mul hsq_factor (hεε_int c c' i)
  simp_rw [aliasingResidual_mul_star_expand]
  exact integrable_add_fun (integrable_add_fun (integrable_add_fun hint_a hint_b) hint_c) hint_d

/-- Single-location multi-coil residual covariance (Appendix equations (12)–(13)): under
Bernoulli sampling `m_i ∈ {0, 1}` with `𝔼[m_i] = p_i ≠ 0` and independent zero-mean noise `ε_i`
with covariance `Σ_{ε,i}^2`,
`𝔼[q_{c,i} q̄_{c',i}] = ((1 - p_i)/p_i) y_{0,c,i} ȳ_{0,c',i} + (1/p_i) Σ_{ε,i,c,c'}`. -/
theorem aliasingResidual_cov_entry {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ι → ℝ} (hp : ∀ i, p i ≠ 0) {m : Ω → ι → ℝ} {ε : Ω → κ → ι → ℂ}
    (hm01 : ∀ ω i, m ω i = 0 ∨ m ω i = 1)
    (hm_int : ∀ i, Integrable (fun ω ↦ m ω i) μ)
    (hm_mean : ∀ i, ∫ ω, m ω i ∂μ = p i)
    (hε_int : ∀ c i, Integrable (fun ω ↦ ε ω c i) μ)
    (hε_mean : ∀ c i, ∫ ω, ε ω c i ∂μ = 0)
    (hεε_int : ∀ c c' i, Integrable (fun ω ↦ ε ω c i * star (ε ω c' i)) μ)
    (hindep_ε : ∀ c i, ProbabilityTheory.IndepFun (fun ω ↦ m ω i) (fun ω ↦ ε ω c i) μ)
    (hindep_εε : ∀ c c' i,
      ProbabilityTheory.IndepFun (fun ω ↦ m ω i) (fun ω ↦ ε ω c i * star (ε ω c' i)) μ)
    (y₀ : κ → ι → ℂ) (sigmaEps : ι → κ → κ → ℂ)
    (hnoise_cov : ∀ c c' i, ∫ ω, ε ω c i * star (ε ω c' i) ∂μ = sigmaEps i c c')
    (c c' : κ) (i : ι) :
    (∫ ω, aliasingResidual p (m ω) y₀ (ε ω) c i *
      star (aliasingResidual p (m ω) y₀ (ε ω) c' i) ∂μ) =
      (((1 - p i) / p i : ℝ) : ℂ) * (y₀ c i * star (y₀ c' i)) +
        (((1 / p i : ℝ) : ℂ) * sigmaEps i c c') := by
  have hreal_int : Integrable (fun ω ↦ (m ω i / p i - 1) ^ 2) μ := by
    have hrew : (fun ω ↦ (m ω i / p i - 1) ^ 2) =
        fun ω ↦ ((1 / p i ^ 2 - 2 / p i) * m ω i + 1) := by
      ext ω
      have h2 : m ω i ^ 2 = m ω i := bernoulli_pow_two_eq (fun ω' ↦ hm01 ω' i) ω
      calc
        (m ω i / p i - 1) ^ 2 = m ω i ^ 2 / p i ^ 2 - 2 * (m ω i / p i) + 1 := by ring
        _ = m ω i / p i ^ 2 - 2 * (m ω i / p i) + 1 := by rw [h2]
        _ = (1 / p i ^ 2 - 2 / p i) * m ω i + 1 := by ring
    rw [hrew]
    exact integrable_add_fun ((hm_int i).const_mul _) (integrable_const 1)
  have hcross_factor := bernoulli_cross_factor_integrable (fun ω ↦ hm01 ω i) (hm_int i) (p i)
  have hsq_factor := bernoulli_sq_factor_integrable (fun ω ↦ hm01 ω i) (hm_int i) (p i)
  let φ : ℝ → ℂ := fun t ↦ (((t / p i - 1) * (t / p i) : ℝ) : ℂ)
  let ψ : ℝ → ℂ := fun t ↦ (((t / p i) ^ 2 : ℝ) : ℂ)
  have hindep1 : ProbabilityTheory.IndepFun
      (fun ω ↦ (((m ω i / p i - 1) * (m ω i / p i) : ℝ) : ℂ))
      (fun ω ↦ star (ε ω c' i)) μ :=
    (hindep_ε c' i).comp (by fun_prop : Measurable φ) continuous_star.measurable
  have hindep2 : ProbabilityTheory.IndepFun
      (fun ω ↦ (((m ω i / p i - 1) * (m ω i / p i) : ℝ) : ℂ))
      (fun ω ↦ ε ω c i) μ :=
    (hindep_ε c i).comp (by fun_prop : Measurable φ) measurable_id
  have hindep3 : ProbabilityTheory.IndepFun
      (fun ω ↦ (((m ω i / p i) ^ 2 : ℝ) : ℂ))
      (fun ω ↦ ε ω c i * star (ε ω c' i)) μ :=
    (hindep_εε c c' i).comp (by fun_prop : Measurable ψ) measurable_id
  have hstar_int : Integrable (fun ω ↦ star (ε ω c' i)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (hε_int c' i)
  have hstar_mean : (∫ ω, star (ε ω c' i) ∂μ) = 0 := by
    simp only [Complex.star_def, integral_conj, hε_mean c' i, map_zero]
  have hcross1_mean : (∫ ω, (((m ω i / p i - 1) * (m ω i / p i) : ℝ) : ℂ) *
      star (ε ω c' i) ∂μ) = 0 := by
    rw [hindep1.integral_fun_mul_eq_mul_integral hcross_factor.aestronglyMeasurable
      hstar_int.aestronglyMeasurable, hstar_mean, mul_zero]
  have hcross2_mean : (∫ ω, (((m ω i / p i - 1) * (m ω i / p i) : ℝ) : ℂ) *
      ε ω c i ∂μ) = 0 := by
    rw [hindep2.integral_fun_mul_eq_mul_integral hcross_factor.aestronglyMeasurable
      (hε_int c i).aestronglyMeasurable, hε_mean c i, mul_zero]
  have hsq_real_int : Integrable (fun ω ↦ (m ω i / p i) ^ 2) μ := by
    have hrew : (fun ω ↦ (m ω i / p i) ^ 2) = fun ω ↦ (1 / p i ^ 2) * m ω i := by
      ext ω
      have h2 : m ω i ^ 2 = m ω i := bernoulli_pow_two_eq (fun ω' ↦ hm01 ω' i) ω
      calc
        (m ω i / p i) ^ 2 = m ω i ^ 2 / p i ^ 2 := by ring
        _ = m ω i / p i ^ 2 := by rw [h2]
        _ = (1 / p i ^ 2) * m ω i := by ring
    rw [hrew]
    exact (hm_int i).const_mul _
  have hnoise_mean : (∫ ω, (((m ω i / p i) ^ 2 : ℝ) : ℂ) *
      (ε ω c i * star (ε ω c' i)) ∂μ) =
      (((1 / p i : ℝ) : ℂ) * sigmaEps i c c') := by
    rw [hindep3.integral_fun_mul_eq_mul_integral hsq_factor.aestronglyMeasurable
      (hεε_int c c' i).aestronglyMeasurable, hnoise_cov c c' i]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hsq_real_int
    change (∫ ω, (((m ω i / p i) ^ 2 : ℝ) : ℂ) ∂μ) =
      ((∫ ω, (m ω i / p i) ^ 2 ∂μ : ℝ) : ℂ) at hcomm
    rw [hcomm, bernoulli_sq_div_integral (fun ω ↦ hm01 ω i) (hp i) (hm_mean i)]
  have hint_a : Integrable
      (fun ω ↦ (y₀ c i * star (y₀ c' i)) * ((((m ω i / p i - 1) ^ 2 : ℝ) : ℂ))) μ :=
    (Complex.ofRealCLM.integrable_comp hreal_int).const_mul (y₀ c i * star (y₀ c' i))
  have hint_b : Integrable
      (fun ω ↦ y₀ c i * ((((m ω i / p i - 1) * (m ω i / p i) : ℝ) : ℂ) * star (ε ω c' i))) μ :=
    (hindep1.integrable_mul hcross_factor hstar_int).const_mul (y₀ c i)
  have hint_c : Integrable
      (fun ω ↦ star (y₀ c' i) * ((((m ω i / p i - 1) * (m ω i / p i) : ℝ) : ℂ) * ε ω c i)) μ :=
    (hindep2.integrable_mul hcross_factor (hε_int c i)).const_mul (star (y₀ c' i))
  have hint_d : Integrable
      (fun ω ↦ (((m ω i / p i) ^ 2 : ℝ) : ℂ) * (ε ω c i * star (ε ω c' i))) μ :=
    hindep3.integrable_mul hsq_factor (hεε_int c c' i)
  simp_rw [aliasingResidual_mul_star_expand]
  rw [integral_add_fun (integrable_add_fun (integrable_add_fun hint_a hint_b) hint_c) hint_d,
    integral_add_fun (integrable_add_fun hint_a hint_b) hint_c,
    integral_add_fun hint_a hint_b,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hcross1_mean, hcross2_mean, mul_zero, mul_zero, add_zero, add_zero, hnoise_mean]
  have hm_sq_C : (∫ ω, (((m ω i / p i - 1) ^ 2 : ℝ) : ℂ) ∂μ) = (((1 - p i) / p i : ℝ) : ℂ) := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm hreal_int
    change (∫ ω, (((m ω i / p i - 1) ^ 2 : ℝ) : ℂ) ∂μ) =
      ((∫ ω, (m ω i / p i - 1) ^ 2 ∂μ : ℝ) : ℂ) at hcomm
    rw [hcomm, bernoulli_centered_sq_integral (fun ω ↦ hm01 ω i) (hm_int i) (hp i) (hm_mean i)]
  rw [hm_sq_C]
  ring

/-- Surrogate expansion (Appendix equation (12)): when `Ψ̂_j^c = ξ_{c,j} Ψ̂_j` for all coils `c`,
the wavelet aliasing error `r_{0,j} - w_{0,j}` equals `∑_{c,i} Ψ̂_{ji} q_{c,i} ξ_{c,j}`. -/
theorem wavelet_error_eq_surrogate_sum [Fintype ι] [Fintype κ] [DecidableEq ι]
    {Ψ F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1) {S : κ → ι → ℂ} (hS : IsNormalizedCoils S)
    (ξ : ι → κ → ℂ) (j : ι)
    (happrox : ∀ c i, psiHatCoil Ψ S F c j i = ξ j c * psiHat Ψ F j i)
    (p m : ι → ℝ) (x₀ : ι → ℂ) (ε : κ → ι → ℂ) :
    waveletZeroFilledCoeffs Ψ F S p (coilMeasurement F S m x₀ ε) j - waveletTrueCoeffs Ψ x₀ j =
      ∑ c, ∑ i, psiHat Ψ F j i *
        aliasingResidual p m (coilTrueKSpace F S x₀) ε c i * ξ j c := by
  rw [waveletZeroFilledCoeffs_sub_waveletTrueCoeffs hF hS p m x₀ ε j]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, happrox c]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Claim 1 (conjugate-corrected Appendix equation (13)): under independent zero-mean k-space
residuals across locations `i` and Bernoulli sampling `m_i ∈ {0, 1}`,
`𝔼[|∑_{c,i} Ψ̂_{ji} q_{c,i} ξ_{c,j}|^2] = oracleAliasingVar Ψ F p y₀ Σ_ε ξ̄_j j`
where `[ξ̄_j]_c = star (ξ_{c,j})`. -/
theorem claim1_surrogate_aliasing_variance_conj [Fintype ι] [Fintype κ]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Ψ F : Matrix ι ι ℂ) {p : ι → ℝ} (hp : ∀ i, p i ≠ 0)
    (m : Ω → ι → ℝ) (y₀ : κ → ι → ℂ) (ε : Ω → κ → ι → ℂ)
    (sigmaEps : ι → κ → κ → ℂ) (ξ : ι → κ → ℂ) (j : ι)
    (hm01 : ∀ ω i, m ω i = 0 ∨ m ω i = 1)
    (hm_int : ∀ i, Integrable (fun ω ↦ m ω i) μ)
    (hm_mean : ∀ i, ∫ ω, m ω i ∂μ = p i)
    (hε_int : ∀ c i, Integrable (fun ω ↦ ε ω c i) μ)
    (hε_mean : ∀ c i, ∫ ω, ε ω c i ∂μ = 0)
    (hεε_int : ∀ c c' i, Integrable (fun ω ↦ ε ω c i * star (ε ω c' i)) μ)
    (hnoise_cov : ∀ c c' i, ∫ ω, ε ω c i * star (ε ω c' i) ∂μ = sigmaEps i c c')
    (hindep_ε : ∀ c i, ProbabilityTheory.IndepFun (fun ω ↦ m ω i) (fun ω ↦ ε ω c i) μ)
    (hindep_εε : ∀ c c' i,
      ProbabilityTheory.IndepFun (fun ω ↦ m ω i) (fun ω ↦ ε ω c i * star (ε ω c' i)) μ)
    (hint_cross : ∀ i i', Integrable
      (fun ω ↦ (psiHat Ψ F j i * ∑ c, aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c) *
        star (psiHat Ψ F j i' * ∑ c', aliasingResidual p (m ω) y₀ (ε ω) c' i' * ξ j c')) μ)
    (huncorr : ∀ i i', i ≠ i' →
      (∫ ω, (∑ c, aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c) *
        star (∑ c', aliasingResidual p (m ω) y₀ (ε ω) c' i' * ξ j c') ∂μ) = 0) :
    (∫ ω, ‖∑ c, ∑ i, psiHat Ψ F j i *
      aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c‖ ^ 2 ∂μ) =
      oracleAliasingVar Ψ F p (fun i c ↦ y₀ c i) sigmaEps
        (fun l c ↦ star (ξ l c)) j := by
  have hcov : ∀ c c' i,
      (∫ ω, aliasingResidual p (m ω) y₀ (ε ω) c i *
        star (aliasingResidual p (m ω) y₀ (ε ω) c' i) ∂μ) =
        (((1 - p i) / p i : ℝ) : ℂ) * (y₀ c i * star (y₀ c' i)) +
          (((1 / p i : ℝ) : ℂ) * sigmaEps i c c') :=
    fun c c' i ↦ aliasingResidual_cov_entry hp hm01 hm_int hm_mean hε_int hε_mean hεε_int
      hindep_ε hindep_εε y₀ sigmaEps hnoise_cov c c' i
  have hint_loc : ∀ i c c', Integrable
      (fun ω ↦ aliasingResidual p (m ω) y₀ (ε ω) c i *
        star (aliasingResidual p (m ω) y₀ (ε ω) c' i)) μ :=
    fun i c c' ↦ aliasingResidual_mul_star_integrable hm01 hm_int hε_int hεε_int
      hindep_ε hindep_εε y₀ c c' i
  have heq_fn : (fun ω ↦ ((‖∑ c, ∑ i, psiHat Ψ F j i *
      aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c‖ ^ 2 : ℝ) : ℂ)) =
      fun ω ↦ ∑ i, ∑ i',
        (psiHat Ψ F j i * ∑ c, aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c) *
        star (psiHat Ψ F j i' * ∑ c', aliasingResidual p (m ω) y₀ (ε ω) c' i' * ξ j c') := by
    ext ω
    rw [Complex.ofReal_pow, complex_normSq_cast']
    have hswap : (∑ c, ∑ i, psiHat Ψ F j i *
        aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c) =
        ∑ i, psiHat Ψ F j i * ∑ c, aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    rw [hswap, star_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hC_int : Integrable
      (fun ω ↦ ∑ i, ∑ i',
        (psiHat Ψ F j i * ∑ c, aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c) *
        star (psiHat Ψ F j i' * ∑ c', aliasingResidual p (m ω) y₀ (ε ω) c' i' * ξ j c')) μ :=
    integrable_finset_sum_complex _ fun i _ ↦
      integrable_finset_sum_complex _ fun i' _ ↦ hint_cross i i'
  have hint_norm : Integrable
      (fun ω ↦ ‖∑ c, ∑ i, psiHat Ψ F j i *
        aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c‖ ^ 2) μ :=
    Complex.reCLM.integrable_comp (heq_fn ▸ hC_int)
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint_norm
  change (∫ ω, ((‖∑ c, ∑ i, psiHat Ψ F j i *
    aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c‖ ^ 2 : ℝ) : ℂ) ∂μ) =
    ((∫ ω, ‖∑ c, ∑ i, psiHat Ψ F j i *
      aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c‖ ^ 2 ∂μ : ℝ) : ℂ) at hcomm
  have hdiag : ∀ i : ι,
      (∫ ω, ∑ i',
        (psiHat Ψ F j i * ∑ c, aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c) *
        star (psiHat Ψ F j i' * ∑ c', aliasingResidual p (m ω) y₀ (ε ω) c' i' * ξ j c') ∂μ) =
      (‖psiHat Ψ F j i‖ ^ 2 : ℂ) * ∑ c, ∑ c', ξ j c * star (ξ j c') *
        ((((1 - p i) / p i : ℝ) : ℂ) * (y₀ c i * star (y₀ c' i)) +
          (((1 / p i : ℝ) : ℂ) * sigmaEps i c c')) := by
    intro i
    rw [integral_finset_sum_complex _ fun i' _ ↦ hint_cross i i']
    rw [Finset.sum_eq_single i]
    · have hfactor : ∀ ω : Ω,
          (psiHat Ψ F j i * ∑ c, aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c) *
          star (psiHat Ψ F j i * ∑ c', aliasingResidual p (m ω) y₀ (ε ω) c' i * ξ j c') =
          (‖psiHat Ψ F j i‖ ^ 2 : ℂ) * ∑ c, ∑ c', (ξ j c * star (ξ j c')) *
            (aliasingResidual p (m ω) y₀ (ε ω) c i *
              star (aliasingResidual p (m ω) y₀ (ε ω) c' i)) := by
        intro ω
        rw [complex_normSq_cast', star_mul]
        simp_rw [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        ring
      simp_rw [hfactor]
      rw [integral_const_mul, integral_finset_sum_complex _ fun c _ ↦
        integrable_finset_sum_complex _ fun c' _ ↦ (hint_loc i c c').const_mul _]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [integral_finset_sum_complex _ fun c' _ ↦ (hint_loc i c c').const_mul _]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [integral_const_mul, hcov c c' i]
    · intro i' _ hii'
      have hfactor : ∀ ω : Ω,
          (psiHat Ψ F j i * ∑ c, aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c) *
          star (psiHat Ψ F j i' * ∑ c', aliasingResidual p (m ω) y₀ (ε ω) c' i' * ξ j c') =
          (psiHat Ψ F j i * star (psiHat Ψ F j i')) *
            ((∑ c, aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c) *
             star (∑ c', aliasingResidual p (m ω) y₀ (ε ω) c' i' * ξ j c')) := by
        intro ω
        rw [star_mul]
        ring
      simp_rw [hfactor]
      rw [integral_const_mul, huncorr i i' (Ne.symm hii'), mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hsumC : ((∫ ω, ‖∑ c, ∑ i, psiHat Ψ F j i *
      aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∑ c, ∑ c', star (star (ξ j c)) *
        (∑ i, (‖psiHat Ψ F j i‖ ^ 2 : ℂ) *
          ((((1 - p i) / p i : ℝ) : ℂ) * (y₀ c i * star (y₀ c' i)) +
            (((1 / p i : ℝ) : ℂ) * sigmaEps i c c'))) * star (ξ j c') := by
    rw [← hcomm, heq_fn, integral_finset_sum_complex _ fun i _ ↦
      integrable_finset_sum_complex _ fun i' _ ↦ hint_cross i i']
    simp_rw [hdiag, star_star]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hre := congrArg Complex.re hsumC
  simpa [oracleAliasingVar_def] using hre

/-- Verbatim Claim 1 identity (Appendix equation (13)) when `ξ_{c,j} ∈ ℝ` (`(ξ j c).im = 0`). -/
theorem claim1_surrogate_aliasing_variance_real [Fintype ι] [Fintype κ]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Ψ F : Matrix ι ι ℂ) {p : ι → ℝ} (hp : ∀ i, p i ≠ 0)
    (m : Ω → ι → ℝ) (y₀ : κ → ι → ℂ) (ε : Ω → κ → ι → ℂ)
    (sigmaEps : ι → κ → κ → ℂ) (ξ : ι → κ → ℂ) (j : ι)
    (hxi_real : ∀ c, (ξ j c).im = 0)
    (hm01 : ∀ ω i, m ω i = 0 ∨ m ω i = 1)
    (hm_int : ∀ i, Integrable (fun ω ↦ m ω i) μ)
    (hm_mean : ∀ i, ∫ ω, m ω i ∂μ = p i)
    (hε_int : ∀ c i, Integrable (fun ω ↦ ε ω c i) μ)
    (hε_mean : ∀ c i, ∫ ω, ε ω c i ∂μ = 0)
    (hεε_int : ∀ c c' i, Integrable (fun ω ↦ ε ω c i * star (ε ω c' i)) μ)
    (hnoise_cov : ∀ c c' i, ∫ ω, ε ω c i * star (ε ω c' i) ∂μ = sigmaEps i c c')
    (hindep_ε : ∀ c i, ProbabilityTheory.IndepFun (fun ω ↦ m ω i) (fun ω ↦ ε ω c i) μ)
    (hindep_εε : ∀ c c' i,
      ProbabilityTheory.IndepFun (fun ω ↦ m ω i) (fun ω ↦ ε ω c i * star (ε ω c' i)) μ)
    (hint_cross : ∀ i i', Integrable
      (fun ω ↦ (psiHat Ψ F j i * ∑ c, aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c) *
        star (psiHat Ψ F j i' * ∑ c', aliasingResidual p (m ω) y₀ (ε ω) c' i' * ξ j c')) μ)
    (huncorr : ∀ i i', i ≠ i' →
      (∫ ω, (∑ c, aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c) *
        star (∑ c', aliasingResidual p (m ω) y₀ (ε ω) c' i' * ξ j c') ∂μ) = 0) :
    (∫ ω, ‖∑ c, ∑ i, psiHat Ψ F j i *
      aliasingResidual p (m ω) y₀ (ε ω) c i * ξ j c‖ ^ 2 ∂μ) =
      oracleAliasingVar Ψ F p (fun i c ↦ y₀ c i) sigmaEps ξ j := by
  rw [claim1_surrogate_aliasing_variance_conj Ψ F hp m y₀ ε sigmaEps ξ j
    hm01 hm_int hm_mean hε_int hε_mean hεε_int hnoise_cov hindep_ε hindep_εε hint_cross huncorr]
  simp only [oracleAliasingVar_def]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
  congr 1
  · congr 1
    exact congrArg star (Complex.conj_eq_iff_im.mpr (hxi_real c))
  · exact Complex.conj_eq_iff_im.mpr (hxi_real c')

/-- End-to-end Claim 1 (conjugate-corrected Appendix equation (13)): combining the wavelet error
decomposition (`wavelet_error_eq_surrogate_sum`) with `claim1_surrogate_aliasing_variance_conj`,
when `Ψ̂_j^c = ξ_{c,j} Ψ̂_j` and `y_{0,c} = F S_c x_0`,
`𝔼[|r_{0,j} - w_{0,j}|^2]` equals
`oracleAliasingVar Ψ F p (fun i c ↦ coilTrueKSpace F S x₀ c i) Σ_ε ξ̄_j j`. -/
theorem claim1_wavelet_aliasing_variance_conj [Fintype ι] [Fintype κ] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ψ F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1) {S : κ → ι → ℂ} (hS : IsNormalizedCoils S)
    {p : ι → ℝ} (hp : ∀ i, p i ≠ 0)
    (m : Ω → ι → ℝ) (x₀ : ι → ℂ) (ε : Ω → κ → ι → ℂ)
    (sigmaEps : ι → κ → κ → ℂ) (ξ : ι → κ → ℂ) (j : ι)
    (happrox : ∀ c i, psiHatCoil Ψ S F c j i = ξ j c * psiHat Ψ F j i)
    (hm01 : ∀ ω i, m ω i = 0 ∨ m ω i = 1)
    (hm_int : ∀ i, Integrable (fun ω ↦ m ω i) μ)
    (hm_mean : ∀ i, ∫ ω, m ω i ∂μ = p i)
    (hε_int : ∀ c i, Integrable (fun ω ↦ ε ω c i) μ)
    (hε_mean : ∀ c i, ∫ ω, ε ω c i ∂μ = 0)
    (hεε_int : ∀ c c' i, Integrable (fun ω ↦ ε ω c i * star (ε ω c' i)) μ)
    (hnoise_cov : ∀ c c' i, ∫ ω, ε ω c i * star (ε ω c' i) ∂μ = sigmaEps i c c')
    (hindep_ε : ∀ c i, ProbabilityTheory.IndepFun (fun ω ↦ m ω i) (fun ω ↦ ε ω c i) μ)
    (hindep_εε : ∀ c c' i,
      ProbabilityTheory.IndepFun (fun ω ↦ m ω i) (fun ω ↦ ε ω c i * star (ε ω c' i)) μ)
    (hint_cross : ∀ i i', Integrable
      (fun ω ↦
        (psiHat Ψ F j i *
          ∑ c, aliasingResidual p (m ω) (coilTrueKSpace F S x₀) (ε ω) c i * ξ j c) *
        star (psiHat Ψ F j i' *
          ∑ c', aliasingResidual p (m ω) (coilTrueKSpace F S x₀) (ε ω) c' i' * ξ j c')) μ)
    (huncorr : ∀ i i', i ≠ i' →
      (∫ ω, (∑ c, aliasingResidual p (m ω) (coilTrueKSpace F S x₀) (ε ω) c i * ξ j c) *
        star (∑ c', aliasingResidual p (m ω) (coilTrueKSpace F S x₀) (ε ω) c' i' * ξ j c')
        ∂μ) = 0) :
    (∫ ω, ‖waveletZeroFilledCoeffs Ψ F S p (coilMeasurement F S (m ω) x₀ (ε ω)) j -
      waveletTrueCoeffs Ψ x₀ j‖ ^ 2 ∂μ) =
      oracleAliasingVar Ψ F p (fun i c ↦ coilTrueKSpace F S x₀ c i) sigmaEps
        (fun l c ↦ star (ξ l c)) j := by
  simp_rw [wavelet_error_eq_surrogate_sum hF hS ξ j happrox]
  exact claim1_surrogate_aliasing_variance_conj Ψ F hp m (coilTrueKSpace F S x₀) ε sigmaEps ξ j
    hm01 hm_int hm_mean hε_int hε_mean hεε_int hnoise_cov hindep_ε hindep_εε hint_cross huncorr

/-- End-to-end verbatim Claim 1 (Appendix equation (13)) when `ξ_{c,j} ∈ ℝ`. -/
theorem claim1_wavelet_aliasing_variance_real [Fintype ι] [Fintype κ] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ψ F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1) {S : κ → ι → ℂ} (hS : IsNormalizedCoils S)
    {p : ι → ℝ} (hp : ∀ i, p i ≠ 0)
    (m : Ω → ι → ℝ) (x₀ : ι → ℂ) (ε : Ω → κ → ι → ℂ)
    (sigmaEps : ι → κ → κ → ℂ) (ξ : ι → κ → ℂ) (j : ι)
    (hxi_real : ∀ c, (ξ j c).im = 0)
    (happrox : ∀ c i, psiHatCoil Ψ S F c j i = ξ j c * psiHat Ψ F j i)
    (hm01 : ∀ ω i, m ω i = 0 ∨ m ω i = 1)
    (hm_int : ∀ i, Integrable (fun ω ↦ m ω i) μ)
    (hm_mean : ∀ i, ∫ ω, m ω i ∂μ = p i)
    (hε_int : ∀ c i, Integrable (fun ω ↦ ε ω c i) μ)
    (hε_mean : ∀ c i, ∫ ω, ε ω c i ∂μ = 0)
    (hεε_int : ∀ c c' i, Integrable (fun ω ↦ ε ω c i * star (ε ω c' i)) μ)
    (hnoise_cov : ∀ c c' i, ∫ ω, ε ω c i * star (ε ω c' i) ∂μ = sigmaEps i c c')
    (hindep_ε : ∀ c i, ProbabilityTheory.IndepFun (fun ω ↦ m ω i) (fun ω ↦ ε ω c i) μ)
    (hindep_εε : ∀ c c' i,
      ProbabilityTheory.IndepFun (fun ω ↦ m ω i) (fun ω ↦ ε ω c i * star (ε ω c' i)) μ)
    (hint_cross : ∀ i i', Integrable
      (fun ω ↦
        (psiHat Ψ F j i *
          ∑ c, aliasingResidual p (m ω) (coilTrueKSpace F S x₀) (ε ω) c i * ξ j c) *
        star (psiHat Ψ F j i' *
          ∑ c', aliasingResidual p (m ω) (coilTrueKSpace F S x₀) (ε ω) c' i' * ξ j c')) μ)
    (huncorr : ∀ i i', i ≠ i' →
      (∫ ω, (∑ c, aliasingResidual p (m ω) (coilTrueKSpace F S x₀) (ε ω) c i * ξ j c) *
        star (∑ c', aliasingResidual p (m ω) (coilTrueKSpace F S x₀) (ε ω) c' i' * ξ j c')
        ∂μ) = 0) :
    (∫ ω, ‖waveletZeroFilledCoeffs Ψ F S p (coilMeasurement F S (m ω) x₀ (ε ω)) j -
      waveletTrueCoeffs Ψ x₀ j‖ ^ 2 ∂μ) =
      oracleAliasingVar Ψ F p (fun i c ↦ coilTrueKSpace F S x₀ c i) sigmaEps ξ j := by
  simp_rw [wavelet_error_eq_surrogate_sum hF hS ξ j happrox]
  exact claim1_surrogate_aliasing_variance_real Ψ F hp m (coilTrueKSpace F S x₀) ε sigmaEps ξ j
    hxi_real hm01 hm_int hm_mean hε_int hε_mean hεε_int hnoise_cov hindep_ε hindep_εε
    hint_cross huncorr

/-- Concrete counterexample showing that for complex coil-spectral weights `ξ_j = (1, i)`
(`N_c = 2`, `N = 1`, `p_0 = 1/2`, `Σ_{ε,0}^2 = 0`, `Ψ = F = I_1`, `y_{0,0} = (1, i)`), omitting
the complex conjugate on `ξ_j` in equation (13) yields `0` on the left-hand side
(`|∑_c ξ_c y_{0,c}|^2 = 0`) versus `4` on the right-hand side (`Re(ξ^H (y_0 y_0^H) ξ) = 4`). -/
theorem claim1_complex_xi_counterexample :
    let Ψ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let F : Matrix (Fin 1) (Fin 1) ℂ := 1
    let p : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let y₀ : Fin 1 → Fin 2 → ℂ := fun _ c ↦ if c = 0 then 1 else Complex.I
    let sigmaEps : Fin 1 → Fin 2 → Fin 2 → ℂ := 0
    let ξ : Fin 1 → Fin 2 → ℂ := fun _ c ↦ if c = 0 then 1 else Complex.I
    ((1 - p 0) / p 0) * ‖∑ c : Fin 2, y₀ 0 c * ξ 0 c‖ ^ 2 = 0 ∧
      oracleAliasingVar Ψ F p y₀ sigmaEps ξ 0 = 4 := by
  dsimp only
  constructor
  · simp [Fin.sum_univ_two, Complex.I_mul_I]
  · simp [oracleAliasingVar_def, psiHat_apply, Fin.sum_univ_two, Complex.conj_I,
      Complex.I_mul_I]
    norm_num

/-- Claim 2 (`clm:imp_samp`, Appendix equation (15)–(17)): the empirical multi-coil wavelet-domain
error estimator `τ_j` is unbiased, `𝔼[τ_j] = oracleAliasingVar Ψ F p y_0 Σ_ε ξ j`, under
Bernoulli sampling `m_i ∈ {0, 1}` (`𝔼[m_i] = p_i ≠ 0`) and independent zero-mean noise `ε_i`
with covariance `Σ_{ε,i}^2`. -/
theorem claim2_aliasingModel_unbiased [Fintype ι] [Fintype κ]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Ψ F : Matrix ι ι ℂ) {p : ι → ℝ} (hp : ∀ i, p i ≠ 0)
    (m : Ω → ι → ℝ) (y₀ : ι → κ → ℂ) (ε : Ω → ι → κ → ℂ)
    (sigmaEps : ι → κ → κ → ℂ) (ξ : ι → κ → ℂ) (j : ι)
    (hm01 : ∀ ω i, m ω i = 0 ∨ m ω i = 1)
    (hm_int : ∀ i, Integrable (fun ω ↦ m ω i) μ)
    (hm_mean : ∀ i, ∫ ω, m ω i ∂μ = p i)
    (hmε1_int : ∀ i c, Integrable (fun ω ↦ (m ω i : ℂ) * star (ε ω i c)) μ)
    (hmε1_mean : ∀ i c, (∫ ω, (m ω i : ℂ) * star (ε ω i c) ∂μ) = 0)
    (hmε2_int : ∀ i c, Integrable (fun ω ↦ (m ω i : ℂ) * ε ω i c) μ)
    (hmε2_mean : ∀ i c, (∫ ω, (m ω i : ℂ) * ε ω i c ∂μ) = 0)
    (hmεε_int : ∀ i c c', Integrable
      (fun ω ↦ (m ω i : ℂ) * (ε ω i c * star (ε ω i c'))) μ)
    (hmεε_mean : ∀ i c c',
      (∫ ω, (m ω i : ℂ) * (ε ω i c * star (ε ω i c')) ∂μ) =
        (p i : ℂ) * sigmaEps i c c') :
    (∫ ω, aliasingModel Ψ F p (m ω)
      (fun i c ↦ (m ω i : ℂ) * (y₀ i c + ε ω i c)) sigmaEps ξ j ∂μ) =
      oracleAliasingVar Ψ F p y₀ sigmaEps ξ j := by
  let term : Ω → ι → κ → κ → ℂ := fun ω i c c' ↦
    ((((1 - p i) / p i : ℝ) : ℂ) *
      (((m ω i : ℂ) * (y₀ i c + ε ω i c)) *
        star ((m ω i : ℂ) * (y₀ i c' + ε ω i c'))) + sigmaEps i c c') *
    (((m ω i / p i : ℝ) : ℂ))
  have hterm_exp : ∀ (ω : Ω) (i : ι) (c c' : κ),
      term ω i c c' =
      ((((1 - p i) / p i ^ 2 : ℝ) : ℂ) * (y₀ i c * star (y₀ i c'))) * (m ω i : ℂ) +
      ((((1 - p i) / p i ^ 2 : ℝ) : ℂ) * y₀ i c) * ((m ω i : ℂ) * star (ε ω i c')) +
      ((((1 - p i) / p i ^ 2 : ℝ) : ℂ) * star (y₀ i c')) * ((m ω i : ℂ) * ε ω i c) +
      (((1 - p i) / p i ^ 2 : ℝ) : ℂ) * ((m ω i : ℂ) * (ε ω i c * star (ε ω i c'))) +
      (((1 / p i : ℝ) : ℂ) * sigmaEps i c c') * (m ω i : ℂ) := by
    intro ω i c c'
    dsimp only [term]
    have hm2 : (m ω i : ℂ) * (m ω i : ℂ) = (m ω i : ℂ) :=
      bernoulli_complex_pow_two (fun ω' ↦ hm01 ω' i) ω
    have hm3 : (m ω i : ℂ) * (m ω i : ℂ) * (m ω i : ℂ) = (m ω i : ℂ) :=
      bernoulli_complex_pow_three (fun ω' ↦ hm01 ω' i) ω
    simp only [star_mul, star_add, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    calc
      (((1 - (p i : ℂ)) / (p i : ℂ)) *
          ((m ω i : ℂ) * (y₀ i c + ε ω i c) *
            ((starRingEnd ℂ (y₀ i c') + starRingEnd ℂ (ε ω i c')) * (m ω i : ℂ))) +
          sigmaEps i c c') * ((m ω i : ℂ) / (p i : ℂ))
        = ((1 - (p i : ℂ)) / ((p i : ℂ) ^ 2)) *
            ((m ω i : ℂ) * (m ω i : ℂ) * (m ω i : ℂ)) *
            ((y₀ i c + ε ω i c) * (starRingEnd ℂ (y₀ i c') + starRingEnd ℂ (ε ω i c'))) +
          (1 / (p i : ℂ)) * sigmaEps i c c' * ((m ω i : ℂ) * (m ω i : ℂ)) +
          (1 / (p i : ℂ)) * sigmaEps i c c' *
            ((m ω i : ℂ) - (m ω i : ℂ) * (m ω i : ℂ)) := by ring
      _ = ((1 - (p i : ℂ)) / ((p i : ℂ) ^ 2)) * (m ω i : ℂ) *
            ((y₀ i c + ε ω i c) * (starRingEnd ℂ (y₀ i c') + starRingEnd ℂ (ε ω i c'))) +
          (1 / (p i : ℂ)) * sigmaEps i c c' * (m ω i : ℂ) := by
            rw [hm3, hm2]
            ring
      _ = ((1 - (p i : ℂ)) / (p i : ℂ) ^ 2 * (y₀ i c * starRingEnd ℂ (y₀ i c'))) * (m ω i : ℂ) +
          ((1 - (p i : ℂ)) / (p i : ℂ) ^ 2 * y₀ i c) *
            ((m ω i : ℂ) * starRingEnd ℂ (ε ω i c')) +
          ((1 - (p i : ℂ)) / (p i : ℂ) ^ 2 * starRingEnd ℂ (y₀ i c')) *
            ((m ω i : ℂ) * ε ω i c) +
          ((1 - (p i : ℂ)) / (p i : ℂ) ^ 2) *
            ((m ω i : ℂ) * (ε ω i c * starRingEnd ℂ (ε ω i c'))) +
          (1 / (p i : ℂ) * sigmaEps i c c') * (m ω i : ℂ) := by ring
  have hint_term : ∀ (i : ι) (c c' : κ), Integrable (fun ω ↦ term ω i c c') μ := by
    intro i c c'
    simp_rw [hterm_exp _ i c c']
    have hmC : Integrable (fun ω ↦ (m ω i : ℂ)) μ :=
      Complex.ofRealCLM.integrable_comp (hm_int i)
    have h1 := hmC.const_mul ((((1 - p i) / p i ^ 2 : ℝ) : ℂ) * (y₀ i c * star (y₀ i c')))
    have h2 := (hmε1_int i c').const_mul ((((1 - p i) / p i ^ 2 : ℝ) : ℂ) * y₀ i c)
    have h3 := (hmε2_int i c).const_mul ((((1 - p i) / p i ^ 2 : ℝ) : ℂ) * star (y₀ i c'))
    have h4 := (hmεε_int i c c').const_mul (((1 - p i) / p i ^ 2 : ℝ) : ℂ)
    have h5 := hmC.const_mul (((1 / p i : ℝ) : ℂ) * sigmaEps i c c')
    exact integrable_add_fun
      (integrable_add_fun (integrable_add_fun (integrable_add_fun h1 h2) h3) h4) h5
  have hint_term_val : ∀ (i : ι) (c c' : κ),
      (∫ ω, term ω i c c' ∂μ) =
        (((1 - p i) / p i : ℝ) : ℂ) * (y₀ i c * star (y₀ i c')) +
          (((1 / p i : ℝ) : ℂ) * sigmaEps i c c') := by
    intro i c c'
    simp_rw [hterm_exp _ i c c']
    have hmC : Integrable (fun ω ↦ (m ω i : ℂ)) μ :=
      Complex.ofRealCLM.integrable_comp (hm_int i)
    have h1 := hmC.const_mul ((((1 - p i) / p i ^ 2 : ℝ) : ℂ) * (y₀ i c * star (y₀ i c')))
    have h2 := (hmε1_int i c').const_mul ((((1 - p i) / p i ^ 2 : ℝ) : ℂ) * y₀ i c)
    have h3 := (hmε2_int i c).const_mul ((((1 - p i) / p i ^ 2 : ℝ) : ℂ) * star (y₀ i c'))
    have h4 := (hmεε_int i c c').const_mul (((1 - p i) / p i ^ 2 : ℝ) : ℂ)
    have h5 := hmC.const_mul (((1 / p i : ℝ) : ℂ) * sigmaEps i c c')
    have hmC_val : (∫ ω, (m ω i : ℂ) ∂μ) = (p i : ℂ) := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm (hm_int i)
      change (∫ ω, (m ω i : ℂ) ∂μ) = ((∫ ω, m ω i ∂μ : ℝ) : ℂ) at hcomm
      rw [hcomm, hm_mean i]
    rw [integral_add_fun
        (integrable_add_fun (integrable_add_fun (integrable_add_fun h1 h2) h3) h4) h5,
      integral_add_fun (integrable_add_fun (integrable_add_fun h1 h2) h3) h4,
      integral_add_fun (integrable_add_fun h1 h2) h3,
      integral_add_fun h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      hmC_val, hmε1_mean i c', hmε2_mean i c, hmεε_mean i c c']
    have hpC : (p i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp i)
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
      mul_zero, add_zero]
    field_simp [hpC]
    ring
  let outer : Ω → ℂ := fun ω ↦ ∑ c, ∑ c', star (ξ j c) *
    (∑ i, (‖psiHat Ψ F j i‖ ^ 2 : ℂ) * term ω i c c') * ξ j c'
  have hint_inner : ∀ c c', Integrable
      (fun ω ↦ star (ξ j c) * (∑ i, (‖psiHat Ψ F j i‖ ^ 2 : ℂ) * term ω i c c') * ξ j c') μ := by
    intro c c'
    have hrew : (fun ω ↦ star (ξ j c) *
        (∑ i, (‖psiHat Ψ F j i‖ ^ 2 : ℂ) * term ω i c c') * ξ j c') =
        fun ω ↦ (star (ξ j c) * ξ j c') *
          ∑ i, (‖psiHat Ψ F j i‖ ^ 2 : ℂ) * term ω i c c' := by
      ext ω
      ring
    rw [hrew]
    exact (integrable_finset_sum_complex _ fun i _ ↦ (hint_term i c c').const_mul _).const_mul _
  have hint_outer : Integrable outer μ :=
    integrable_finset_sum_complex _ fun c _ ↦
      integrable_finset_sum_complex _ fun c' _ ↦ hint_inner c c'
  have hcomm := Complex.reCLM.integral_comp_comm hint_outer
  have hL_eq : (∫ ω, aliasingModel Ψ F p (m ω)
      (fun i c ↦ (m ω i : ℂ) * (y₀ i c + ε ω i c)) sigmaEps ξ j ∂μ) =
      Complex.re (∫ ω, outer ω ∂μ) := by
    have hpt : (fun ω ↦ aliasingModel Ψ F p (m ω)
        (fun i c ↦ (m ω i : ℂ) * (y₀ i c + ε ω i c)) sigmaEps ξ j) =
        fun ω ↦ Complex.reCLM (outer ω) := by
      ext ω
      simp only [aliasingModel_def, outer, term, Complex.reCLM_apply, mul_assoc]
    rw [hpt]
    exact hcomm
  rw [hL_eq]
  have houter_val : (∫ ω, outer ω ∂μ) =
      ∑ c, ∑ c', star (ξ j c) *
        (∑ i, (‖psiHat Ψ F j i‖ ^ 2 : ℂ) *
          ((((1 - p i) / p i : ℝ) : ℂ) * (y₀ i c * star (y₀ i c')) +
            (((1 / p i : ℝ) : ℂ) * sigmaEps i c c'))) * ξ j c' := by
    dsimp only [outer]
    rw [integral_finset_sum_complex _ fun c _ ↦
      integrable_finset_sum_complex _ fun c' _ ↦ hint_inner c c']
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_finset_sum_complex _ fun c' _ ↦ hint_inner c c']
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    have hrew : (fun ω ↦ star (ξ j c) *
        (∑ i, (‖psiHat Ψ F j i‖ ^ 2 : ℂ) * term ω i c c') * ξ j c') =
        fun ω ↦ (star (ξ j c) * ξ j c') *
          ∑ i, (‖psiHat Ψ F j i‖ ^ 2 : ℂ) * term ω i c c' := by
      ext ω
      ring
    rw [hrew, integral_const_mul,
      integral_finset_sum_complex _ fun i _ ↦ (hint_term i c c').const_mul _]
    simp_rw [integral_const_mul, hint_term_val]
    ring
  rw [houter_val]
  rfl

end Claims

end Papers.arxiv_2203_04180

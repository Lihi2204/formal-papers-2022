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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Multi-Coil Compressed Sensing MRI Forward Model and Wavelet Aliasing

Formalizes the multi-coil k-space acquisition model, density-compensated zero-filled image
reconstruction, wavelet-domain aliasing residual decomposition, least-squares coil-spectral
scaling factors, and multi-coil wavelet-domain aliasing variance estimators for Parallel Variable
Density Approximate Message Passing (P-VDAMP).

## Main declarations

- `coilTrueKSpace`: noiseless coil-weighted Fourier coefficients `y_{0,c} = F S_c x_0`.
- `coilMeasurement`: undersampled noisy k-space measurements `y_c = M_Ω (F S_c x_0 + ε_c)`.
- `zeroFilledEstimate`: density-compensated coil-combined zero-filled estimate `x̂_0`.
- `zeroFilledEstimate_unbiased`: unbiasedness of `x̂_0` under Bernoulli sampling and
  zero-mean noise.
- `waveletZeroFilledCoeffs_sub_waveletTrueCoeffs`: decomposition of `r_0 - w_0` via `q_c`.
- `coilSpectralScale`: least-squares optimal scalar `ξ_{c,j}` approximating `Ψ̂_j^c ≈ ξ_{c,j} Ψ̂_j`.
- `coilSpectralScale_normSq_eq`: Pythagorean identity establishing global optimality of `ξ_{c,j}`.
- `aliasingModel`: empirical multi-coil wavelet-domain error covariance estimator `τ_j`.
- `oracleAliasingVar`: ground-truth k-space multi-coil wavelet-domain aliasing variance expression.

## Source correspondence

Corresponds to Section II-A (`sec:err_prop`, equations (1)–(3)) and the preliminary Appendix
derivations (equations (9)–(11)) of `manuscript.tex`
(`arXiv:2203.04180v3`).

## Formalization Notes

In `manuscript.tex` line 105, `ξ_{c,j}` is written with
`Diag(S_c)` rather than `Diag(S_c^H)`, whereas Algorithm 1 (line 149) and the Appendix
derivation (line 356) both use `Diag(S_c^H)` as required by least-squares optimality of
`‖Ψ̂_j^c - ξ Ψ̂_j‖_2^2`. We follow Algorithm 1 and the Appendix (`Diag(S_c^H)`).
-/

@[expose] public section

namespace Papers.arxiv_2203_04180

open scoped Matrix ComplexConjugate

universe u v

section ForwardModel

variable {ι : Type u} {κ : Type v}

/-- Noiseless coil-weighted Fourier coefficients `y_{0,c} = F S_c x_0` on coil `c`. -/
def coilTrueKSpace [Fintype ι] (F : Matrix ι ι ℂ) (S : κ → ι → ℂ) (x₀ : ι → ℂ) (c : κ) :
    ι → ℂ :=
  F.mulVec fun i ↦ S c i * x₀ i

lemma coilTrueKSpace_def [Fintype ι] (F : Matrix ι ι ℂ) (S : κ → ι → ℂ) (x₀ : ι → ℂ) (c : κ) :
    coilTrueKSpace F S x₀ c = F.mulVec fun i ↦ S c i * x₀ i :=
  rfl

@[simp]
lemma coilTrueKSpace_apply [Fintype ι] (F : Matrix ι ι ℂ) (S : κ → ι → ℂ) (x₀ : ι → ℂ)
    (c : κ) (i : ι) :
    coilTrueKSpace F S x₀ c i = ∑ k, F i k * (S c k * x₀ k) :=
  rfl

/-- Undersampled noisy k-space measurement `y_c = M_Ω (F S_c x_0 + ε_c)` on coil `c`, where `m i`
is the diagonal entry of the sampling mask `M_Ω`. -/
def coilMeasurement [Fintype ι] (F : Matrix ι ι ℂ) (S : κ → ι → ℂ) (m : ι → ℝ) (x₀ : ι → ℂ)
    (ε : κ → ι → ℂ) (c : κ) : ι → ℂ :=
  fun i ↦ (m i : ℂ) * (coilTrueKSpace F S x₀ c i + ε c i)

lemma coilMeasurement_def [Fintype ι] (F : Matrix ι ι ℂ) (S : κ → ι → ℂ) (m : ι → ℝ) (x₀ : ι → ℂ)
    (ε : κ → ι → ℂ) (c : κ) :
    coilMeasurement F S m x₀ ε c = fun i ↦ (m i : ℂ) * (coilTrueKSpace F S x₀ c i + ε c i) :=
  rfl

@[simp]
lemma coilMeasurement_apply [Fintype ι] (F : Matrix ι ι ℂ) (S : κ → ι → ℂ) (m : ι → ℝ)
    (x₀ : ι → ℂ) (ε : κ → ι → ℂ) (c : κ) (i : ι) :
    coilMeasurement F S m x₀ ε c i = (m i : ℂ) * (coilTrueKSpace F S x₀ c i + ε c i) :=
  rfl

/-- Density-compensated coil-combined zero-filled image estimate
`x̂_0 = ∑_c S_c^H F^H P^{-1} y_c` from k-space measurements `y` and sampling probabilities `p`. -/
noncomputable def zeroFilledEstimate [Fintype ι] [Fintype κ] (F : Matrix ι ι ℂ) (S : κ → ι → ℂ)
    (p : ι → ℝ) (y : κ → ι → ℂ) : ι → ℂ :=
  fun k ↦ ∑ c, star (S c k) * Fᴴ.mulVec (fun i ↦ ((p i)⁻¹ : ℂ) * y c i) k

lemma zeroFilledEstimate_def [Fintype ι] [Fintype κ] (F : Matrix ι ι ℂ) (S : κ → ι → ℂ)
    (p : ι → ℝ) (y : κ → ι → ℂ) :
    zeroFilledEstimate F S p y =
      fun k ↦ ∑ c, star (S c k) * Fᴴ.mulVec (fun i ↦ ((p i)⁻¹ : ℂ) * y c i) k :=
  rfl

@[simp]
lemma zeroFilledEstimate_apply [Fintype ι] [Fintype κ] (F : Matrix ι ι ℂ) (S : κ → ι → ℂ)
    (p : ι → ℝ) (y : κ → ι → ℂ) (k : ι) :
    zeroFilledEstimate F S p y k =
      ∑ c, star (S c k) * ∑ i, star (F i k) * (((p i)⁻¹ : ℂ) * y c i) := by
  simp [zeroFilledEstimate_def, Matrix.mulVec, dotProduct]

/-- Coil sensitivity normalization `∑_c S_c^H S_c = I_N`. -/
def IsNormalizedCoils [Fintype κ] (S : κ → ι → ℂ) : Prop :=
  ∀ k, ∑ c, star (S c k) * S c k = 1

/-- Reconstruction of `x_0` from noiseless full k-space data `y_{0,c} = F S_c x_0` when `F` is
unitary (`F^H F = I`) and the coils satisfy `∑_c S_c^H S_c = I`. -/
theorem sum_coil_adjoint_fourier_trueKSpace [Fintype ι] [Fintype κ] [DecidableEq ι]
    {F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1) {S : κ → ι → ℂ} (hS : IsNormalizedCoils S)
    (x₀ : ι → ℂ) (k : ι) :
    (∑ c, star (S c k) * Fᴴ.mulVec (coilTrueKSpace F S x₀ c) k) = x₀ k := by
  have hFmul : ∀ v : ι → ℂ, Fᴴ.mulVec (F.mulVec v) k = v k := by
    intro v
    rw [Matrix.mulVec_mulVec, hF, Matrix.one_mulVec]
  simp only [coilTrueKSpace_def, hFmul]
  calc
    ∑ c, star (S c k) * (S c k * x₀ k)
      = (∑ c, star (S c k) * S c k) * x₀ k := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          ring
    _ = 1 * x₀ k := by rw [hS k]
    _ = x₀ k := one_mul _

private lemma integrable_finset_sum' {Ω α : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (s : Finset α) {f : α → Ω → ℂ}
    (hf : ∀ a ∈ s, MeasureTheory.Integrable (f a) μ) :
    MeasureTheory.Integrable (fun ω ↦ ∑ a ∈ s, f a ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum' {Ω α : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (s : Finset α) {f : α → Ω → ℂ}
    (hf : ∀ a ∈ s, MeasureTheory.Integrable (f a) μ) :
    (∫ ω, ∑ a ∈ s, f a ω ∂μ) = ∑ a ∈ s, ∫ ω, f a ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum' s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
        ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- Unbiasedness of the density-compensated zero-filled estimate `x̂_0` under independent Bernoulli
sampling (`𝔼[m_i] = p_i > 0`) and zero-mean additive measurement noise (`𝔼[ε_{c,i}] = 0`). -/
theorem zeroFilledEstimate_unbiased [Fintype ι] [Fintype κ] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1) {S : κ → ι → ℂ} (hS : IsNormalizedCoils S)
    {p : ι → ℝ} (hp : ∀ i, p i ≠ 0) {m : Ω → ι → ℝ} {ε : Ω → κ → ι → ℂ}
    (hm_int : ∀ i, MeasureTheory.Integrable (fun ω ↦ m ω i) μ)
    (hm_mean : ∀ i, ∫ ω, m ω i ∂μ = p i)
    (hmε_int : ∀ c i, MeasureTheory.Integrable (fun ω ↦ (m ω i : ℂ) * ε ω c i) μ)
    (hmε_mean : ∀ c i, ∫ ω, (m ω i : ℂ) * ε ω c i ∂μ = 0)
    (x₀ : ι → ℂ) (k : ι) :
    (∫ ω, zeroFilledEstimate F S p (coilMeasurement F S (m ω) x₀ (ε ω)) k ∂μ) = x₀ k := by
  have hsplit_term : ∀ (c : κ) (i : ι) (ω : Ω),
      star (S c k) * (star (F i k) *
        (((p i)⁻¹ : ℂ) * coilMeasurement F S (m ω) x₀ (ε ω) c i)) =
        (star (S c k) * star (F i k) * ((p i)⁻¹ : ℂ) * coilTrueKSpace F S x₀ c i) *
          (m ω i : ℂ) +
        (star (S c k) * star (F i k) * ((p i)⁻¹ : ℂ)) * ((m ω i : ℂ) * ε ω c i) := by
    intro c i ω
    simp only [coilMeasurement_apply]
    ring
  have hint_term : ∀ (c : κ) (i : ι), MeasureTheory.Integrable
      (fun ω ↦ star (S c k) * (star (F i k) *
        (((p i)⁻¹ : ℂ) * coilMeasurement F S (m ω) x₀ (ε ω) c i))) μ := by
    intro c i
    simp_rw [hsplit_term c i]
    exact ((Complex.ofRealCLM.integrable_comp (hm_int i)).const_mul _).add
      ((hmε_int c i).const_mul _)
  have hterm : ∀ (c : κ) (i : ι),
      (∫ ω, star (S c k) * (star (F i k) *
        (((p i)⁻¹ : ℂ) * coilMeasurement F S (m ω) x₀ (ε ω) c i)) ∂μ) =
        star (S c k) * (star (F i k) * coilTrueKSpace F S x₀ c i) := by
    intro c i
    simp_rw [hsplit_term c i]
    have hint1 : MeasureTheory.Integrable
        (fun ω ↦ (star (S c k) * star (F i k) * ((p i)⁻¹ : ℂ) * coilTrueKSpace F S x₀ c i) *
          (m ω i : ℂ)) μ :=
      (Complex.ofRealCLM.integrable_comp (hm_int i)).const_mul _
    have hint2 : MeasureTheory.Integrable
        (fun ω ↦ (star (S c k) * star (F i k) * ((p i)⁻¹ : ℂ)) * ((m ω i : ℂ) * ε ω c i)) μ :=
      (hmε_int c i).const_mul _
    rw [MeasureTheory.integral_add hint1 hint2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      hmε_mean c i, mul_zero, add_zero]
    have hmC : (∫ ω, (m ω i : ℂ) ∂μ) = (p i : ℂ) := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm (hm_int i)
      change (∫ ω, (m ω i : ℂ) ∂μ) = ((∫ ω, m ω i ∂μ : ℝ) : ℂ) at hcomm
      rw [hcomm, hm_mean i]
    rw [hmC]
    have hpC : (p i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp i)
    calc
      star (S c k) * star (F i k) * ((p i)⁻¹ : ℂ) * coilTrueKSpace F S x₀ c i * (p i : ℂ)
        = star (S c k) * (star (F i k) * coilTrueKSpace F S x₀ c i) *
            (((p i)⁻¹ : ℂ) * (p i : ℂ)) := by ring
      _ = star (S c k) * (star (F i k) * coilTrueKSpace F S x₀ c i) * 1 := by
            rw [inv_mul_cancel₀ hpC]
      _ = star (S c k) * (star (F i k) * coilTrueKSpace F S x₀ c i) := mul_one _
  have hint_inner : ∀ c : κ, MeasureTheory.Integrable
      (fun ω ↦ star (S c k) * ∑ i, star (F i k) *
        (((p i)⁻¹ : ℂ) * coilMeasurement F S (m ω) x₀ (ε ω) c i)) μ := by
    intro c
    simp_rw [Finset.mul_sum]
    exact integrable_finset_sum' _ fun i _ ↦ hint_term c i
  simp only [zeroFilledEstimate_apply]
  rw [integral_finset_sum' _ fun c _ ↦ hint_inner c]
  have hsum_c : ∀ c : κ,
      (∫ ω, star (S c k) * ∑ i, star (F i k) *
        (((p i)⁻¹ : ℂ) * coilMeasurement F S (m ω) x₀ (ε ω) c i) ∂μ) =
        star (S c k) * Fᴴ.mulVec (coilTrueKSpace F S x₀ c) k := by
    intro c
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum' _ fun i _ ↦ hint_term c i]
    simp_rw [hterm c]
    rw [← Finset.mul_sum]
    rfl
  simp_rw [hsum_c]
  exact sum_coil_adjoint_fourier_trueKSpace hF hS x₀ k

end ForwardModel

section WaveletAliasing

variable {ι : Type u} {κ : Type v}

/-- Unweighted wavelet spectral matrix `Ψ̂ = Ψ F^H`. -/
def psiHat [Fintype ι] (Ψ F : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Ψ * Fᴴ

lemma psiHat_def [Fintype ι] (Ψ F : Matrix ι ι ℂ) : psiHat Ψ F = Ψ * Fᴴ :=
  rfl

@[simp]
lemma psiHat_apply [Fintype ι] (Ψ F : Matrix ι ι ℂ) (j i : ι) :
    psiHat Ψ F j i = ∑ k, Ψ j k * star (F i k) :=
  rfl

/-- Coil-weighted wavelet spectral matrix `Ψ̂^c = Ψ S_c^H F^H` for coil `c`. -/
def psiHatCoil [Fintype ι] [DecidableEq ι] (Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ)
    (F : Matrix ι ι ℂ) (c : κ) : Matrix ι ι ℂ :=
  Ψ * Matrix.diagonal (fun k ↦ star (S c k)) * Fᴴ

lemma psiHatCoil_def [Fintype ι] [DecidableEq ι] (Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ)
    (F : Matrix ι ι ℂ) (c : κ) :
    psiHatCoil Ψ S F c = Ψ * Matrix.diagonal (fun k ↦ star (S c k)) * Fᴴ :=
  rfl

@[simp]
lemma psiHatCoil_apply [Fintype ι] [DecidableEq ι] (Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ)
    (F : Matrix ι ι ℂ) (c : κ) (j i : ι) :
    psiHatCoil Ψ S F c j i = ∑ k, Ψ j k * star (S c k) * star (F i k) := by
  simp only [psiHatCoil_def, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single l]
  · simp [mul_assoc]
  · intro k _ hkl
    simp [hkl]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-- Ground-truth wavelet coefficients `w_0 = Ψ x_0`. -/
def waveletTrueCoeffs [Fintype ι] (Ψ : Matrix ι ι ℂ) (x₀ : ι → ℂ) : ι → ℂ :=
  Ψ.mulVec x₀

lemma waveletTrueCoeffs_def [Fintype ι] (Ψ : Matrix ι ι ℂ) (x₀ : ι → ℂ) :
    waveletTrueCoeffs Ψ x₀ = Ψ.mulVec x₀ :=
  rfl

@[simp]
lemma waveletTrueCoeffs_apply [Fintype ι] (Ψ : Matrix ι ι ℂ) (x₀ : ι → ℂ) (j : ι) :
    waveletTrueCoeffs Ψ x₀ j = ∑ k, Ψ j k * x₀ k :=
  rfl

/-- Initial wavelet-domain estimate `r_0 = Ψ x̂_0`. -/
noncomputable def waveletZeroFilledCoeffs [Fintype ι] [Fintype κ] (Ψ F : Matrix ι ι ℂ)
    (S : κ → ι → ℂ) (p : ι → ℝ) (y : κ → ι → ℂ) : ι → ℂ :=
  Ψ.mulVec (zeroFilledEstimate F S p y)

lemma waveletZeroFilledCoeffs_def [Fintype ι] [Fintype κ] (Ψ F : Matrix ι ι ℂ) (S : κ → ι → ℂ)
    (p : ι → ℝ) (y : κ → ι → ℂ) :
    waveletZeroFilledCoeffs Ψ F S p y = Ψ.mulVec (zeroFilledEstimate F S p y) :=
  rfl

@[simp]
lemma waveletZeroFilledCoeffs_apply [Fintype ι] [Fintype κ] (Ψ F : Matrix ι ι ℂ) (S : κ → ι → ℂ)
    (p : ι → ℝ) (y : κ → ι → ℂ) (j : ι) :
    waveletZeroFilledCoeffs Ψ F S p y j = ∑ k, Ψ j k * zeroFilledEstimate F S p y k :=
  rfl

/-- Effective k-space perturbation `q_c = (P^{-1} M_Ω - I) y_{0,c} + P^{-1} M_Ω ε_c` on coil `c`
satisfying `P^{-1} y_c - y_{0,c} = q_c`. -/
noncomputable def aliasingResidual (p m : ι → ℝ) (y₀ ε : κ → ι → ℂ) (c : κ) (i : ι) : ℂ :=
  (((p i)⁻¹ * m i - 1 : ℝ) : ℂ) * y₀ c i + (((p i)⁻¹ * m i : ℝ) : ℂ) * ε c i

lemma aliasingResidual_def (p m : ι → ℝ) (y₀ ε : κ → ι → ℂ) (c : κ) (i : ι) :
    aliasingResidual p m y₀ ε c i =
      (((p i)⁻¹ * m i - 1 : ℝ) : ℂ) * y₀ c i + (((p i)⁻¹ * m i : ℝ) : ℂ) * ε c i :=
  rfl

lemma inv_p_mul_measurement_sub_trueKSpace [Fintype ι] (F : Matrix ι ι ℂ) (S : κ → ι → ℂ)
    (p m : ι → ℝ) (x₀ : ι → ℂ) (ε : κ → ι → ℂ) (c : κ) (i : ι) :
    ((p i)⁻¹ : ℂ) * coilMeasurement F S m x₀ ε c i - coilTrueKSpace F S x₀ c i =
      aliasingResidual p m (coilTrueKSpace F S x₀) ε c i := by
  simp only [coilMeasurement_apply, aliasingResidual_def, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

/-- Exact wavelet-domain aliasing decomposition `r_0 - w_0 = ∑_c Ψ̂^c q_c` under `F^H F = I` and
normalized coil sensitivities `∑_c S_c^H S_c = I`. -/
theorem waveletZeroFilledCoeffs_sub_waveletTrueCoeffs [Fintype ι] [Fintype κ] [DecidableEq ι]
    {Ψ F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1) {S : κ → ι → ℂ} (hS : IsNormalizedCoils S)
    (p m : ι → ℝ) (x₀ : ι → ℂ) (ε : κ → ι → ℂ) (j : ι) :
    waveletZeroFilledCoeffs Ψ F S p (coilMeasurement F S m x₀ ε) j - waveletTrueCoeffs Ψ x₀ j =
      ∑ c, (psiHatCoil Ψ S F c).mulVec
        (aliasingResidual p m (coilTrueKSpace F S x₀) ε c) j := by
  have hx₀ : ∀ k, x₀ k = ∑ c, star (S c k) * Fᴴ.mulVec (coilTrueKSpace F S x₀ c) k :=
    fun k ↦ (sum_coil_adjoint_fourier_trueKSpace hF hS x₀ k).symm
  calc
    waveletZeroFilledCoeffs Ψ F S p (coilMeasurement F S m x₀ ε) j - waveletTrueCoeffs Ψ x₀ j
      = ∑ k, Ψ j k * (zeroFilledEstimate F S p (coilMeasurement F S m x₀ ε) k - x₀ k) := by
          simp only [waveletZeroFilledCoeffs_apply, waveletTrueCoeffs_apply,
            ← Finset.sum_sub_distrib, mul_sub]
    _ = ∑ k, Ψ j k * ∑ c, star (S c k) *
          (∑ i, star (F i k) *
            (((p i)⁻¹ : ℂ) * coilMeasurement F S m x₀ ε c i - coilTrueKSpace F S x₀ c i)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [zeroFilledEstimate_apply, hx₀ k, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
            ← Finset.sum_sub_distrib, ← mul_sub, Complex.star_def]
    _ = ∑ c, ∑ k, Ψ j k * star (S c k) *
          (∑ i, star (F i k) *
            (((p i)⁻¹ : ℂ) * coilMeasurement F S m x₀ ε c i - coilTrueKSpace F S x₀ c i)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [← mul_assoc]
    _ = ∑ c, (psiHatCoil Ψ S F c).mulVec
          (aliasingResidual p m (coilTrueKSpace F S x₀) ε c) j := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, psiHatCoil_apply,
            inv_p_mul_measurement_sub_trueKSpace, Complex.star_def]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          ring

/-- Coil-spectral scaling factor `ξ_{c,j} = ⟨|Ψ_j|^2, Diag(S_c^H)⟩ = ∑_k |Ψ_{jk}|^2 S̄_{c,k}`
approximating the `j`-th row of `Ψ̂^c` by `ξ_{c,j} Ψ̂_j`. -/
noncomputable def coilSpectralScale [Fintype ι] (Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ)
    (c : κ) (j : ι) : ℂ :=
  ∑ k, (‖Ψ j k‖ ^ 2 : ℂ) * star (S c k)

lemma coilSpectralScale_def [Fintype ι] (Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ) (c : κ) (j : ι) :
    coilSpectralScale Ψ S c j = ∑ k, (‖Ψ j k‖ ^ 2 : ℂ) * star (S c k) :=
  rfl

private lemma complex_normSq_cast (z : ℂ) : (‖z‖ ^ 2 : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma unitary_col_inner [Fintype ι] [DecidableEq ι] {F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1)
    (k l : ι) :
    (∑ i, star (F i k) * F i l) = if k = l then 1 else 0 := by
  have hkl := congrFun (congrFun hF k) l
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hkl

/-- Inner product of the `j`-th row of `Ψ̂^c` with the conjugate `j`-th row of `Ψ̂` equals
`ξ_{c,j}` whenever `F^H F = I`. -/
theorem row_psiHatCoil_inner_psiHat [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1) (Ψ : Matrix ι ι ℂ) (S : κ → ι → ℂ) (c : κ) (j : ι) :
    (∑ i, psiHatCoil Ψ S F c j i * star (psiHat Ψ F j i)) = coilSpectralScale Ψ S c j := by
  calc
    ∑ i, psiHatCoil Ψ S F c j i * star (psiHat Ψ F j i)
      = ∑ i, (∑ k, Ψ j k * star (S c k) * star (F i k)) *
          (∑ l, star (Ψ j l) * F i l) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [psiHatCoil_apply, psiHat_apply, star_sum, star_mul, star_star]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    _ = ∑ k, ∑ l, Ψ j k * star (S c k) * star (Ψ j l) * (∑ i, star (F i k) * F i l) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∑ k, Ψ j k * star (S c k) * star (Ψ j k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single k]
          · rw [unitary_col_inner hF k k]
            simp
          · intro l _ hlk
            rw [unitary_col_inner hF k l]
            simp [Ne.symm hlk]
          · intro hk
            exact absurd (Finset.mem_univ k) hk
    _ = coilSpectralScale Ψ S c j := by
          simp only [coilSpectralScale_def]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          calc
            Ψ j k * star (S c k) * star (Ψ j k)
              = (Ψ j k * star (Ψ j k)) * star (S c k) := by ring
            _ = (‖Ψ j k‖ ^ 2 : ℂ) * star (S c k) := by rw [← complex_normSq_cast]

/-- Squared `ℓ_2` norm of the `j`-th row of `Ψ̂` equals `1` when `F^H F = I` and row `j` of `Ψ` is
unit-norm (`∑_k ‖Ψ_{jk}‖^2 = 1`). -/
theorem row_psiHat_normSq [Fintype ι] [DecidableEq ι] {F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1)
    {Ψ : Matrix ι ι ℂ} {j : ι} (hΨj : ∑ k, ‖Ψ j k‖ ^ 2 = 1) :
    (∑ i, ‖psiHat Ψ F j i‖ ^ 2) = 1 := by
  have hC : ((∑ i, ‖psiHat Ψ F j i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    simp_rw [complex_normSq_cast, psiHat_apply, star_sum, star_mul, star_star]
    calc
      ∑ i, (∑ k, Ψ j k * star (F i k)) * (∑ l, F i l * star (Ψ j l))
        = ∑ k, ∑ l, Ψ j k * star (Ψ j l) * (∑ i, star (F i k) * F i l) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = ∑ k, (‖Ψ j k‖ ^ 2 : ℂ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_eq_single k]
            · rw [unitary_col_inner hF k k]
              simp [complex_normSq_cast]
            · intro l _ hlk
              rw [unitary_col_inner hF k l]
              simp [Ne.symm hlk]
            · intro hk
              exact absurd (Finset.mem_univ k) hk
      _ = ((∑ k, ‖Ψ j k‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      _ = 1 := by rw [hΨj]; simp
  exact Complex.ofReal_inj.mp hC

/-- Pythagorean identity for the least-squares approximation `‖Ψ̂_j^c - ξ Ψ̂_j‖_2^2`: for every
`ξ ∈ ℂ`, `‖Ψ̂_j^c - ξ Ψ̂_j‖_2^2 = ‖Ψ̂_j^c - ξ_{c,j} Ψ̂_j‖_2^2 + ‖ξ - ξ_{c,j}‖^2`. -/
theorem coilSpectralScale_normSq_eq [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1)
    {Ψ : Matrix ι ι ℂ} {j : ι} (hΨj : ∑ k, ‖Ψ j k‖ ^ 2 = 1)
    (S : κ → ι → ℂ) (c : κ) (ξ : ℂ) :
    (∑ i, ‖psiHatCoil Ψ S F c j i - ξ * psiHat Ψ F j i‖ ^ 2) =
      (∑ i, ‖psiHatCoil Ψ S F c j i - coilSpectralScale Ψ S c j * psiHat Ψ F j i‖ ^ 2) +
        ‖ξ - coilSpectralScale Ψ S c j‖ ^ 2 := by
  set ξ₀ := coilSpectralScale Ψ S c j
  have hinner : (∑ i, psiHatCoil Ψ S F c j i * star (psiHat Ψ F j i)) = ξ₀ :=
    row_psiHatCoil_inner_psiHat hF Ψ S c j
  have hunit : ((∑ i, ‖psiHat Ψ F j i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [row_psiHat_normSq hF hΨj, Complex.ofReal_one]
  have hexpand : ∀ α : ℂ,
      ((∑ i, ‖psiHatCoil Ψ S F c j i - α * psiHat Ψ F j i‖ ^ 2 : ℝ) : ℂ) =
      (∑ i, psiHatCoil Ψ S F c j i * star (psiHatCoil Ψ S F c j i)) -
        star α * ξ₀ - α * star ξ₀ + α * star α := by
    intro α
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow, complex_normSq_cast]
    calc
      ∑ i, (psiHatCoil Ψ S F c j i - α * psiHat Ψ F j i) *
          star (psiHatCoil Ψ S F c j i - α * psiHat Ψ F j i)
        = (∑ i, psiHatCoil Ψ S F c j i * star (psiHatCoil Ψ S F c j i)) -
            star α * (∑ i, psiHatCoil Ψ S F c j i * star (psiHat Ψ F j i)) -
            α * star (∑ i, psiHatCoil Ψ S F c j i * star (psiHat Ψ F j i)) +
            α * star α * ((∑ i, ‖psiHat Ψ F j i‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]
            simp only [star_sub, star_mul, star_sum, Finset.mul_sum,
              ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Complex.ofReal_pow, complex_normSq_cast, star_star]
            ring
      _ = (∑ i, psiHatCoil Ψ S F c j i * star (psiHatCoil Ψ S F c j i)) -
            star α * ξ₀ - α * star ξ₀ + α * star α := by
            rw [hinner, hunit]
            ring
  have hC : ((∑ i, ‖psiHatCoil Ψ S F c j i - ξ * psiHat Ψ F j i‖ ^ 2 : ℝ) : ℂ) =
      (((∑ i, ‖psiHatCoil Ψ S F c j i - ξ₀ * psiHat Ψ F j i‖ ^ 2) + ‖ξ - ξ₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_pow, hexpand ξ, hexpand ξ₀, complex_normSq_cast]
    simp only [star_sub]
    ring
  exact Complex.ofReal_inj.mp hC

/-- Global least-squares optimality of `coilSpectralScale Ψ S c j`: it minimizes
`‖Ψ̂_j^c - ξ Ψ̂_j‖_2^2` over all `ξ ∈ ℂ`. -/
theorem coilSpectralScale_isMin [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1)
    {Ψ : Matrix ι ι ℂ} {j : ι} (hΨj : ∑ k, ‖Ψ j k‖ ^ 2 = 1)
    (S : κ → ι → ℂ) (c : κ) (ξ : ℂ) :
    (∑ i, ‖psiHatCoil Ψ S F c j i - coilSpectralScale Ψ S c j * psiHat Ψ F j i‖ ^ 2) ≤
      ∑ i, ‖psiHatCoil Ψ S F c j i - ξ * psiHat Ψ F j i‖ ^ 2 := by
  rw [coilSpectralScale_normSq_eq hF hΨj S c ξ]
  linarith [sq_nonneg ‖ξ - coilSpectralScale Ψ S c j‖]

/-- Empirical multi-coil wavelet-domain error covariance estimator
`τ_j = Re(ξ_j^H (∑_i |Ψ̂_{ji}|^2 [((1 - p_i)/p_i) y_i y_i^H + Σ_{ε,i}^2] (m_i / p_i)) ξ_j)`. -/
noncomputable def aliasingModel [Fintype ι] [Fintype κ] (Ψ F : Matrix ι ι ℂ) (p m : ι → ℝ)
    (y : ι → κ → ℂ) (sigmaEps : ι → κ → κ → ℂ) (ξ : ι → κ → ℂ) (j : ι) : ℝ :=
  Complex.re <| ∑ c, ∑ c', star (ξ j c) *
    (∑ i, (‖psiHat Ψ F j i‖ ^ 2 : ℂ) *
      ((((1 - p i) / p i : ℝ) : ℂ) * (y i c * star (y i c')) + sigmaEps i c c') *
      (((m i / p i : ℝ) : ℂ))) * ξ j c'

lemma aliasingModel_def [Fintype ι] [Fintype κ] (Ψ F : Matrix ι ι ℂ) (p m : ι → ℝ)
    (y : ι → κ → ℂ) (sigmaEps : ι → κ → κ → ℂ) (ξ : ι → κ → ℂ) (j : ι) :
    aliasingModel Ψ F p m y sigmaEps ξ j =
      Complex.re (∑ c, ∑ c', star (ξ j c) *
        (∑ i, (‖psiHat Ψ F j i‖ ^ 2 : ℂ) *
          ((((1 - p i) / p i : ℝ) : ℂ) * (y i c * star (y i c')) + sigmaEps i c c') *
          (((m i / p i : ℝ) : ℂ))) * ξ j c') :=
  rfl

/-- Ground-truth k-space multi-coil wavelet-domain aliasing variance expression
`Re(ξ_j^H (∑_i |Ψ̂_{ji}|^2 [((1 - p_i)/p_i) y_{0,i} y_{0,i}^H + (1/p_i) Σ_{ε,i}^2]) ξ_j)`. -/
noncomputable def oracleAliasingVar [Fintype ι] [Fintype κ] (Ψ F : Matrix ι ι ℂ) (p : ι → ℝ)
    (y₀ : ι → κ → ℂ) (sigmaEps : ι → κ → κ → ℂ) (ξ : ι → κ → ℂ) (j : ι) : ℝ :=
  Complex.re <| ∑ c, ∑ c', star (ξ j c) *
    (∑ i, (‖psiHat Ψ F j i‖ ^ 2 : ℂ) *
      ((((1 - p i) / p i : ℝ) : ℂ) * (y₀ i c * star (y₀ i c')) +
        (((1 / p i : ℝ) : ℂ) * sigmaEps i c c'))) * ξ j c'

lemma oracleAliasingVar_def [Fintype ι] [Fintype κ] (Ψ F : Matrix ι ι ℂ) (p : ι → ℝ)
    (y₀ : ι → κ → ℂ) (sigmaEps : ι → κ → κ → ℂ) (ξ : ι → κ → ℂ) (j : ι) :
    oracleAliasingVar Ψ F p y₀ sigmaEps ξ j =
      Complex.re (∑ c, ∑ c', star (ξ j c) *
        (∑ i, (‖psiHat Ψ F j i‖ ^ 2 : ℂ) *
          ((((1 - p i) / p i : ℝ) : ℂ) * (y₀ i c * star (y₀ i c')) +
            (((1 / p i : ℝ) : ℂ) * sigmaEps i c c'))) * ξ j c') :=
  rfl

/-- Intended-domain joint non-vacuity check: exhibits a concrete non-degenerate 2-pixel, 2-coil
multi-coil MRI system with complex coil sensitivities, unitary Fourier and wavelet transforms,
and nonzero image vector satisfying all structural model assumptions jointly. -/
theorem nonvacuous_multiCoil_setup :
    ∃ (F Ψ : Matrix (Fin 2) (Fin 2) ℂ) (S : Fin 2 → Fin 2 → ℂ) (x₀ : Fin 2 → ℂ),
      Fᴴ * F = 1 ∧ Ψᴴ * Ψ = 1 ∧ IsNormalizedCoils S ∧
      (∀ j, ∑ k, ‖Ψ j k‖ ^ 2 = 1) ∧ x₀ ≠ 0 := by
  let a : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let F : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then -a else a
  let S : Fin 2 → Fin 2 → ℂ := fun c k ↦
    if c = k then a else a * Complex.I
  let x₀ : Fin 2 → ℂ := fun k ↦ if k = 0 then 1 else 2
  have ha_sq : a * a = (1 / 2 : ℂ) := by
    have h2 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [a]
    push_cast
    calc
      ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)
        = ((Real.sqrt 2 : ℂ) * Real.sqrt 2)⁻¹ := (mul_inv_rev _ _).symm
      _ = (2 : ℂ)⁻¹ := by rw [h2]
      _ = 1 / 2 := (one_div (2 : ℂ)).symm
  have hstar_a : starRingEnd ℂ a = a := Complex.conj_ofReal _
  have hF : Fᴴ * F = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F, Matrix.mul_apply, Fin.sum_univ_two, hstar_a] <;>
      linear_combination (2 : ℂ) * ha_sq
  have hS : IsNormalizedCoils S := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    intro k
    fin_cases k <;>
      simp [S, Fin.sum_univ_two, hstar_a, Complex.conj_I] <;>
      linear_combination (2 : ℂ) * ha_sq - a * a * hI
  have hΨ : ∀ j : Fin 2, ∑ k, ‖F j k‖ ^ 2 = 1 := by
    intro j
    have hnorm_a : ‖a‖ ^ 2 = 1 / 2 := by
      dsimp only [a]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    fin_cases j <;> simp [F, Fin.sum_univ_two, hnorm_a]; norm_num
  have hx₀ : x₀ ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [x₀] at h0
  exact ⟨F, F, S, x₀, hF, hF, hS, hΨ, hx₀⟩

/-- Counterexample for Section II-A (`manuscript.tex`, line 105): omitting the Hermitian conjugate
on `S_c` in `ξ_{c,j} = ⟨|Ψ_j|^2, Diag(S_c)⟩` yields a strictly suboptimal approximation
`‖Ψ̂_j^c - ξ_raw Ψ̂_j‖_2^2 = 4 > 0 = ‖Ψ̂_j^c - ξ_{c,j} Ψ̂_j‖_2^2` on a normalized 2-coil system
(`N = 1`, `N_c = 2`, `F = Ψ = I_1`, `S = (i, 0)`). -/
theorem coilSpectralScale_unconjugated_counterexample :
    let F : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Ψ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let S : Fin 2 → Fin 1 → ℂ := fun c _ ↦ if c = 0 then Complex.I else 0
    let xiRaw : ℂ := ∑ k, (‖Ψ 0 k‖ ^ 2 : ℂ) * S 0 k
    Fᴴ * F = 1 ∧ Ψᴴ * Ψ = 1 ∧ IsNormalizedCoils S ∧
      (∑ i, ‖psiHatCoil Ψ S F 0 0 i - xiRaw * psiHat Ψ F 0 i‖ ^ 2) = 4 ∧
      (∑ i, ‖psiHatCoil Ψ S F 0 0 i - coilSpectralScale Ψ S 0 0 * psiHat Ψ F 0 i‖ ^ 2) = 0 := by
  dsimp only
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    simp [Complex.conj_I]
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, psiHatCoil_apply,
      ↓reduceIte, RCLike.star_def, Complex.conj_I, mul_neg, neg_mul, Finset.sum_neg_distrib,
      Finset.sum_singleton, Matrix.one_apply_eq, one_mul, norm_one, Complex.ofReal_one, one_pow,
      psiHat_apply, map_one, mul_one]
    have h2I : -Complex.I - Complex.I = (-2 : ℂ) * Complex.I := by ring
    rw [h2I, norm_mul, Complex.norm_I, mul_one]
    norm_num
  · simp [psiHatCoil_apply, psiHat_apply, coilSpectralScale_def, Complex.conj_I]

/-- Counterexample for Appendix (`manuscript.tex`, lines 342 & 346): writing
`q_c = (P^{-1} M_Ω - I) y_{0,c} - P^{-1} M_Ω ε_c` with a minus sign violates the wavelet-domain
error decomposition `r_0 - w_0 = ∑_c Ψ̂^c q_c` (`-1 ≠ 1` for `N = 1`, `N_c = 1`, `F = Ψ = S = I_1`,
`p_0 = m_0 = 1`, `x_0 = 0`, `ε_{0,0} = 1`), whereas the plus sign (`aliasingResidual`) holds. -/
theorem aliasingResidual_minus_sign_counterexample :
    let F : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Ψ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let S : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let m : Fin 1 → ℝ := fun _ ↦ 1
    let x₀ : Fin 1 → ℂ := fun _ ↦ 0
    let ε : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let y₀ := coilTrueKSpace F S x₀
    let qMinus : Fin 1 → Fin 1 → ℂ := fun c i ↦
      (((p i)⁻¹ * m i - 1 : ℝ) : ℂ) * y₀ c i - (((p i)⁻¹ * m i : ℝ) : ℂ) * ε c i
    Fᴴ * F = 1 ∧ Ψᴴ * Ψ = 1 ∧ IsNormalizedCoils S ∧
      waveletZeroFilledCoeffs Ψ F S p (coilMeasurement F S m x₀ ε) 0 -
        waveletTrueCoeffs Ψ x₀ 0 = 1 ∧
      (∑ c, (psiHatCoil Ψ S F c).mulVec (qMinus c) 0) = -1 ∧
      (∑ c, (psiHatCoil Ψ S F c).mulVec (aliasingResidual p m y₀ ε c) 0) = 1 := by
  dsimp only
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro k
    simp
  · simp [waveletZeroFilledCoeffs_apply, waveletTrueCoeffs_apply, zeroFilledEstimate_apply,
      coilMeasurement_apply, coilTrueKSpace_apply]
  · simp [psiHatCoil_apply, Matrix.mulVec, dotProduct, coilTrueKSpace_apply]
  · simp [psiHatCoil_apply, Matrix.mulVec, dotProduct, aliasingResidual_def,
      coilTrueKSpace_apply]

end WaveletAliasing

end Papers.arxiv_2203_04180

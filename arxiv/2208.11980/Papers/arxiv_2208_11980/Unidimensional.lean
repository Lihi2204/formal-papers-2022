module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Falconi, Augusto Ferrante, Mattia
   Zorzi, "Mean-square consistency of the $f$-truncated $\text{M}^2$-periodogram",
   arXiv:2208.11980, https://arxiv.org/abs/2208.11980. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11980.ComplexMultidim
public import Papers.arxiv_2208_11980.RealMultidimConsistency

/-!
# Unidimensional Spectral Consistency, Cross-Spectrum Estimation, and Non-Vacuity Witnesses

Formalizes Section 2 (`\label{sec:1d}`, lines 220--292) of Lucia Falconi, Augusto Ferrante, and
Mattia Zorzi, *Mean-square consistency of the $f$-truncated $\mathrm{M}^2$-periodogram*
(`arXiv:2208.11980`), together with intended-domain non-vacuity instantiations of Theorems 1--4:

1. **Unidimensional causal and non-causal linear processes (`\eqref{eq:model_1d}`, Remark 1,
   lines 221--230)**: `IsCausalBIBOStable1D`, `IsBIBOStable1D`, `realCausalLinearProcess1D`,
   `realLinearProcess1D`, and equivalence with the `d = 1` multidimensional framework via
   `intToFin1` and `liftImpulse1D`.
2. **1D spectrum and sample covariances (`\eqref{eq:spectrum_1d}`, `\eqref{eq:periodogram_1d}`,
   `\eqref{eq:unbiasedACS}`, `\eqref{eq:biasedACS}`, lines 231--254)**: `realCovLag1D`,
   `realSpectrum1D`, `realUnbiasedSampleCov1D`, `realBiasedSampleCov1D`,
   `realUnbiasedPeriodogram1D`, and `realBiasedPeriodogram1D`.
3. **Theorem 1 (`\label{th:cons_1d}`, lines 270--277) and Remark 1 (lines 227--230)**:
   `th_cons_1d_unbias`, `th_cons_1d_bias`, `remark1_noncausal_1d_unbias`, and
   `remark1_noncausal_1d_bias` deduced directly from Theorems 2 and 3 at `d = 1`.
4. **Remark 2 (`\eqref{eq:joint_spectrum}`, lines 281--291)**: stacked joint process
   `stackProcesses1D`, block partition of the joint periodogram into auto-spectra and cross-spectrum
   `realCrossUnbiasedPeriodogram1D` / `realCrossBiasedPeriodogram1D` (including the conjugate
   transpose lower-left block `\hat{\Phi}_{yu}^*`), and uniform mean-square consistency
   `remark2_cross_spectrum_consistency_unbias` and `remark2_cross_spectrum_consistency_bias`.
5. **Intended-domain non-vacuity instantiations**: concrete non-diagonal, non-causal multivariate
   filters on `stdGaussianFieldMeasure` and `circularGaussianFieldMeasure` instantiating
   Theorems 1--4.

## Main declarations

- `Papers.«arxiv-2208.11980».IsCausalBIBOStable1D`, `Papers.«arxiv-2208.11980».IsBIBOStable1D`,
  `Papers.«arxiv-2208.11980».realCausalLinearProcess1D`,
  `Papers.«arxiv-2208.11980».realLinearProcess1D`.
- `Papers.«arxiv-2208.11980».realCovLag1D`, `Papers.«arxiv-2208.11980».realSpectrum1D`,
  `Papers.«arxiv-2208.11980».realUnbiasedSampleCov1D`,
  `Papers.«arxiv-2208.11980».realBiasedSampleCov1D`,
  `Papers.«arxiv-2208.11980».realUnbiasedPeriodogram1D`,
  `Papers.«arxiv-2208.11980».realBiasedPeriodogram1D`.
- `Papers.«arxiv-2208.11980».th_cons_1d_unbias`, `Papers.«arxiv-2208.11980».th_cons_1d_bias`,
  `Papers.«arxiv-2208.11980».remark1_noncausal_1d_unbias`,
  `Papers.«arxiv-2208.11980».remark1_noncausal_1d_bias`.
- `Papers.«arxiv-2208.11980».stackProcesses1D`, `Papers.«arxiv-2208.11980».stackImpulse1D`,
  `Papers.«arxiv-2208.11980».realCrossCovLag1D`, `Papers.«arxiv-2208.11980».realCrossSpectrum1D`,
  `Papers.«arxiv-2208.11980».realCrossUnbiasedPeriodogram1D`,
  `Papers.«arxiv-2208.11980».realCrossBiasedPeriodogram1D`,
  `Papers.«arxiv-2208.11980».remark2_cross_spectrum_consistency_unbias`,
  `Papers.«arxiv-2208.11980».remark2_cross_spectrum_consistency_bias`.
- `Papers.«arxiv-2208.11980».nondegFilter2D`,
  `Papers.«arxiv-2208.11980».th_cons_unbias_nondeg2D`,
  `Papers.«arxiv-2208.11980».th_cons_bias_nondeg2D`,
  `Papers.«arxiv-2208.11980».th_cons_1d_nondeg1D`,
  `Papers.«arxiv-2208.11980».th_cons_complex_nondeg2D`.

## Source correspondence

- `consistency.tex` (`arXiv:2208.11980`):
  - Section 2 (`\label{sec:1d}`, lines 220--292): `\eqref{eq:model_1d}`, Remark 1
    (`lines 227--230`), `\eqref{eq:spectrum_1d}`--`\eqref{eq:biasedACS}`, Theorem 1
    (`\label{th:cons_1d}`, lines 270--277), Remark 2 (`\eqref{eq:joint_spectrum}`,
    lines 281--291).

## Formalization notes

None.
-/

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

namespace Papers.arxiv_2208_11980

/-! ### 1. Embedding `ℤ` and `ℝ` into `Fin 1 → ℤ` and `Fin 1 → ℝ` -/

@[expose] public section
section Embedding1D

/-- Canonical embedding `ℤ → (Fin 1 → ℤ)`. -/
def intToFin1 (t : ℤ) : Fin 1 → ℤ := fun _ ↦ t

/-- Canonical projection `(Fin 1 → ℤ) → ℤ`. -/
def fin1ToInt (t : Fin 1 → ℤ) : ℤ := t 0

/-- Canonical embedding `ℝ → (Fin 1 → ℝ)`. -/
def realToFin1 (θ : ℝ) : Fin 1 → ℝ := fun _ ↦ θ

/-- Canonical projection `(Fin 1 → ℝ) → ℝ`. -/
def fin1ToReal (θ : Fin 1 → ℝ) : ℝ := θ 0

@[simp, grind =]
theorem intToFin1_apply (t : ℤ) (j : Fin 1) : intToFin1 t j = t := rfl

@[simp, grind =]
theorem fin1ToInt_intToFin1 (t : ℤ) : fin1ToInt (intToFin1 t) = t := rfl

@[simp, grind =]
theorem intToFin1_fin1ToInt (t : Fin 1 → ℤ) : intToFin1 (fin1ToInt t) = t := by
  ext j; rw [Fin.eq_zero j]; rfl

@[simp, grind =]
theorem realToFin1_apply (θ : ℝ) (j : Fin 1) : realToFin1 θ j = θ := rfl

@[simp, grind =]
theorem fin1ToReal_realToFin1 (θ : ℝ) : fin1ToReal (realToFin1 θ) = θ := rfl

@[simp, grind =]
theorem realToFin1_fin1ToReal (θ : Fin 1 → ℝ) : realToFin1 (fin1ToReal θ) = θ := by
  ext j; rw [Fin.eq_zero j]; rfl

/-- Equivalence `ℤ ≃ (Fin 1 → ℤ)`. -/
def intEquivFin1 : ℤ ≃ (Fin 1 → ℤ) where
  toFun := intToFin1
  invFun := fin1ToInt
  left_inv := fin1ToInt_intToFin1
  right_inv := intToFin1_fin1ToInt

/-- Membership of `realToFin1 θ` in `torusCube 1` is equivalent to `θ ∈ [0, 2π)`. -/
@[grind =]
theorem realToFin1_mem_torusCube_iff {θ : ℝ} :
    realToFin1 θ ∈ torusCube 1 ↔ θ ∈ Set.Ico 0 (2 * Real.pi) := by
  simp [mem_torusCube]

/-- Lift a 1D impulse response `M : ℤ → Matrix (Fin m) (Fin p) ℝ` to `(Fin 1 → ℤ)`. -/
def liftImpulse1D {m p : ℕ} (M : ℤ → Matrix (Fin m) (Fin p) ℝ) :
    (Fin 1 → ℤ) → Matrix (Fin m) (Fin p) ℝ :=
  fun σ ↦ M (σ 0)

/-- Lift a 1D noise sequence `e : ℤ → Ω → Fin p → ℝ` to `(Fin 1 → ℤ)`. -/
def liftNoise1D {p : ℕ} {Ω : Type*} (e : ℤ → Ω → Fin p → ℝ) :
    (Fin 1 → ℤ) → Ω → Fin p → ℝ :=
  fun t ↦ e (t 0)

/-- Lift a 1D stochastic process `y : ℤ → Ω → Fin m → ℝ` to `(Fin 1 → ℤ)`. -/
def liftProcess1D {m : ℕ} {Ω : Type*} (y : ℤ → Ω → Fin m → ℝ) :
    (Fin 1 → ℤ) → Ω → Fin m → ℝ :=
  fun t ↦ y (t 0)

@[simp, grind =]
theorem liftImpulse1D_apply {m p : ℕ} (M : ℤ → Matrix (Fin m) (Fin p) ℝ) (σ : Fin 1 → ℤ) :
    liftImpulse1D M σ = M (σ 0) := rfl

@[simp, grind =]
theorem liftNoise1D_apply {p : ℕ} {Ω : Type*} (e : ℤ → Ω → Fin p → ℝ) (t : Fin 1 → ℤ) :
    liftNoise1D e t = e (t 0) := rfl

@[simp, grind =]
theorem liftProcess1D_apply {m : ℕ} {Ω : Type*} (y : ℤ → Ω → Fin m → ℝ) (t : Fin 1 → ℤ) :
    liftProcess1D y t = y (t 0) := rfl

end Embedding1D
end

/-! ### 2. Unidimensional White Noise, Causal/Non-Causal Models, and Estimators -/

public section
section Defs1D
variable {m p : ℕ} {Ω : Type*}

/-- Standard normalized 1D white Gaussian noise sequence `e : ℤ → Ω → Fin p → ℝ`. -/
@[expose] def IsStdGaussianWhiteNoise1D [MeasurableSpace Ω] (P : Measure Ω)
    (e : ℤ → Ω → Fin p → ℝ) : Prop :=
  IsStdGaussianWhiteNoiseField P (liftNoise1D e)

theorem isStdGaussianWhiteNoise1D_def [MeasurableSpace Ω] (P : Measure Ω)
    (e : ℤ → Ω → Fin p → ℝ) :
    IsStdGaussianWhiteNoise1D P e = IsStdGaussianWhiteNoiseField P (liftNoise1D e) := rfl

/-- Two-sided 1D BIBO stability: `∑_{σ ∈ ℤ} ‖M(σ)‖ < ∞`. -/
@[expose] def IsBIBOStable1D (M : ℤ → Matrix (Fin m) (Fin p) ℝ) : Prop :=
  Summable fun σ : ℤ ↦ ‖M σ‖

theorem isBIBOStable1D_def (M : ℤ → Matrix (Fin m) (Fin p) ℝ) :
    IsBIBOStable1D M = Summable fun σ : ℤ ↦ ‖M σ‖ := rfl

/-- Causal 1D BIBO stability (`\eqref{eq:model_1d}`, line 225): `M(σ) = 0` for `σ < 0` and
`∑_{σ = 0}^∞ ‖M(σ)‖ < ∞`. -/
@[expose] def IsCausalBIBOStable1D (M : ℤ → Matrix (Fin m) (Fin p) ℝ) : Prop :=
  (∀ σ : ℤ, σ < 0 → M σ = 0) ∧ Summable fun σ : ℕ ↦ ‖M (σ : ℤ)‖

theorem isCausalBIBOStable1D_def (M : ℤ → Matrix (Fin m) (Fin p) ℝ) :
    IsCausalBIBOStable1D M =
      ((∀ σ : ℤ, σ < 0 → M σ = 0) ∧ Summable fun σ : ℕ ↦ ‖M (σ : ℤ)‖) := rfl

/-- Causal 1D linear random process `y(t) = ∑_{σ = 0}^∞ M(σ) e(t - σ)` (`\eqref{eq:model_1d}`). -/
@[expose] noncomputable def realCausalLinearProcess1D (M : ℤ → Matrix (Fin m) (Fin p) ℝ)
    (e : ℤ → Ω → Fin p → ℝ) (t : ℤ) (ω : Ω) : Fin m → ℝ :=
  fun q ↦ ∑' σ : ℕ, (M (σ : ℤ)).mulVec (e (t - (σ : ℤ)) ω) q

theorem realCausalLinearProcess1D_def (M : ℤ → Matrix (Fin m) (Fin p) ℝ)
    (e : ℤ → Ω → Fin p → ℝ) (t : ℤ) (ω : Ω) :
    realCausalLinearProcess1D M e t ω =
      fun q ↦ ∑' σ : ℕ, (M (σ : ℤ)).mulVec (e (t - (σ : ℤ)) ω) q := rfl

/-- Non-causal 1D linear random process `y(t) = ∑_{σ = -∞}^∞ M(σ) e(t - σ)` (`Remark 1`,
lines 227--230). -/
@[expose] noncomputable def realLinearProcess1D (M : ℤ → Matrix (Fin m) (Fin p) ℝ)
    (e : ℤ → Ω → Fin p → ℝ) (t : ℤ) (ω : Ω) : Fin m → ℝ :=
  fun q ↦ ∑' σ : ℤ, (M σ).mulVec (e (t - σ) ω) q

theorem realLinearProcess1D_def (M : ℤ → Matrix (Fin m) (Fin p) ℝ)
    (e : ℤ → Ω → Fin p → ℝ) (t : ℤ) (ω : Ω) :
    realLinearProcess1D M e t ω =
      fun q ↦ ∑' σ : ℤ, (M σ).mulVec (e (t - σ) ω) q := rfl

/-- 1D autocovariance sequence `R_k = ∑_{σ ∈ ℤ} M(σ + k) M(σ)ᵀ` (`line 232`). -/
@[expose] noncomputable def realCovLag1D (M : ℤ → Matrix (Fin m) (Fin p) ℝ) (k : ℤ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun q z ↦ ∑' σ : ℤ, (M (σ + k) * (M σ)ᵀ) q z

theorem realCovLag1D_def (M : ℤ → Matrix (Fin m) (Fin p) ℝ) (k : ℤ) :
    realCovLag1D M k = Matrix.of fun q z ↦ ∑' σ : ℤ, (M (σ + k) * (M σ)ᵀ) q z := rfl

@[simp, grind =]
theorem realCovLag1D_apply (M : ℤ → Matrix (Fin m) (Fin p) ℝ) (k : ℤ) (q z : Fin m) :
    realCovLag1D M k q z = ∑' σ : ℤ, (M (σ + k) * (M σ)ᵀ) q z := rfl

/-- 1D power spectral density `Φ(e^{iθ}) = ∑_{k = -∞}^∞ R_k e^{-i θ k}`
(`\eqref{eq:spectrum_1d}`). -/
@[expose] noncomputable def realSpectrum1D (M : ℤ → Matrix (Fin m) (Fin p) ℝ) (θ : ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  ∑' k : ℤ, Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) • (realCovLag1D M k).map Complex.ofReal

theorem realSpectrum1D_def (M : ℤ → Matrix (Fin m) (Fin p) ℝ) (θ : ℝ) :
    realSpectrum1D M θ =
      ∑' k : ℤ, Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) •
        (realCovLag1D M k).map Complex.ofReal := rfl

/-- 1D unbiased sample covariance `\hat{R}_k` (`\eqref{eq:unbiasedACS}`, extended by symmetry to
negative lags `k < 0`). -/
@[expose] noncomputable def realUnbiasedSampleCov1D (y : ℤ → Ω → Fin m → ℝ) (N : ℕ) (k : ℤ)
    (ω : Ω) : Matrix (Fin m) (Fin m) ℝ :=
  ((N - k.natAbs : ℕ) : ℝ)⁻¹ •
    ∑ t ∈ Finset.Icc (if 0 ≤ k then (1 : ℤ) else -k + 1) (if 0 ≤ k then (N : ℤ) - k else N),
      Matrix.of fun q z ↦ y (t + k) ω q * y t ω z

theorem realUnbiasedSampleCov1D_def (y : ℤ → Ω → Fin m → ℝ) (N : ℕ) (k : ℤ) (ω : Ω) :
    realUnbiasedSampleCov1D y N k ω =
      ((N - k.natAbs : ℕ) : ℝ)⁻¹ •
        ∑ t ∈ Finset.Icc (if 0 ≤ k then (1 : ℤ) else -k + 1) (if 0 ≤ k then (N : ℤ) - k else N),
          Matrix.of fun q z ↦ y (t + k) ω q * y t ω z := rfl

/-- 1D biased sample covariance `\hat{R}_k` (`\eqref{eq:biasedACS}`). -/
@[expose] noncomputable def realBiasedSampleCov1D (y : ℤ → Ω → Fin m → ℝ) (N : ℕ) (k : ℤ)
    (ω : Ω) : Matrix (Fin m) (Fin m) ℝ :=
  ((N : ℝ))⁻¹ •
    ∑ t ∈ Finset.Icc (if 0 ≤ k then (1 : ℤ) else -k + 1) (if 0 ≤ k then (N : ℤ) - k else N),
      Matrix.of fun q z ↦ y (t + k) ω q * y t ω z

theorem realBiasedSampleCov1D_def (y : ℤ → Ω → Fin m → ℝ) (N : ℕ) (k : ℤ) (ω : Ω) :
    realBiasedSampleCov1D y N k ω =
      ((N : ℝ))⁻¹ •
        ∑ t ∈ Finset.Icc (if 0 ≤ k then (1 : ℤ) else -k + 1) (if 0 ≤ k then (N : ℤ) - k else N),
          Matrix.of fun q z ↦ y (t + k) ω q * y t ω z := rfl

/-- 1D $f$-truncated periodogram `\hat{\Phi}(e^{i\theta}) = ∑_{k = -n}^n \hat{R}_k e^{-i\theta k}`
(`\eqref{eq:periodogram_1d}`) using unbiased sample covariances. -/
@[expose] noncomputable def realUnbiasedPeriodogram1D (y : ℤ → Ω → Fin m → ℝ) (n N : ℕ) (θ : ℝ)
    (ω : Ω) : Matrix (Fin m) (Fin m) ℂ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) •
      (realUnbiasedSampleCov1D y N k ω).map Complex.ofReal

theorem realUnbiasedPeriodogram1D_def (y : ℤ → Ω → Fin m → ℝ) (n N : ℕ) (θ : ℝ) (ω : Ω) :
    realUnbiasedPeriodogram1D y n N θ ω =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) •
          (realUnbiasedSampleCov1D y N k ω).map Complex.ofReal := rfl

/-- 1D $f$-truncated periodogram `\hat{\Phi}(e^{i\theta}) = ∑_{k = -n}^n \hat{R}_k e^{-i\theta k}`
(`\eqref{eq:periodogram_1d}`) using biased sample covariances. -/
@[expose] noncomputable def realBiasedPeriodogram1D (y : ℤ → Ω → Fin m → ℝ) (n N : ℕ) (θ : ℝ)
    (ω : Ω) : Matrix (Fin m) (Fin m) ℂ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) •
      (realBiasedSampleCov1D y N k ω).map Complex.ofReal

theorem realBiasedPeriodogram1D_def (y : ℤ → Ω → Fin m → ℝ) (n N : ℕ) (θ : ℝ) (ω : Ω) :
    realBiasedPeriodogram1D y n N θ ω =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) •
          (realBiasedSampleCov1D y N k ω).map Complex.ofReal := rfl

end Defs1D

section WhiteNoise1D
variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]

@[simp, grind =]
theorem isStdGaussianWhiteNoise1D_iff {P : Measure Ω} {e : ℤ → Ω → Fin p → ℝ} :
    IsStdGaussianWhiteNoise1D P e ↔
      iIndepFun (fun (s : ℤ × Fin p) ω ↦ e s.1 ω s.2) P ∧
        ∀ t i, HasLaw (fun ω ↦ e t ω i) (gaussianReal 0 1) P := by
  rw [isStdGaussianWhiteNoise1D_def, isStdGaussianWhiteNoiseField_iff]
  constructor
  · rintro ⟨hind, hlaw⟩
    refine ⟨?_, fun t i ↦ hlaw (intToFin1 t) i⟩
    let eqv : (ℤ × Fin p) ≃ ((Fin 1 → ℤ) × Fin p) := Equiv.prodCongr intEquivFin1 (Equiv.refl _)
    simpa [eqv, intEquivFin1, intToFin1] using hind.precomp eqv.injective
  · rintro ⟨hind, hlaw⟩
    refine ⟨?_, fun t i ↦ hlaw (t 0) i⟩
    let eqv : ((Fin 1 → ℤ) × Fin p) ≃ (ℤ × Fin p) :=
      Equiv.prodCongr intEquivFin1.symm (Equiv.refl _)
    simpa [eqv, intEquivFin1, fin1ToInt] using hind.precomp eqv.injective

/-- Canonical 1D standard Gaussian white noise on `(stdGaussianFieldMeasure 1 p)`. -/
theorem isStdGaussianWhiteNoise1D_eval (p : ℕ) :
    IsStdGaussianWhiteNoise1D (stdGaussianFieldMeasure 1 p)
      (fun (t : ℤ) (ω : (Fin 1 → ℤ) × Fin p → ℝ) (i : Fin p) ↦ ω (intToFin1 t, i)) := by
  rw [isStdGaussianWhiteNoise1D_def]
  convert isStdGaussianWhiteNoiseField_eval 1 p using 3 with t ω i
  ext j
  simp only [liftNoise1D_apply]
  congr 1
  exact Prod.ext (by ext k; rw [Fin.eq_zero k]; rfl) rfl

end WhiteNoise1D

section Models1D
variable {m p : ℕ} {Ω : Type*}

@[grind =]
theorem isBIBOStable_liftImpulse1D_iff {M : ℤ → Matrix (Fin m) (Fin p) ℝ} :
    IsBIBOStable (liftImpulse1D M) ↔ IsBIBOStable1D M := by
  rw [isBIBOStable_iff, isBIBOStable1D_def]
  exact intEquivFin1.summable_iff.symm

/-- Any causal 1D BIBO-stable impulse response is two-sided 1D BIBO-stable. -/
theorem IsCausalBIBOStable1D.isBIBOStable1D {M : ℤ → Matrix (Fin m) (Fin p) ℝ}
    (hM : IsCausalBIBOStable1D M) : IsBIBOStable1D M := by
  rw [isBIBOStable1D_def, summable_int_iff_summable_nat_and_neg]
  refine ⟨hM.2, ?_⟩
  have hzero : (fun n : ℕ ↦ ‖M (-(n : ℤ))‖) = fun n : ℕ ↦ if n = 0 then ‖M 0‖ else 0 := by
    ext n
    rcases n with _ | n
    · simp
    · simp only [Nat.cast_add, Nat.cast_one, neg_add_rev, add_eq_zero, one_ne_zero, and_false,
        ↓reduceIte, norm_eq_zero]
      have hlt : (-1 + -(n : ℤ)) < 0 := by omega
      exact hM.1 _ hlt
  rw [hzero]
  exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    simp [Finset.mem_singleton.not.mp hn]

/-- Any causal 1D BIBO-stable impulse response lifts to a `d = 1` BIBO-stable field filter. -/
theorem IsCausalBIBOStable1D.isBIBOStable_liftImpulse1D {M : ℤ → Matrix (Fin m) (Fin p) ℝ}
    (hM : IsCausalBIBOStable1D M) : IsBIBOStable (liftImpulse1D M) :=
  isBIBOStable_liftImpulse1D_iff.mpr hM.isBIBOStable1D

/-- When `M(σ) = 0` for all `σ < 0`, the causal 1D process equals the two-sided 1D process. -/
theorem realCausalLinearProcess1D_eq_realLinearProcess1D {M : ℤ → Matrix (Fin m) (Fin p) ℝ}
    (hcausal : ∀ σ : ℤ, σ < 0 → M σ = 0) (e : ℤ → Ω → Fin p → ℝ) :
    realCausalLinearProcess1D M e = realLinearProcess1D M e := by
  ext t ω q
  rw [realCausalLinearProcess1D_def, realLinearProcess1D_def]
  symm
  refine tsum_eq_tsum_of_ne_zero_bij
    (fun n : Function.support (fun σ : ℕ ↦ (M (σ : ℤ)).mulVec (e (t - (σ : ℤ)) ω) q) ↦
      (n.1 : ℤ))
    (fun _ _ h ↦ Subtype.ext (Nat.cast_injective h)) ?_ (fun _ ↦ rfl)
  intro σ hσ
  by_cases hneg : σ < 0
  · exfalso; apply hσ
    simp [hcausal σ hneg]
  · refine ⟨⟨σ.toNat, ?_⟩, ?_⟩
    · rw [Function.mem_support, Int.toNat_of_nonneg (not_lt.mp hneg)]
      exact hσ
    · simp [Int.toNat_of_nonneg (not_lt.mp hneg)]

/-- Lifting a non-causal 1D linear process to `Fin 1 → ℤ` yields `realLinearField`. -/
theorem liftProcess1D_realLinearProcess1D_eq (M : ℤ → Matrix (Fin m) (Fin p) ℝ)
    (e : ℤ → Ω → Fin p → ℝ) :
    liftProcess1D (realLinearProcess1D M e) =
      realLinearField (liftImpulse1D M) (liftNoise1D e) := by
  ext t ω q
  simp only [liftProcess1D_apply, realLinearProcess1D_def, realLinearField_apply,
    liftImpulse1D_apply, liftNoise1D_apply]
  exact (intEquivFin1.symm.tsum_eq fun σ : ℤ ↦ (M σ).mulVec (e (t 0 - σ) ω) q).symm

/-- Lifting a causal 1D linear process to `Fin 1 → ℤ` yields `realLinearField`. -/
theorem liftProcess1D_realCausalLinearProcess1D_eq {M : ℤ → Matrix (Fin m) (Fin p) ℝ}
    (hcausal : ∀ σ : ℤ, σ < 0 → M σ = 0) (e : ℤ → Ω → Fin p → ℝ) :
    liftProcess1D (realCausalLinearProcess1D M e) =
      realLinearField (liftImpulse1D M) (liftNoise1D e) := by
  rw [realCausalLinearProcess1D_eq_realLinearProcess1D hcausal]
  exact liftProcess1D_realLinearProcess1D_eq M e

theorem realCovLag_liftImpulse1D_eq (M : ℤ → Matrix (Fin m) (Fin p) ℝ) (k : ℤ) :
    realCovLag (liftImpulse1D M) (intToFin1 k) = realCovLag1D M k := by
  ext q z
  rw [realCovLag_apply, realCovLag1D_apply]
  exact intEquivFin1.symm.tsum_eq fun σ : ℤ ↦ (M (σ + k) * (M σ)ᵀ) q z

theorem realSpectrum_liftImpulse1D_eq (M : ℤ → Matrix (Fin m) (Fin p) ℝ) (θ : ℝ) :
    realSpectrum (liftImpulse1D M) (realToFin1 θ) = realSpectrum1D M θ := by
  have h1 : (∑' k : Fin 1 → ℤ,
      Complex.exp (-Complex.I * ((∑ j : Fin 1, (k j : ℝ) * realToFin1 θ j : ℝ) : ℂ)) •
        (realCovLag (liftImpulse1D M) k).map Complex.ofReal) =
    ∑' k : Fin 1 → ℤ,
      Complex.exp (-Complex.I * (((intEquivFin1.symm k : ℝ) * θ : ℝ) : ℂ)) •
        (realCovLag1D M (intEquivFin1.symm k)).map Complex.ofReal := by
    refine tsum_congr fun k ↦ ?_
    have hk : intToFin1 (k 0) = k := intToFin1_fin1ToInt k
    rw [← hk]
    simp [intEquivFin1, fin1ToInt, realToFin1, ← realCovLag_liftImpulse1D_eq]
  rw [realSpectrum_def, realSpectrum1D_def, h1]
  exact intEquivFin1.symm.tsum_eq
    (f := fun k : ℤ ↦ Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) •
      (realCovLag1D M k).map Complex.ofReal)

/-- For nonnegative lags `k = (j : ℤ)`, `realUnbiasedSampleCov1D` simplifies to
`\eqref{eq:unbiasedACS}`: `(N - j)⁻¹ • ∑_{t = 1}^{N - j} y(t + j) y(t)ᵀ`. -/
theorem realUnbiasedSampleCov1D_ofNat (y : ℤ → Ω → Fin m → ℝ) (N j : ℕ) (ω : Ω) :
    realUnbiasedSampleCov1D y N (j : ℤ) ω =
      ((N - j : ℕ) : ℝ)⁻¹ •
        ∑ t ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - (j : ℤ)),
          Matrix.of fun q z ↦ y (t + (j : ℤ)) ω q * y t ω z := by
  simp [realUnbiasedSampleCov1D_def]

theorem realUnbiasedSampleCov_liftProcess1D_eq (y : ℤ → Ω → Fin m → ℝ) (N : ℕ) (k : ℤ)
    (ω : Ω) :
    realUnbiasedSampleCov (liftProcess1D y) N (intToFin1 k) ω =
      realUnbiasedSampleCov1D y N k ω := by
  rw [realUnbiasedSampleCov_def, realUnbiasedSampleCov1D_def]
  have hcard : lagCount 1 N (intToFin1 k) = N - k.natAbs := by
    rw [lagCount_def, card_xiSet_eq_prod]
    simp [intToFin1]
  rw [hcard]
  congr 1
  rw [xiSet_def]
  refine Finset.sum_bij
    (s := Fintype.piFinset fun _ : Fin 1 ↦
      Finset.Icc (if 0 ≤ k then (1 : ℤ) else -k + 1) (if 0 ≤ k then (N : ℤ) - k else N))
    (t := Finset.Icc (if 0 ≤ k then (1 : ℤ) else -k + 1) (if 0 ≤ k then (N : ℤ) - k else N))
    (fun (t : Fin 1 → ℤ) _ ↦ t 0) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Fintype.mem_piFinset] at ht
    simpa [intToFin1] using ht 0
  · intro t₁ _ t₂ _ h
    ext j; rw [Fin.eq_zero j]; exact h
  · intro t ht
    refine ⟨intToFin1 t, ?_, rfl⟩
    rw [Finset.mem_Icc] at ht
    rw [Fintype.mem_piFinset]
    intro j; rw [Fin.eq_zero j]; simpa [intToFin1] using ht
  · intro t _
    rfl

/-- Lag negation symmetry `\hat{R}_{-k} = \hat{R}_kᵀ` for the 1D unbiased sample covariance. -/
theorem realUnbiasedSampleCov1D_neg (y : ℤ → Ω → Fin m → ℝ) (N : ℕ) (k : ℤ) (ω : Ω) :
    realUnbiasedSampleCov1D y N (-k) ω = (realUnbiasedSampleCov1D y N k ω)ᵀ := by
  rw [← realUnbiasedSampleCov_liftProcess1D_eq, ← realUnbiasedSampleCov_liftProcess1D_eq]
  have hneg : intToFin1 (-k) = -intToFin1 k := by ext j; simp [intToFin1]
  rw [hneg, realUnbiasedSampleCov_neg]

/-- For nonnegative lags `k = (j : ℤ)`, `realBiasedSampleCov1D` simplifies to
`\eqref{eq:biasedACS}`: `N⁻¹ • ∑_{t = 1}^{N - j} y(t + j) y(t)ᵀ`. -/
theorem realBiasedSampleCov1D_ofNat (y : ℤ → Ω → Fin m → ℝ) (N j : ℕ) (ω : Ω) :
    realBiasedSampleCov1D y N (j : ℤ) ω =
      ((N : ℝ))⁻¹ •
        ∑ t ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - (j : ℤ)),
          Matrix.of fun q z ↦ y (t + (j : ℤ)) ω q * y t ω z := by
  simp [realBiasedSampleCov1D_def]

theorem realBiasedSampleCov_liftProcess1D_eq (y : ℤ → Ω → Fin m → ℝ) (N : ℕ) (k : ℤ)
    (ω : Ω) :
    realBiasedSampleCov (liftProcess1D y) N (intToFin1 k) ω =
      realBiasedSampleCov1D y N k ω := by
  rw [realBiasedSampleCov_def, realBiasedSampleCov1D_def, pow_one]
  congr 1
  rw [xiSet_def]
  refine Finset.sum_bij
    (s := Fintype.piFinset fun _ : Fin 1 ↦
      Finset.Icc (if 0 ≤ k then (1 : ℤ) else -k + 1) (if 0 ≤ k then (N : ℤ) - k else N))
    (t := Finset.Icc (if 0 ≤ k then (1 : ℤ) else -k + 1) (if 0 ≤ k then (N : ℤ) - k else N))
    (fun (t : Fin 1 → ℤ) _ ↦ t 0) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Fintype.mem_piFinset] at ht
    simpa [intToFin1] using ht 0
  · intro t₁ _ t₂ _ h
    ext j; rw [Fin.eq_zero j]; exact h
  · intro t ht
    refine ⟨intToFin1 t, ?_, rfl⟩
    rw [Finset.mem_Icc] at ht
    rw [Fintype.mem_piFinset]
    intro j; rw [Fin.eq_zero j]; simpa [intToFin1] using ht
  · intro t _
    rfl

theorem realUnbiasedPeriodogram_liftProcess1D_eq (y : ℤ → Ω → Fin m → ℝ) (n N : ℕ) (θ : ℝ)
    (ω : Ω) :
    realUnbiasedPeriodogram (liftProcess1D y) n N (realToFin1 θ) ω =
      realUnbiasedPeriodogram1D y n N θ ω := by
  rw [realUnbiasedPeriodogram_def, realUnbiasedPeriodogram1D_def, lambdaBox_def]
  refine Finset.sum_bij
    (s := Fintype.piFinset fun _ : Fin 1 ↦ Finset.Icc (-(n : ℤ)) (n : ℤ))
    (t := Finset.Icc (-(n : ℤ)) (n : ℤ))
    (fun (k : Fin 1 → ℤ) _ ↦ k 0) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Fintype.mem_piFinset] at hk; exact hk 0
  · intro k₁ _ k₂ _ h; ext j; rw [Fin.eq_zero j]; exact h
  · intro k hk
    refine ⟨intToFin1 k, ?_, rfl⟩
    rw [Fintype.mem_piFinset]; intro j; rw [Fin.eq_zero j]; exact hk
  · intro k _
    have hk : intToFin1 (k 0) = k := intToFin1_fin1ToInt k
    rw [← hk, realUnbiasedSampleCov_liftProcess1D_eq]
    simp [realToFin1]

theorem realBiasedPeriodogram_liftProcess1D_eq (y : ℤ → Ω → Fin m → ℝ) (n N : ℕ) (θ : ℝ)
    (ω : Ω) :
    realBiasedPeriodogram (liftProcess1D y) n N (realToFin1 θ) ω =
      realBiasedPeriodogram1D y n N θ ω := by
  rw [realBiasedPeriodogram_def, realBiasedPeriodogram1D_def, lambdaBox_def]
  refine Finset.sum_bij
    (s := Fintype.piFinset fun _ : Fin 1 ↦ Finset.Icc (-(n : ℤ)) (n : ℤ))
    (t := Finset.Icc (-(n : ℤ)) (n : ℤ))
    (fun (k : Fin 1 → ℤ) _ ↦ k 0) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Fintype.mem_piFinset] at hk; exact hk 0
  · intro k₁ _ k₂ _ h; ext j; rw [Fin.eq_zero j]; exact h
  · intro k hk
    refine ⟨intToFin1 k, ?_, rfl⟩
    rw [Fintype.mem_piFinset]; intro j; rw [Fin.eq_zero j]; exact hk
  · intro k _
    have hk : intToFin1 (k 0) = k := intToFin1_fin1ToInt k
    rw [← hk, realBiasedSampleCov_liftProcess1D_eq]
    simp [realToFin1]

end Models1D
end

/-! ### 3. Theorem 1 (`\label{th:cons_1d}`) and Remark 1 (Non-Causal 1D Specialization) -/

public section
section Consistency1D
variable {m p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Remark 1 (`consistency.tex`, lines 227--230, unbiased case): uniform mean-square consistency
over `[0, 2π)` of the unbiased $f$-truncated periodogram for possibly non-causal 1D BIBO-stable
linear processes, deduced directly from Theorem 2 (`th_cons_unbias`) at `d = 1`. -/
theorem remark1_noncausal_1d_unbias [IsProbabilityMeasure P]
    {M : ℤ → Matrix (Fin m) (Fin p) ℝ} (hM : IsBIBOStable1D M)
    {e : ℤ → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoise1D P e)
    {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f) :
    TendstoUniformlyOn (fun N θ ↦ ∫ ω, ‖realSpectrum1D M θ -
      realUnbiasedPeriodogram1D (realLinearProcess1D M e) (f N) N θ ω‖ ^ 2 ∂P)
      0 atTop (Set.Ico 0 (2 * Real.pi)) := by
  have h2 := th_cons_unbias (d := 1) Nat.one_pos
    (isBIBOStable_liftImpulse1D_iff.mpr hM) he hf
  rw [Metric.tendstoUniformlyOn_iff] at h2 ⊢
  intro ε hε
  filter_upwards [h2 ε hε] with N hN θ hθ
  have hmem : realToFin1 θ ∈ torusCube 1 := realToFin1_mem_torusCube_iff.mpr hθ
  have h1 := hN (realToFin1 θ) hmem
  rw [realSpectrum_liftImpulse1D_eq, ← liftProcess1D_realLinearProcess1D_eq M e] at h1
  simp_rw [realUnbiasedPeriodogram_liftProcess1D_eq] at h1
  exact h1

/-- Remark 1 (`consistency.tex`, lines 227--230, biased case): uniform mean-square consistency
over `[0, 2π)` of the biased $f$-truncated periodogram for possibly non-causal 1D BIBO-stable
linear processes, deduced directly from Theorem 3 (`th_cons_bias`) at `d = 1`. -/
theorem remark1_noncausal_1d_bias [IsProbabilityMeasure P]
    {M : ℤ → Matrix (Fin m) (Fin p) ℝ} (hM : IsBIBOStable1D M)
    {e : ℤ → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoise1D P e)
    {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f) :
    TendstoUniformlyOn (fun N θ ↦ ∫ ω, ‖realSpectrum1D M θ -
      realBiasedPeriodogram1D (realLinearProcess1D M e) (f N) N θ ω‖ ^ 2 ∂P)
      0 atTop (Set.Ico 0 (2 * Real.pi)) := by
  have h3 := th_cons_bias (d := 1) Nat.one_pos
    (isBIBOStable_liftImpulse1D_iff.mpr hM) he hf
  rw [Metric.tendstoUniformlyOn_iff] at h3 ⊢
  intro ε hε
  filter_upwards [h3 ε hε] with N hN θ hθ
  have hmem : realToFin1 θ ∈ torusCube 1 := realToFin1_mem_torusCube_iff.mpr hθ
  have h1 := hN (realToFin1 θ) hmem
  rw [realSpectrum_liftImpulse1D_eq, ← liftProcess1D_realLinearProcess1D_eq M e] at h1
  simp_rw [realBiasedPeriodogram_liftProcess1D_eq] at h1
  exact h1

/-- Theorem 1 (`\label{th:cons_1d}`, lines 270--277 of `arXiv:2208.11980`, unbiased case):
for a causal 1D BIBO-stable linear Gaussian process `y` (`\eqref{eq:model_1d}`) and an admissible
truncation function `f` (`\eqref{eq:limit_1}`--`\eqref{eq:limit}`), the unbiased $f$-truncated
periodogram (`\eqref{eq:periodogram_1d}`, `\eqref{eq:unbiasedACS}`) converges in mean square to
the true spectral density `realSpectrum1D M θ` uniformly over `[0, 2π)`. -/
theorem th_cons_1d_unbias [IsProbabilityMeasure P]
    {M : ℤ → Matrix (Fin m) (Fin p) ℝ} (hM : IsCausalBIBOStable1D M)
    {e : ℤ → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoise1D P e)
    {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f) :
    TendstoUniformlyOn (fun N θ ↦ ∫ ω, ‖realSpectrum1D M θ -
      realUnbiasedPeriodogram1D (realCausalLinearProcess1D M e) (f N) N θ ω‖ ^ 2 ∂P)
      0 atTop (Set.Ico 0 (2 * Real.pi)) := by
  rw [realCausalLinearProcess1D_eq_realLinearProcess1D hM.1]
  exact remark1_noncausal_1d_unbias hM.isBIBOStable1D he hf

/-- Theorem 1 (`\label{th:cons_1d}`, lines 270--277 of `arXiv:2208.11980`, biased case):
for a causal 1D BIBO-stable linear Gaussian process `y` (`\eqref{eq:model_1d}`) and an admissible
truncation function `f` (`\eqref{eq:limit_1}`--`\eqref{eq:limit}`), the biased $f$-truncated
periodogram (`\eqref{eq:periodogram_1d}`, `\eqref{eq:biasedACS}`) converges in mean square to
the true spectral density `realSpectrum1D M θ` uniformly over `[0, 2π)`. -/
theorem th_cons_1d_bias [IsProbabilityMeasure P]
    {M : ℤ → Matrix (Fin m) (Fin p) ℝ} (hM : IsCausalBIBOStable1D M)
    {e : ℤ → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoise1D P e)
    {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f) :
    TendstoUniformlyOn (fun N θ ↦ ∫ ω, ‖realSpectrum1D M θ -
      realBiasedPeriodogram1D (realCausalLinearProcess1D M e) (f N) N θ ω‖ ^ 2 ∂P)
      0 atTop (Set.Ico 0 (2 * Real.pi)) := by
  rw [realCausalLinearProcess1D_eq_realLinearProcess1D hM.1]
  exact remark1_noncausal_1d_bias hM.isBIBOStable1D he hf

end Consistency1D

/-! ### 4. Remark 2 (`\eqref{eq:joint_spectrum}`): Cross-Spectrum Consistency -/

public section
section CrossSpectrumDefs
variable {my mu p : ℕ} {Ω : Type*}

/-- Stacked joint process `z(t) = [y(t)ᵀ, u(t)ᵀ]ᵀ` (`line 284`). -/
@[expose] def stackProcesses1D (y : ℤ → Ω → Fin my → ℝ) (u : ℤ → Ω → Fin mu → ℝ)
    (t : ℤ) (ω : Ω) : Fin (my + mu) → ℝ :=
  Fin.append (y t ω) (u t ω)

/-- Stacked impulse response `M_z(σ) = [M_y(σ); M_u(σ)]`. -/
@[expose] def stackImpulse1D (My : ℤ → Matrix (Fin my) (Fin p) ℝ)
    (Mu : ℤ → Matrix (Fin mu) (Fin p) ℝ) (σ : ℤ) : Matrix (Fin (my + mu)) (Fin p) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (fun q ↦ My σ q j) (fun r ↦ Mu σ r j) i

/-- True cross-covariance lag `R_{yu, k} = ∑_{σ ∈ ℤ} M_y(σ + k) M_u(σ)ᵀ` (`line 283`). -/
@[expose] noncomputable def realCrossCovLag1D (My : ℤ → Matrix (Fin my) (Fin p) ℝ)
    (Mu : ℤ → Matrix (Fin mu) (Fin p) ℝ) (k : ℤ) : Matrix (Fin my) (Fin mu) ℝ :=
  Matrix.of fun q z ↦ ∑' σ : ℤ, (My (σ + k) * (Mu σ)ᵀ) q z

/-- True cross-spectral density `Φ_{yu}(e^{iθ}) = ∑_{k = -∞}^∞ R_{yu, k} e^{-iθ k}`
(`line 282`). -/
@[expose] noncomputable def realCrossSpectrum1D (My : ℤ → Matrix (Fin my) (Fin p) ℝ)
    (Mu : ℤ → Matrix (Fin mu) (Fin p) ℝ) (θ : ℝ) : Matrix (Fin my) (Fin mu) ℂ :=
  ∑' k : ℤ, Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) •
    (realCrossCovLag1D My Mu k).map Complex.ofReal

/-- Unbiased cross-periodogram `\hat{\Phi}_{yu}(e^{i\theta})` extracted as the top-right
`m_y × m_u` block of `\hat{\Phi}_z(e^{i\theta})` (`\eqref{eq:joint_spectrum}`). -/
@[expose] noncomputable def realCrossUnbiasedPeriodogram1D (y : ℤ → Ω → Fin my → ℝ)
    (u : ℤ → Ω → Fin mu → ℝ) (n N : ℕ) (θ : ℝ) (ω : Ω) : Matrix (Fin my) (Fin mu) ℂ :=
  (realUnbiasedPeriodogram1D (stackProcesses1D y u) n N θ ω).submatrix
    (Fin.castAdd mu) (Fin.natAdd my)

/-- Biased cross-periodogram `\hat{\Phi}_{yu}(e^{i\theta})` extracted as the top-right
`m_y × m_u` block of `\hat{\Phi}_z(e^{i\theta})` (`\eqref{eq:joint_spectrum}`). -/
@[expose] noncomputable def realCrossBiasedPeriodogram1D (y : ℤ → Ω → Fin my → ℝ)
    (u : ℤ → Ω → Fin mu → ℝ) (n N : ℕ) (θ : ℝ) (ω : Ω) : Matrix (Fin my) (Fin mu) ℂ :=
  (realBiasedPeriodogram1D (stackProcesses1D y u) n N θ ω).submatrix
    (Fin.castAdd mu) (Fin.natAdd my)

end CrossSpectrumDefs

section CrossSpectrum
variable {my mu p : ℕ} {Ω : Type*}

@[simp]
theorem stackImpulse1D_castAdd (My : ℤ → Matrix (Fin my) (Fin p) ℝ)
    (Mu : ℤ → Matrix (Fin mu) (Fin p) ℝ) (σ : ℤ) (q : Fin my) (j : Fin p) :
    stackImpulse1D My Mu σ (Fin.castAdd mu q) j = My σ q j := by
  simp [stackImpulse1D]

@[simp]
theorem stackImpulse1D_natAdd (My : ℤ → Matrix (Fin my) (Fin p) ℝ)
    (Mu : ℤ → Matrix (Fin mu) (Fin p) ℝ) (σ : ℤ) (r : Fin mu) (j : Fin p) :
    stackImpulse1D My Mu σ (Fin.natAdd my r) j = Mu σ r j := by
  simp [stackImpulse1D]

/-- Stacking two 1D BIBO-stable impulse responses yields a 1D BIBO-stable joint filter. -/
theorem isBIBOStable1D_stackImpulse1D {My : ℤ → Matrix (Fin my) (Fin p) ℝ}
    {Mu : ℤ → Matrix (Fin mu) (Fin p) ℝ} (hMy : IsBIBOStable1D My) (hMu : IsBIBOStable1D Mu) :
    IsBIBOStable1D (stackImpulse1D My Mu) := by
  rw [isBIBOStable1D_def]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun σ ↦ ?_) (hMy.add hMu)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hsq : ‖stackImpulse1D My Mu σ‖ ^ 2 = ‖My σ‖ ^ 2 + ‖Mu σ‖ ^ 2 := by
    simp only [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      Fin.sum_univ_add]
    simp [stackImpulse1D_castAdd, stackImpulse1D_natAdd]
  nlinarith [norm_nonneg (My σ), norm_nonneg (Mu σ)]

/-- Stacking two 1D linear processes driven by the same white noise `e` yields the linear process
with stacked impulse response `stackImpulse1D My Mu`. -/
theorem stackProcesses1D_realLinearProcess1D (My : ℤ → Matrix (Fin my) (Fin p) ℝ)
    (Mu : ℤ → Matrix (Fin mu) (Fin p) ℝ) (e : ℤ → Ω → Fin p → ℝ) :
    stackProcesses1D (realLinearProcess1D My e) (realLinearProcess1D Mu e) =
      realLinearProcess1D (stackImpulse1D My Mu) e := by
  ext t ω i
  refine Fin.addCases (fun q ↦ ?_) (fun r ↦ ?_) i
  · simp [stackProcesses1D, realLinearProcess1D_def, Matrix.mulVec, dotProduct]
  · simp [stackProcesses1D, realLinearProcess1D_def, Matrix.mulVec, dotProduct]

/-- Top-left block of `\hat{\Phi}_z` equals `\hat{\Phi}_y` (`\eqref{eq:joint_spectrum}`). -/
theorem realUnbiasedPeriodogram1D_stack_topLeft (y : ℤ → Ω → Fin my → ℝ)
    (u : ℤ → Ω → Fin mu → ℝ) (n N : ℕ) (θ : ℝ) (ω : Ω) :
    (realUnbiasedPeriodogram1D (stackProcesses1D y u) n N θ ω).submatrix
      (Fin.castAdd mu) (Fin.castAdd mu) =
      realUnbiasedPeriodogram1D y n N θ ω := by
  ext q z
  simp [realUnbiasedPeriodogram1D_def, realUnbiasedSampleCov1D_def, stackProcesses1D,
    Matrix.submatrix_apply, Matrix.sum_apply]

/-- Bottom-right block of `\hat{\Phi}_z` equals `\hat{\Phi}_u` (`\eqref{eq:joint_spectrum}`). -/
theorem realUnbiasedPeriodogram1D_stack_bottomRight (y : ℤ → Ω → Fin my → ℝ)
    (u : ℤ → Ω → Fin mu → ℝ) (n N : ℕ) (θ : ℝ) (ω : Ω) :
    (realUnbiasedPeriodogram1D (stackProcesses1D y u) n N θ ω).submatrix
      (Fin.natAdd my) (Fin.natAdd my) =
      realUnbiasedPeriodogram1D u n N θ ω := by
  ext q z
  simp [realUnbiasedPeriodogram1D_def, realUnbiasedSampleCov1D_def, stackProcesses1D,
    Matrix.submatrix_apply, Matrix.sum_apply]

/-- Bottom-left block of `\hat{\Phi}_z` equals `\hat{\Phi}_{yu}^*` (`\eqref{eq:joint_spectrum}`). -/
theorem realUnbiasedPeriodogram1D_stack_bottomLeft (y : ℤ → Ω → Fin my → ℝ)
    (u : ℤ → Ω → Fin mu → ℝ) (n N : ℕ) (θ : ℝ) (ω : Ω) :
    (realUnbiasedPeriodogram1D (stackProcesses1D y u) n N θ ω).submatrix
      (Fin.natAdd my) (Fin.castAdd mu) =
      (realCrossUnbiasedPeriodogram1D y u n N θ ω)ᴴ := by
  have hherm := isHermitian_realUnbiasedPeriodogram
    (liftProcess1D (stackProcesses1D y u)) n N (realToFin1 θ) ω
  rw [realUnbiasedPeriodogram_liftProcess1D_eq] at hherm
  ext q z
  have h := congrFun (congrFun hherm (Fin.natAdd my q)) (Fin.castAdd mu z)
  simpa [realCrossUnbiasedPeriodogram1D, Matrix.conjTranspose_apply, Matrix.submatrix_apply] using
    h.symm

private lemma frobenius_norm_submatrix_castAdd_natAdd_le {a b : ℕ}
    (A : Matrix (Fin (a + b)) (Fin (a + b)) ℂ) :
    ‖A.submatrix (Fin.castAdd b) (Fin.natAdd a)‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    Fin.sum_univ_add]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ ↦ ?_)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
  rw [Fin.sum_univ_add]
  exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ by positivity) le_rfl

private lemma frobenius_norm_submatrix_castAdd_natAdd_le_real {a b : ℕ}
    (A : Matrix (Fin (a + b)) (Fin (a + b)) ℝ) :
    ‖A.submatrix (Fin.castAdd b) (Fin.natAdd a)‖ ≤ ‖A‖ := by
  rw [← frobenius_norm_map_ofReal (A.submatrix (Fin.castAdd b) (Fin.natAdd a)),
    ← frobenius_norm_map_ofReal A]
  exact frobenius_norm_submatrix_castAdd_natAdd_le (A.map Complex.ofReal)

private lemma realCovLag1D_stack_topRight (My : ℤ → Matrix (Fin my) (Fin p) ℝ)
    (Mu : ℤ → Matrix (Fin mu) (Fin p) ℝ) (k : ℤ) :
    (realCovLag1D (stackImpulse1D My Mu) k).submatrix (Fin.castAdd mu) (Fin.natAdd my) =
      realCrossCovLag1D My Mu k := by
  ext q z
  simp only [Matrix.submatrix_apply, realCovLag1D_apply, realCrossCovLag1D, Matrix.of_apply]
  refine tsum_congr fun σ ↦ ?_
  simp [Matrix.mul_apply, Matrix.transpose_apply]

/-- Top-right block of the true joint spectrum `\Phi_z` equals the cross-spectrum `\Phi_{yu}`. -/
theorem realSpectrum1D_stack_topRight {My : ℤ → Matrix (Fin my) (Fin p) ℝ}
    {Mu : ℤ → Matrix (Fin mu) (Fin p) ℝ} (hMy : IsBIBOStable1D My) (hMu : IsBIBOStable1D Mu)
    (θ : ℝ) :
    (realSpectrum1D (stackImpulse1D My Mu) θ).submatrix (Fin.castAdd mu) (Fin.natAdd my) =
      realCrossSpectrum1D My Mu θ := by
  have hMz : IsBIBOStable (liftImpulse1D (stackImpulse1D My Mu)) :=
    isBIBOStable_liftImpulse1D_iff.mpr (isBIBOStable1D_stackImpulse1D hMy hMu)
  have hnorm_exp (k : ℤ) : ‖Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ))‖ = 1 := by
    rw [show -Complex.I * ((k : ℝ) * θ : ℝ) = (((-((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hsum_k : Summable fun k : ℤ ↦
      Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) •
        (realCovLag1D (stackImpulse1D My Mu) k).map Complex.ofReal := by
    refine Summable.of_norm ?_
    have hnorm1 : Summable (fun k : Fin 1 → ℤ ↦
        ‖Complex.exp (-Complex.I * ((∑ j : Fin 1, (k j : ℝ) * realToFin1 θ j : ℝ) : ℂ)) •
          (realCovLag (liftImpulse1D (stackImpulse1D My Mu)) k).map Complex.ofReal‖) :=
      (hMz.summable_realSpectrum_term (realToFin1 θ)).norm
    have hnorm2 : Summable ((fun k : ℤ ↦
        ‖Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) •
          (realCovLag1D (stackImpulse1D My Mu) k).map Complex.ofReal‖) ∘ intEquivFin1.symm) := by
      convert hnorm1 using 1
      ext k
      simp only [Function.comp_apply, intEquivFin1, Equiv.coe_fn_symm_mk, fin1ToInt,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        realToFin1_apply, ← realCovLag_liftImpulse1D_eq]
      have hk : intToFin1 (k 0) = k := intToFin1_fin1ToInt k
      rw [hk]
    exact intEquivFin1.symm.summable_iff.mp hnorm2
  have hsum_c : Summable fun k : ℤ ↦
      Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) •
        (realCrossCovLag1D My Mu k).map Complex.ofReal := by
    refine Summable.of_norm_bounded hsum_k.norm fun k ↦ ?_
    rw [norm_smul, norm_smul, hnorm_exp k, one_mul, one_mul,
      frobenius_norm_map_ofReal, frobenius_norm_map_ofReal,
      ← realCovLag1D_stack_topRight My Mu k]
    exact frobenius_norm_submatrix_castAdd_natAdd_le_real _
  ext q z
  let hclm_z : (Matrix (Fin (my + mu)) (Fin (my + mu)) ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A (Fin.castAdd mu q) (Fin.natAdd my z)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1 fun A ↦ by
      change ‖A (Fin.castAdd mu q) (Fin.natAdd my z)‖ ≤ 1 * ‖A‖
      rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A _ _
  let hclm_c : (Matrix (Fin my) (Fin mu) ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A q z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun A ↦ by
      change ‖A q z‖ ≤ 1 * ‖A‖
      rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A q z
  rw [Matrix.submatrix_apply, realSpectrum1D_def, realCrossSpectrum1D]
  have hz_eq : (∑' k : ℤ, Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) •
      (realCovLag1D (stackImpulse1D My Mu) k).map Complex.ofReal)
      (Fin.castAdd mu q) (Fin.natAdd my z) =
    hclm_z (∑' k : ℤ, Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) •
      (realCovLag1D (stackImpulse1D My Mu) k).map Complex.ofReal) := rfl
  have hc_eq : (∑' k : ℤ, Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) •
      (realCrossCovLag1D My Mu k).map Complex.ofReal) q z =
    hclm_c (∑' k : ℤ, Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) •
      (realCrossCovLag1D My Mu k).map Complex.ofReal) := rfl
  rw [hz_eq, hc_eq, hclm_z.map_tsum hsum_k, hclm_c.map_tsum hsum_c]
  refine tsum_congr fun k ↦ ?_
  have hblk := congrFun (congrFun (realCovLag1D_stack_topRight My Mu k) q) z
  rw [Matrix.submatrix_apply] at hblk
  change Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) *
      ((realCovLag1D (stackImpulse1D My Mu) k (Fin.castAdd mu q) (Fin.natAdd my z) : ℝ) : ℂ) =
    Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) *
      ((realCrossCovLag1D My Mu k q z : ℝ) : ℂ)
  rw [hblk]

private lemma memLp_realLinearProcess1D_entry [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m p : ℕ} {M : ℤ → Matrix (Fin m) (Fin p) ℝ}
    (hM : IsBIBOStable1D M) {e : ℤ → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoise1D P e)
    (t : ℤ) (q : Fin m) :
    MemLp (fun ω ↦ realLinearProcess1D M e t ω q) 4 P := by
  have hm : IsBIBOStable (liftImpulse1D M) := isBIBOStable_liftImpulse1D_iff.mpr hM
  have heq : (fun ω ↦ realLinearProcess1D M e t ω q) =
      fun ω ↦ realLinearField (liftImpulse1D M) (liftNoise1D e) (intToFin1 t) ω q := by
    ext ω
    exact congrFun (congrFun (congrFun
      (liftProcess1D_realLinearProcess1D_eq M e) (intToFin1 t)) ω) q
  rw [heq]
  exact realLinearField_memLp_four hm (by norm_num) he.isRealWhiteNoiseL4 (intToFin1 t) q

private lemma integrable_norm_sq_matrix_of_entries [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n₁ n₂ : ℕ} (A : Ω → Matrix (Fin n₁) (Fin n₂) ℂ)
    (hA : ∀ q z, MemLp (fun ω ↦ A ω q z) 2 P) :
    Integrable (fun ω ↦ ‖A ω‖ ^ 2) P := by
  have hsq : (fun ω ↦ ‖A ω‖ ^ 2) = fun ω ↦ ∑ q : Fin n₁, ∑ z : Fin n₂, ‖A ω q z‖ ^ 2 := by
    ext ω
    simp only [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.rpow_two]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [hsq]
  exact integrable_finsetSum Finset.univ fun q _ ↦
    integrable_finsetSum Finset.univ fun z _ ↦ (hA q z).integrable_norm_pow'

/-- Remark 2 (`\eqref{eq:joint_spectrum}`, lines 281--291 of `arXiv:2208.11980`, unbiased case):
the off-diagonal block `\hat{\Phi}_{yu}` of the joint $f$-truncated periodogram `\hat{\Phi}_z`
converges in mean square to the true cross-spectrum `\Phi_{yu}` uniformly over `[0, 2π)`. -/
theorem remark2_cross_spectrum_consistency_unbias [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {My : ℤ → Matrix (Fin my) (Fin p) ℝ} {Mu : ℤ → Matrix (Fin mu) (Fin p) ℝ}
    (hMy : IsBIBOStable1D My) (hMu : IsBIBOStable1D Mu)
    {e : ℤ → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoise1D P e)
    {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f) :
    TendstoUniformlyOn (fun N θ ↦ ∫ ω, ‖realCrossSpectrum1D My Mu θ -
      realCrossUnbiasedPeriodogram1D (realLinearProcess1D My e)
        (realLinearProcess1D Mu e) (f N) N θ ω‖ ^ 2 ∂P)
      0 atTop (Set.Ico 0 (2 * Real.pi)) := by
  have hMz := isBIBOStable1D_stackImpulse1D hMy hMu
  have hz := remark1_noncausal_1d_unbias hMz he hf
  rw [Metric.tendstoUniformlyOn_iff] at hz ⊢
  simp only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] at hz ⊢
  intro ε hε
  filter_upwards [hz ε hε] with N hN θ hθ
  have hN' : ∫ ω, ‖realSpectrum1D (stackImpulse1D My Mu) θ -
      realUnbiasedPeriodogram1D (realLinearProcess1D (stackImpulse1D My Mu) e)
        (f N) N θ ω‖ ^ 2 ∂P < ε := by
    have h1 := hN θ hθ
    rwa [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
  rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hholder : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hint_z : Integrable (fun ω ↦ ‖realSpectrum1D (stackImpulse1D My Mu) θ -
      realUnbiasedPeriodogram1D (realLinearProcess1D (stackImpulse1D My Mu) e)
        (f N) N θ ω‖ ^ 2) P := by
    refine integrable_norm_sq_matrix_of_entries _ fun q z ↦ ?_
    refine (memLp_const _).sub ?_
    have h_entry_eq : (fun ω ↦ realUnbiasedPeriodogram1D
        (realLinearProcess1D (stackImpulse1D My Mu) e) (f N) N θ ω q z) =
        fun ω ↦ ∑ k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ),
          Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) *
            ((((N - k.natAbs : ℕ) : ℝ)⁻¹ *
              ∑ t ∈ Finset.Icc (if 0 ≤ k then (1 : ℤ) else -k + 1)
                (if 0 ≤ k then (N : ℤ) - k else N),
                realLinearProcess1D (stackImpulse1D My Mu) e (t + k) ω q *
                  realLinearProcess1D (stackImpulse1D My Mu) e t ω z : ℝ) : ℂ) := by
      ext ω
      simp [realUnbiasedPeriodogram1D_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, realUnbiasedSampleCov1D_def]
    rw [h_entry_eq]
    refine memLp_finsetSum _ fun k _ ↦
      ((Complex.ofRealCLM.toContinuousLinearMap.comp_memLp'
        ((memLp_finsetSum _ fun t _ ↦
          (memLp_realLinearProcess1D_entry hMz he (t + k) q).fun_mul
            (memLp_realLinearProcess1D_entry hMz he t z)).const_mul _)).const_mul _)
  have hsub_mat (A B : Matrix (Fin (my + mu)) (Fin (my + mu)) ℂ) :
      A.submatrix (Fin.castAdd mu) (Fin.natAdd my) -
        B.submatrix (Fin.castAdd mu) (Fin.natAdd my) =
        (A - B).submatrix (Fin.castAdd mu) (Fin.natAdd my) := by ext q z; rfl
  have hint_c : Integrable (fun ω ↦ ‖realCrossSpectrum1D My Mu θ -
      realCrossUnbiasedPeriodogram1D (realLinearProcess1D My e)
        (realLinearProcess1D Mu e) (f N) N θ ω‖ ^ 2) P := by
    refine hint_z.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · have hmeas_mat : AEStronglyMeasurable (fun ω ↦ realCrossSpectrum1D My Mu θ -
          realCrossUnbiasedPeriodogram1D (realLinearProcess1D My e)
            (realLinearProcess1D Mu e) (f N) N θ ω) P := by
        dsimp only [realCrossUnbiasedPeriodogram1D]
        simp_rw [← realSpectrum1D_stack_topRight hMy hMu θ,
          stackProcesses1D_realLinearProcess1D, hsub_mat]
        have h1 : AEStronglyMeasurable (fun ω ↦ realSpectrum1D (stackImpulse1D My Mu) θ -
            realUnbiasedPeriodogram1D (realLinearProcess1D (stackImpulse1D My Mu) e)
              (f N) N θ ω) P := by
          have hd : (fun ω ↦ realSpectrum1D (stackImpulse1D My Mu) θ -
              realUnbiasedPeriodogram1D (realLinearProcess1D (stackImpulse1D My Mu) e)
                (f N) N θ ω) =
              ∑ q : Fin (my + mu), ∑ z : Fin (my + mu), fun ω ↦
                (realSpectrum1D (stackImpulse1D My Mu) θ -
                  realUnbiasedPeriodogram1D (realLinearProcess1D (stackImpulse1D My Mu) e)
                    (f N) N θ ω) q z • Matrix.single q z (1 : ℂ) := by
            ext ω q z
            simp [Finset.sum_apply, Matrix.sum_apply, Matrix.single_apply, ite_and, eq_comm]
          rw [hd]
          refine Finset.aestronglyMeasurable_sum Finset.univ fun q _ ↦
            Finset.aestronglyMeasurable_sum Finset.univ fun z _ ↦ ?_
          have hmem : MemLp (fun ω ↦ (realSpectrum1D (stackImpulse1D My Mu) θ -
              realUnbiasedPeriodogram1D (realLinearProcess1D (stackImpulse1D My Mu) e)
                (f N) N θ ω) q z) 2 P := by
            refine (memLp_const _).sub ?_
            have h_entry_eq : (fun ω ↦ realUnbiasedPeriodogram1D
                (realLinearProcess1D (stackImpulse1D My Mu) e) (f N) N θ ω q z) =
                fun ω ↦ ∑ k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ),
                  Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) *
                    ((((N - k.natAbs : ℕ) : ℝ)⁻¹ *
                      ∑ t ∈ Finset.Icc (if 0 ≤ k then (1 : ℤ) else -k + 1)
                        (if 0 ≤ k then (N : ℤ) - k else N),
                        realLinearProcess1D (stackImpulse1D My Mu) e (t + k) ω q *
                          realLinearProcess1D (stackImpulse1D My Mu) e t ω z : ℝ) : ℂ) := by
              ext ω
              simp [realUnbiasedPeriodogram1D_def, Matrix.sum_apply, Matrix.smul_apply,
                Matrix.map_apply, smul_eq_mul, realUnbiasedSampleCov1D_def]
            rw [h_entry_eq]
            refine memLp_finsetSum _ fun k _ ↦
              ((Complex.ofRealCLM.toContinuousLinearMap.comp_memLp'
                ((memLp_finsetSum _ fun t _ ↦
                  (memLp_realLinearProcess1D_entry hMz he (t + k) q).fun_mul
                    (memLp_realLinearProcess1D_entry hMz he t z)).const_mul _)).const_mul _)
          exact hmem.aestronglyMeasurable.smul_const _
        exact Continuous.comp_aestronglyMeasurable
          (g := fun A : Matrix (Fin (my + mu)) (Fin (my + mu)) ℂ ↦
            A.submatrix (Fin.castAdd mu) (Fin.natAdd my))
          (by fun_prop) h1
      exact hmeas_mat.norm.pow 2
    · dsimp only [realCrossUnbiasedPeriodogram1D]
      rw [Real.norm_of_nonneg (sq_nonneg _), ← realSpectrum1D_stack_topRight hMy hMu θ,
        stackProcesses1D_realLinearProcess1D, hsub_mat]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (frobenius_norm_submatrix_castAdd_natAdd_le _) 2
  have hbound :
      ∫ ω, ‖realCrossSpectrum1D My Mu θ -
        realCrossUnbiasedPeriodogram1D (realLinearProcess1D My e)
          (realLinearProcess1D Mu e) (f N) N θ ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖realSpectrum1D (stackImpulse1D My Mu) θ -
        realUnbiasedPeriodogram1D (realLinearProcess1D (stackImpulse1D My Mu) e)
          (f N) N θ ω‖ ^ 2 ∂P := by
    refine integral_mono hint_c hint_z fun ω ↦ ?_
    dsimp only [realCrossUnbiasedPeriodogram1D]
    rw [← realSpectrum1D_stack_topRight hMy hMu θ,
      stackProcesses1D_realLinearProcess1D, hsub_mat]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (frobenius_norm_submatrix_castAdd_natAdd_le _) 2
  exact hbound.trans_lt hN'

/-- Remark 2 (`\eqref{eq:joint_spectrum}`, lines 281--291 of `arXiv:2208.11980`, biased case):
the off-diagonal block `\hat{\Phi}_{yu}` of the biased joint $f$-truncated periodogram
`\hat{\Phi}_z` converges in mean square to `\Phi_{yu}` uniformly over `[0, 2π)`. -/
theorem remark2_cross_spectrum_consistency_bias [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {My : ℤ → Matrix (Fin my) (Fin p) ℝ} {Mu : ℤ → Matrix (Fin mu) (Fin p) ℝ}
    (hMy : IsBIBOStable1D My) (hMu : IsBIBOStable1D Mu)
    {e : ℤ → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoise1D P e)
    {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f) :
    TendstoUniformlyOn (fun N θ ↦ ∫ ω, ‖realCrossSpectrum1D My Mu θ -
      realCrossBiasedPeriodogram1D (realLinearProcess1D My e)
        (realLinearProcess1D Mu e) (f N) N θ ω‖ ^ 2 ∂P)
      0 atTop (Set.Ico 0 (2 * Real.pi)) := by
  have hMz := isBIBOStable1D_stackImpulse1D hMy hMu
  have hz := remark1_noncausal_1d_bias hMz he hf
  rw [Metric.tendstoUniformlyOn_iff] at hz ⊢
  simp only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] at hz ⊢
  intro ε hε
  filter_upwards [hz ε hε] with N hN θ hθ
  have hN' : ∫ ω, ‖realSpectrum1D (stackImpulse1D My Mu) θ -
      realBiasedPeriodogram1D (realLinearProcess1D (stackImpulse1D My Mu) e)
        (f N) N θ ω‖ ^ 2 ∂P < ε := by
    have h1 := hN θ hθ
    rwa [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
  rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hholder : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hint_z : Integrable (fun ω ↦ ‖realSpectrum1D (stackImpulse1D My Mu) θ -
      realBiasedPeriodogram1D (realLinearProcess1D (stackImpulse1D My Mu) e)
        (f N) N θ ω‖ ^ 2) P := by
    refine integrable_norm_sq_matrix_of_entries _ fun q z ↦ ?_
    refine (memLp_const _).sub ?_
    have h_entry_eq : (fun ω ↦ realBiasedPeriodogram1D
        (realLinearProcess1D (stackImpulse1D My Mu) e) (f N) N θ ω q z) =
        fun ω ↦ ∑ k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ),
          Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) *
            ((((N : ℝ))⁻¹ *
              ∑ t ∈ Finset.Icc (if 0 ≤ k then (1 : ℤ) else -k + 1)
                (if 0 ≤ k then (N : ℤ) - k else N),
                realLinearProcess1D (stackImpulse1D My Mu) e (t + k) ω q *
                  realLinearProcess1D (stackImpulse1D My Mu) e t ω z : ℝ) : ℂ) := by
      ext ω
      simp [realBiasedPeriodogram1D_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, realBiasedSampleCov1D_def]
    rw [h_entry_eq]
    refine memLp_finsetSum _ fun k _ ↦
      ((Complex.ofRealCLM.toContinuousLinearMap.comp_memLp'
        ((memLp_finsetSum _ fun t _ ↦
          (memLp_realLinearProcess1D_entry hMz he (t + k) q).fun_mul
            (memLp_realLinearProcess1D_entry hMz he t z)).const_mul _)).const_mul _)
  have hsub_mat (A B : Matrix (Fin (my + mu)) (Fin (my + mu)) ℂ) :
      A.submatrix (Fin.castAdd mu) (Fin.natAdd my) -
        B.submatrix (Fin.castAdd mu) (Fin.natAdd my) =
        (A - B).submatrix (Fin.castAdd mu) (Fin.natAdd my) := by ext q z; rfl
  have hint_c : Integrable (fun ω ↦ ‖realCrossSpectrum1D My Mu θ -
      realCrossBiasedPeriodogram1D (realLinearProcess1D My e)
        (realLinearProcess1D Mu e) (f N) N θ ω‖ ^ 2) P := by
    refine hint_z.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · have hmeas_mat : AEStronglyMeasurable (fun ω ↦ realCrossSpectrum1D My Mu θ -
          realCrossBiasedPeriodogram1D (realLinearProcess1D My e)
            (realLinearProcess1D Mu e) (f N) N θ ω) P := by
        dsimp only [realCrossBiasedPeriodogram1D]
        simp_rw [← realSpectrum1D_stack_topRight hMy hMu θ,
          stackProcesses1D_realLinearProcess1D, hsub_mat]
        have h1 : AEStronglyMeasurable (fun ω ↦ realSpectrum1D (stackImpulse1D My Mu) θ -
            realBiasedPeriodogram1D (realLinearProcess1D (stackImpulse1D My Mu) e)
              (f N) N θ ω) P := by
          have hd : (fun ω ↦ realSpectrum1D (stackImpulse1D My Mu) θ -
              realBiasedPeriodogram1D (realLinearProcess1D (stackImpulse1D My Mu) e)
                (f N) N θ ω) =
              ∑ q : Fin (my + mu), ∑ z : Fin (my + mu), fun ω ↦
                (realSpectrum1D (stackImpulse1D My Mu) θ -
                  realBiasedPeriodogram1D (realLinearProcess1D (stackImpulse1D My Mu) e)
                    (f N) N θ ω) q z • Matrix.single q z (1 : ℂ) := by
            ext ω q z
            simp [Finset.sum_apply, Matrix.sum_apply, Matrix.single_apply, ite_and, eq_comm]
          rw [hd]
          refine Finset.aestronglyMeasurable_sum Finset.univ fun q _ ↦
            Finset.aestronglyMeasurable_sum Finset.univ fun z _ ↦ ?_
          have hmem : MemLp (fun ω ↦ (realSpectrum1D (stackImpulse1D My Mu) θ -
              realBiasedPeriodogram1D (realLinearProcess1D (stackImpulse1D My Mu) e)
                (f N) N θ ω) q z) 2 P := by
            refine (memLp_const _).sub ?_
            have h_entry_eq : (fun ω ↦ realBiasedPeriodogram1D
                (realLinearProcess1D (stackImpulse1D My Mu) e) (f N) N θ ω q z) =
                fun ω ↦ ∑ k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ),
                  Complex.exp (-Complex.I * ((k : ℝ) * θ : ℝ)) *
                    ((((N : ℝ))⁻¹ *
                      ∑ t ∈ Finset.Icc (if 0 ≤ k then (1 : ℤ) else -k + 1)
                        (if 0 ≤ k then (N : ℤ) - k else N),
                        realLinearProcess1D (stackImpulse1D My Mu) e (t + k) ω q *
                          realLinearProcess1D (stackImpulse1D My Mu) e t ω z : ℝ) : ℂ) := by
              ext ω
              simp [realBiasedPeriodogram1D_def, Matrix.sum_apply, Matrix.smul_apply,
                Matrix.map_apply, smul_eq_mul, realBiasedSampleCov1D_def]
            rw [h_entry_eq]
            refine memLp_finsetSum _ fun k _ ↦
              ((Complex.ofRealCLM.toContinuousLinearMap.comp_memLp'
                ((memLp_finsetSum _ fun t _ ↦
                  (memLp_realLinearProcess1D_entry hMz he (t + k) q).fun_mul
                    (memLp_realLinearProcess1D_entry hMz he t z)).const_mul _)).const_mul _)
          exact hmem.aestronglyMeasurable.smul_const _
        exact Continuous.comp_aestronglyMeasurable
          (g := fun A : Matrix (Fin (my + mu)) (Fin (my + mu)) ℂ ↦
            A.submatrix (Fin.castAdd mu) (Fin.natAdd my))
          (by fun_prop) h1
      exact hmeas_mat.norm.pow 2
    · dsimp only [realCrossBiasedPeriodogram1D]
      rw [Real.norm_of_nonneg (sq_nonneg _), ← realSpectrum1D_stack_topRight hMy hMu θ,
        stackProcesses1D_realLinearProcess1D, hsub_mat]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (frobenius_norm_submatrix_castAdd_natAdd_le _) 2
  have hbound :
      ∫ ω, ‖realCrossSpectrum1D My Mu θ -
        realCrossBiasedPeriodogram1D (realLinearProcess1D My e)
          (realLinearProcess1D Mu e) (f N) N θ ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖realSpectrum1D (stackImpulse1D My Mu) θ -
        realBiasedPeriodogram1D (realLinearProcess1D (stackImpulse1D My Mu) e)
          (f N) N θ ω‖ ^ 2 ∂P := by
    refine integral_mono hint_c hint_z fun ω ↦ ?_
    dsimp only [realCrossBiasedPeriodogram1D]
    rw [← realSpectrum1D_stack_topRight hMy hMu θ,
      stackProcesses1D_realLinearProcess1D, hsub_mat]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (frobenius_norm_submatrix_castAdd_natAdd_le _) 2
  exact hbound.trans_lt hN'

end CrossSpectrum

/-! ### 5. Intended-Domain Non-Vacuity Instantiations (Theorems 1--4) -/

section NonVacuity

/-- Concrete non-diagonal, non-causal 2D multivariate filter (`d = 2, m = 2, p = 2`) supported on
`{0, (1, 0), (-1, 0)}`, serving as an intended-domain witness for Theorems 2, 3, and 4. -/
noncomputable def nondegFilter2D (σ : Fin 2 → ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if σ = 0 then !![(1 : ℝ), (1 / 2 : ℝ); (-1 / 3 : ℝ), (1 : ℝ)]
  else if σ = ![1, 0] then !![(1 / 4 : ℝ), 0; (1 / 5 : ℝ), (-1 / 4 : ℝ)]
  else if σ = ![-1, 0] then !![0, (1 / 6 : ℝ); (1 / 7 : ℝ), 0]
  else 0

/-- `nondegFilter2D` is finitely supported and hence BIBO-stable (`\eqref{eq:BIBO}`). -/
theorem isBIBOStable_nondegFilter2D : IsBIBOStable nondegFilter2D := by
  rw [isBIBOStable_iff]
  refine summable_of_ne_finset_zero (s := ({0, ![1, 0], ![-1, 0]} : Finset (Fin 2 → ℤ))) ?_
  intro σ hσ
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ
  simp [nondegFilter2D, hσ.1, hσ.2.1, hσ.2.2]

/-- Intended-domain instantiation of Theorem 2 (`th_cons_unbias`) on the canonical 2D bivariate
standard Gaussian white noise measure `(stdGaussianFieldMeasure 2 2)` with `nondegFilter2D` and
`f(N) = ⌊N^{1/3}⌋`. -/
theorem th_cons_unbias_nondeg2D :
    TendstoUniformlyOn (fun (N : ℕ) (θ : Fin 2 → ℝ) ↦ ∫ ω, ‖realSpectrum nondegFilter2D θ -
      realUnbiasedPeriodogram
        (realLinearField nondegFilter2D
          (fun (t : Fin 2 → ℤ) (ω : (Fin 2 → ℤ) × Fin 2 → ℝ) (i : Fin 2) ↦ ω (t, i)))
        (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 3))) N θ ω‖ ^ 2
      ∂(stdGaussianFieldMeasure 2 2))
      0 atTop (torusCube 2) :=
  th_cons_unbias (by decide) isBIBOStable_nondegFilter2D
    (isStdGaussianWhiteNoiseField_eval 2 2) isAdmissibleTruncation_cbrt

/-- Intended-domain instantiation of Theorem 3 (`th_cons_bias`) on `(stdGaussianFieldMeasure 2 2)`
with `nondegFilter2D` and `f(N) = ⌊N^{1/3}⌋`. -/
theorem th_cons_bias_nondeg2D :
    TendstoUniformlyOn (fun (N : ℕ) (θ : Fin 2 → ℝ) ↦ ∫ ω, ‖realSpectrum nondegFilter2D θ -
      realBiasedPeriodogram
        (realLinearField nondegFilter2D
          (fun (t : Fin 2 → ℤ) (ω : (Fin 2 → ℤ) × Fin 2 → ℝ) (i : Fin 2) ↦ ω (t, i)))
        (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 3))) N θ ω‖ ^ 2
      ∂(stdGaussianFieldMeasure 2 2))
      0 atTop (torusCube 2) :=
  th_cons_bias (by decide) isBIBOStable_nondegFilter2D
    (isStdGaussianWhiteNoiseField_eval 2 2) isAdmissibleTruncation_cbrt

/-- Concrete non-diagonal causal 1D bivariate filter (`m = 2, p = 2`) supported on `{0, 1}`. -/
noncomputable def nondegCausalFilter1D (σ : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if σ = 0 then !![(1 : ℝ), (1 / 3 : ℝ); (-1 / 4 : ℝ), (1 : ℝ)]
  else if σ = 1 then !![(1 / 2 : ℝ), (-1 / 5 : ℝ); 0, (1 / 3 : ℝ)]
  else 0

/-- `nondegCausalFilter1D` is causal and 1D BIBO-stable. -/
theorem isCausalBIBOStable1D_nondegCausalFilter1D :
    IsCausalBIBOStable1D nondegCausalFilter1D := by
  refine ⟨fun σ hσ ↦ ?_, ?_⟩
  · simp [nondegCausalFilter1D, show σ ≠ 0 by omega, show σ ≠ 1 by omega]
  · refine summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ)) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [nondegCausalFilter1D, hn.1, hn.2]

/-- Intended-domain instantiation of Theorem 1 (`th_cons_1d_unbias`) on
`(stdGaussianFieldMeasure 1 2)` with `nondegCausalFilter1D` and `f(N) = ⌊N^{1/3}⌋`. -/
theorem th_cons_1d_nondeg1D :
    TendstoUniformlyOn (fun (N : ℕ) (θ : ℝ) ↦ ∫ ω, ‖realSpectrum1D nondegCausalFilter1D θ -
      realUnbiasedPeriodogram1D
        (realCausalLinearProcess1D nondegCausalFilter1D
          (fun (t : ℤ) (ω : (Fin 1 → ℤ) × Fin 2 → ℝ) (i : Fin 2) ↦ ω (intToFin1 t, i)))
        (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 3))) N θ ω‖ ^ 2
      ∂(stdGaussianFieldMeasure 1 2))
      0 atTop (Set.Ico 0 (2 * Real.pi)) :=
  th_cons_1d_unbias isCausalBIBOStable1D_nondegCausalFilter1D
    (isStdGaussianWhiteNoise1D_eval 2) isAdmissibleTruncation_cbrt

/-- Intended-domain instantiation of Theorem 4 (`th_cons_complex_unbias`) on the canonical 2D
bivariate circular complex Gaussian white noise measure `(circularGaussianFieldMeasure 2 2)`. -/
theorem th_cons_complex_nondeg2D :
    TendstoUniformlyOn (fun (N : ℕ) (θ : Fin 2 → ℝ) ↦ ∫ ω,
      ‖complexSpectrum (fun σ ↦ (nondegFilter2D σ).map Complex.ofReal) θ -
        complexUnbiasedPeriodogram
          (complexLinearField (fun σ ↦ (nondegFilter2D σ).map Complex.ofReal)
            (fun (t : Fin 2 → ℤ) (ω : (Fin 2 → ℤ) × Fin 2 → ℝ × ℝ) (i : Fin 2) ↦
              (ω (t, i)).1 + (ω (t, i)).2 * Complex.I))
          (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 3))) N θ ω‖ ^ 2
      ∂(circularGaussianFieldMeasure 2 2))
      0 atTop (torusCube 2) := by
  have hMc : IsBIBOStable (fun σ ↦ (nondegFilter2D σ).map Complex.ofReal) := by
    rw [isBIBOStable_iff]
    simpa [frobenius_norm_map_ofReal] using
      isBIBOStable_iff.mp isBIBOStable_nondegFilter2D
  exact th_cons_complex_unbias (by decide) hMc
    (isCircularGaussianWhiteNoiseField_eval 2 2) isAdmissibleTruncation_cbrt

end NonVacuity
end
end

end Papers.arxiv_2208_11980

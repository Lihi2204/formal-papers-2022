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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Core Definitions for Computational XPCS and XSVS from Molecular Dynamics

Shared definitions and definitional unfolding lemmas in `namespace Papers.arxiv_2204_13241` for
Mohanty, Cooper, Wang, Liang, and Cai, *Computational Approaches to Model X-ray Photon Correlation
Spectroscopy from Molecular Dynamics*, `arXiv:2204.13241v2`
(`XPCS_paper.tex`).
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2204_13241

/-- Wavevector transfer $\bm{q} = \bm{k}_{\mathrm{f}} - \bm{k}_{\mathrm{i}}$. -/
noncomputable def wavevectorTransfer (ki kf : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  kf - ki

theorem wavevectorTransfer_def (ki kf : EuclideanSpace ℝ (Fin 3)) :
    wavevectorTransfer ki kf = kf - ki := by unfold wavevectorTransfer; rfl

@[simp]
theorem wavevectorTransfer_apply (ki kf : EuclideanSpace ℝ (Fin 3)) (μ : Fin 3) :
    wavevectorTransfer ki kf μ = kf μ - ki μ := by unfold wavevectorTransfer; rfl

/-- Elastic X-ray scattering condition $|\bm{k}_{\mathrm{i}}| = |\bm{k}_{\mathrm{f}}| =
2\pi / \lambda$ for `0 < wavelength`. -/
def IsElasticScattering (wavelength : ℝ) (ki kf : EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 < wavelength ∧ ‖ki‖ = 2 * Real.pi / wavelength ∧ ‖kf‖ = 2 * Real.pi / wavelength

theorem isElasticScattering_def (wavelength : ℝ) (ki kf : EuclideanSpace ℝ (Fin 3)) :
    IsElasticScattering wavelength ki kf =
      (0 < wavelength ∧ ‖ki‖ = 2 * Real.pi / wavelength ∧
        ‖kf‖ = 2 * Real.pi / wavelength) := by unfold IsElasticScattering; rfl

@[simp]
theorem isElasticScattering_iff {wavelength : ℝ} {ki kf : EuclideanSpace ℝ (Fin 3)} :
    IsElasticScattering wavelength ki kf ↔
      0 < wavelength ∧ ‖ki‖ = 2 * Real.pi / wavelength ∧ ‖kf‖ = 2 * Real.pi / wavelength := by
  unfold IsElasticScattering; exact Iff.rfl

/-- Isotropic Gaussian-sum atomic form factor. -/
noncomputable def gaussianSumFormFactor {K : ℕ} (a b : Fin K → ℝ) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  c + ∑ k : Fin K, a k * Real.exp (-b k * ‖q‖ ^ 2)

theorem gaussianSumFormFactor_def {K : ℕ} (a b : Fin K → ℝ) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    gaussianSumFormFactor a b c q = c + ∑ k : Fin K, a k * Real.exp (-b k * ‖q‖ ^ 2) := by
  unfold gaussianSumFormFactor; rfl

/-- Single-species atomic structure amplitude $p(\bm{q})$. -/
noncomputable def atomicStructureAmplitude {N : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∑ i : Fin N, Complex.exp (-Complex.I * ↑(inner ℝ q (r i)))

theorem atomicStructureAmplitude_def {N : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    atomicStructureAmplitude r q =
      ∑ i : Fin N, Complex.exp (-Complex.I * ↑(inner ℝ q (r i))) := by
  unfold atomicStructureAmplitude; rfl

/-- Multi-species electron structure amplitude $p^{\mathrm{e}}(\bm{q})$. -/
noncomputable def electronStructureAmplitude {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∑ i : Fin N, (f i q : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q (r i)))

theorem electronStructureAmplitude_def {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    electronStructureAmplitude f r q =
      ∑ i : Fin N, (f i q : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q (r i))) := by
  unfold electronStructureAmplitude; rfl

/-- Instantaneous diffracted X-ray intensity (`eq:Iq_rij`). -/
noncomputable def scatteringIntensity {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N,
    (f i q : ℂ) * (f j q : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q (r i - r j)))).re

theorem scatteringIntensity_def {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    scatteringIntensity f r q =
      (∑ i : Fin N, ∑ j : Fin N,
        (f i q : ℂ) * (f j q : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q (r i - r j)))).re := by
  unfold scatteringIntensity; rfl

/-- Three-dimensional spatial Fourier transform $\hat{\rho}(\bm{q})$. -/
noncomputable def spatialFourierTransform
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin 3), (ρ x : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q x))

theorem spatialFourierTransform_def
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    spatialFourierTransform ρ q =
      ∫ x : EuclideanSpace ℝ (Fin 3), (ρ x : ℂ) * Complex.exp (-Complex.I * ↑(inner ℝ q x)) := by
  unfold spatialFourierTransform; rfl

/-- Three-dimensional inverse spatial Fourier transform $\check{F}(\bm{r})$. -/
noncomputable def inverseSpatialFourierTransform
    (F : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (1 / (2 * Real.pi) ^ 3 : ℂ) *
    ∫ q : EuclideanSpace ℝ (Fin 3), F q * Complex.exp (Complex.I * ↑(inner ℝ q x))

theorem inverseSpatialFourierTransform_def
    (F : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    inverseSpatialFourierTransform F x =
      (1 / (2 * Real.pi) ^ 3 : ℂ) *
        ∫ q : EuclideanSpace ℝ (Fin 3), F q * Complex.exp (Complex.I * ↑(inner ℝ q x)) := by
  unfold inverseSpatialFourierTransform; rfl

/-- Total sample electron density field $\rho^{\mathrm{e}}(\bm{r})$. -/
noncomputable def totalElectronDensity {N : ℕ}
    (ρe : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin N, ρe i (x - r i)

theorem totalElectronDensity_def {N : ℕ}
    (ρe : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    totalElectronDensity ρe r x = ∑ i : Fin N, ρe i (x - r i) := by
  unfold totalElectronDensity; rfl

/-- Single-species instantaneous static structure factor (`eq:sq_def_pure`). -/
noncomputable def pureStructureFactor {N : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (N : ℝ)) * ‖atomicStructureAmplitude r q‖ ^ 2

theorem pureStructureFactor_def {N : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    pureStructureFactor r q = (1 / (N : ℝ)) * ‖atomicStructureAmplitude r q‖ ^ 2 := by
  unfold pureStructureFactor; rfl

/-- Sum of squared atomic form factors $\sum_{j=1}^{N} f_j(\bm{q})^2$. -/
noncomputable def formFactorSqSum {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin N, (f j q) ^ 2

theorem formFactorSqSum_def {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    formFactorSqSum f q = ∑ j : Fin N, (f j q) ^ 2 := by
  unfold formFactorSqSum; rfl

/-- Multi-species static structure factor (`eq:Sq_def`). -/
noncomputable def structureFactor {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  scatteringIntensity f r q / formFactorSqSum f q

theorem structureFactor_def {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    structureFactor f r q = scatteringIntensity f r q / formFactorSqSum f q := by
  unfold structureFactor; rfl

/-- Normalized time-averaged speckle intensity autocorrelation (`eq:g2_def`). -/
noncomputable def speckleG2 {N : ℕ} (μ_t : Measure ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) : ℝ :=
  (⨍ t, scatteringIntensity f (r t) q * scatteringIntensity f (r (t + τ)) q ∂μ_t) /
    (⨍ t, scatteringIntensity f (r t) q ∂μ_t) ^ 2

theorem speckleG2_def {N : ℕ} (μ_t : Measure ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    speckleG2 μ_t f r q τ =
      (⨍ t, scatteringIntensity f (r t) q * scatteringIntensity f (r (t + τ)) q ∂μ_t) /
        (⨍ t, scatteringIntensity f (r t) q ∂μ_t) ^ 2 := by
  unfold speckleG2; rfl

/-- Square-wave finite-pulse X-ray scattering intensity (`eq:inte_Iq`). -/
noncomputable def pulseIntegratedIntensity {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3))
    (Δt : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ∫ s in t..(t + Δt), scatteringIntensity f (r s) q

theorem pulseIntegratedIntensity_def {N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3))
    (Δt : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    pulseIntegratedIntensity f r Δt q t =
      ∫ s in t..(t + Δt), scatteringIntensity f (r s) q := by
  unfold pulseIntegratedIntensity; rfl

/-- Finite-pulse time-averaged intensity autocorrelation (`eq:g2_def_pulse`). -/
noncomputable def pulseSpeckleG2 {N : ℕ} (μ_t : Measure ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3))
    (Δt : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) : ℝ :=
  (⨍ t, pulseIntegratedIntensity f r Δt q t *
      pulseIntegratedIntensity f r Δt q (t + τ) ∂μ_t) /
    (⨍ t, pulseIntegratedIntensity f r Δt q t ∂μ_t) ^ 2

theorem pulseSpeckleG2_def {N : ℕ} (μ_t : Measure ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3))
    (Δt : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    pulseSpeckleG2 μ_t f r Δt q τ =
      (⨍ t, pulseIntegratedIntensity f r Δt q t *
          pulseIntegratedIntensity f r Δt q (t + τ) ∂μ_t) /
        (⨍ t, pulseIntegratedIntensity f r Δt q t ∂μ_t) ^ 2 := by
  unfold pulseSpeckleG2; rfl

/-- Diffusive relaxation rate $\Gamma(\bm{q}) = D\lvert\bm{q}\rvert^2$ (`eq:fq_exp`). -/
noncomputable def diffusiveDecayRate (D : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ := D * ‖q‖ ^ 2

theorem diffusiveDecayRate_def (D : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    diffusiveDecayRate D q = D * ‖q‖ ^ 2 := by unfold diffusiveDecayRate; rfl

end Papers.arxiv_2204_13241

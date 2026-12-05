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

public import Papers.arxiv_2204_13241.IntermediateScattering
public import Papers.arxiv_2204_13241.ReciprocalGridFFT
public import Papers.arxiv_2204_13241.SpeckleCorrelation

/-!
# Gaussian-Smeared Intermediate Scattering, Dynamical Torus FFT, and Periodic Wrapping

Formalization (under standard Lean axioms) of continuous 3D Gaussian-smeared time-averaged
intermediate scattering functions (`eq:Fq_pq_alt`), Algorithm 2 discrete 3D torus FFT evaluation
and exact kernel-FFT deconvolution for dynamical ISFs, intensity autocorrelations $g_2$,
finite-pulse exposure observables, and temporal optical contrasts on grid-aligned trajectories,
time-dependent periodic-image wrapping invariance on `reciprocalLattice`, and an end-to-end
dynamical periodic-grid XPCS non-vacuity witness in `namespace Papers.arxiv_2204_13241` from
Shaswat Mohanty, Christopher B. Cooper, Hui Wang, Mengning Liang, and Wei Cai, *Computational
Approaches to Model X-ray Photon Correlation Spectroscopy from Molecular Dynamics*,
`arXiv:2204.13241v2` (`XPCS_paper.tex`, Sections 2.3, 3.1--3.2,
and 4.2--4.3).

## Main declarations

- **Gaussian-smeared intermediate scattering (`eq:Fq_pq_alt`)**:
  `pureIntermediateScattering_eq_smearedAtomicDensity`,
  `intermediateScattering_eq_smearedAtomicDensity`,
  `normalizedIntermediateScattering_eq_smearedAtomicDensity`.
- **Algorithm 2 discrete 3D torus FFT for dynamical XPCS & XSVS**: `fftDeconvolvedISF`,
  `fftDeconvolvedISF_def`, `fftDeconvolvedISF_zero_measure`,
  `fftDeconvolvedISF_eq_pureIntermediateScattering`,
  `fftDeconvolvedISF_eq_intermediateScattering`, `fftDeconvolved_speckleG2_eq`,
  `fftDeconvolved_pulseIntegratedIntensity_eq`, `fftDeconvolved_pulseSpeckleG2_eq`,
  `fftDeconvolved_temporalOpticalContrast_eq`, `fftDeconvolved_pulseTemporalOpticalContrast_eq`.
- **Time-dependent periodic wrapping invariance**:
  `pureIntermediateScattering_add_of_mem_reciprocalLattice`,
  `intermediateScattering_add_of_mem_reciprocalLattice`,
  `normalizedIntermediateScattering_add_of_mem_reciprocalLattice`,
  `speckleG2_add_of_mem_reciprocalLattice`,
  `pulseIntegratedIntensity_add_of_mem_reciprocalLattice`,
  `pulseSpeckleG2_add_of_mem_reciprocalLattice`,
  `temporalOpticalContrast_add_of_mem_reciprocalLattice`,
  `pulseTemporalOpticalContrast_add_of_mem_reciprocalLattice`.
- **Dynamical periodic-grid XPCS non-vacuity witness**:
  `exists_dynamical_periodicGrid_xpcs_witness`.
-/

public section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2204_13241

/-! ### 1. Gaussian-Smeared Time-Averaged Intermediate Scattering -/

/-- Single-species Gaussian-smeared intermediate scattering formula: for any positive Gaussian
smearing width `0 < η`, `pureIntermediateScattering` equals
$(N\,f^\eta(\bm{q})^2)^{-1}\langle p^\eta(\bm{q}, t)\,p^{\eta*}(\bm{q}, t + \tau)\rangle_t$. -/
theorem pureIntermediateScattering_eq_smearedAtomicDensity {N : ℕ} (μ_t : Measure ℝ)
    {η : ℝ} (hη : 0 < η) (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    pureIntermediateScattering μ_t r q τ =
      (1 / (((N : ℝ) * gaussianSmearingFormFactor η q ^ 2 : ℝ) : ℂ)) *
        ⨍ t, spatialFourierTransform (smearedAtomicDensity η (r t)) q *
          starRingEnd ℂ
            (spatialFourierTransform (smearedAtomicDensity η (r (t + τ))) q) ∂μ_t := by
  rw [pureIntermediateScattering_eq_amplitude_corr, ← average_const_mul, ← average_const_mul]
  congr 1 with t
  exact crossAmplitude_atomic_eq_smearedAtomicDensity hη (r t) (r (t + τ)) q

/-- **Gaussian-Smeared Intermediate Scattering Deconvolution Theorem**: for `0 < N` single-species
atoms sharing nonzero form factor `f₀ ≠ 0` at `q` and positive Gaussian smearing width `0 < η`,
$F(\bm{q}, \tau) = (N\,f^\eta(\bm{q})^2)^{-1}
  \langle p^\eta(\bm{q}, t)\,p^{\eta*}(\bm{q}, t + \tau)\rangle_t$. -/
theorem intermediateScattering_eq_smearedAtomicDensity {N : ℕ} (μ_t : Measure ℝ)
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {q : EuclideanSpace ℝ (Fin 3)} {η f₀ : ℝ}
    (hN : 0 < N) (hη : 0 < η) (hf₀ : f₀ ≠ 0)
    (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (hf : ∀ j : Fin N, f j q = f₀) (τ : ℝ) :
    intermediateScattering μ_t f r q τ =
      (1 / (((N : ℝ) * gaussianSmearingFormFactor η q ^ 2 : ℝ) : ℂ)) *
        ⨍ t, spatialFourierTransform (smearedAtomicDensity η (r t)) q *
          starRingEnd ℂ
            (spatialFourierTransform (smearedAtomicDensity η (r (t + τ))) q) ∂μ_t := by
  rw [intermediateScattering_eq_pureIntermediateScattering μ_t r hN hf₀ hf τ,
    pureIntermediateScattering_eq_smearedAtomicDensity μ_t hη r q τ]

/-- Normalized Gaussian-smeared intermediate scattering formula: for `0 < N`, `0 < η`, and
`∀ j, f j q = f₀ ≠ 0`, both `N` and `gaussianSmearingFormFactor η q ^ 2` cancel completely from
`normalizedIntermediateScattering`. -/
theorem normalizedIntermediateScattering_eq_smearedAtomicDensity {N : ℕ} (μ_t : Measure ℝ)
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {q : EuclideanSpace ℝ (Fin 3)} {η f₀ : ℝ}
    (hN : 0 < N) (hη : 0 < η) (hf₀ : f₀ ≠ 0)
    (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (hf : ∀ j : Fin N, f j q = f₀) (τ : ℝ) :
    normalizedIntermediateScattering μ_t f r q τ =
      (⨍ t, spatialFourierTransform (smearedAtomicDensity η (r t)) q *
          starRingEnd ℂ
            (spatialFourierTransform (smearedAtomicDensity η (r (t + τ))) q) ∂μ_t) /
        (⨍ t, spatialFourierTransform (smearedAtomicDensity η (r t)) q *
          starRingEnd ℂ
            (spatialFourierTransform (smearedAtomicDensity η (r (t + 0))) q) ∂μ_t) := by
  have hc_pos : 0 < (N : ℝ) * gaussianSmearingFormFactor η q ^ 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (pow_pos (gaussianSmearingFormFactor_pos η q) 2)
  have hc_ne : (1 / (((N : ℝ) * gaussianSmearingFormFactor η q ^ 2 : ℝ) : ℂ)) ≠ 0 :=
    one_div_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne')
  rw [normalizedIntermediateScattering_def,
    intermediateScattering_eq_smearedAtomicDensity μ_t hN hη hf₀ r hf τ,
    intermediateScattering_eq_smearedAtomicDensity μ_t hN hη hf₀ r hf 0,
    mul_div_mul_left _ _ hc_ne]

/-! ### 2. Discrete 3D Torus FFT for Dynamical XPCS & XSVS -/

/-- Discrete 3D torus FFT estimator of the intermediate scattering function
$F(\bm{q}_{\bm{m}}, \tau)$, deconvolved by the squared modulus of the discrete kernel DFT
`ZMod.piDFT K_grid m`. -/
noncomputable def fftDeconvolvedISF {N N_grid : ℕ} [NeZero N_grid] (μ_t : Measure ℝ)
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : ℝ → Fin N → Fin 3 → ZMod N_grid)
    (m : Fin 3 → ZMod N_grid) (τ : ℝ) : ℂ :=
  (1 / (((N : ℝ) * ‖ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m‖ ^ 2 : ℝ) : ℂ)) *
    ⨍ t, ZMod.piDFT (discreteSmearedDensity K_grid (g_atom t)) m *
      starRingEnd ℂ (ZMod.piDFT (discreteSmearedDensity K_grid (g_atom (t + τ))) m) ∂μ_t

theorem fftDeconvolvedISF_def {N N_grid : ℕ} [NeZero N_grid] (μ_t : Measure ℝ)
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : ℝ → Fin N → Fin 3 → ZMod N_grid)
    (m : Fin 3 → ZMod N_grid) (τ : ℝ) :
    fftDeconvolvedISF μ_t K_grid g_atom m τ =
      (1 / (((N : ℝ) * ‖ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m‖ ^ 2 : ℝ) : ℂ)) *
        ⨍ t, ZMod.piDFT (discreteSmearedDensity K_grid (g_atom t)) m *
          starRingEnd ℂ
            (ZMod.piDFT (discreteSmearedDensity K_grid (g_atom (t + τ))) m) ∂μ_t := by
  unfold fftDeconvolvedISF; rfl

@[simp]
theorem fftDeconvolvedISF_zero_measure {N N_grid : ℕ} [NeZero N_grid]
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : ℝ → Fin N → Fin 3 → ZMod N_grid)
    (m : Fin 3 → ZMod N_grid) (τ : ℝ) :
    fftDeconvolvedISF 0 K_grid g_atom m τ = 0 := by simp [fftDeconvolvedISF_def]

/-- **Exact FFT-to-Direct Equivalence for Single-Species Intermediate Scattering**: for `0 < L_box`
and nonzero discrete kernel FFT at mode `m`, `fftDeconvolvedISF` equals `pureIntermediateScattering`
on grid-aligned atomic positions identically. -/
theorem fftDeconvolvedISF_eq_pureIntermediateScattering {N N_grid : ℕ} [NeZero N_grid]
    (μ_t : Measure ℝ) {L_box : ℝ} (hL : 0 < L_box)
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : ℝ → Fin N → Fin 3 → ZMod N_grid)
    (m : Fin 3 → ℤ)
    (hK : ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) (fun μ ↦ (m μ : ZMod N_grid)) ≠ 0) (τ : ℝ) :
    fftDeconvolvedISF μ_t K_grid g_atom (fun μ ↦ (m μ : ZMod N_grid)) τ =
      pureIntermediateScattering μ_t (fun t i ↦ gridPosition L_box N_grid (g_atom t i))
        (gridWavevector L_box m) τ := by
  let c : ℂ := ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) (fun μ ↦ (m μ : ZMod N_grid))
  have hc_sq : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hK))
  have hprod : (fun t : ℝ ↦
        ZMod.piDFT (discreteSmearedDensity K_grid (g_atom t)) (fun μ ↦ (m μ : ZMod N_grid)) *
          starRingEnd ℂ (ZMod.piDFT (discreteSmearedDensity K_grid (g_atom (t + τ)))
            (fun μ ↦ (m μ : ZMod N_grid)))) =
      fun t ↦ ((‖c‖ ^ 2 : ℝ) : ℂ) *
        (atomicStructureAmplitude (fun i ↦ gridPosition L_box N_grid (g_atom t i))
            (gridWavevector L_box m) *
          starRingEnd ℂ (atomicStructureAmplitude
            (fun i ↦ gridPosition L_box N_grid (g_atom (t + τ) i))
            (gridWavevector L_box m))) := by
    ext t
    rw [piDFT_discreteSmearedDensity hL K_grid (g_atom t) m,
      piDFT_discreteSmearedDensity hL K_grid (g_atom (t + τ)) m, map_mul]
    have hcc : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    calc (c * atomicStructureAmplitude (fun i ↦ gridPosition L_box N_grid (g_atom t i))
            (gridWavevector L_box m)) *
          (starRingEnd ℂ c * starRingEnd ℂ (atomicStructureAmplitude
            (fun i ↦ gridPosition L_box N_grid (g_atom (t + τ) i)) (gridWavevector L_box m)))
        = (c * starRingEnd ℂ c) *
            (atomicStructureAmplitude (fun i ↦ gridPosition L_box N_grid (g_atom t i))
              (gridWavevector L_box m) *
            starRingEnd ℂ (atomicStructureAmplitude
              (fun i ↦ gridPosition L_box N_grid (g_atom (t + τ) i))
              (gridWavevector L_box m))) := by ring
      _ = _ := by rw [hcc]
  rw [fftDeconvolvedISF_def, pureIntermediateScattering_eq_amplitude_corr]
  change (1 / (((N : ℝ) * ‖c‖ ^ 2 : ℝ) : ℂ)) * _ = _
  rw [hprod, average_const_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  field_simp [hc_sq]

/-- **Exact FFT-to-Direct Equivalence for Multi-Species Form-Factor ISF**: when `0 < N` atoms share
nonzero form factor `f₀ ≠ 0` at `gridWavevector L_box m`, `fftDeconvolvedISF` equals
`intermediateScattering` on grid-aligned atomic positions identically. -/
theorem fftDeconvolvedISF_eq_intermediateScattering {N N_grid : ℕ} [NeZero N_grid]
    (μ_t : Measure ℝ) {L_box f₀ : ℝ} {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hN : 0 < N) (hL : 0 < L_box) (hf₀ : f₀ ≠ 0)
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : ℝ → Fin N → Fin 3 → ZMod N_grid)
    (m : Fin 3 → ℤ)
    (hK : ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) (fun μ ↦ (m μ : ZMod N_grid)) ≠ 0)
    (hf : ∀ j : Fin N, f j (gridWavevector L_box m) = f₀) (τ : ℝ) :
    fftDeconvolvedISF μ_t K_grid g_atom (fun μ ↦ (m μ : ZMod N_grid)) τ =
      intermediateScattering μ_t f (fun t i ↦ gridPosition L_box N_grid (g_atom t i))
        (gridWavevector L_box m) τ := by
  rw [fftDeconvolvedISF_eq_pureIntermediateScattering μ_t hL K_grid g_atom m hK τ,
    intermediateScattering_eq_pureIntermediateScattering μ_t _ hN hf₀ hf τ]

/-- **Exact FFT-to-Direct Equivalence for $g_2(\bm{q}, \tau)$**: on grid-aligned positions, the
time-averaged intensity autocorrelation computed from `fftDeconvolvedIntensity` equals the direct
real-space `speckleG2` identically. -/
theorem fftDeconvolved_speckleG2_eq {N N_grid : ℕ} [NeZero N_grid] (μ_t : Measure ℝ)
    {L_box f₀ : ℝ} {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} (hL : 0 < L_box)
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : ℝ → Fin N → Fin 3 → ZMod N_grid)
    (m : Fin 3 → ℤ)
    (hK : ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) (fun μ ↦ (m μ : ZMod N_grid)) ≠ 0)
    (hf : ∀ i : Fin N, f i (gridWavevector L_box m) = f₀) (τ : ℝ) :
    (⨍ t, fftDeconvolvedIntensity f₀ K_grid (g_atom t) (fun μ ↦ (m μ : ZMod N_grid)) *
        fftDeconvolvedIntensity f₀ K_grid (g_atom (t + τ))
          (fun μ ↦ (m μ : ZMod N_grid)) ∂μ_t) /
      (⨍ t, fftDeconvolvedIntensity f₀ K_grid (g_atom t)
        (fun μ ↦ (m μ : ZMod N_grid)) ∂μ_t) ^ 2 =
      speckleG2 μ_t f (fun t i ↦ gridPosition L_box N_grid (g_atom t i))
        (gridWavevector L_box m) τ := by
  have heq : ∀ s : ℝ,
      fftDeconvolvedIntensity f₀ K_grid (g_atom s) (fun μ ↦ (m μ : ZMod N_grid)) =
        scatteringIntensity f (fun i ↦ gridPosition L_box N_grid (g_atom s i))
          (gridWavevector L_box m) :=
    fun s ↦ fftDeconvolvedIntensity_eq_scatteringIntensity hL K_grid (g_atom s) m hK hf
  simp_rw [heq, speckleG2_def]

/-- **Exact FFT-to-Direct Equivalence for Finite-Pulse Integrated Intensity**: integrating
`fftDeconvolvedIntensity` over `[t, t + Δt]` reproduces `pulseIntegratedIntensity` on grid-aligned
positions identically without assuming the Siegert relation. -/
theorem fftDeconvolved_pulseIntegratedIntensity_eq {N N_grid : ℕ} [NeZero N_grid]
    {L_box f₀ : ℝ} {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} (hL : 0 < L_box)
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : ℝ → Fin N → Fin 3 → ZMod N_grid)
    (m : Fin 3 → ℤ)
    (hK : ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) (fun μ ↦ (m μ : ZMod N_grid)) ≠ 0)
    (hf : ∀ i : Fin N, f i (gridWavevector L_box m) = f₀) (Δt t : ℝ) :
    (∫ s in t..(t + Δt),
        fftDeconvolvedIntensity f₀ K_grid (g_atom s) (fun μ ↦ (m μ : ZMod N_grid))) =
      pulseIntegratedIntensity f (fun s i ↦ gridPosition L_box N_grid (g_atom s i)) Δt
        (gridWavevector L_box m) t := by
  rw [pulseIntegratedIntensity_def]
  exact intervalIntegral.integral_congr fun s _ ↦
    fftDeconvolvedIntensity_eq_scatteringIntensity hL K_grid (g_atom s) m hK hf

/-- **Exact FFT-to-Direct Equivalence for Finite-Pulse $g_{2,\Delta}$**: on grid-aligned
positions, the finite-pulse autocorrelation of `fftDeconvolvedIntensity` agrees with
`pulseSpeckleG2`. -/
theorem fftDeconvolved_pulseSpeckleG2_eq {N N_grid : ℕ} [NeZero N_grid] (μ_t : Measure ℝ)
    {L_box f₀ : ℝ} {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} (hL : 0 < L_box)
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : ℝ → Fin N → Fin 3 → ZMod N_grid)
    (m : Fin 3 → ℤ)
    (hK : ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) (fun μ ↦ (m μ : ZMod N_grid)) ≠ 0)
    (hf : ∀ i : Fin N, f i (gridWavevector L_box m) = f₀) (Δt τ : ℝ) :
    (⨍ t, (∫ s in t..(t + Δt),
          fftDeconvolvedIntensity f₀ K_grid (g_atom s) (fun μ ↦ (m μ : ZMod N_grid))) *
        (∫ s in (t + τ)..(t + τ + Δt),
          fftDeconvolvedIntensity f₀ K_grid (g_atom s)
            (fun μ ↦ (m μ : ZMod N_grid))) ∂μ_t) /
      (⨍ t, (∫ s in t..(t + Δt),
          fftDeconvolvedIntensity f₀ K_grid (g_atom s)
            (fun μ ↦ (m μ : ZMod N_grid))) ∂μ_t) ^ 2 =
      pulseSpeckleG2 μ_t f (fun s i ↦ gridPosition L_box N_grid (g_atom s i)) Δt
        (gridWavevector L_box m) τ := by
  simp_rw [fftDeconvolved_pulseIntegratedIntensity_eq hL K_grid g_atom m hK hf Δt,
    pulseSpeckleG2_def]

/-- **Exact FFT-to-Direct Equivalence for Temporal Optical Contrast $\beta_0$**: on grid-aligned
positions, the zero-lag contrast of `fftDeconvolvedIntensity` agrees with `temporalOpticalContrast`.
-/
theorem fftDeconvolved_temporalOpticalContrast_eq {N N_grid : ℕ} [NeZero N_grid] (μ_t : Measure ℝ)
    {L_box f₀ : ℝ} {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} (hL : 0 < L_box)
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : ℝ → Fin N → Fin 3 → ZMod N_grid)
    (m : Fin 3 → ℤ)
    (hK : ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) (fun μ ↦ (m μ : ZMod N_grid)) ≠ 0)
    (hf : ∀ i : Fin N, f i (gridWavevector L_box m) = f₀) :
    (⨍ t, fftDeconvolvedIntensity f₀ K_grid (g_atom t) (fun μ ↦ (m μ : ZMod N_grid)) ^ 2 ∂μ_t) /
        (⨍ t, fftDeconvolvedIntensity f₀ K_grid (g_atom t)
          (fun μ ↦ (m μ : ZMod N_grid)) ∂μ_t) ^ 2 - 1 =
      temporalOpticalContrast μ_t f (fun t i ↦ gridPosition L_box N_grid (g_atom t i))
        (gridWavevector L_box m) := by
  have hg2 := fftDeconvolved_speckleG2_eq μ_t hL K_grid g_atom m hK hf 0
  simp only [add_zero, ← sq] at hg2
  rw [temporalOpticalContrast_def, ← hg2]

/-- **Exact FFT-to-Direct Equivalence for Finite-Pulse XSVS Temporal Contrast**: on grid-aligned
positions, the finite-pulse contrast of `fftDeconvolvedIntensity` agrees with
`pulseTemporalOpticalContrast`. -/
theorem fftDeconvolved_pulseTemporalOpticalContrast_eq {N N_grid : ℕ} [NeZero N_grid]
    (μ_t : Measure ℝ) {L_box f₀ : ℝ} {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} (hL : 0 < L_box)
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : ℝ → Fin N → Fin 3 → ZMod N_grid)
    (m : Fin 3 → ℤ)
    (hK : ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) (fun μ ↦ (m μ : ZMod N_grid)) ≠ 0)
    (hf : ∀ i : Fin N, f i (gridWavevector L_box m) = f₀) (Δt : ℝ) :
    (⨍ t, (∫ s in t..(t + Δt),
          fftDeconvolvedIntensity f₀ K_grid (g_atom s)
            (fun μ ↦ (m μ : ZMod N_grid))) ^ 2 ∂μ_t) /
        (⨍ t, (∫ s in t..(t + Δt),
          fftDeconvolvedIntensity f₀ K_grid (g_atom s)
            (fun μ ↦ (m μ : ZMod N_grid))) ∂μ_t) ^ 2 - 1 =
      pulseTemporalOpticalContrast μ_t f (fun s i ↦ gridPosition L_box N_grid (g_atom s i)) Δt
        (gridWavevector L_box m) := by
  have hg2 := fftDeconvolved_pulseSpeckleG2_eq μ_t hL K_grid g_atom m hK hf Δt 0
  simp only [add_zero, ← sq] at hg2
  rw [pulseTemporalOpticalContrast_def, ← hg2]

/-! ### 3. Time-Dependent Periodic Wrapping Invariance -/

section TimeDependentPBC

variable {N : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))} {q : EuclideanSpace ℝ (Fin 3)}
  {R : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)}

/-- Invariance of `pureIntermediateScattering` under arbitrary time-dependent periodic box
wrapping `r t i + R t i` (`R t i ∈ L`) on `q ∈ reciprocalLattice L`. -/
theorem pureIntermediateScattering_add_of_mem_reciprocalLattice (μ_t : Measure ℝ)
    (hq : q ∈ reciprocalLattice L) (hR : ∀ t i, R t i ∈ L)
    (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    pureIntermediateScattering μ_t (fun t i ↦ r t i + R t i) q τ =
      pureIntermediateScattering μ_t r q τ := by
  rw [pureIntermediateScattering_eq_amplitude_corr, pureIntermediateScattering_eq_amplitude_corr]
  congr 2 with t
  rw [atomicStructureAmplitude_add_of_mem_reciprocalLattice hq (hR t),
    atomicStructureAmplitude_add_of_mem_reciprocalLattice hq (hR (t + τ))]

/-- Invariance of `intermediateScattering` under time-dependent periodic wrapping on
`reciprocalLattice L`. -/
theorem intermediateScattering_add_of_mem_reciprocalLattice (μ_t : Measure ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (hq : q ∈ reciprocalLattice L)
    (hR : ∀ t i, R t i ∈ L) (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    intermediateScattering μ_t f (fun t i ↦ r t i + R t i) q τ =
      intermediateScattering μ_t f r q τ := by
  rw [intermediateScattering_eq_electronAmplitude_corr,
    intermediateScattering_eq_electronAmplitude_corr]
  congr 2 with t
  rw [electronStructureAmplitude_add_of_mem_reciprocalLattice hq (hR t),
    electronStructureAmplitude_add_of_mem_reciprocalLattice hq (hR (t + τ))]

/-- Invariance of `normalizedIntermediateScattering` under time-dependent periodic wrapping on
`reciprocalLattice L`. -/
theorem normalizedIntermediateScattering_add_of_mem_reciprocalLattice (μ_t : Measure ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (hq : q ∈ reciprocalLattice L)
    (hR : ∀ t i, R t i ∈ L) (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    normalizedIntermediateScattering μ_t f (fun t i ↦ r t i + R t i) q τ =
      normalizedIntermediateScattering μ_t f r q τ := by
  rw [normalizedIntermediateScattering_def, normalizedIntermediateScattering_def,
    intermediateScattering_add_of_mem_reciprocalLattice μ_t f hq hR r τ,
    intermediateScattering_add_of_mem_reciprocalLattice μ_t f hq hR r 0]

/-- Invariance of `speckleG2` under time-dependent periodic wrapping on `reciprocalLattice L`. -/
theorem speckleG2_add_of_mem_reciprocalLattice (μ_t : Measure ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (hq : q ∈ reciprocalLattice L)
    (hR : ∀ t i, R t i ∈ L) (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    speckleG2 μ_t f (fun t i ↦ r t i + R t i) q τ = speckleG2 μ_t f r q τ := by
  have hI : ∀ s : ℝ, scatteringIntensity f (fun i ↦ r s i + R s i) q =
      scatteringIntensity f (r s) q :=
    fun s ↦ scatteringIntensity_add_of_mem_reciprocalLattice hq (hR s) f (r s)
  rw [speckleG2_def, speckleG2_def]; simp_rw [hI]

/-- Invariance of `pulseIntegratedIntensity` under time-dependent periodic wrapping on
`reciprocalLattice L`. -/
theorem pulseIntegratedIntensity_add_of_mem_reciprocalLattice
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (hq : q ∈ reciprocalLattice L)
    (hR : ∀ t i, R t i ∈ L) (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (Δt t : ℝ) :
    pulseIntegratedIntensity f (fun s i ↦ r s i + R s i) Δt q t =
      pulseIntegratedIntensity f r Δt q t := by
  rw [pulseIntegratedIntensity_def, pulseIntegratedIntensity_def]
  exact intervalIntegral.integral_congr fun s _ ↦
    scatteringIntensity_add_of_mem_reciprocalLattice hq (hR s) f (r s)

/-- Invariance of `pulseSpeckleG2` under time-dependent periodic wrapping on
`reciprocalLattice L`. -/
theorem pulseSpeckleG2_add_of_mem_reciprocalLattice (μ_t : Measure ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (hq : q ∈ reciprocalLattice L)
    (hR : ∀ t i, R t i ∈ L) (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (Δt τ : ℝ) :
    pulseSpeckleG2 μ_t f (fun s i ↦ r s i + R s i) Δt q τ = pulseSpeckleG2 μ_t f r Δt q τ := by
  have hP : ∀ s : ℝ, pulseIntegratedIntensity f (fun u i ↦ r u i + R u i) Δt q s =
      pulseIntegratedIntensity f r Δt q s :=
    fun s ↦ pulseIntegratedIntensity_add_of_mem_reciprocalLattice f hq hR r Δt s
  rw [pulseSpeckleG2_def, pulseSpeckleG2_def]; simp_rw [hP]

/-- Invariance of `temporalOpticalContrast` under time-dependent periodic wrapping on
`reciprocalLattice L`. -/
theorem temporalOpticalContrast_add_of_mem_reciprocalLattice (μ_t : Measure ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (hq : q ∈ reciprocalLattice L)
    (hR : ∀ t i, R t i ∈ L) (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) :
    temporalOpticalContrast μ_t f (fun t i ↦ r t i + R t i) q =
      temporalOpticalContrast μ_t f r q := by
  rw [temporalOpticalContrast_def, temporalOpticalContrast_def,
    speckleG2_add_of_mem_reciprocalLattice μ_t f hq hR r 0]

/-- Invariance of `pulseTemporalOpticalContrast` under time-dependent periodic wrapping on
`reciprocalLattice L`. -/
theorem pulseTemporalOpticalContrast_add_of_mem_reciprocalLattice (μ_t : Measure ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (hq : q ∈ reciprocalLattice L)
    (hR : ∀ t i, R t i ∈ L) (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (Δt : ℝ) :
    pulseTemporalOpticalContrast μ_t f (fun s i ↦ r s i + R s i) Δt q =
      pulseTemporalOpticalContrast μ_t f r Δt q := by
  rw [pulseTemporalOpticalContrast_def, pulseTemporalOpticalContrast_def,
    pulseSpeckleG2_add_of_mem_reciprocalLattice μ_t f hq hR r Δt 0]

end TimeDependentPBC

/-! ### 4. End-to-End Dynamical Periodic-Grid XPCS Non-Vacuity Witness -/

/-- **Dynamical Multi-Atom Periodic-Grid XPCS Non-Vacuity Theorem**: for every box size
`0 < L_box` and Gaussian width `0 < η`, there exists a time-varying 2-atom configuration trajectory
`g_atom` on `Fin 3 → ZMod 4` sampled over discrete MD snapshots `μ_t` at a nonzero reciprocal
lattice vector `q ∈ reciprocalLattice (cubicLattice L_box)` such that:
1. the scattered speckle intensity fluctuates strictly over time (`0 < temporalOpticalContrast`),
2. `0 < speckleG2` and `intermediateScattering ≠ 0`, and
3. the discrete torus FFT estimators (`fftDeconvolvedISF`, `fftDeconvolvedIntensity`) reproduce
   both `intermediateScattering` and `speckleG2` of the direct real-space method identically. -/
theorem exists_dynamical_periodicGrid_xpcs_witness {L_box η : ℝ} (hL : 0 < L_box) (hη : 0 < η) :
    ∃ (μ_t : Measure ℝ) (g_atom : ℝ → Fin 2 → Fin 3 → ZMod 4) (m : Fin 3 → ℤ)
      (K_grid : (Fin 3 → ZMod 4) → ℝ) (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) (f₀ : ℝ),
      let q := gridWavevector L_box m
      let r := fun t i ↦ gridPosition L_box 4 (g_atom t i)
      let m_mod : Fin 3 → ZMod 4 := fun μ ↦ (m μ : ZMod 4)
      q ≠ 0 ∧ q ∈ reciprocalLattice (cubicLattice L_box) ∧
      ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m_mod ≠ 0 ∧
      0 < temporalOpticalContrast μ_t f r q ∧
      0 < speckleG2 μ_t f r q 1 ∧
      intermediateScattering μ_t f r q 1 ≠ 0 ∧
      fftDeconvolvedISF μ_t K_grid g_atom m_mod 1 = intermediateScattering μ_t f r q 1 ∧
      (⨍ t, fftDeconvolvedIntensity f₀ K_grid (g_atom t) m_mod *
          fftDeconvolvedIntensity f₀ K_grid (g_atom (t + 1)) m_mod ∂μ_t) /
        (⨍ t, fftDeconvolvedIntensity f₀ K_grid (g_atom t) m_mod ∂μ_t) ^ 2 =
        speckleG2 μ_t f r q 1 := by
  let t_snap : Fin 2 → ℝ := ![0, 1]
  let μ_t : Measure ℝ := ∑ k : Fin 2, Measure.dirac (t_snap k)
  let g0 : Fin 2 → Fin 3 → ZMod 4 := ![0, 0]
  let g1 : Fin 2 → Fin 3 → ZMod 4 := ![0, Pi.single 0 1]
  let g_atom : ℝ → Fin 2 → Fin 3 → ZMod 4 := fun t ↦ if t = 0 then g0 else g1
  let m : Fin 3 → ℤ := Pi.single 0 1
  let K_grid := discreteGaussianKernel (N_grid := 4) η (L_box / 4)
  let fAtom := gaussianSumFormFactor (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) 1
  let f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ fAtom
  let q := gridWavevector L_box m
  let r := fun t (i : Fin 2) ↦ gridPosition L_box 4 (g_atom t i)
  let m_mod : Fin 3 → ZMod 4 := fun μ ↦ (m μ : ZMod 4)
  have hm_mod : m_mod = Pi.single 0 1 := by ext μ; fin_cases μ <;> simp [m_mod, m]
  have hq_ne : q ≠ 0 := fun hq0 ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hq0
    simp only [q, m, gridWavevector_apply, Pi.single_eq_same, Int.cast_one, one_mul,
      PiLp.zero_apply] at h0
    linarith [div_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hL]
  have hK_dft : ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m_mod ≠ 0 := by
    rw [hm_mod]
    exact piDFT_discreteGaussianKernel_finFour_ne_zero hη (div_pos hL (by positivity))
  have hf₀_pos : 0 < fAtom q :=
    gaussianSumFormFactor_pos (fun _ ↦ 1) zero_lt_one (fun _ ↦ zero_le_one) q
  have hphase_zero :
      Complex.exp (-Complex.I * ↑(inner ℝ q (gridPosition L_box 4 0))) = 1 := by
    rw [show gridPosition L_box 4 0 = 0 by ext μ; simp [gridPosition_apply]]; simp
  have hphase_one :
      Complex.exp (-Complex.I * ↑(inner ℝ q (gridPosition L_box 4 (Pi.single 0 1)))) =
        -Complex.I := by
    have hinner : inner ℝ q (gridPosition L_box 4 (Pi.single 0 1)) = Real.pi / 2 := by
      have hL_ne : L_box ≠ 0 := hL.ne'
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [q, m, show (1 : ZMod 4).val = 1 from rfl, show (0 : ZMod 4).val = 0 from rfl]
      field_simp [hL_ne]; norm_num
    rw [hinner,
      show -Complex.I * ↑(Real.pi / 2) = ↑(-(Real.pi / 2)) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two]; simp
  have hp0 : atomicStructureAmplitude (r 0) q = 2 := by
    rw [atomicStructureAmplitude_def, Fin.sum_univ_two]
    simp only [r, g_atom, ↓reduceIte, g0, Matrix.cons_val_zero, Matrix.cons_val_one, hphase_zero]
    norm_num
  have hp_ne0 : ∀ t : ℝ, t ≠ 0 → atomicStructureAmplitude (r t) q = 1 - Complex.I := fun t ht ↦ by
    rw [atomicStructureAmplitude_def, Fin.sum_univ_two]
    simp only [r, g_atom, ht, ↓reduceIte, g1, Matrix.cons_val_zero, Matrix.cons_val_one,
      hphase_zero, hphase_one, sub_eq_add_neg]
  have hpure0 : pureStructureFactor (r 0) q = 2 := by
    rw [pureStructureFactor_def, hp0]; norm_num
  have hpure_ne0 : ∀ t : ℝ, t ≠ 0 → pureStructureFactor (r t) q = 1 := fun t ht ↦ by
    rw [pureStructureFactor_def, hp_ne0 t ht, show ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num]; norm_num
  have hg2_0 : speckleG2 μ_t f r q 0 = 10 / 9 := by
    rw [speckleG2_eq_pureStructureFactor_corr μ_t r (by decide : 0 < 2) hf₀_pos.ne'
      (fun _ ↦ rfl) 0, average_finset_dirac (by decide : 0 < 2),
      average_finset_dirac (by decide : 0 < 2), Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [t_snap, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, hpure0,
      hpure_ne0 1 one_ne_zero]; norm_num
  have hg2_1 : speckleG2 μ_t f r q 1 = 2 / 3 := by
    rw [speckleG2_eq_pureStructureFactor_corr μ_t r (by decide : 0 < 2) hf₀_pos.ne'
      (fun _ ↦ rfl) 1, average_finset_dirac (by decide : 0 < 2),
      average_finset_dirac (by decide : 0 < 2), Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [t_snap, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, hpure0,
      hpure_ne0 1 one_ne_zero, hpure_ne0 (1 + 1) (by norm_num)]; norm_num
  have hisf_ne : intermediateScattering μ_t f r q 1 ≠ 0 := by
    rw [intermediateScattering_eq_pureIntermediateScattering μ_t r (by decide : 0 < 2)
      hf₀_pos.ne' (fun _ ↦ rfl) 1, pureIntermediateScattering_eq_amplitude_corr]
    have havg : (⨍ t, atomicStructureAmplitude (r t) q *
        starRingEnd ℂ (atomicStructureAmplitude (r (t + 1)) q) ∂μ_t) =
        (4 : ℝ) / 2 + Complex.I := by
      let hC : ℝ → ℂ := fun t ↦ atomicStructureAmplitude (r t) q *
        starRingEnd ℂ (atomicStructureAmplitude (r (t + 1)) q)
      have : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
      have hreal : μ_t.real Set.univ = 2 := by
        simp [measureReal_def, μ_t]
        norm_num
      have hint : (∫ t, hC t ∂μ_t) = hC 0 + hC 1 := by
        rw [integral_finsetSum_measure (fun k _ ↦ integrable_dirac (by simp)), Fin.sum_univ_two]
        simp [t_snap, integral_dirac]
      have hsmul := measure_smul_average μ_t hC
      rw [hreal, hint, Complex.real_smul] at hsmul
      push_cast at hsmul
      have hval : hC 0 + hC 1 = 4 + 2 * Complex.I := by
        dsimp only [hC]
        rw [zero_add, hp0, hp_ne0 1 one_ne_zero, hp_ne0 (1 + 1) (by norm_num)]
        simp [Complex.conj_I]
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hval] at hsmul
      calc (⨍ t, hC t ∂μ_t) = ((2 : ℂ) * ⨍ t, hC t ∂μ_t) / 2 := by field_simp
        _ = (4 + 2 * Complex.I) / 2 := by rw [← hsmul]
        _ = (4 : ℝ) / 2 + Complex.I := by push_cast; ring
    rw [havg]
    intro h0
    have him := congrArg Complex.im (mul_eq_zero.mp h0 |>.resolve_left (by norm_num))
    norm_num at him
  refine ⟨μ_t, g_atom, m, K_grid, f, fAtom q, hq_ne, gridWavevector_mem_reciprocalLattice hL m,
    hK_dft, by rw [temporalOpticalContrast_def, hg2_0]; norm_num, by rw [hg2_1]; norm_num,
    hisf_ne, fftDeconvolvedISF_eq_intermediateScattering μ_t (by decide : 0 < 2) hL hf₀_pos.ne'
      K_grid g_atom m hK_dft (fun _ ↦ rfl) 1,
    fftDeconvolved_speckleG2_eq μ_t hL K_grid g_atom m hK_dft (fun _ ↦ rfl) 1⟩

end Papers.arxiv_2204_13241

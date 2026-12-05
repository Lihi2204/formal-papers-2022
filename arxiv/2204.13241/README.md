# Formalization of `arXiv:2204.13241v2`

Complete, `sorry`-free, standard Lean axioms Lean 4 (`v4.36.0`) formalization of:

> Shaswat Mohanty, Christopher B. Cooper, Hui Wang, Mengning Liang, and Wei Cai,
> *Computational Approaches to Model X-ray Photon Correlation Spectroscopy from Molecular Dynamics*,
> `arXiv:2204.13241v2` (`XPCS_paper.tex`; initial submission `v1`:
> 2022-04-27, updated `v2`: 2023-01-05).

## Source & Attribution

- **Title**: *Computational Approaches to Model X-ray Photon Correlation Spectroscopy from Molecular Dynamics*
- **Author(s)**: Shaswat Mohanty, Christopher B. Cooper, Hui Wang, Mengning Liang, Wei Cai
- **Copyright**: Copyright © 2022 Shaswat Mohanty, Christopher B. Cooper, Hui Wang, Mengning Liang, Wei Cai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.13241 (`arXiv:2204.13241v2`, updated 2023-01-05; initial `v1`: 2022-04-27); DOI: https://doi.org/10.1088/1361-651X/ac860c; Modelling and Simulation in Materials Science and Engineering 30 (2022) 075004
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Printed integration-variable index slip in `eq:beta_alt_int` (`XPCS_paper.tex:441`, `arXiv:2204.13241v2`)**:
  Equation (`\ref{eq:beta_alt_int}`) prints
  $\beta_{\Delta}(q) = 2\beta_0(q)\int_0^{\Delta_t}(1 - t/\Delta_t)\lvert\hat{F}(\bm{q},\tau)\rvert^2\,\frac{\mathrm{d}t}{\Delta_t}$,
  leaving the intermediate scattering argument as $\tau$ instead of the integration variable $t$.
  With a frozen argument $\tau$, the integral evaluates to $\beta_0\lvert\hat{F}(\bm{q},\tau)\rvert^2$
  independently of $\Delta_t$ (`Papers.arxiv_2204_13241.literal_eq_beta_alt_int_eval`) and
  strictly disagrees with the true exposure-dependent Bartlett contrast
  (`Papers.arxiv_2204_13241.exists_literal_eq_beta_alt_int_ne`,
  `Papers.arxiv_2204_13241.not_forall_eq_literal_eq_beta_alt_int`). Replacing the frozen
  argument $\tau$ with the integration variable $t$ yields `xsvsExposureContrast`, whose Bartlett
  derivation (`Papers.arxiv_2204_13241.bartlett_exposure_contrast`) and downstream XSVS theorems
  in `BartlettXSVS.lean` hold in full.

## Module Architecture

All definitions and theorems live in `namespace Papers.arxiv_2204_13241` on genuine canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin 3)`,
`MeasureTheory.Measure`, `MeasureTheory.average`, `ProbabilityTheory.HasGaussianLaw`,
`ProbabilityTheory.IsGaussianProcess`, `ProbabilityTheory.circularComplexGaussianMeasure`,
`ProbabilityTheory.IsIndepBrownian`, `ZLattice.dual`, `ZMod.piDFT`, and `ZMod.piTranslate`),
exported via `Papers/arxiv_2204_13241.lean`:

1. **`Papers/arxiv_2204_13241/Defs.lean`** (Shared Definitions):
   - Core wavevector transfer (`wavevectorTransfer`), elastic scattering predicate
     (`IsElasticScattering`), Gaussian-sum atomic form factors (`gaussianSumFormFactor`), single-
     and multi-species structure amplitudes (`atomicStructureAmplitude`,
     `electronStructureAmplitude`), scattering intensity (`scatteringIntensity`), 3D Fourier
     transforms (`spatialFourierTransform`, `inverseSpatialFourierTransform`), electron density
     (`totalElectronDensity`), static structure factors (`pureStructureFactor`, `formFactorSqSum`,
     `structureFactor`), time-averaged $g_2$ and finite-pulse intensity (`speckleG2`,
     `pulseIntegratedIntensity`, `pulseSpeckleG2`), and diffusive relaxation rate
     (`diffusiveDecayRate`).
2. **`Papers/arxiv_2204_13241/DiffractionKinematics.lean`** & **`Diffraction.lean`** (Sections 2.1, 2.2, 3.1, and 4.1):
   - Elastic X-ray scattering kinematics, Ewald sphere bound $|\bm{q}| \le 4\pi/\lambda$, and
     $|\bm{q}| = (4\pi/\lambda)\sin(\theta/2)$.
   - Dirac atomic density and pair distribution measures (`atomicDensityMeasure`,
     `pairDistributionMeasure`, `fullPairDistributionMeasure`), 3D continuous Fourier inversion
     (`inverseSpatialFourierTransform_spatialFourierTransform`,
     `spatialFourierTransform_totalElectronDensity_of_inverseFourier`), and static structure factors
     (`eq:sq_def_pure`, `eq:Sq_def`, `eq:Iq_Sq`).
   - Sharp real-space pair-cutoff structure factor (`cutoffPureStructureFactor`) with an explicit
     unphysical negativity counterexample (`exists_cutoffPureStructureFactor_lt_zero`), uniform
     unit-sphere plane-wave averaging (`sphericalAverage_exp_neg_I_inner`), smooth Debye
     angularly averaged structure factor (`isotropicStructureFactor`,
     `sphericalAverage_pureStructureFactor`), and the 12-6 Lennard-Jones interatomic potential
     (`lennardJonesPotential`, equilibrium minimum at $2^{1/6}\sigma$).
3. **`Papers/arxiv_2204_13241/GaussianSmearing.lean`**, **`ReciprocalLattice.lean`**, & **`ReciprocalGridFFT.lean`** (Sections 3.1, 3.2, 4.2, and 4.3):
   - Continuous 3D Gaussian atomic-density smearing and exact $\mathbb{R}^3$ Fourier deconvolution
     for single- and multi-species configurations (`gaussianSmearingKernel`,
     `smearedAtomicDensity`, `speciesSmearedDensity`, `gaussianSmearingFormFactor`,
     `eq:modified_r`, `eq:p_rq_app`, `eq:pq_rq_app_alt`, `eq:Iq_pq_new`) and PME cubic truncation
     exponential $L^1$ and uniform Fourier error bounds
     (`norm_spatialFourierTransform_smearedAtomicDensity_sub_le`, $\pm 5\eta$ specialization).
   - Crystallographic reciprocal lattices (`reciprocalLattice`, `reciprocalBasis`, `cubicLattice`),
     periodic-image phase invariance and its sharp converse
     (`mem_reciprocalLattice_iff_phase_invariant`), supercell lattice interference and off-lattice
     diffraction extinction (`supercellScatteringIntensity_eq_zero_of_smul_mem`,
     `tendsto_supercellScatteringIntensity_of_not_mem`), and Algorithm 1 single-sum evaluation
     (`eq:sq_cut_simple`).
   - Algorithm 2 discrete 3D torus FFT on `Fin 3 → ZMod N_grid` (`discreteSmearedDensity`,
     `discreteSpeciesSmearedDensity`, `fftDeconvolvedStructureFactor`, `fftDeconvolvedIntensity`,
     `fftDeconvolvedMultiSpeciesIntensity`), strict kernel-FFT vs. analytic deconvolution
     discrepancy (`exists_analytic_vs_kernel_fft_discrepancy`), off-grid $N_{\mathrm{grid}} \to \infty$
     convergence (`tendsto_fftDeconvolvedStructureFactor_nearestGridNode`), and a multi-atom
     periodic-grid witness (`exists_multiAtom_periodicGrid_fft_witness`).
4. **`Papers/arxiv_2204_13241/GaussianSpeckle.lean`** & **`SpeckleIntensityLaws.lean`** (Sections 2.3 and 4.5):
   - Real and complex fourth-moment Isserlis theorems (`integral_sq_mul_sq_of_hasGaussianLaw`,
     `integral_norm_sq_mul_norm_sq_of_hasGaussianLaw_complex`) and centered circularly symmetric
     ($U(1)$-invariant) complex Gaussian processes (`IsCircularComplexGaussianProcess`).
   - Single-mode ($\beta_0 = 1$) and $M$-mode incoherent-superposition ($\beta_0 = 1/M$) Siegert
     relations (`eq:g2_from_fq`), concrete `harmonicCircularGaussianField` witness, coherent
     exponential (`expMeasure 1`) and $M$-mode Erlang (`erlangSpeckleDensity`, `gammaMeasure M M`,
     `eq:Erlang`) normalized intensity laws, and joint $M$-mode harmonic witness
     (`exists_incoherentModeIntensity_witness`).
5. **`Papers/arxiv_2204_13241/BartlettXSVS.lean`** & **`SpeckleCorrelation.lean`** (Sections 2.3, 4.5, and 4.6):
   - Bartlett finite-exposure XSVS contrast (`xsvsExposureContrast`, `bartlett_exposure_contrast`),
     short-pulse limit, exposure and decay-rate monotonicity, diffusive closed form, $M$-mode
     master-curve collapse, and verification of the `eq:beta_alt_int` printed-index discrepancy.
   - Time-averaged speckle autocorrelation (`speckleG2`, `eq:g2_def`), discrete MD snapshot
     `Measure.dirac` averages (`average_finset_dirac`), square-wave and general-envelope finite
     pulse integration (`weightedPulseIntensity`, `pulseSpeckleG2`, `eq:inte_Iq`,
     `eq:g2_def_pulse`), wavevector-shell vs. temporal optical contrast (`wavevectorShell`,
     `shellOpticalContrast`, `temporalOpticalContrast`, `pulseTemporalOpticalContrast`,
     `eq:bq_Iq`, `eq:bq_bt`, `eq:bq_g2`), and ergodic--isotropic equivalence.
6. **`Papers/arxiv_2204_13241/IntermediateScattering.lean`** & **`BrownianDiffusion.lean`** (Sections 2.3 and 4.4):
   - Intermediate scattering functions (`pureIntermediateScattering`, `intermediateScattering`,
     `normalizedIntermediateScattering`, `eq:fq_def_pos`, `eq:Fq_pq`, `eq:norm_Fq`),
     stretched-exponential KWW relaxation (`stretchedExponentialISF`, `eq:brown`, `eq:other`),
     isotope-tracer subset reductions (`tracer_intermediateScattering_eq_pureIntermediateScattering`),
     and quartic dispersion diffusivity extraction (`quarticDispersion`,
     `tendsto_quarticDispersion_div_norm_sq`).
   - 3D Brownian tracer diffusion on periodic cubic simulation boxes (`brownianParticleTrajectory`,
     Einstein MSD $= 6D\tau$, `uniformCubeMeasure`, `integral_manyBody_brownian_isf`, `eq:fq_exp`),
     and continuous-path Wiener-space joint witness (`exists_manyBody_brownian_wiener_witness`).
7. **`Papers/arxiv_2204_13241/DynamicalFFT.lean`**, **`ManyBodySiegert.lean`**, **`ContinuumCutoff.lean`**, & **`ComputationalXPCS.lean`** (Cross-Section Synthesis):
   - Continuous $\mathbb{R}^3$ Gaussian-smeared time-averaged ISF (`eq:Fq_pq_alt`), Algorithm 2
     discrete torus FFT equivalence for dynamical ISF (`fftDeconvolvedISF`), $g_2$, finite-pulse
     intensity, and XSVS contrasts, time-dependent periodic wrapping invariance on
     `reciprocalLattice`, and a dynamical periodic-grid XPCS witness
     (`exists_dynamical_periodicGrid_xpcs_witness`).
   - Exact finite-$N$ 4-index many-body periodic Brownian intensity autocorrelation and Siegert
     relation (`integral_manyBody_brownian_scatteringIntensity`,
     `integral_manyBody_brownian_scatteringIntensity_mul`, `siegert_manyBody_brownian_g2`,
     `contrast_manyBody_brownian_zero`, `siegert_manyBody_brownian_eq_contrast_mul_isf_sq`) with
     $\beta_0 = 1 - 1/N$, $N \to \infty$ coherent limit $\beta_0 \to 1$, and continuous-path
     Wiener-space joint witness (`exists_manyBody_brownian_siegert_wiener_witness`).
   - Continuum truncated radial pair-correlation structure factor
     (`truncatedIsotropicStructureFactor`), 3D spherical-shell Fourier derivation on balls
     (`spatialFourierTransform_ball_radial`, `truncatedIsotropicStructureFactor_eq_fourier`),
     empty-core closed form, and sharp-cutoff negativity
     (`exists_truncatedIsotropicStructureFactor_lt_zero`).

# Rutherford scattering of quantum and classical fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of *Rutherford scattering of quantum and classical fields*
(`arXiv:2211.14113v1`), by Martin Pijnenburg, Giulia Cusin, Cyril Pitrou, and Jean-Philippe Uzan.

## Source & Attribution

- **Title**: *Rutherford scattering of quantum and classical fields*
- **Author(s)**: Martin Pijnenburg, Giulia Cusin, Cyril Pitrou, Jean-Philippe Uzan
- **Copyright**: Copyright © 2022 Martin Pijnenburg, Giulia Cusin, Cyril Pitrou, Jean-Philippe Uzan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.14113 (`arXiv:2211.14113v1`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `DraftRutherford.tex` (`arXiv:2211.14113v1`).
- **Namespace**: All paper-specific declarations live inside `namespace Papers.arxiv_2211_14113`.
- **Mathematical scope**:
  - Formalizes all analytical definitions, PDE reductions, parabolic and spherical-harmonic solutions,
    probability-current and interference calculations, large-argument asymptotic expansions, multipole
    convergence and divergence proofs, generalized summation uniqueness, Cesàro `(C, 1)`
    summability, and classical Schwarzschild scalar-wave scattering reductions in Sections 1–5 and
    Appendices A–C of `arXiv:2211.14113v1`.
  - Two analytical convergence-domain refinements (in Appendix B eq. `Magic1` and in Section 4.2 /
    Appendix C Cesàro summation at $\theta = \pi$) are documented with compiling Lean
    counterexamples and sharp repaired theorems in [Formalization Notes](#formalization-notes).
  - On Section 3.2 (line 330), the outgoing scattered component and no-backreaction approximation
    diverge in norm as $\theta \to 0$ for all $\gamma \neq 0$, while for the full approximation
    `approxWavefunction` including backreaction, the modulus diverges to $+\infty$ when
    $|\gamma| \neq 1$ and remains oscillatory with no limit (taking values of modulus $1$ infinitely
    often while remaining unbounded) at the critical coupling $|\gamma| = 1$ (see
    `AsymptoticRegimes.lean`).
  - Numerical plots in Figures 1–6 (`ExactVSAsymptotic.pdf`, `Plot3NewIm4.pdf`, `ParaboloidNew.pdf`,
    `F4CorrLog_v2.pdf`, `F3Corr_newLog_v2.pdf`, `FscatVSsphLog3_v2.pdf`, `NoConvergence.pdf`,
    `P100C.pdf`, `P1000C.pdf`, `P100.pdf`, `P1000.pdf`) are illustrative numerical evaluations whose
    exact analytical formulas and convergence/divergence behaviors are proved directly in the Lean
    modules.
- **Shared upstream prerequisites**: General special-function machinery developed alongside this
  formalization resides in `PaperLib.Analysis.SpecialFunctions.Hypergeometric.ImaginaryAsymptotics`
  (Euler Beta integral for complex parameters, Kummer contiguous relations, all-orders
  imaginary-axis asymptotics, and boundedness dichotomy on $[0, \infty)$) and
  `PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.LegendrePowerExpansion` (Rodrigues
  integration by parts, Legendre expansion of $(1 - \mu)^{a - 1}$, sharp convergence regimes, and
  the Rayleigh–Bauer plane-wave expansion).

## Module & Section Map

| Source section | Lean module | Key formalized results |
| :--- | :--- | :--- |
| Notation & core carriers | [`Defs.lean`](Papers/arxiv_2211_14113/Defs.lean) | `Vec3`, `coulombPotential`, `yukawaPotential`, `sommerfeldParam`, `angularVar`, `exactWavefunction`, `rutherfordAmplitude`, `rutherfordAmplitudePhased`, `probCurrent`, `interferenceCurrent`, `coulombPhaseFactor`, `regularCoulombRadial`, `coulombPartialWave`, `SummationMethod`, `cesaroPartialSum`, `schwarzschildLapse`, `tortoiseCoord`, `reggeWheelerVeff` |
| Sections 1–2 | [`BornAndCrossSection.lean`](Papers/arxiv_2211_14113/BornAndCrossSection.lean) | `schrodingerEq_coulomb_iff`, `laplacian_radial_mul_angular_rescaled`, `probCurrent_incidentPlaneWave3D`, `isBigO_probCurrent_sphericalScatteredWave3D_sub`, `differentialCrossSection_eq_norm_sq`, `norm_momentum_transfer`, `born_radial_fourier_reduction`, `radial_fourier_powerLaw_Ioo`, `born_yukawaPotential_eq`, `tendsto_fourier_coulomb_yukawa_damped`, `tendsto_born_yukawa_nhdsGT_zero`, `tendsto_rutherfordCrossSection_nhdsNE_zero` |
| Sections 1, 3.1, 3.3–3.4 & Appendix A | [`ExactSolution.lean`](Papers/arxiv_2211_14113/ExactSolution.lean) | `parabolic_helmholtz_separation`, `generalSeparatedWavefunction_helmholtz`, `isBounded_range_generalSeparatedWavefunction_zero_iff`, `generalSeparatedWavefunction_zero_eq_planeWave_iff`, `exactWavefunction_helmholtz`, `not_differentiableAt_exactWavefunction_zero`, `isBigO_kummerM_imag_sub_quadratic`, `isBigO_exactWavefunctionSpherical_sub_linear`, `paraboloid_boundary_iff`, `paraboloid_interior_iff`, `norm_exactNormConst_sq`, `tendsto_norm_exactWavefunction_slice_atTop`, `tendsto_norm_exactWavefunction_slice_atBot` |
| Sections 3.2 & 4.1 | [`AsymptoticRegimes.lean`](Papers/arxiv_2211_14113/AsymptoticRegimes.lean) | `isBigO_exactWavefunctionSpherical_sub_approx_comap`, `isBigO_exactWavefunction_sub_distorted_ray`, `tendsto_exactWavefunctionSpherical_nhds_zero`, `not_tendsto_approxWavefunction_nhdsNE_zero`, `distortedScatteredWave3D_eq_phased_mul_coulombRadial`, `hasSum_planeWave_legendre_sphericalBesselJ`, `laplacian_legendre_cos_polar`, `regularCoulombRadial_ode`, `coulombPartialWave_ode`, `exp_two_mul_I_coulombPhaseShift`, `isBigO_coulombPartialWave_sub_asymptotic`, `coulombPartialWave_zero_gamma`, `isBigO_sphericalBesselJ_mode_sub_asymptotic` |
| Sections 2, 3.2 & 3.5 | [`CurrentsAndInterference.lean`](Papers/arxiv_2211_14113/CurrentsAndInterference.lean) | `probCurrent_distortedPlaneWave3D_spherical`, `isBigO_norm_probCurrent_distortedPlaneWave3D_sub`, `inner_probCurrent_distortedScatteredWave3D_radialUnit`, `tendsto_distortedFluxRatio_rutherfordCrossSection`, `probCurrent_add`, `exists_probCurrent_plane_add_spherical_sub_ne`, `inner_interferenceCurrent_distorted_radialUnit`, `isBigO_inner_interferenceCurrent_distorted_ray_sub`, `two_pi_div_orthoradial_deriv_interferencePhase`, `abs_average_cos_oscillation_le`, `exactOutgoingCurrent_sub_exactOutgoingCurrentBackreaction` |
| Section 4.2 & Appendix B | [`MultipoleSeries.lean`](Papers/arxiv_2211_14113/MultipoleSeries.lean) | `legendrePowerCoeff_eq_rodrigues_beta_integral`, `legendrePower_tendsto_of_one_fourth_lt_re`, `legendrePower_hasSum_of_three_fourths_lt_re`, `legendrePower_counterexample_one_eighth_zero`, `hasSum_legendre_coulomb_inter`, `tendsto_legendre_coulomb_inter`, `norm_coulombPartialWave_le`, `summable_norm_coulombPartialWave_mul_legendre`, `tendsto_norm_coulombPartialWave_doubleFactorial`, `not_exists_tendsto_sum_asymptoticPlaneWaveTerm`, `not_exists_tendsto_sum_rutherfordMultipoleTerm` |
| Section 4.2 & Appendix C | [`CesaroSummability.lean`](Papers/arxiv_2211_14113/CesaroSummability.lean) | `coulombPhaseFactor_mul_diff_eq_gamma_ratio`, `hasSum_resummedMultipoleTerm`, `tendsto_sum_resummedMultipoleTerm`, `angularVar_mul_sum_rutherfordMultipoleTerm`, `SummationMethod.sum_rutherfordMultipoleTerm_eq`, `cesaroSummationMethod`, `tendsto_cesaroPartialSum_rutherfordMultipoleTerm`, `tendsto_cesaroPartialSum_rutherfordMultipoleTerm_of_mem_Ioo`, `not_exists_tendsto_cesaroPartialSum_rutherfordMultipoleTerm_pi` |
| Section 5 | [`SchwarzschildScattering.lean`](Papers/arxiv_2211_14113/SchwarzschildScattering.lean) | `hasDerivAt_tortoiseCoord`, `bijOn_tortoiseCoord`, `schwarzschildWaveOp_mode_eq_zero_iff`, `schwarzschildWaveOp_mode_eq_zero_iff_tortoise`, `reggeWheeler_liouville_iff`, `isBigO_schwarzschildExactPotential_sub_expansion`, `longWavelength_centrifugal_dominance`, `longWavelengthODE_rescale_iff`, `exp_two_mul_I_schwarzschildPhaseShift`, `schwarzschildLongWavelengthUbar_ode`, `isBigO_schwarzschildLongWavelengthU_div_sub_asymptotic` |
| Barrel entry point | [`../arxiv-2211.14113.lean`](Papers/arxiv_2211_14113/) | Re-exports all modules in `Papers.arxiv_2211_14113` |

## Formalization Notes

Formalized from `DraftRutherford.tex` (`arXiv:2211.14113v1`). Two
convergence-domain statements in the preprint require stricter hypotheses than written; both are
accompanied below by compiling Lean counterexamples and sharp repaired theorems under standard Lean
axioms.

### 1. Appendix B, Eq. (`Magic1`) and Eq. (`cl`): Domain of Convergence of the Legendre Expansion of $(1 - \mu)^{a - 1}$

- **Source location**: `DraftRutherford.tex` (`arXiv:2211.14113v1`),
  Appendix B, lines 898–906.
- **Discrepancy**: Eq. (`Magic1`) asserts
  $$(1 - \mu)^{a - 1} = \sum_{\ell=0}^{\infty} c_\ell(a) P_\ell(\mu)$$
  for all complex parameters satisfying $\mathrm{Re}(a) > 0$. While the coefficient integral eq.
  (909) holds for all $\mathrm{Re}(a) > 0$ (and the $\Gamma(1 - a)$ ratio representation eq. (`cl`)
  requires $1 - a \notin -\mathbb{N}$, i.e., $a \notin \mathbb{N}_{\ge 1}$, with the Pochhammer
  form `Polynomial.legendrePowerCoeff` extending smoothly to all $a \in \mathbb{C}$), the ordinary
  infinite series diverges on $(-1, 1)$ when $0 < \mathrm{Re}(a) \le 1/4$:
  - By Stirling asymptotics (`Polynomial.exists_norm_legendrePowerCoeff_le`),
    $|c_\ell(a)| \asymp \ell^{1 - 2\,\mathrm{Re}(a)}$, and by Bernstein's envelope bound
    $|P_\ell(\mu)| \le K(\mu)\,\ell^{-1/2}$ on $(-1, 1)$, whereas at $\mu = 0$ the even modes grow
    as $|c_{2m}(a) P_{2m}(0)| \asymp m^{1/2 - 2\,\mathrm{Re}(a)}$.
  - Consequently, ordinary convergence holds pointwise on $(-1, 1)$ for $\mathrm{Re}(a) > 1/4$,
    absolutely on $(-1, 1)$ for $\mathrm{Re}(a) > 3/4$, at the endpoint $\mu = -1$ for
    $\mathrm{Re}(a) > 1/2$, and uniformly on $[-1, 1]$ for $\mathrm{Re}(a) > 1$.
  - Note that the paper's subsequent application in eq. (`inter`) (lines 924–927) evaluates the
    expansion at $a = 1 - i\gamma$ ($\mathrm{Re}(a) = 1 > 3/4$), which lies strictly inside the
    region of absolute convergence on $(-1, 1)$ (and pointwise convergence at $\mu = -1$).
- **Compiling counterexample**: `Papers.arxiv_2211_14113.legendrePower_counterexample_one_eighth_zero`
  in [`MultipoleSeries.lean`](Papers/arxiv_2211_14113/MultipoleSeries.lean) (backed by
  `Polynomial.four_le_norm_legendrePowerCoeff_one_eighth_even_zero` and
  `Polynomial.not_exists_tendsto_sum_legendrePowerCoeff_one_eighth_zero` in
  `PaperLib/Analysis/SpecialFunctions/SphericalHarmonics/LegendrePowerExpansion.lean`) proves
  that at $a = 1/8$ ($\mathrm{Re}(a) = 1/8 > 0$) and $\mu = 0 \in (-1, 1)$, every even term satisfies
  $\|c_{2m}(1/8) P_{2m}(0)\| \ge 4$ and the partial sums $\sum_{\ell=0}^{N-1} c_\ell(1/8) P_\ell(0)$
  have no limit in $\mathbb{C}$.
- **Repaired statements**:
  - `legendrePower_tendsto_of_one_fourth_lt_re` ($\mathrm{Re}(a) > 1/4$, $\mu \in (-1, 1)$)
  - `legendrePower_summable_norm_of_three_fourths_lt_re` and
    `legendrePower_hasSum_of_three_fourths_lt_re` ($\mathrm{Re}(a) > 3/4$, $\mu \in (-1, 1)$)
  - `legendrePower_tendsto_neg_one_of_one_half_lt_re` ($\mathrm{Re}(a) > 1/2$, $\mu = -1$)
  - `legendrePower_tendstoUniformlyOn_of_one_lt_re` ($\mathrm{Re}(a) > 1$, uniformly on $[-1, 1]$)
  - `hasSum_legendre_coulomb_inter` ($\cos\theta \in (-1, 1)$) and
    `tendsto_legendre_coulomb_inter` ($\cos\theta \neq 1$, including $\theta = \pi$) in
    [`MultipoleSeries.lean`](Papers/arxiv_2211_14113/MultipoleSeries.lean).

### 2. Section 4.2 and Appendix C: Divergence of $(C, 1)$ Cesàro Partial Sums at $\theta = \pi$

- **Source location**: `DraftRutherford.tex` (`arXiv:2211.14113v1`),
  Section 4.2, line 641, and Appendix C, line 945.
- **Discrepancy**: The text states that substituting ordinary partial sums in eq. (`nightmare`) with
  $(C, 1)$ Cesàro partial sums $\Sigma^{C_n}$ yields convergence to eq. (`e.fFromExact2`) for
  $\theta \neq 0$. Analytically, $(C, 1)$ Cesàro partial sums converge for all angles satisfying
  $\cos\theta \in (-1, 1)$ (in particular $\theta \in (0, \pi)$), where $|P_\ell(\cos\theta)| =
  O(\ell^{-1/2})$ makes the Bonnet boundary terms $O(n^{-1/2})$. At the antipodal angle $\theta = \pi$
  (where $\theta \neq 0$ and $\cos\pi = -1$), $|P_\ell(-1)| = 1$ and infinitely many adjacent
  modes satisfy $\|e^{2i\delta_\ell} - 1\| \ge 1$ when $\gamma \neq 0$, so
  $\|a_\ell(\pi)\| / (\ell + 1) \ge 1 / (2 |k|)$ infinitely often. Because $(C, 1)$ convergence of
  $\sum a_\ell$ requires $a_\ell / (\ell + 1) \to 0$, the $(C, 1)$ Cesàro partial sums diverge at
  $\theta = \pi$ whenever $k \neq 0$ and $\gamma \neq 0$ (consistent with the oscillatory boundary
  artifact at the right edge $\theta \to \pi$ of Fig. 5, `P100C.pdf`).
- **Remark on uniqueness**: The general uniqueness theorem in Section 4.2 (lines 650–704) states
  that *if* a regular, linear, and stable summation method $M$ sums eq. (`nightmare`), its sum must
  equal `rutherfordAmplitudePhased k γ θ`. Because the resummed series eq. (`series`) converges
  ordinarily at $\theta = \pi$ as well (`tendsto_sum_resummedMultipoleTerm`), this conditional
  uniqueness statement holds for all $\cos\theta \neq 1$, including $\theta = \pi$.
- **Compiling counterexample**:
  `Papers.arxiv_2211_14113.not_exists_tendsto_cesaroPartialSum_rutherfordMultipoleTerm_pi` in
  [`CesaroSummability.lean`](Papers/arxiv_2211_14113/CesaroSummability.lean) proves that for every $k \neq 0$ and
  $\gamma \neq 0$, there is no limit $L \in \mathbb{C}$ to which
  `cesaroPartialSum (rutherfordMultipoleTerm k γ π) n` converges as $n \to \infty$.
- **Repaired statements**:
  - `tendsto_cesaroPartialSum_rutherfordMultipoleTerm` ($k \neq 0$, $\cos\theta \in (-1, 1)$)
  - `tendsto_cesaroPartialSum_rutherfordMultipoleTerm_of_mem_Ioo` ($k \neq 0$, $\theta \in (0, \pi)$)
  - `SummationMethod.sum_rutherfordMultipoleTerm_eq` (uniqueness for any regular, linear, stable
    method that sums the series, valid for all $\cos\theta \neq 1$ including $\theta = \pi$) in
    [`CesaroSummability.lean`](Papers/arxiv_2211_14113/CesaroSummability.lean).

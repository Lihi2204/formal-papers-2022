# Formalization of `arXiv:2206.14323v2`: *A Wideband Generalization of the Near-Field Region for Extremely Large Phased-Arrays*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two minor mathematical inaccuracies in `arXiv:2206.14323v2` were identified during formalization, repaired minimally where needed, and accompanied by formal counterexamples in `Errata.lean` (full details in [Formalization Notes](#formalization-notes)):

1. **Fixed-$d$ wording vs. fixed-aperture scaling in Lemma 2**: Lemma 2 (Equation (8)) writes "for large $N$ with fixed $d$", whereas its proof holds the normalized aperture $\bar{L} = N \bar{d}$ (and thus $\gamma_2$ in Equation (7)) constant as $\Delta_m = 1/N \to 0$. Under literally fixed spacing $\bar{d} = 1$ ($\bar{r} = 1/2, \theta = 0, \bar{f} = 0$), integer-cycle quadratic phase aliasing gives $\mu_{\mathrm{nf,wb}}^{\mathrm{approx}}(2k+1, 1, 1/2, 0, 0) = 1$ for every $k \in \mathbb{N}$ while $\mathcal{G}(0, 2k+1) \to 0$ (`not_tendsto_gainNfWbApprox_sub_fresnelGain_fixed_spacing`).
2. **Unqualified minimum of $\mathsf{BAND}$ at $f_{\mathrm{c}}$**: The caption of Fig. 5 and Section VI state without angular qualification that $\mathsf{BAND}$ (Equation (15)) attains a minimum at $f_{\mathrm{c}}$ ($f = 0$). At broadside $\theta = 0$, $\sin 0 = 0$ eliminates beam squint for all frequencies while Equation (14) gives $\bar{r} \propto 1 + f / f_{\mathrm{c}}$, so $\mathsf{BAND}(f, f_{\mathrm{c}}, c, \tau, L, 0) = (1 + f / f_{\mathrm{c}}) \, \mathsf{BAND}(0, f_{\mathrm{c}}, c, \tau, L, 0)$ is strictly smaller on $f \in (-f_{\mathrm{c}}, 0)$ than at $f = 0$ (`bandDist_broadside_lt_at_neg_freq`). Moreover, for every non-endfire angle $\theta$ ($\cos \theta \ne 0$) and narrowband threshold $\tau = \mathcal{G}^{\mathrm{nb}}(\gamma_0)$ with $\gamma_0 \in (0, \sqrt{2})$ — including Fig. 5's $\theta = \pi / 3$ ($60^\circ$) and $\tau = 0.95$ — there exist negative baseband offsets $f \in (-f_{\mathrm{c}}, 0)$ where $\mathsf{BAND}(f, f_{\mathrm{c}}, c, \tau, L, \theta) < \mathsf{BAND}(0, f_{\mathrm{c}}, c, \tau, L, \theta)$ (`bandDist_neg_freq_eq`, `exists_neg_freq_bandDist_lt_of_fresnelGainNb`, `exists_neg_freq_bandDist_lt_erd`, `exists_neg_freq_bandDist_lt_erd_pi_div_three`).

This document records minor mathematical inaccuracies identified in the compiled source of
Nitish Deshpande, Miguel R. Castellanos, Saeed R. Khosravirad, Jinfeng Du, Harish Viswanathan,
and Robert W. Heath, *"A wideband generalization of the near-field region for extremely large
phased-arrays"*, `arXiv:2206.14323v2` (2022), together with the minimal repairs adopted in Lean
and the self-contained counterexamples proved under standard Lean axioms in
`Papers/arxiv_2206_14323/Errata.lean`.

### 1. Fixed-$d$ vs. Fixed-Aperture Scaling in Lemma 2 (`arXiv:2206.14323v2`, Section III, Lemma 2, line 677)

- **Source statement**: Lemma 2 (Equation (8)) states that
  $\mu_{\mathsf{nf,wb}}^{\mathsf{approx}}(\bar{f})$ in Equation (4) can be approximated "for large
  $N$ with fixed $d$" as
  $$\mathcal{G}(\gamma_1, \gamma_2) = \lim_{N \to \infty} \mu_{\mathsf{nf,wb}}^{\mathsf{approx}}(\bar{f})
    = \left|\frac{\bar{\mathcal{C}}(\gamma_1, \gamma_2) + j \bar{\mathcal{S}}(\gamma_1, \gamma_2)}{2 \gamma_2}\right|.$$
- **Note**: In Equation (7), $\gamma_2 = \bar{L} \cos(\theta) \sqrt{\frac{1 + \bar{f}}{2 \bar{r}}}$
  with $\bar{L} = N \bar{d}$. If the element spacing $d > 0$ (and $\bar{r} > 0, \cos\theta \ne 0,
  1 + \bar{f} > 0$) is held literally fixed as $N \to \infty$, then $\gamma_2 \propto N \to \infty$,
  so $\mathcal{G}(\gamma_1, \gamma_2)$ depends on $N$ and decays to $0$, whereas discrete phase
  aliasing can keep $\mu_{\mathsf{nf,wb}}^{\mathsf{approx}}(\bar{f}) = 1$. Specifically, at
  $\bar{d} = 1, \bar{r} = 1/2, \theta = 0, \bar{f} = 0$, every odd array size $N = 2k + 1$ has
  integer quadratic phases $\phi_{\mathsf{nf}}(n) = (n - k)^2 \in \mathbb{Z}$, giving
  $\mu_{\mathsf{nf,wb}}^{\mathsf{approx}}(2k + 1, 1, 1/2, 0, 0) = 1$ for all $k$, while
  $\mathcal{G}(0, 2k + 1) \to 0$ (`gainNfWbApprox_odd_fixed_spacing_eq_one`,
  `tendsto_fresnelGain_odd_fixed_spacing_zero`, and
  `not_tendsto_gainNfWbApprox_sub_fresnelGain_fixed_spacing` in `Errata.lean`).
- **Formalization**: As used in the proof of Lemma 2 (line 694, "$N \bar{d} = \bar{L}$" with $\gamma_2$
  constant as $\Delta_m = 1/N \to 0$), the intended continuum-aperture limit holds the normalized
  aperture $\bar{L}$ constant by scaling $\bar{d}_N = \bar{L} / N$ (for $\cos \theta \ne 0$, where
  $\gamma_1$ and $\gamma_2$ are well-defined and satisfy $\gamma_1 \gamma_2 = -\bar{f} \bar{L} \sin\theta$).
  This amended statement and its explicit $\mathcal{O}(1/N)$ error bound (Equation (10)) are proved
  in `abs_gainNfWbApprox_sub_fresnelGain_le`, `tendsto_gainNfWbApprox_fresnelGain`, and
  `gainNfWbApprox_sub_fresnelGain_isBigO` in `FresnelGain.lean` (with the endfire boundary case
  $\cos\theta = 0$ proved separately in `tendsto_gainNfWbApprox_of_cos_eq_zero` in
  `FresnelAsymptotics.lean`).

### 2. Minimum of $\mathsf{BAND}$ at $f_{\mathsf{c}}$ (`arXiv:2206.14323v2`, Section V Fig. 5 caption line 831 & Section VI line 860)

- **Source statement**: The caption of Fig. 5 ("The $\mathsf{BAND}$ attains a global minima at
  $f_{\mathsf{c}}$", evaluated at $\theta = 60^\circ$ and $\tau = 0.95$) and the Conclusion ("We
  showed that the $\mathsf{BAND}$ corresponding to a particular threshold attains minima at
  $f_{\mathsf{c}}$ and increases for frequencies away from $f_{\mathsf{c}}$") state that
  $\mathsf{BAND}$ (Equation (15)) is minimized at $f = 0$ (passband frequency $f_{\mathsf{c}}$).
- **Note**:
  1. **Broadside ($\theta = 0$)**: At $\theta = 0$ (used in Section IV-B line 809 to evaluate
     $d_{\mathsf{FA}}$), $\sin 0 = 0$ makes $\gamma_1 = 0$ for all $f$ while Equation (14) gives
     $\bar{r}(\bar{f}, \gamma_2, \bar{L}, 0) = \frac{\bar{L}^2 (1 + \bar{f})}{2 \gamma_2^2}$.
     Consequently, for every $1 + f / f_{\mathsf{c}} \ge 0$,
     $$\mathsf{BAND}(f, f_{\mathsf{c}}, c, \tau, L, 0)
       = \left(1 + \frac{f}{f_{\mathsf{c}}}\right) \mathsf{BAND}(0, f_{\mathsf{c}}, c, \tau, L, 0),$$
     which is strictly smaller for every $f \in (-f_{\mathsf{c}}, 0)$ than at $f = 0$ whenever
     $\tau \in (0, 1)$ (`bandDist_broadside_eq`, `bandDist_zero_broadside_pos`, and
     `bandDist_broadside_lt_at_neg_freq` in `NearFieldDistance.lean` and `Errata.lean`).
  2. **Non-endfire angles ($\cos\theta \ne 0$, including $\theta = 60^\circ$ in Fig. 5)**:
     Because $\mathcal{G}(-\gamma_1, \gamma_2) = \mathcal{G}(\gamma_1, \gamma_2)$, the gain
     condition in Equation (15) depends only on $|f / f_{\mathsf{c}}|$, whereas Equation (14) scales
     linearly with $1 + f / f_{\mathsf{c}}$. This yields the exact frequency asymmetry
     $$\mathsf{BAND}(-f, f_{\mathsf{c}}, c, \tau, L, \theta)
       = \frac{1 - f / f_{\mathsf{c}}}{1 + f / f_{\mathsf{c}}}
         \mathsf{BAND}(f, f_{\mathsf{c}}, c, \tau, L, \theta)
       \quad (|f| < f_{\mathsf{c}})$$
     (`bandDist_neg_freq_eq` in `Errata.lean`). Moreover, near $f = 0$, the beam-squint gain
     penalty is $\mathcal{O}((f / f_{\mathsf{c}})^2)$ while the distance prefactor $(1 + f /
     f_{\mathsf{c}})$ decreases linearly with slope $1 / f_{\mathsf{c}}$; hence for **every**
     non-endfire angle $\theta$ ($\cos\theta \ne 0$) and narrowband threshold $\tau =
     \mathcal{G}^{\mathsf{nb}}(\gamma_0)$ with $\gamma_0 \in (0, \sqrt{2})$ (in particular
     $\tau = 0.95$ and $\theta = \pi / 3 = 60^\circ$ as in Fig. 5), there exist negative baseband
     offsets $f \in (-f_{\mathsf{c}}, 0)$ where $\mathsf{BAND}(f, f_{\mathsf{c}}, c, \tau, L, \theta)
     < \mathsf{BAND}(0, f_{\mathsf{c}}, c, \tau, L, \theta)$
     (`exists_neg_freq_bandDist_lt_of_fresnelGainNb`, `exists_neg_freq_bandDist_lt_erd`, and
     `exists_neg_freq_bandDist_lt_erd_pi_div_three` in `Errata.lean`).
- **Scope note**: In `NearFieldDistance.lean`, Equation (15) is formalized faithfully verbatim as
  `bandDist`, together with its exact broadside scaling law `bandDist_broadside_eq`, converse
  minimality `bandDist_le_of_forall_gt_fresnelGain`, and general super-threshold and
  usable-bandwidth theorems (`fresnelGain_ge_of_gt_bandDist`, `bandSet_nonempty_of_lt_abs_sinc`,
  `bandSet_eq_empty_of_abs_sinc_lt`).

## Source & Attribution

- **Title**: *A wideband generalization of the near-field region for extremely large phased-arrays*
- **Author(s)**: Nitish Deshpande, Miguel R. Castellanos, Saeed R. Khosravirad, Jinfeng Du, Harish Viswanathan, Robert W. Heath
- **Copyright**: Copyright © 2022 Nitish Deshpande, Miguel R. Castellanos, Saeed R. Khosravirad, Jinfeng Du, Harish Viswanathan, Robert W. Heath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.14323 (`arXiv:2206.14323v2`); arXiv eess.SP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2206.14323v2` inside `namespace Papers.arxiv_2206_14323` (exported via `Papers/arxiv_2206_14323.lean`). Every theorem is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero unproven conjecture hypotheses.

The paper analyzes the joint effect of spherical wavefront curvature (near-field beamfocusing) and frequency-selective phase squint (wideband beamforming) for an $N$-element uniform linear phased-array (ULA). Starting from planar Euclidean geometry and Dirac time-domain impulse responses (Equations (1)–(3)), it approximates the discrete array factor via second-order Fresnel expansion (Lemma 1, Equations (4)–(5)) and continuum Fresnel integrals $\mathcal{C}, \mathcal{S}$ in two compressed variables $(\gamma_1, \gamma_2)$ (Equations (6)–(10), Lemma 2), then inverts $(\gamma_1, \gamma_2)$ to derive the maximum usable aperture-bandwidth product $B_{\max}$ (Section IV-A, Equations (11)–(13), Remark 1) and the bandwidth-aware near-field distance $\mathsf{BAND}$ generalizing the Fraunhofer and effective Rayleigh distances (Section IV-B, Equations (14)–(15)).

## Canonical Shared Carriers

| Mathematical Concept | Canonical Lean Carrier / Declaration | Upstream Source |
|---|---|---|
| 2D planar array & receiver coordinates | `EuclideanSpace ℝ (Fin 2)`, `dist` | `Mathlib.Analysis.InnerProductSpace.PiL2` |
| Time-domain passband & baseband Dirac impulse responses | `MeasureTheory.SignedMeasure ℝ`, `MeasureTheory.ComplexMeasure ℝ`, `VectorMeasure.dirac` | `Mathlib.MeasureTheory.Measure.Complex`, `Mathlib.MeasureTheory.VectorMeasure.Integral` |
| $N$-antenna complex channel & beamformer vectors | `EuclideanSpace ℂ (Fin N)`, `⟪·, ·⟫` | `Mathlib.Analysis.InnerProductSpace.PiL2` |
| Fresnel cosine and sine integrals $\mathcal{C}(x), \mathcal{S}(x)$ | `Real.fresnelC`, `Real.fresnelS` | `PaperLib.Analysis.SpecialFunctions.Mehler` |
| Normalized sinc function $\mathrm{sinc}(x) = \sin(x)/x$ | `Real.sinc` | `Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc` |
| Asymptotic remainder bounds $\mathcal{O}(1/r^2), \mathcal{O}(1/N)$ | `Asymptotics.IsBigO` (`=O[atTop]`) | `Mathlib.Analysis.Asymptotics.Defs` |

## Module Structure

| Module | Lines | Scope |
|---|---:|---|
| `Papers/arxiv_2206_14323.lean` | 71 | Root umbrella re-exporting all eight modules of the formalization. |
| `Papers/arxiv_2206_14323/SystemModel.lean` | 626 | Section II planar ULA geometry (`antennaCoord`, `txPos`, `rxPos`, `antennaDist`), second-order Fresnel distance approximation `fresnelDist` with explicit $\mathcal{O}(1/r^2)$ remainder, Dirac vector-measure passband and baseband impulse responses (Equations (1)–(2)) and Fourier derivation of Equation (3), normalized system parameters, Table I channel and unit-norm beamforming vectors on `EuclideanSpace ℂ (Fin N)`, and Cauchy–Schwarz SNR optimality of `beamformerNfWb`. |
| `Papers/arxiv_2206_14323/BeamformingGain.lean` | 709 | Section III Table II normalized gains (`gainNfWb`, `gainFfWb`, `gainNfNb`, `gainNfWbFresnel`), Cauchy–Schwarz $[0, 1]$ bounds, closed-form Dirichlet evaluation of `gainFfWb`, **Lemma 1** (Equations (4)–(5): `gainNfWbApprox`, `abs_gainNfWb_sub_gainNfWbApprox_le`, `gainNfWb_sub_gainNfWbApprox_isBigO`), carrier-frequency invariance, and far-field / narrowband reductions. |
| `Papers/arxiv_2206_14323/FresnelGain.lean` | 728 | Equations (6)–(8) compressed parameters `gamma1`, `gamma2` and continuum Fresnel gain `fresnelGain` / `fresnelGainNb`, symmetries, continuity, unit upper bound, Equation (9) completion of the square (`gainNfWbApprox_eq_completedSquare`), and **Lemma 2** (Equation (10): `abs_gainNfWbApprox_sub_fresnelGain_le`, `tendsto_gainNfWbApprox_fresnelGain`, `gainNfWbApprox_sub_fresnelGain_isBigO`). |
| `Papers/arxiv_2206_14323/FresnelAsymptotics.lean` | 711 | Punctured far-field limit $\lim_{\gamma_2 \to 0} \mathcal{G}(-\beta/\gamma_2, \gamma_2) = |\mathrm{sinc}(\pi\beta)|$, endfire ($\cos\theta = 0$) continuum limit, stationary-phase decay bounds (`fresnelGain_le_inv_pi_mul_sub`, `fresnelGain_le_two_div_abs`), hyperbolic confinement (`abs_mul_le_of_le_fresnelGain`), and strict antitonicity of `fresnelGainNb` on $[0, \sqrt{2}]$. |
| `Papers/arxiv_2206_14323/ApertureBandwidth.lean` | 484 | Section IV-A aperture-bandwidth product (Equations (11)–(13), sector worst-case monotonicity, `maxGammaProd`, `maxGammaProd_pos`, `maxGammaProd_anti`, far-field sinc lower bound `abs_le_maxGammaProd_of_lt_abs_sinc`, `maxBandwidth`, `maxBandwidth_pos`, `maxBandwidth_anti`, near-attainability sharpness `exists_gamma_of_lt_maxBandwidth`, worst-case and sector-wide usable-bandwidth bounds and threshold-drop converses, **Remark 1** `fracBandwidth_mul_normAperture_eq_delay_ratio`, and Section V aperture-halving doubling `maxBandwidth_aperture_div_two`). |
| `Papers/arxiv_2206_14323/NearFieldDistance.lean` | 505 | Section IV-B $\mathsf{BAND}$ (Equations (14)–(15): `normDistOfGamma2`, `gamma2_normDistOfGamma2`, `bandSet`, `bandDist`, `fresnelGain_ge_of_gt_bandDist`, `bandDist_le_of_forall_gt_fresnelGain`, `bandSet_nonempty_of_lt_abs_sinc`, `bandSet_eq_empty_of_abs_sinc_lt`, angular and broadside frequency scaling). |
| `Papers/arxiv_2206_14323/NarrowbandReductions.lean` | 786 | Closed-form narrowband $\mathsf{BAND}$ inversion (`bandDist_narrowband_fresnelGainNb`), unconditional reductions to the Fraunhofer distance (`bandDist_fraunhofer`, `fraunhoferDist_mem_bandSet_iff`) and effective Rayleigh distance (`gamma2Erd`, `effectiveRayleighDist`, `bandDist_effectiveRayleigh`), alternating Taylor certification of $\gamma_{\mathrm{ERD}} \in (0.825, 0.826)$, the $0.367$ prefactor (`effectiveRayleighDist_coeff_bounds`), and $\mathcal{G}^{\mathrm{nb}}(1/2) \in (0.993, 0.994)$ (`fresnelGainNb_half_bounds`), plus the 5G NR n260 witness `n260Params_valid`. |
| `Papers/arxiv_2206_14323/Errata.lean` | 746 | Self-contained formal counterexamples for the two minor source inaccuracies documented in `## Formalization Notes`, including fixed-spacing aliasing (`not_tendsto_gainNfWbApprox_sub_fresnelGain_fixed_spacing`), broadside scaling (`bandDist_broadside_lt_at_neg_freq`), exact frequency asymmetry (`bandDist_neg_freq_eq`), and off-broadside counterexamples at arbitrary non-endfire angles including Fig. 5's $\theta = \pi / 3$ and $\tau = 0.95$ (`exists_neg_freq_bandDist_lt_erd_pi_div_three`). |

## Paper-to-Lean Correspondence

| Source Item (`arXiv:2206.14323v2`) | Lean Declaration(s) |
|---|---|
| Section II ULA geometry & Fresnel expansion of $r_n$ | `antennaCoord`, `txPos`, `rxPos`, `antennaDist`, `dist_txPos_rxPos`, `fresnelDist`, `abs_antennaDist_sub_fresnelDist_le`, `antennaDist_sub_fresnelDist_isBigO` |
| Equations (1)–(3) passband/baseband Dirac impulse responses & Fourier channel | `passbandImpulse`, `basebandImpulse`, `integral_passbandImpulse_downconvert`, `fourier_basebandImpulse_eq_channelNfWb`, `channelNfWb` |
| Table I channel & beamforming vectors and SNR optimality | `channelNfWb`, `channelNfNb`, `channelFfWb`, `channelFfNb`, `beamformerNfWb`, `beamformerNfNb`, `beamformerFfWb`, `beamformerFfNb`, `norm_beamformer*_eq_one`, `norm_inner_channelNfWb_beamformerNfWb`, `norm_inner_channelNfWb_le` |
| Table II normalized beamforming gains, $[0,1]$ bounds & closed-form `gainFfWb` | `gainNfWb`, `gainFfWb`, `gainNfNb`, `gainNfWbFresnel`, `gain*_nonneg`, `gain*_le_one`, `gainFfWb_eq_abs_sin_div`, `gainFfWb_eq_one_of_mem_int` |
| **Lemma 1** (Equations (4)–(5)) & $\mathcal{O}(1/r^2)$ error | `phaseWb`, `phaseNf`, `gainNfWbApprox`, `gainNfWbFresnel_eq_gainNfWbApprox`, `abs_gainNfWb_sub_gainNfWbApprox_le`, `gainNfWb_sub_gainNfWbApprox_isBigO`, `gainNfWbApprox_carrier_invariant` |
| Equations (6)–(8) $(\gamma_1, \gamma_2)$, $\bar{\mathcal{C}}, \bar{\mathcal{S}}$, $\mathcal{G}$, $\mathcal{G}^{\mathrm{nb}}$ | `gamma1`, `gamma2`, `fresnelCDiff`, `fresnelSDiff`, `fresnelGain`, `fresnelGainNb`, `fresnelGain_eq_norm_unit_integral`, `continuous_fresnelGain` |
| Equation (9) completion of the square | `quadCoeffA`, `quadCoeffB`, `gainNfWbApprox_eq_completedSquare`, `gamma1_mul_gamma2_eq` |
| **Lemma 2** (Equation (10)) & $\mathcal{O}(1/N)$ bound | `abs_gainNfWbApprox_sub_fresnelGain_le`, `tendsto_gainNfWbApprox_fresnelGain`, `gainNfWbApprox_sub_fresnelGain_isBigO`, `tendsto_gainNfWbApprox_of_cos_eq_zero` |
| Far-field sinc limit, decay, superlevel confinement & $\mathcal{G}^{\mathrm{nb}}$ monotonicity | `tendsto_fresnelGain_div_zero_punctured`, `tendsto_fresnelGain_zero_right`, `fresnelGain_le_two_div_abs`, `tendsto_fresnelGainNb_atTop`, `abs_mul_le_of_le_fresnelGain`, `strictAntiOn_fresnelGainNb` |
| Equations (11)–(13), $[\gamma_1\gamma_2]_{\max}$, $B_{\max}$ & sector threshold bounds | `fracBandwidth`, `normFreq_eq_neg_gamma1_mul_gamma2_div`, `abs_fracBandwidth_mul_normAperture_mul_sin_eq`, `abs_gamma1_mul_gamma2_le_worst`, `abs_fracBandwidth_mul_normAperture_le_of_angle`, `fracBandwidth_mul_normAperture_eq_worst`, `fracBandwidth_mul_normAperture_le`, `aperture_bandwidth_le`, `maxGammaProd`, `maxGammaProd_pos`, `maxGammaProd_anti`, `abs_le_maxGammaProd_of_lt_abs_sinc`, `maxBandwidth`, `maxBandwidth_pos`, `maxBandwidth_anti`, `maxBandwidth_mul_aperture`, `exists_gamma_of_lt_maxBandwidth`, `bandwidth_le_maxBandwidth_of_gain_ge`, `fresnelGain_lt_of_maxBandwidth_lt`, `bandwidth_le_maxBandwidth_of_forall_sector_gain_ge`, `exists_sector_fresnelGain_lt_of_maxBandwidth_lt`, `maxBandwidth_aperture_div_two` |
| **Remark 1** (propagation delay vs. symbol duration) | `fracBandwidth_mul_normAperture_eq_delay_ratio` |
| Equations (14)–(15) $\bar{r}(\bar{f}, \gamma_2, \bar{L}, \theta)$ and $\mathsf{BAND}$ | `normDistOfGamma2`, `gamma2_normDistOfGamma2`, `bandSet`, `bandDist`, `fresnelGain_ge_of_gt_bandDist`, `bandDist_le_of_forall_gt_fresnelGain`, `bandSet_nonempty_of_lt_abs_sinc`, `bandSet_eq_empty_of_abs_sinc_lt` |
| Narrowband $d_{\mathrm{ERD}}(\theta)$, $d_{\mathrm{FA}}$, Taylor brackets, broadside scaling & 5G NR n260 | `bandDist_narrowband_angle_scaling`, `bandDist_narrowband_fresnelGainNb`, `fraunhoferDist`, `fraunhoferDist_mem_bandSet_iff`, `bandDist_fraunhofer`, `fresnelGainNb_half_bounds`, `gamma2Erd`, `gamma2Erd_unique`, `gamma2Erd_gt`, `gamma2Erd_lt`, `effectiveRayleighDist`, `effectiveRayleighDist_eq_fraunhoferDist_mul`, `effectiveRayleighDist_coeff_bounds`, `bandDist_effectiveRayleigh`, `bandDist_broadside_eq`, `bandDist_zero_broadside_pos`, `n260Params_valid` |

# A deterministic counterexample for high dimensional $L^2 L^{\infty}$ Strichartz estimates for the Wave equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Cristian Gavrus's preprint proving the failure of the homogeneous $L^2_t L^\infty_x$ Strichartz estimate for the wave equation via a Fourier-analytic traveling-wave counterexample on the dual estimate.

## Source & Attribution

- **Title**: *A deterministic counterexample for high dimensional $L^2 L^{\infty}$ Strichartz estimates for the Wave equation*
- **Author / Creator**: Cristian Gavrus
- **Copyright Notice**: Copyright © 2022 Cristian Gavrus (retained under the source license).
- **Source & Identifier**: [https://arxiv.org/abs/2208.08822](https://arxiv.org/abs/2208.08822) (`arXiv:2208.08822v1`, math.AP, staged `2022-08-18`; exact arXiv version tag `vN` is unavailable in the offline source metadata).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties as set forth in Section 5 of CC BY 4.0 (Disclaimer of Warranties and Limitation of Liability).
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2208.08822/`, `Papers/arxiv-2208.08822.lean`, and this `README.md` constitute an AI-generated Lean 4 formalization by The Formal Papers contributors (Apache-2.0) adapted from the source preprint. Modifications translate the informal definitions and arguments into Lean 4 and supply explicit details for duality, Pettis measurability, Bochner integrability, and polar/latitude slice decompositions.
- **Non-Endorsement**: Attribution under CC BY 4.0 does not in any way imply that the original author endorses this formalization or its use.

## Formalization Notes

None.

## Scope

All theorems are proved in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

### Formalized Content

Every formalizable analytic object, duality argument, and counterexample theorem in Sections 1 and 2 of `Arxiv.tex` is included on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Lp.homSobolevNorm`, `eMixedLpNorm`, `MemMixedLp`, `mixedLpNorm`, `TauCeti.halfWavePropagator`, `sphereSlice`) inside `namespace Papers.arxiv_2208_08822`:

1. **Core Definitions (`Defs.lean`)**:
   - Pointwise free half-wave evolution `Papers.arxiv_2208_08822.halfWaveSol u t x`.
   - Complex and real homogeneous $L^2_t L^\infty_x$ wave Strichartz estimates `Papers.arxiv_2208_08822.HasWaveL2LInftyStrichartz n C` and `Papers.arxiv_2208_08822.HasRealWaveL2LInftyStrichartz n C`: $\lVert e^{it|D|} u \rVert_{L^2_t L^\infty_x} \le C \lVert u \rVert_{\dot{H}^{(n-1)/2}}$ for all Schwartz functions $u \in \mathcal{S}(\mathbb{R}^n)$. (Under Mathlib's Fourier convention $\mathcal{F} u(\xi) = \int e^{-2\pi i \langle x, \xi\rangle} u(x)\,dx$, the operator $|D|^s = (-\Delta)^{s/2}$ carries the frequency multiplier $(2\pi\lVert\xi\rVert)^s$; changing $2\pi$ factors only rescales $C > 0$.)
   - Dual Strichartz integral `Papers.arxiv_2208_08822.waveDualityIntegral n F`, Fourier-weighted Riesz slice `Papers.arxiv_2208_08822.waveRieszSlice n g`, dual Strichartz predicate `Papers.arxiv_2208_08822.HasDualWaveStrichartz n C`, and traveling-wave test datum `Papers.arxiv_2208_08822.travelingWaveDatum`.

2. **Wave Equation & Propagator Equivalence (`WaveEquation.lean`)**:
   - Verification that $v(t, x) = \mathrm{halfWaveSol}\,u\,t\,x$ recovers $u$ at $t = 0$ (`halfWaveSol_zero_time`), is jointly continuous and $C^2$ in space, solves $(-\partial_t^2 + \Delta) v = 0$ (`hasWaveEquation_halfWaveSol`, `hasWaveEquation_iteratedDeriv_halfWaveSol`), agrees a.e. with `TauCeti.halfWavePropagator ℂ t (u.toLp 2)` (`halfWaveSol_ae_eq_halfWavePropagator`), and satisfies `hasWaveL2LInftyStrichartz_iff_halfWavePropagator`.
   - Intended-domain non-vacuity checks confirming strict positivity of both $\dot{H}^{(n-1)/2}$ and $L^2_t L^\infty_x$ norms for complex and real Schwartz Gaussians when $n \ge 1$ (`exists_schwartz_wave_norms_pos`, `exists_real_schwartz_wave_norms_pos`).

3. **Radial Littlewood–Paley Projections & Dirac Approximation (`LittlewoodPaley.lean`)**:
   - Smoothed radial Littlewood–Paley projections `Papers.arxiv_2208_08822.littlewoodPaleyProj` and Dirac approximations `Papers.arxiv_2208_08822.littlewoodPaleyDeltaZero`, compatibility bridges with `MeasureTheory.Lp.MemHomSobolev` and `MeasureTheory.Lp.homSobolevNorm`, Dirac convolution identity (`integral_dirac_sub_littlewoodPaleyDeltaZero`), $L^1$ scaling invariance (`norm_toLp_one_littlewoodPaleyDeltaZero`), strict positivity (`norm_toLp_one_littlewoodPaleyDeltaZero_pos`), $\dot{H}^{-(n-1)/2}$ membership for all $n \ge 1$ (`memLp_invRpowLaplacian_littlewoodPaleyDeltaZero`), and dual-input non-vacuity (`exists_dual_wave_input_nonempty`).

4. **Smooth Annulus Cutoffs & Riesz Preimages (`AnnulusCutoff.lean`)**:
   - Smooth radial annulus cutoffs `Papers.arxiv_2208_08822.annulusCutoff`, frequency-localized Schwartz functions `Papers.arxiv_2208_08822.annulusFreqCut`, smoothed Riesz preimages `Papers.arxiv_2208_08822.annulusRieszPreimage`, exact $\dot{H}^{(n-1)/2}$ norm identity (`homSobolevNorm_annulusRieszPreimage`), and $L^2(\mathbb{R}^n)$ density for $n \ge 1$ (`dense_annulusFreqCut`).

5. **Duality Argument (`Duality.lean`)**:
   - Pointwise duality pairing identity `Papers.arxiv_2208_08822.inner_halfWavePropagator_waveRieszSlice_eq`, Pettis measurability and Bochner integrability of the dual wave integrand, and `Papers.arxiv_2208_08822.hasDualWaveStrichartz_of_hasWaveL2LInftyStrichartz` showing that for every $n \ge 1$ and $C > 0$, `HasWaveL2LInftyStrichartz n C` implies `HasDualWaveStrichartz n C`.

6. **Traveling-Wave Test Family (`TravelingWave.lean`)**:
   - Exact $L^2_t L^1_x$ norm factorization `Papers.arxiv_2208_08822.mixedLpNorm_travelingWaveDatum`, fixed-time $\dot{H}^{-(n-1)/2}$ slice membership and $L^1_t$ integrability, Fourier evaluation `Papers.arxiv_2208_08822.fourier_waveDualityIntegral_travelingWaveDatum`, and strengthened non-vacuity `Papers.arxiv_2208_08822.exists_dual_wave_input_and_integral_pos` showing strict positivity of both $\lVert \mathrm{waveDualityIntegral}\,n\,F \rVert_{L^2}$ and $\lVert F \rVert_{L^2_t L^1_x}$.

7. **Traveling-Wave Counterexamples (`Counterexample.lean`)**:
   - Passage $k \to \infty$ via Fatou's lemma for $f(t) = e^{-\pi t^2}$ and $h_k = P_{\le k} \delta_0$, combined with polar and codimension-1 spherical latitude coordinates on $S^{d+1}$ ($n = d + 2$).
   - Refutation of `HasDualWaveStrichartz` and `HasWaveL2LInftyStrichartz` for $n = 3$ with velocity $c = 1$ (`not_hasDualWaveStrichartz_three`, `not_hasWaveL2LInftyStrichartz_three`, formalizing the Fourier-side remark in Section 2).
   - Refutation of `HasDualWaveStrichartz` and `HasWaveL2LInftyStrichartz` for every $n \ge 4$ with velocity $c = 2$ and $\theta \in (\pi/2, 2\pi/3)$ (`not_hasDualWaveStrichartz_of_four_le`, `not_hasWaveL2LInftyStrichartz_of_four_le`, `not_wave_strichartz_statementW`, and `not_exists_uniform_waveL2LInftyStrichartz`, formalizing Theorem `ThmW` and statement `(W)`).
   - Real-to-complex Strichartz transfer (`hasWaveL2LInftyStrichartz_two_mul_of_real`) and refutation of real-valued homogeneous $L^2_t L^\infty_x$ wave Strichartz estimates for $n = 3$ and all $n \ge 4$ (`not_hasRealWaveL2LInftyStrichartz_three`, `not_hasRealWaveL2LInftyStrichartz_of_four_le`, `not_real_wave_strichartz_statementW`, `not_exists_uniform_realWaveL2LInftyStrichartz`).

### Background Context

Section 1 and Remark `Wn3` also survey related literature results for historical context (dispersive estimates for $q \in (2, \infty)$, the Keel–Tao endpoint estimate, BMO/Besov variants, the Schrödinger operator $a = 2$, Klainerman–Machedon's physical-space $n = 3$ Kirchhoff construction, and spherical maximal analogies); all results proved in the paper itself are formalized above.

## Module Structure

- `Papers/arxiv-2208.08822.lean` — Umbrella module re-exporting all project declarations.
- `Papers/arxiv-2208.08822/Defs.lean` — Core definitions for the half-wave evolution, Strichartz predicates, Riesz slices, and traveling-wave datum.
- `Papers/arxiv-2208.08822/WaveEquation.lean` — Wave equation verification, `L²` propagator equivalence, and Schwartz non-vacuity checks.
- `Papers/arxiv-2208.08822/LittlewoodPaley.lean` — Radial Littlewood–Paley projections, Dirac approximations, and homogeneous Sobolev bridges.
- `Papers/arxiv-2208.08822/AnnulusCutoff.lean` — Smooth radial annulus cutoffs, Riesz preimages, and $L^2(\mathbb{R}^n)$ density.
- `Papers/arxiv-2208.08822/Duality.lean` — Duality from homogeneous $L^2_t L^\infty_x$ Strichartz to the dual $L^2_t L^1_x \to L^2_x$ estimate.
- `Papers/arxiv-2208.08822/TravelingWave.lean` — Traveling-wave norm factorization, slice integrability, Fourier evaluation, and dual-integral non-vacuity.
- `Papers/arxiv-2208.08822/Counterexample.lean` — Traveling-wave Fatou passage, polar/spherical slice reduction, and refutation for $n = 3$ and $n \ge 4$.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2208_08822'
```

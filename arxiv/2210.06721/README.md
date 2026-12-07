# Formalization of `arXiv:2210.06721v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luis Daniel Abreu, *"Local maxima of white noise spectrograms and Gaussian
Entire Functions"* (`arXiv:2210.06721v1`, DOI `10.1007/s00041-022-09979-7`), carried out under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Local maxima of white noise spectrograms and Gaussian Entire Functions*
- **Author(s)**: Luis Daniel Abreu
- **Copyright**: Copyright © 2022 Luis Daniel Abreu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.06721 (`arXiv:2210.06721v1`); DOI: https://doi.org/10.1007/s00041-022-09979-7; Journal of Fourier Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every main definition, lemma, proposition, theorem, corollary, and proof in
  `21136FIN.tex` (`arXiv:2210.06721v1`) is formalized in `namespace Papers.arxiv_2210_06721`
  using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero external
  axioms and zero conditional hypotheses. (In Section 5.5, `polyanalyticFockSubmodule n` is
  constructed as the closed linear span of the orthonormal Landau basis `{landauBasisLp r k | r < n}`,
  with orthogonal decomposition and inclusion into `IsPolyanalytic n` proved in
  `LandauPolyanalytic.lean`; the reverse completeness inclusion from `IsPolyanalytic n ∩ L²(μ₁)` is
  not separately formalized.)
- Figure 1 (`Honeycomb.png`) illustrates Patrick Flandrin's double
  honeycomb heuristic (area ratio `3 : 1` between zero-centered and local-maximum-centered
  hexagons), confirmed quantitatively by `theorem1_gef` and `gravitational_allocation_ratios`.
- Five minor scaling, sign, and phase discrepancies in Section 5 of `21136FIN.tex` are logged in
  [Formalization Notes](#formalization-notes), refuted by explicit counterexamples in `SourceErrata.lean`, and proved
  in repaired form across `StftBargmannHermite.lean`, `WeylHeisenbergField.lean`,
  `PointProcessDensity.lean`, and `BiEntireProcess.lean`.

## Module Map

- [StftBargmannHermite.lean](Papers/arxiv_2210_06721/StftBargmannHermite.lean): Hermite basis, STFT isometry,
  Bargmann–STFT identities, first-Hermite STFT, repaired STFT swap symmetry, and Weyl–Heisenberg
  Laguerre kernels for all `r : ℕ`.
- [ChernHessian.lean](Papers/arxiv_2210_06721/ChernHessian.lean): normalized measure `nuMeasure = π⁻¹ • volume`, Chern
  operators (`chernRaise`, `chernLower`, `chernConn`), `weightedModSq`, `logSpectrogram`,
  deterministic Proposition 1, complex/real Hessian bridge, and holomorphic saddle points.
- [PlanarCoarea.lean](Papers/arxiv_2210_06721/PlanarCoarea.lean): deterministic planar Banach indicatrix / coarea formula
  on open subsets of `ℂ`.
- [PlanarKacRice.lean](Papers/arxiv_2210_06721/PlanarKacRice.lean): conditional-shift Bulinskaya regularity and weighted
  planar Gaussian Kac–Rice integration theorem.
- [GaussianEntire.lean](Papers/arxiv_2210_06721/GaussianEntire.lean): `whiteNoiseMeasure`, `IsTemperedSeq`, planar GEF
  `gef`, `chernCritFun`, `whiteNoiseStft`, `whiteNoiseSpectrogram`, a.s. smoothness, and STFT–GEF
  identities.
- [GaussianSeriesCov.lean](Papers/arxiv_2210_06721/GaussianSeriesCov.lean): infinite-series proper complex Gaussian law
  and exact Bargmann–Fock jet series covariance sums.
- [GaussianJetLaws.lean](Papers/arxiv_2210_06721/GaussianJetLaws.lean): weighted 3-jet laws (`diag(1, 2, 1)` for `gef` and
  `diag(2, 3, 1)` for `biEntireGef`), holomorphic critical-point 2-jet law, and coordinate splits.
- [LandauPolyanalytic.lean](Papers/arxiv_2210_06721/LandauPolyanalytic.lean): Landau operator `landauOp`, inter-Landau
  ladders, iterated Laguerre reproducing kernels `landauKernel r`, and Vasilevski orthogonal
  decomposition of `polyanalyticFockSubmodule`.
- [WeylHeisenbergField.lean](Papers/arxiv_2210_06721/WeylHeisenbergField.lean): `L²(whiteNoiseMeasure)` white-noise
  series convergence, Section 5.3 Gaussian Weyl–Heisenberg fields and covariance kernels, and
  Section 5.4 white-noise window STFT modulus swap symmetry.
- [ChernKacRice.lean](Papers/arxiv_2210_06721/ChernKacRice.lean): almost-sure Bulinskaya regularity, a.s. Proposition 1,
  weighted Chern Kac–Rice engine, and planar radial Gaussian integral primitives.
- [PointProcessDensity.lean](Papers/arxiv_2210_06721/PointProcessDensity.lean): GEF and Chern covariance kernels
  (`Section 2.2`), Edelman–Kostlan zero density (`1`) and `R → ∞` disc density limit, Theorem 1
  (`5/3`, `1/3`, `4/3`), Corollary 1, Remark 1 (`1 + (1 + ‖z‖²)⁻²`), gravitational allocation
  ratios (`8/3`, `8`), and Section 5.2 / Remark 7 (`5/3`, intertwining).
- [OrdinateDensity.lean](Papers/arxiv_2210_06721/OrdinateDensity.lean): radial and planar ordinate densities `D^{\max}`,
  `D^{sadd}`, `D^{crit}` and `D^\wedge`, polar integration, total masses (`1/3`, `4/3`, `5/3`),
  and weak `ENNReal` and Bochner-integral Theorem 2 formulations.
- [BiEntireProcess.lean](Papers/arxiv_2210_06721/BiEntireProcess.lean): Section 5.5 Gaussian bi-entire function
  `biEntireGef`, bi-analyticity, STFT sum, `L_1^{(1)}` kernel, and Kac–Rice zero density `5/4`.
- [SourceErrata.lean](Papers/arxiv_2210_06721/SourceErrata.lean): explicit counterexamples for the five compiled source
  discrepancies and non-vacuity witnesses for Theorems 1 and 2.

## Formalization Notes

This document records the typographical and sign discrepancies identified in the compiled LaTeX
source `21136FIN.tex` (`arXiv:2210.06721v1`, DOI
`10.1007/s00041-022-09979-7`) relative to the paper's stated normalizations, together with the
formal counterexamples and repaired identities verified in `Papers.arxiv_2210_06721`. All main
theorems (Theorem 1, Corollary 1, Remark 1, Theorem 2, and Section 5 identities) are true under
the repaired scaling and phase conventions and are formally proved in Lean 4 under standard Lean
axioms.

### Discrepancies Found and Formalized

1. **First-Hermite and higher-Hermite STFT phase-space scaling (`21136FIN.tex:1336, 1351-1352, 1355-1358`)**:
   Section 5.2 writes `V_{h_1} \mathcal{W}(\bar{z}/\pi)` (and `V_{h_r} \mathcal{W}(\bar{z}/\pi)`)
   with `\pi` in the denominator instead of `\sqrt{\pi}`, inconsistent with Section 2.1 Eq. (2.4)
   (`21136FIN.tex:291`); similarly, Remark 7 (`21136FIN.tex:1354-1362`) omits `/ \sqrt{\pi}` in
   `V_{h_0} \mathcal{W}(\bar{z})` and `V_{h_1} \mathcal{W}(\bar{z})`.
   - Counterexample: `Papers.arxiv_2210_06721.erratum_hermiteOne_scaling_counterexample`
     (witnessed by the tempered sequence `a = δ₀` at `z = 1`).
   - Repaired formalization: `Papers.arxiv_2210_06721.whiteNoiseStft_hermiteFunOne_eq`,
     `Papers.arxiv_2210_06721.expected_zeros_hermiteOne_spectrogram`, and
     `Papers.arxiv_2210_06721.ae_localMax_hermiteZero_is_zero_hermiteOne` using
     `(\bar{z} / \sqrt{\pi})`.

2. **Weyl–Heisenberg self-STFT scaling and phase mismatch (`21136FIN.tex:1370, 1375-1377`)**:
   Section 5.3 writes `V_g \mathcal{W}(\bar{z}/\pi) = \sum_{k=0}^\infty a_k V_g h_k(\bar{z}/\sqrt{\pi})`
   and prints `K_g(z, z') = V_g g(\bar{z}/\pi - \overline{z'}/\pi)` without `\sqrt{\pi}` scaling
   and without the phase factor relating the shifted STFT integral to the inner product.
   - Counterexample: `Papers.arxiv_2210_06721.erratum_weylHeisenbergKernel_self_stft_counterexample`
     (witnessed by `g = h₀`, `z = 1`, `z' = 0`).
   - Repaired formalization: `Papers.arxiv_2210_06721.weylHeisenbergKernel_eq_phase_mul_stft_self`
     and `Papers.arxiv_2210_06721.inner_weylHeisenbergL2`.

3. **Exponent sign and phase sign in Hermite Weyl–Heisenberg kernels (`21136FIN.tex:1384-1394`)**:
   Section 5.3 writes `-(|z|^2 - |z'|^2)/2` and `e^{i(x'y' - xy)}` in the formulas for
   `K_{h_0}(z, z')` and `K_{h_r}(z, z')`, whereas Hermiticity and the Bargmann–Fock reproducing
   kernel require `-(|z|^2 + |z'|^2)/2` and `e^{i(xy - x'y')}`.
   - Counterexample: `Papers.arxiv_2210_06721.erratum_weylHeisenbergKernel_sign_counterexample`
     (witnessed at `r = 0`, `z = 0`, `z' = 1`).
   - Repaired formalization: `Papers.arxiv_2210_06721.weylHeisenbergKernel_hermiteFunZero` and
     `Papers.arxiv_2210_06721.weylHeisenbergKernel_hermiteFunLp` (proved for all `r : ℕ`).

4. **STFT window–signal swap formula (`21136FIN.tex:1420-1429`)**:
   Section 5.4 prints `V_g f(x, \xi) = e^{-2\pi i \xi x} V_f g(x, \xi)` and
   `|V_{\mathcal{W}} f(\bar{z}/\pi)| = |V_f \mathcal{W}(\bar{z}/\pi)|`, omitting complex conjugation
   and negation `(-x, -\xi)` (respectively `-\bar{z}/\sqrt{\pi}`).
   - Counterexample: `Papers.arxiv_2210_06721.erratum_stft_swap_counterexample`
     (witnessed by `g = h₀`, `f = h₀ + h₁`, `x = 1/√π`, `ξ = 0`).
   - Repaired formalization: `Papers.arxiv_2210_06721.stft_swap_symm`,
     `Papers.arxiv_2210_06721.whiteNoiseWindowStft_eq_phase_conj`,
     `Papers.arxiv_2210_06721.norm_whiteNoiseWindowStft`, and
     `Papers.arxiv_2210_06721.ae_norm_whiteNoiseWindowL2_eq`.

5. **Bi-entire STFT sum phase factor (`21136FIN.tex:1511-1513`)**:
   Section 5.5 prints `e^{\pi i x \xi}` in the sum identity for
   `V_{h_0}\mathcal{W}^{(0)}(\bar{z}/\sqrt{\pi}) + V_{h_1}\mathcal{W}^{(1)}(\bar{z}/\sqrt{\pi})`,
   introducing an extraneous factor of `\pi` in the phase exponent compared to the true phase
   `e^{i x \xi}` for `z = x + i\xi`.
   - Counterexample: `Papers.arxiv_2210_06721.erratum_biEntire_phase_counterexample`
     (witnessed by `p = (δ₀, 0)` at `z = 1 + i`).
   - Repaired formalization: `Papers.arxiv_2210_06721.biEntireGef_stft_sum`.

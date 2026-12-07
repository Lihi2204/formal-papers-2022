# On the Level Crossing Rate of Fluid Antenna Systems (`arXiv:2205.01711v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *On the Level Crossing Rate of Fluid Antenna Systems*
- **Author(s)**: Priyadarshi Mukherjee, Constantinos Psomas, Ioannis Krikidis
- **Version Formalized**: `arXiv:2205.01711v1`

## Scope & Foundations

All mathematical definitions, intermediate derivations, theorem statements, corollaries, structural
properties, and appendix proofs from Sections II, III, IV, and Appendices A, B, and C of
`arXiv:2205.01711v1` are formalized in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Section IV's Monte Carlo numerical plots are outside formal
theorem scope; the normalized level crossing rate $L(x_{\mathrm{th}}) / f_D$ and parameter regimes
($N \in \{2, 3, 4\}$, $W \in \{0.1, 0.2, 0.3\}$, $\sigma = 1$) are formalized directly.

The formalization builds on shared mathematical carriers from `Mathlib`, `TauCeti`, and
`PaperLib`:

- Bessel functions of the first kind `Real.besselJ` and positive zeros `Real.besselJZero`
  (`PaperLib.Analysis.RadonTransform.BesselZero`) for the spatial correlation parameter
  $\mu_k = J_0\left(\frac{2\pi(k-1)}{N-1} W\right)$ and its monotonicity and $(0, 1)$ bounds on
  $W \in (0, 0.38]$.
- Canonical Rayleigh measures and densities `ProbabilityTheory.rayleighMeasure`,
  `ProbabilityTheory.rayleighPDF`, and `ProbabilityTheory.rayleighPDFReal`
  (`PaperLib.Probability.Distributions.Rayleigh`) for the port envelope marginal laws and the
  unit-correlation reduction in Corollary 2.
- Modified Bessel functions of the first kind `Real.besselI`
  (`TauCeti.Analysis.SpecialFunctions.BesselI`) and degree-two noncentral chi (Rice) laws and
  densities `TauCeti.Probability.noncentralChiMeasure` and
  `TauCeti.Probability.noncentralChiPDFReal`
  (`TauCeti.Probability.Distributions.NoncentralChi.{Basic,PDF}`) for the conditional port
  envelopes, the probabilistic derivation of the $N$-port joint envelope PDF, and the first-order
  Marcum $Q$-function $Q_1(a, b)$.
- Real Gaussian measures `ProbabilityTheory.gaussianReal` and densities
  `ProbabilityTheory.gaussianPDFReal` (`Mathlib.Probability.Distributions.Gaussian.Real`) for the
  complex Gaussian port channels and the isotropic-scattering envelope time-derivative distribution.
- Finite-product measures `MeasureTheory.Measure.pi`, coordinate splitting
  `TauCeti.measurePreserving_piSplitAt` (`TauCeti.MeasureTheory.Constructions.Pi`), and
  coordinatewise density products `TauCeti.pi_withDensity`
  (`TauCeti.MeasureTheory.Measure.PiWithDensity`) for the joint envelope density pushforward and the
  $(N-1)$-fold spatial marginal integrals in Appendix A.
- The lower incomplete Gamma function `TauCeti.lowerIncompleteGamma`
  (`TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic`) for the two-port series expansion in
  Corollary 3 and Appendix C.
- Log-concavity and the Prékopa–Leindler inequality `TauCeti.LogConcave` and
  `TauCeti.LogConcave.lintegral_prod_right` (`TauCeti.Analysis.Convex.LogConcave`,
  `TauCeti.MeasureTheory.Integral.PrekopaLeindler`) for strict log-concavity and unique-mode
  unimodality of the two-port LCR.

## Module Organization

| Module | Paper Sections Covered | Description |
|:--- |:--- |:--- |
| `Papers/arxiv_2205_01711/SystemModel.lean` | Section II (Eqs. 1–4) | Complex Gaussian $N$-port FAS channel model, Gaussian marginals and $\mathbb{E}[\lvert h_k\rvert^2] = \sigma^2$, spatial correlation $\mu_k$ via $J_0$, monotonicity and $(0, 1)$ bounds on $W \in (0, 0.38]$, strongest-port envelope selection $\lvert h_{\mathrm{FAS}}\rvert$, and the $N$-port joint envelope PDF with Rayleigh/Rice density bridges. |
| `Papers/arxiv_2205_01711/EnvelopeLaw.lean` | Section II (Eqs. 1, 3, 4) | Marginal Rayleigh laws of port envelopes and the fully correlated selected envelope, conditional degree-two noncentral chi (Rice) laws given the reference channel, pushforward derivation of the $N$-port joint envelope PDF from the complex Gaussian channel model, and normalization over $(0, \infty)^N$. |
| `Papers/arxiv_2205_01711/MarcumQ.lean` | Section III (Eq. 8), Appendix A steps (b)–(c) | First-order Marcum $Q$-function $Q_1(a, b)$, integrability and full-half-line normalization via `noncentralChiMeasure`, zero-noncentrality closed form $Q_1(0, b) = e^{-b^2 / 2}$, and conditional Rician CDF integral identity. |
| `Papers/arxiv_2205_01711/LevelCrossingRate.lean` | Section III (Eqs. 5–7, 9, Theorem 1, Corollaries 1 & 2), Appendices A & B (Eqs. 11–18) | Rice's level crossing rate formula, Gaussian envelope derivative first moment, $(N-1)$-fold spatial marginal Fubini reduction, Theorem 1 ($N$-port FAS LCR closed form and instantiation on `spatialCorrelationVec`), Corollary 1 ($\mu_k = 0$ i.i.d. selection-combining reduction), and Corollary 2 ($\mu_k = 1$ single-port Rayleigh reduction on `rayleighPDFReal`). |
| `Papers/arxiv_2205_01711/TwoPortLCR.lean` | Section III (Corollary 3, Eq. 10), Appendix C (Eqs. 19–21) | Two-port bivariate Rayleigh envelope PDF, $N = 2$ specialization of Theorem 1, modified Bessel integral reduction, power-series expansion and termwise integration via `TauCeti.lowerIncompleteGamma`, Corollary 3 infinite series representation, instantiation on `spatialCorrelationVec 2 W`, and consistency at $\mu = 0$. |
| `Papers/arxiv_2205_01711/TwoPortAnalysis.lean` | Section III (post-Corollary-3 unimodality), Section IV (NLCR & regimes) | Factorization into a strictly unimodal Rayleigh-like factor and a strictly increasing series factor, continuity, tail decay, strict log-concavity via Prékopa–Leindler, unique-mode strict unimodality of the two-port LCR itself, normalized LCR $L(x_{\mathrm{th}}) / f_D$, and intended-domain witnesses for $N \in \{2, 3, 4\}$, $W \in \{0.1, 0.2, 0.3\}$, $\sigma = 1$. |
| `Papers/arxiv_2205_01711.lean` | Umbrella export | Public entry point re-exporting all modules in `namespace Papers.arxiv_2205_01711`. |

## Formalization Notes

- **Title**: *On the Level Crossing Rate of Fluid Antenna Systems*
- **Author(s)**: Priyadarshi Mukherjee, Constantinos Psomas, Ioannis Krikidis
- **Source Version**: `arXiv:2205.01711v1` (https://arxiv.org/abs/2205.01711, licensed under CC BY 4.0)

None.

## Source & Attribution

- **Title**: *On the Level Crossing Rate of Fluid Antenna Systems*
- **Author(s)**: Priyadarshi Mukherjee, Constantinos Psomas, Ioannis Krikidis
- **Copyright**: Copyright © 2022 Priyadarshi Mukherjee, Constantinos Psomas, Ioannis Krikidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.01711 (`arXiv:2205.01711v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

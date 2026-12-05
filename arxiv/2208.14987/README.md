# On the two-point function of the one-dimensional KPZ equation (`arXiv:2208.14987v1`)

Lean 4 formalization of Sergio I. López and Leandro P. R. Pimentel, *On the two-point function of the one-dimensional KPZ equation* (`arXiv:2208.14987v1`, `KPZEqTwoPtV2.tex`; figure `polimero.pdf` inspected).

## Source & Attribution

- **Title**: *On the two-point function of the one-dimensional KPZ equation*
- **Author(s)**: Sergio I. López, Leandro P. R. Pimentel
- **Copyright**: Copyright © 2022 Sergio I. López, Leandro P. R. Pimentel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14987 (`arXiv:2208.14987v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every declaration lives inside `namespace Papers.arxiv_2208_14987` and builds with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or custom megatheorems.
- All compiled lemmas, formulas, and theorems in `KPZEqTwoPtV2.tex` (**Lemma 1**, **Lemma 2**, **Theorem 1(1)–(3)**, and the introduction/proof identities on lines `207`, `211`, `222–223`, `281`, `364`, and `372`) are proved parametrically over any Cameron–Martin Gaussian space `(I, P, τ)` (`IsCameronMartinShift`) and stochastic heat equation Green-kernel realization `(Z, W, σ)` (`IsSheGreenKernel`, which assumes the standing regularity, integrability, shift-invariance, spatial translation stationarity, and origin reflection properties from Sections `1–2`).
- In addition, `GaussianIsonormal.lean` and `WienerNonVacuity.lean` establish joint non-vacuity under **standard Lean axioms** (`exists_isCameronMartinShift_lpReal` and `exists_isSheGreenKernel_nontrivial`) by constructing an explicit nontrivial infinite-dimensional probability space from the Lévy–Ciesielski Haar wavelet Brownian path and the whole-line heat kernel (`σ = 1`), also proving `Continuous (annealedDensity ...)` and `Var[W y; P] = |y|`.
- Formal-level distributional notations $\partial_x h_t(z)\partial_x h_0(y)$ in the introduction are formalized via the paper's smooth compactly supported test-function formulation $X_t(\phi) = -\int_{\mathbb{R}} \phi'(z) h_t(z)\,\mathrm{d}z$ (`kpzSlope`). Heuristic KPZ fixed-point and $\sigma \searrow 0$ flat-limit remarks on lines `216–218` are commentary rather than proved claims.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2208.14987.lean` | Umbrella module re-exporting all 13 submodules |
| `Papers/arxiv-2208.14987/Defs.lean` | Core observables, `IsCameronMartinShift`, `malliavinDeriv`, `shePartition`, `kpzHeight`, `quenchedDensity`, `annealedMeasure`, `kpzScaling`, `kpzSlope`, `crossCorrelation`, `steinTwoDimOp`, `IsSheGreenKernel` |
| `Papers/arxiv-2208.14987/PolymerEndpoint.lean` | Partition positivity, polymer density normalization, atomlessness of `annealedMeasure`, origin reflection symmetry, spatial translation stationarity (`Eqs. (1.2)–(1.5)`), and line `281` distributional shift identity |
| `Papers/arxiv-2208.14987/MalliavinCalculus.lean` | Malliavin rules, Gaussian integration by parts (`Eqs. (2.1)–(2.2)`), $L^2(\mathbb{R})$ representation of quenched endpoint indicators, and `malliavinDeriv_kpzHeight` (`Eq. (2.4)`) |
| `Papers/arxiv-2208.14987/SlopeMalliavin.lean` | Malliavin pairing of `kpzSlope` (`Eq. (2.6)`), shift moment bounds, $L^2(P)$ regularity, initial Gaussian law (line `364`), and finite moments of `slopeJointLaw` / `slopeProductLaw` |
| `Papers/arxiv-2208.14987/TwoPointLemmas.lean` | **Lemma 1** (label `Variance`, `variance_kpzHeight_eq`) and **Lemma 2** (label `CrossFor`, `integral_inner_malliavinDeriv_kpzSlope_eq`, `integral_abs_inner_malliavinDeriv_kpzSlope_le`) |
| `Papers/arxiv-2208.14987/SteinWasserstein.lean` | Sharp 1D/2D Stein regularity bounds (Pimentel Lemma 8), $C^2$ Gaussian mollification on $\mathbb{R}^2$, and smooth Kantorovich–Rubinstein Wasserstein bound |
| `Papers/arxiv-2208.14987/MainTheorem.lean` | **Theorem 1(1)–(3)** (label `Main`), second-derivative density and Wasserstein formulas (lines `207`, `211`), cross-correlation Fubini symmetry (lines `222–223`), and Stein–Malliavin IBP identity (line `372`) |
| `Papers/arxiv-2208.14987/GaussianIsonormal.lean` | Product Gaussian space $(\mathbb{R}^{\mathbb{N}}, \gamma^{\otimes \mathbb{N}})$, `piLpIsonormal`, Cameron–Martin quasi-invariance, and `exists_isCameronMartinShift_lpReal` |
| `Papers/arxiv-2208.14987/HaarBasis.lean` | Explicit orthonormal Haar wavelet Hilbert basis `haarHilbertBasis` of $L^2(\mathbb{R})$ |
| `Papers/arxiv-2208.14987/HaarPaths.lean` | Oriented Haar antiderivatives and Borel–Cantelli shift-invariant full-measure subspace `GoodHaarDomain` |
| `Papers/arxiv-2208.14987/HaarWiener.lean` | Continuous linearly bounded Lévy–Ciesielski two-sided Brownian path `piTwoSidedWiener` |
| `Papers/arxiv-2208.14987/WienerBounds.lean` | Whole-line heat kernel exponential-moment bounds and Chernoff exponential integrability on `GoodHaarDomain` |
| `Papers/arxiv-2208.14987/WienerNonVacuity.lean` | Explicit nontrivial infinite-dimensional witness `exists_isSheGreenKernel_nontrivial` for `IsCameronMartinShift` and `IsSheGreenKernel` |
| `## Formalization Notes` | Compiled source discrepancy log (`None.`) |

## Main Source Results

| Source label (`KPZEqTwoPtV2.tex`) | Lean declaration (`Papers.arxiv_2208_14987`) |
|:--- |:--- |
| Eqs. `(1.2)–(1.5)` | `shePartition_pos`, `integral_quenchedDensity_eq_one`, `isProbabilityMeasure_annealedMeasure`, `annealedMeasure_map_neg`, `annealedMeasure_eq_map_add` |
| Eqs. `(2.1)–(2.2)`, `(2.4)` | `malliavinDeriv_isonormal`, `malliavinDeriv_twoSidedWiener`, `integral_mul_isonormal_eq_integral_inner_malliavinDeriv`, `malliavinDeriv_kpzHeight` |
| Eq. `(2.6)` (label `Fub`) | `inner_malliavinDeriv_kpzSlope_eq` |
| Lemma `1` (label `Variance`, lines `271–295`) | `identDistrib_kpzHeight_sub_zero`, `variance_kpzHeight_eq` |
| Lemma `2` (label `CrossFor`, lines `297–325`) | `integral_inner_malliavinDeriv_kpzSlope_eq`, `integral_abs_inner_malliavinDeriv_kpzSlope_le` |
| Theorem `1(1)` (label `Main`, line `228`) | `hasDerivAt_kpzScaling`, `deriv_kpzScaling` |
| Theorem `1(2)` (label `Main`, line `229`) | `integral_kpzSlope_mul_kpzSlope_zero` |
| Theorem `1(3)` (label `Main`, line `230`) | `wassersteinEDist_slopeJointLaw_slopeProductLaw_le` |
| Second-derivative formulas (lines `207`, `211`) | `hasDerivAt_deriv_kpzScaling`, `annealedDensity_eq_deriv_deriv_kpzScaling_div`, `wassersteinEDist_slopeJointLaw_slopeProductLaw_le_deriv_deriv_kpzScaling` |
| Cross-correlation symmetry & Stein IBP (lines `222–223`, `372`) | `integral_mul_crossCorrelation_eq`, `integral_steinTwoDimOp_slope_eq` |
| Standing assumption non-vacuity | `exists_isCameronMartinShift_lpReal`, `exists_isSheGreenKernel_nontrivial` |

# Formalization of arXiv:2212.09021v2 — *Landau-Bloch type theorem for elliptic and $K$-quasiregular harmonic mappings*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Vasudevarao Allu and Rohit Kumar, *Landau-Bloch type theorem for elliptic and $K$-quasiregular harmonic mappings* ([arXiv:2212.09021v2](https://arxiv.org/abs/2212.09021), published in *J. Math. Anal. Appl.* **535** (2024), 128215)
- **Source**: `main.tex` (`arXiv:2212.09021v2`)
- **Lean modules**: `Papers/arxiv_2212_09021/CoefficientBounds.lean`, `Papers/arxiv_2212_09021/LandauRadii.lean`, and `Papers/arxiv_2212_09021/LandauBloch.lean` (`Papers.arxiv_2212_09021.*`)
- **Upstream `PaperLib` foundations used**:
  - `PaperLib.Analysis.HarmonicMapping.Basic` (stretch moduli $\Lambda_f, \lambda_f$, canonical harmonic decomposition $f = h + \overline{g}$, schlicht disks `Complex.IsSchlichtDisk`)
  - `PaperLib.Analysis.HarmonicMapping.Elliptic` (`(K, K')`-elliptic, elliptic harmonic, $K$-quasiregular harmonic, and $K$-quasiconformal harmonic mappings; Chen--Ponnusamy characterization Lemma G)
  - `PaperLib.Analysis.HarmonicMapping.BoundaryDisc` & `PaperLib.Analysis.HarmonicMapping.Bloch` (boundary-distance ball inclusion and schlicht-disk bridges)
  - `PaperLib.Analysis.HarmonicMapping.PartykaSakan` (Partyka--Sakan boundary bi-Lipschitz theorem and Fourier--Poisson coefficient bridge, proved under standard Lean axioms)

## Source & Attribution

- **Title**: *Landau-Bloch type theorem for elliptic and $K$-quasiregular harmonic mappings*
- **Author(s)**: Vasudevarao Allu, Rohit Kumar
- **Copyright**: Copyright © 2022 Vasudevarao Allu, Rohit Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.09021 (`arXiv:2212.09021`, `arXiv:2212.09021v2`); DOI: https://doi.org/10.1016/j.jmaa.2024.128215; J. Math. Anal. Appl. 535 (2024), 128215
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

1. **Coefficient Estimates (`CoefficientBounds.lean`)**:
   - Proves Theorem 2.1 (`Papers.arxiv_2212_09021.norm_add_norm_coeff_le_of_isEllipticHarmonicOn`): for a $(K, K')$-elliptic harmonic mapping $f = h + \overline{g}$ on the open unit disk `Metric.ball (0 : ℂ) 1` with power series $h(z) = \sum_{n=1}^\infty a_n z^n$, $g(z) = \sum_{n=1}^\infty b_n z^n$, and minimal directional stretch $\lambda_f(z) \le \lambda$, circle-average Cauchy estimates combined with Chen--Ponnusamy's Lemma G yield $|a_n| + |b_n| \le (K\lambda + \sqrt{K'}) / n$ for every $n \ge 1$.
   - Specializes to $K$-quasiregular harmonic mappings (Corollary 2.4, `Papers.arxiv_2212_09021.norm_add_norm_coeff_le_of_isQuasiregularHarmonicOn`) and the conformal $K = 1$ case (`Papers.arxiv_2212_09021.norm_add_norm_coeff_le_of_isEllipticHarmonicOn_one_zero`, `Papers.arxiv_2212_09021.norm_add_norm_coeff_le_of_isQuasiregularHarmonicOn_one`).
   - Derives Theorem 2.8 (`Papers.arxiv_2212_09021.norm_coeff_le_of_isQuasiconformalHarmonicOn_ball`) for $K$-quasiconformal harmonic self-mappings of `Metric.ball (0 : ℂ) 1` via `Complex.norm_add_conj_series_coeffs_le_of_isQuasiconformalHarmonicOn_ball` (note that line 505 of `main.tex` informally writes "Theorem G" when citing Partyka--Sakan's Theorem F from line 429).
2. **Landau--Bloch Radius Functions (`LandauRadii.lean`)**:
   - Defines the explicit univalence radii $\rho_1(\lambda)$, $\rho(\lambda)$ and schlicht-disk radii $R_1(\lambda)$, $R(\lambda)$ (`Papers.arxiv_2212_09021.ellipticLandauRadius`, `Papers.arxiv_2212_09021.ellipticLandauSchlichtRadius`, `Papers.arxiv_2212_09021.quasiregularLandauRadius`, `Papers.arxiv_2212_09021.quasiregularLandauSchlichtRadius`, `Papers.arxiv_2212_09021.quasiregularJacobianOneLandauRadius`, `Papers.arxiv_2212_09021.quasiregularJacobianOneLandauSchlichtRadius`) and establishes their unfolding identities, positivity, unit-interval upper bounds, and $K' = 0$ reductions.
3. **Landau--Bloch Type Theorems (`LandauBloch.lean`)**:
   - Internally extracts the canonical decomposition $f = h + \overline{g}$ on `Metric.ball (0 : ℂ) 1` via `Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball` and Taylor series coefficients $a_n, b_n$ via `Complex.hasSum_taylorSeries_on_ball`, without leaking `{h, g, a, b}` decomposition binders into theorem signatures.
   - Proves Theorem 2.5 (`Papers.arxiv_2212_09021.landau_of_isEllipticHarmonicOn`) with sharp-series univalence radius $\rho_1 = (1 + K\lambda + \sqrt{K'})^{-1}$ and schlicht radius $R_1 = \rho_1 + (K\lambda + \sqrt{K'})(\rho_1 + \ln((K\lambda + \sqrt{K'})\rho_1)) > 0$, Corollary 2.6 (`Papers.arxiv_2212_09021.landau_of_isQuasiregularHarmonicOn`), and Theorem 2.7 (`Papers.arxiv_2212_09021.landau_of_isQuasiregularHarmonicOn_jacobian_one`) under Jacobian normalization $J_f(0) = 1$, establishing injectivity on the inner disk, coverage of the schlicht ball, and `Complex.IsSchlichtDisk f 0 R`.
   - Verifies joint intended-domain non-vacuity via explicit non-holomorphic harmonic mappings (`Papers.arxiv_2212_09021.ellipticHarmonic_coefficient_witness`, `Papers.arxiv_2212_09021.quasiconformalHarmonic_coefficient_witness`, `Papers.arxiv_2212_09021.ellipticHarmonic_landau_witness`, `Papers.arxiv_2212_09021.quasiregularJacobianOne_landau_witness`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 2, Thm. 2.1 (lines 449–458) | `CoefficientBounds.lean` | `Papers.arxiv_2212_09021.norm_add_norm_coeff_le_of_isEllipticHarmonicOn` |
| Sec. 2, `K = 1, K' = 0` Remark (line 459) | `CoefficientBounds.lean` | `Papers.arxiv_2212_09021.norm_add_norm_coeff_le_of_isEllipticHarmonicOn_one_zero`, `Papers.arxiv_2212_09021.norm_add_norm_coeff_le_of_isQuasiregularHarmonicOn_one` |
| Sec. 2, Cor. 2.4 (lines 462–473) | `CoefficientBounds.lean` | `Papers.arxiv_2212_09021.norm_add_norm_coeff_le_of_isQuasiregularHarmonicOn` |
| Sec. 2, Thm. 2.5 (lines 475–485) | `LandauRadii.lean`, `LandauBloch.lean` | `Papers.arxiv_2212_09021.ellipticLandauRadius`, `Papers.arxiv_2212_09021.ellipticLandauSchlichtRadius`, `Papers.arxiv_2212_09021.landau_of_isEllipticHarmonicOn` |
| Sec. 2, Cor. 2.6 (lines 487–497) | `LandauRadii.lean`, `LandauBloch.lean` | `Papers.arxiv_2212_09021.quasiregularLandauRadius`, `Papers.arxiv_2212_09021.quasiregularLandauSchlichtRadius`, `Papers.arxiv_2212_09021.landau_of_isQuasiregularHarmonicOn` |
| Sec. 2, Thm. 2.7 (lines 499–503) | `LandauRadii.lean`, `LandauBloch.lean` | `Papers.arxiv_2212_09021.quasiregularJacobianOneLandauRadius`, `Papers.arxiv_2212_09021.quasiregularJacobianOneLandauSchlichtRadius`, `Papers.arxiv_2212_09021.landau_of_isQuasiregularHarmonicOn_jacobian_one` |
| Sec. 2, Thm. 2.8 (lines 507–516) | `CoefficientBounds.lean` | `Papers.arxiv_2212_09021.norm_coeff_le_of_isQuasiconformalHarmonicOn_ball` |

## Formalization Notes

None.

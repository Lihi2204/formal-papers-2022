# Gromov–Hausdorff Distance Between Vertex Sets of Regular Polygons Inscribed in a Given Circle

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Talant Talipov, *Gromov–Hausdorff distance between vertex sets of regular polygons inscribed in a given circle*, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All Section 2 metric-geometry preliminaries and all Section 3 definitions, lemmas, propositions, and theorems from `main.tex` are formalized.

## Formalization Notes

All compiled Definition, Lemma, Proposition, and Theorem statements in `main.tex` (`arXiv:2210.09971v1`) hold as written. Two intermediate expressions occurring inside proofs in `main.tex` require side conditions or modified constants as noted below.

### 1. Ultrametric-quotient distance formula in the proof of Theorem 3.1 (`main.tex` line 181)

- **Source location**: `main.tex`, Section 3, proof of Theorem 3.1 ($2 \le n \le m$, line 181).
- **Note**: Line 181 writes
  $$d_{\mathrm{GH}}\bigl(\mathbf{U}(P_m), \mathbf{U}(P_n)\bigr) = \frac{1}{2}\max\Bigl\{\frac{2\pi}{m}, \frac{2\pi}{n} - \frac{2\pi}{m}\Bigr\}$$
  without excluding the diagonal case $n = m$. At $n = m$, the left-hand side is $d_{\mathrm{GH}}(\mathbf{U}(P_n), \mathbf{U}(P_n)) = 0$, whereas the right-hand side evaluates to $\frac{1}{2}\max\bigl\{\frac{2\pi}{n}, 0\bigr\} = \frac{\pi}{n} > 0$.
- **Lean counterexample**: `Papers.arxiv_2210_09971.ghDist_ultrametricQuotient_regularPolygon_self_ne` in `Papers/arxiv_2210_09971/PolygonDistances.lean` proves that for every $n \ge 2$,
  $$d_{\mathrm{GH}}\bigl(\mathbf{U}(P_n), \mathbf{U}(P_n)\bigr) \ne \frac{1}{2}\max\Bigl\{\frac{2\pi}{n}, \frac{2\pi}{n} - \frac{2\pi}{n}\Bigr\}.$$
- **Formalization**: The equality holds strictly under $2 \le n < m$, proved in `Papers.arxiv_2210_09971.ghDist_ultrametricQuotient_regularPolygon_of_lt` via Theorem 2.3 (which requires $n < m$ whenever $n = m$ would otherwise violate the partition-diameter calculation). The theorem statement $p_{n, m} = \pi / n - \pi / m$ itself remains true at $n = m$ directly because $p_{n, n} = 0 = \pi / n - \pi / n$ (`Papers.arxiv_2210_09971.polygonGHDist_of_dvd`).

### 2. Geodesic diameter of odd regular $m$-gons in the proof of Theorem 3.2 (`main.tex` lines 211 and 217)

- **Source location**: `main.tex`, Section 3, proof of the odd-$m$ case of Theorem 3.2 ($m \ge 3$ odd, lines 211 and 217).
- **Note**: Line 211 writes $\mathrm{diam}\, P_m = \pi - \frac{\pi}{2m}$, and line 217 asserts $\mathrm{diam}\, D \ge \pi - \frac{\pi}{2m}$ for every $2$-partition $D \in \mathcal{D}_2(P_m)$. Since an odd regular $m$-gon has $\frac{m - 1}{2}$ steps of arc length $\frac{2\pi}{m}$ between furthest vertices, its actual geodesic diameter is
  $$\mathrm{diam}\, P_m = \frac{m - 1}{2}\cdot\frac{2\pi}{m} = \pi - \frac{\pi}{m} < \pi - \frac{\pi}{2m}.$$
  Consequently, the trivial $2$-partition (or any $2$-partition of $P_m$, whose subsets have diameter at most $\mathrm{diam}\, P_m = \pi - \frac{\pi}{m}$) cannot satisfy $\mathrm{diam}\, D \ge \pi - \frac{\pi}{2m}$. At $m = 3$, $\mathrm{diam}\, P_3 = \frac{2\pi}{3} \ne \frac{5\pi}{6} = \pi - \frac{\pi}{2 \cdot 3}$.
- **Lean counterexample**: `Papers.arxiv_2210_09971.diam_regularPolygon_three_ne_pi_sub_pi_div_six` in `Papers/arxiv_2210_09971/CircleGeometry.lean` (and `Papers.arxiv_2210_09971.diam_regularPolygon_odd` for all odd $m \ge 3$).
- **Formalization**: The exact geodesic diameter for odd $m \ge 3$ is $\mathrm{diam}\, P_m = \pi - \frac{\pi}{m}$ (`diam_regularPolygon_odd`), and the sharp lower bound for every $2$-partition $D = \{X_1, X_2\}$ of $P_m$ is $\max(\mathrm{diam}\, X_1, \mathrm{diam}\, X_2) \ge \pi - \frac{\pi}{m}$ (`le_max_diam_of_cover_regularPolygon_odd`). Together with the explicit $2$-partition of diameter $\pi - \frac{\pi}{m}$, this yields $2 p_{2, m} = \pi - \frac{\pi}{m}$, recovering the stated theorem value $p_{2, m} = \frac{\pi}{2} - \frac{\pi}{2m}$ (`polygonGHDist_two_of_odd`).

## Source & Attribution

- **Title**: *Gromov–Hausdorff distance between vertex sets of regular polygons inscribed in a given circle*
- **Author(s)**: Talant Talipov
- **Copyright**: Copyright © 2022 Talant Talipov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09971 (`arXiv:2210.09971v1`); DOI: https://doi.org/10.3103/S0027132223030075; Moscow Univ. Math. Bull. 78, 130-135 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of the compiled LaTeX source `main.tex` (`arXiv:2210.09971v1`), covering Hausdorff and realization Gromov–Hausdorff distances, the Burago–Burago–Ivanov correspondence formula (Theorem 2.1), Mémoli's chain pseudo-ultrametric quotient $\mathbf{U}(X)$ and contraction inequality (Theorem 2.2), the Grigor'ev–Ivanov–Tuzhilin simplex distance theorem for arbitrary cardinals $2 \le m \le \#X$ (Theorem 2.3), the intrinsic geodesic unit circle $S^1$ and inscribed regular $n$-gons $P_n$, Lemma 3.1, Proposition 3.1 ($d_{\mathrm{GH}}(S^1, P_m) = \pi / m$ and $p_{m, m+1} = \pi / (m + 1)$), Theorem 3.1 ($p_{n, m} = \pi / n - \pi / m$ for $2 \le n \le m$ with $n \mid m$), and the full $2$-gon and $3$-gon distance theorems (Theorem 3.2 for $p_{2, m}$ with $m \ge 2$, and Theorem 3.3 for $p_{3, m}$ with $m \ge 3$).
- **Proof-step notes**: Every compiled Definition, Lemma, Proposition, and Theorem statement holds verbatim; two minor intermediate proof-step discrepancies in `main.tex` (lines 181, 211, and 217) are recorded with verified Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Source-to-Module Mapping

| Source section / statement | Description | Lean module & declarations |
|:--- |:--- |:--- |
| Section 2 (Theorem 2.1) | Hausdorff & realization GH distance, BBI correspondence theorem | `Papers/arxiv_2210_09971/Preliminaries.lean` (`realizationGHDist`, `realizationGHDist_eq_ghDist`, `ghDist_eq_half_sInf_distortion`) |
| Section 2 (Theorem 2.2) | Chain pseudo-ultrametric, quotient $\mathbf{U}(X)$, Mémoli contraction | `Papers/arxiv_2210_09971/Preliminaries.lean` (`ultrametricChainDist`, `UltrametricQuotient`, `ghDist_ultrametricQuotient_le`) |
| Section 2 (Theorem 2.3) | Metric simplexes $\lambda\Delta_m$, cardinal partitions, Grigor'ev–Ivanov–Tuzhilin formula | `Papers/arxiv_2210_09971/Preliminaries.lean` (`MetricSimplex`, `cardPartitions`, `two_mul_realizationGHDist_metricSimplex`, `two_mul_ghDist_metricSimplexOn_fin`) |
| Section 3 setup | Intrinsic geodesic unit circle $S^1$, inscribed $P_n$, cyclic distances & arc bounds | `Papers/arxiv_2210_09971/CircleGeometry.lean` (`RoundCircle`, `RegularPolygon`, `inscribedRegularPolygonIsometryEquiv`, `polygonGHDist`, `diam_regularPolygon_even`, `diam_regularPolygon_odd`) |
| Section 3 (Lemma 3.1) | Piecewise-linear cyclic shift Lipschitz bound | `Papers/arxiv_2210_09971/CircleGeometry.lean` (`abs_min_sub_min_add_le`, `abs_min_sub_min_div_le`, `abs_min_sub_min_div_le_Icc`) |
| Section 3 (Proposition 3.1) | Ultrametric quotients of $S^1$ & $P_m$, $d_{\mathrm{GH}}(S^1, P_m)$, $p_{m, m+1}$ | `Papers/arxiv_2210_09971/PolygonDistances.lean` (`ultrametricQuotientRoundCircleIsometryEquivPUnit`, `ghDist_roundCircle_regularPolygon`, `polygonGHDist_succ`) |
| Section 3 (Theorem 3.1) | Divisible regular polygons $p_{n, m} = \pi / n - \pi / m$ ($n \mid m$) | `Papers/arxiv_2210_09971/PolygonDistances.lean` (`ultrametricQuotientRegularPolygonIsometryEquiv`, `ghDist_ultrametricQuotient_regularPolygon_of_lt`, `polygonGHDist_of_dvd`) |
| Section 3 (Theorem 3.2) | Complete formula for $p_{2, m}$ ($m \ge 2$) | `Papers/arxiv_2210_09971/PolygonDistances.lean` (`polygonGHDist_two_of_even`, `polygonGHDist_two_of_odd`, `polygonGHDist_two`) |
| Section 3 (Theorem 3.3) | Complete formula for $p_{3, m}$ ($m \ge 3$) | `Papers/arxiv_2210_09971/PolygonDistances.lean` (`polygonGHDist_three_of_dvd`, `polygonGHDist_three_of_mod_eq_one`, `polygonGHDist_three_of_mod_eq_two`, `polygonGHDist_three`) |
| Verification benchmarks | Concrete non-degenerate evaluations | `Papers/arxiv_2210_09971/PolygonDistances.lean` (`polygonGHDist_two_three`, `polygonGHDist_two_four`, `polygonGHDist_three_five`, `polygonGHDist_three_six`, `polygonGHDist_four_twelve`) |

## Build & Verification

- Umbrella module: `Papers/arxiv_2210_09971.lean` (`Papers.arxiv_2210_09971`)
- Scoped build: `lake build`

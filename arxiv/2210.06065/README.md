# Matérn Cluster Process with Holes at the Cluster Centers (`arXiv:2210.06065v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical definitions, geometric intersection volume derivations,
conditional distance distributions, pushforward radial laws, contact distance distributions, and
probability generating functionals (PGFLs) in:

> Seyed Mohammad Azimi-Abarghouyi and Harpreet S. Dhillon,
> *Matérn Cluster Process with Holes at the Cluster Centers*,
> `arXiv:2210.06065v1` (2022).

## Source & Attribution

- **Title**: *Matern Cluster Process with Holes at the Cluster Centers*
- **Author(s)**: Seyed Mohammad Azimi-Abarghouyi, Harpreet S. Dhillon
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2210.06065 (`arXiv:2210.06065v1`); arXiv cs.IT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Empirical figures**: Numerical simulation curves in Figure 2 (`MCP-Hsimul.pdf`, Section IV-A) are not formalized as numerical plots; the 2D realization schematic in Figure 1 (`PPill.pdf`, Section II) and the geometric intersection region depicted in Figure 3 (`newPPappendix.jpg`, Appendix B) are formalized analytically in `Defs.lean`, `IntersectionVolume.lean`, and `PointProcessProperties.lean`.
- **Appendix B, Case 4 middle-branch normalization (`MCPHole_Arxiv.tex:526`, Eq. (32) in `arXiv:2210.06065v1`)**:
  - *Compiled statement*: For $\max\{r_0, \frac{R - r_0}{2}\} \le \|\mathbf{x}\| < \frac{R + r_0}{2}$ and $R - \|\mathbf{x}\| \le r < \|\mathbf{x}\| + r_0$, Eq. (32) writes $\mathbb{P}(d \le r) = \frac{\mathcal{V}_{\|\mathbf{x}\|}(r, R) - \mathcal{V}_{\|\mathbf{x}\|}(r, r_0)}{R^3 - r_0^3}$, omitting the spherical volume factor $\frac{4}{3}\pi$ in the denominator (which appears in Cases 2, 5, and 6 and was used when differentiating to obtain Theorem 2, Case 4, Eq. (7)).
  - *Counterexample & repair*: At $R = 3$, $r_0 = 1$, $\|\mathbf{x}\| = 1.9$, and $r = 2.8$ (strictly inside the Case 4 regime), the unnormalized ratio evaluates to $\frac{2239}{3705}\pi > 1$. `Papers.arxiv_2210_06065.mcphUpperCondCdf` in `Papers/arxiv-2210.06065/Defs.lean` uses the normalized denominator $\frac{4}{3}\pi(R^3 - r_0^3)$, `Papers.arxiv_2210_06065.appendixB_case4_unnormalized_gt_one` in `Papers/arxiv-2210.06065/DistanceDistributions.lean` verifies the counterexample under standard Lean axioms, and all downstream Theorem 2 and Section IV results are proved for the normalized CDF.
- **3D spherical Jacobian and radial-test-function restriction in spatial density and PGFL integrals (`MCPHole_Arxiv.tex:190-194` [Eq. (1)] and `413-416` [Eq. (24)] in `arXiv:2210.06065v1`)**:
  - *Compiled statement*: Eq. (1) writes $f_{\mathbf{Y}_1}(\mathbf{y}) = \frac{3\|\mathbf{y}\|^2}{R^3}$ for $\|\mathbf{y}\| \le R$ as the 3D spatial PDF of an offspring point in $\mathbb{R}^3$, and Eq. (24) integrates $v(\mathbf{y}) f_d(\|\mathbf{y}\| \mid \|\mathbf{z}\|)$ directly against 3D Lebesgue measure $\mathrm{d}\mathbf{y}$ over $\mathbb{R}^3$.
  - *Counterexamples & repair*:
    1. Both $\frac{3u^2}{R^3}$ and $f_d(u \mid \|\mathbf{z}\|)$ are one-dimensional radial distance PDFs normalized with respect to $\mathrm{d}u$ on $[0, \infty)$ rather than three-dimensional spatial densities with respect to $\mathrm{d}\mathbf{y} = 4\pi u^2\,\mathrm{d}u\,\mathrm{d}\sigma$. Integrating directly against 3D Lebesgue measure on $\mathbf{b}(\mathbf{o}, 1)$ at $R = 1$ yields $\int_{\mathbf{b}(\mathbf{o}, 1)} 3\|\mathbf{y}\|^2\,\mathrm{d}\mathbf{y} = \frac{12}{5}\pi \ne 1$, and evaluating Eq. (24) at $v(\mathbf{y}) \equiv 1$ yields $G(1) \ne 1$.
    2. Even after restoring the 3D spherical Jacobian $(4\pi\|\mathbf{y}\|^2)^{-1}$, substituting the marginal radial distance density $f_d(\|\mathbf{y}\| \mid \|\mathbf{z}\|)$ in Eq. (24) holds for radial test functions $v(\mathbf{y}) = v_{\mathrm{rad}}(\|\mathbf{y}\|)$, but fails for general non-radial measurable functions $v : \mathbb{R}^3 \to [0, 1]$ because $\mathbf{y} + \mathbf{z}$ is uniformly distributed on $\mathbf{b}(\mathbf{z}, R)$ rather than isotropic about $\mathbf{o}$ when $\mathbf{z} \ne \mathbf{o}$. At $v(\mathbf{y}) = \mathbf{1}_{\{y_0 > 0\}} + \frac{1}{2}\mathbf{1}_{\{y_0 \le 0\}}$, $\mathbf{z} = (10, 0, 0)$, and $R = 1$, the true 3D cluster expectation is $1$ whereas the isotropic radial-PDF integral evaluates to $\frac{3}{4} \ne 1$.
    3. `Papers.arxiv_2210_06065.mcpPgflClosedForm` and `Papers.arxiv_2210_06065.mcphUpperPgflClosedForm` in `Papers/arxiv-2210.06065/Defs.lean` integrate against the normalized 3D uniform spatial densities $(\frac{4}{3}\pi R^3)^{-1}\mathbf{1}_{\mathbf{b}(\mathbf{z}, R)}(\mathbf{y})$ and $(\frac{4}{3}\pi(R^3 - r_0^3))^{-1}\mathbf{1}_{\mathbf{b}(\mathbf{z}, R) \setminus \mathbf{b}(\mathbf{z}, r_0)}(\mathbf{y})$. In `Papers/arxiv-2210.06065/PointProcessProperties.lean`, `Papers.arxiv_2210_06065.tprodPts_pgfl_mcpProcessLaw_eq_mcpPgflClosedForm` and `Papers.arxiv_2210_06065.tprodPts_pgfl_mcphSelfHoleProcessLaw_eq_mcphUpperPgflClosedForm` prove the exact PGFL identities for all measurable $v : \mathbb{R}^3 \to [0, 1]$, `Papers.arxiv_2210_06065.mcpPgflClosedForm_one` and `Papers.arxiv_2210_06065.mcphUpperPgflClosedForm_one` verify $G(1) = 1$, and `Papers.arxiv_2210_06065.radial_pdf_without_jacobian_ne_one`, `Papers.arxiv_2210_06065.pgfl_without_jacobian_ne_one`, and `Papers.arxiv_2210_06065.pgfl_nonradial_counterexample` verify all three counterexamples under standard Lean axioms. In `Papers/arxiv-2210.06065/ContactAndPgfl.lean`, `Papers.arxiv_2210_06065.mcpPgflClosedForm_radial`, `Papers.arxiv_2210_06065.mcphUpperPgflClosedForm_radial`, `Papers.arxiv_2210_06065.tprodPts_pgfl_mcpProcessLaw_radial`, and `Papers.arxiv_2210_06065.tprodPts_pgfl_mcphSelfHoleProcessLaw_radial` establish the 1D radial-PDF PGFL forms whenever $v(\mathbf{y}) = v_{\mathrm{rad}}(\|\mathbf{y}\|)$.

## Module Map

| Module | Contents | Paper Reference |
| :--- | :--- | :--- |
| `Papers/arxiv-2210.06065.lean` | Top-level module re-exporting all formalization leaves | `arXiv:2210.06065v1` |
| `Papers/arxiv-2210.06065/Defs.lean` | 3D sphere-sphere intersection volume `sphereInterVol`, conditional CDFs/PDFs, closed-form PGF/CDF/PGFL expressions, and Cox-process kernels | Sections II–IV, Appendices A–B (`Eqs. (1)–(34)`) |
| `Papers/arxiv-2210.06065/IntersectionVolume.lean` | 3D Euclidean ball and ball-ball / ball-annulus intersection volumes via cylindrical solids of revolution | Appendices A & B (`Eqs. (25)–(34)`) |
| `Papers/arxiv-2210.06065/DistanceDistributions.lean` | Conditional radial distance PDFs, FTC CDF identities, probability normalization, and closed-form branch integrals | Theorems 1 & 2 (`Eqs. (2)–(9)`), Section IV-A (`Eqs. (13)–(21)`) |
| `Papers/arxiv-2210.06065/RadialLaw.lean` | Exact pushforward distance laws (`Measure.withDensity`) and radial expectation identities for 3D MCP and self-hole MCP-H | Theorems 1 & 2 (`Eqs. (2)–(9)`), Appendices A & B |
| `Papers/arxiv-2210.06065/PointProcessProperties.lean` | Directed Cox-process realization of 3D MCP, self-hole MCP-H, and exact thinned MCP-H, Laplace functionals, `PointConfig.tprodPts` PGFLs, and counterexamples | Section II, Section IV-A & IV-B (`Eqs. (23)–(24)`) |
| `Papers/arxiv-2210.06065/ContactAndPgfl.lean` | Unconditional contact distance CDFs, ball-count PGFs, exact MCP-H domination bounds, radial PGFL reductions, and non-vacuity witnesses | Section IV-A (`Definition 1`, `Eqs. (10)–(22)`) & IV-B (`Definition 2`, `Eqs. (23)–(24)`) |

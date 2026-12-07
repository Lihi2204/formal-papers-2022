# Mandelbrot Sets for Fixed Template Iterations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Mandelbrot sets for fixed template iterations*
- **Author(s)**: Mark Comerford, Anca Rădulescu, Kieran Cavanagh
- **Copyright**: Copyright © 2022 Mark Comerford, Anca Rădulescu, Kieran Cavanagh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.03605 (`arXiv:2206.03605v1`); arXiv `math.DS` (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Mark Comerford, Anca Rădulescu, and Kieran Cavanagh, *"Mandelbrot sets for fixed template iterations"* (`arXiv:2206.03605v1`).

Given $D \ge 1$ unicritical step maps $f_{c_i, d_i}(z) = z^{d_i} + c_i$ with $2 \le d_i \le d$ and a template sequence $s : \mathbb{N} \to \{0, \dots, D - 1\}$, non-autonomous iteration generates compositions $Q^{s, c, \mathrm{deg}}_{m, n} = f_{c_{s(n-1)}, \mathrm{deg}_{s(n-1)}} \circ \cdots \circ f_{c_{s(m)}, \mathrm{deg}_{s(m)}}$, iterated basins of infinity $\mathcal{A}^s_{\infty, m}$, iterated filled Julia sets $\mathcal{K}^s_m$, iterated Julia sets $\mathcal{J}^s_m = \partial \mathcal{K}^s_m$, and the fixed-template Mandelbrot set $\mathcal{M}^s \subseteq \mathbb{C}^D \times \{2, \dots, d\}^D$. The formalization establishes:

1. **Complete invariance and connectedness dichotomy** (Section 1, Lemmas 1.1 and 1.2): forward and backward invariance of $\mathcal{A}^s_{\infty, m}$, $\mathcal{K}^s_m$, and $\mathcal{J}^s_m$ under $Q^{s,c,\mathrm{deg}}_{m,n}$, closedness of $\mathcal{M}^s$, equivalence of six connectedness and critical-orbit criteria for $(c, \mathrm{deg}) \in \mathcal{M}^s$, and equality of $\mathbb{C} \setminus \mathcal{J}^s_m$ with the extended normality locus.
2. **Unboundedness vs. uniform boundedness and compactness** (Section 2, Lemmas 2.1 and 2.2): unboundedness of $\mathcal{M}^s$ when $s$ omits a template index, the uniform bound $\mathcal{K}^s_m \subseteq \overline{D}(0, 2)$ for $(c, \mathrm{deg}) \in \mathcal{M}^s$ (via the Riemann mapping theorem and Koebe's quarter theorem), and compactness of $\mathcal{M}^s$ inside $\overline{D}(0, 2)^D \times \{2, \dots, d\}^D$ whenever $s$ is full.
3. **Hausdorff upper semicontinuity and discontinuity** (Section 3, Theorems 3.1 and 3.2 and Lemma 3.3): convergence $\lim_{N \to \infty} d(\mathcal{M}^{s^N}, \mathcal{M}^s) = 0$ in the Hausdorff semidistance at every full template $s$, contrasted with failure of lower semicontinuity $d(\mathcal{M}^s, \mathcal{M}^{s^N}) \not\to 0$ (and hence failure of Hausdorff continuity $d_H(\mathcal{M}^s, \mathcal{M}^{s^N}) \not\to 0$) at $s = (0, 1, 1, \dots)$ for $D = d = 2$.

## Module Architecture

- [`Papers/arxiv_2206_03605.lean`](Papers/arxiv_2206_03605/Umbrella.lean): Root umbrella importing all five modules below.
- [`Papers/arxiv_2206_03605/Defs.lean`](Papers/arxiv_2206_03605/Defs.lean): Unicritical step polynomials/maps, finite template compositions `templateComp`, shift operator `templateShift`, `iteratedBasinInf`, `iteratedFilledJulia`, `iteratedJulia`, escape-radius and lower growth bounds, complete invariance (`complete_invariance`, Lemma 1.1), `fixedTemplateMandelbrot`, `IsFullTemplate`, `templateDist`, `limitTemplate`, and product-metric lemmas on $\mathbb{C}^D \times \{2, \dots, d\}^D$.
- [`Papers/arxiv_2206_03605/Perturbation.lean`](Papers/arxiv_2206_03605/Perturbation.lean): Real and complex fixed points $\alpha, \beta$ of $z^2 + c_1$ (`isAttractingFixedPt_alphaParam`, `isRepellingFixedPt_betaParam`), uniform perturbation stability of the basin of infinity (`exists_ball_subset_basinInf_of_le_real` and `exists_ball_subset_iteratedBasinInf_of_le_real`, Lemma 3.3), membership of $((\tfrac{1}{2} - \varepsilon_0, \tfrac{1}{4} - \varepsilon_1), (2, 2))$ in $\mathcal{M}^{(0,1,1,\dots)}$, and the asymmetric $(0, 1, \dots, 1, 0)$ escape trap.
- [`Papers/arxiv_2206_03605/Connectedness.lean`](Papers/arxiv_2206_03605/Connectedness.lean): Topological boundary connectedness equivalences (`isConnected_frontier_iff_of_isCompact_of_isConnected_compl`), connectedness dichotomy (`characterizing_fixedTemplateMandelbrot`, Lemma 1.2), and characterization of $\mathbb{C} \setminus \mathcal{J}^s_m$ as the extended normality locus (`compl_iteratedJulia_eq_extendedNormalLocus`).
- [`Papers/arxiv_2206_03605/Boundedness.lean`](Papers/arxiv_2206_03605/Boundedness.lean): Unboundedness of $\mathcal{M}^s$ for non-full templates (`not_isBounded_fixedTemplateMandelbrot_of_not_isFullTemplate`), uniform bound $\mathcal{K}^s_m \subseteq \overline{D}(0, 2)$ (`iteratedFilledJulia_subset_closedBall_two_of_mem_fixedTemplateMandelbrot`, Lemma 2.1), and compactness of $\mathcal{M}^s$ for full templates (`isCompact_fixedTemplateMandelbrot`, Lemma 2.2).
- [`Papers/arxiv_2206_03605/Semicontinuity.lean`](Papers/arxiv_2206_03605/Semicontinuity.lean): Hausdorff upper semicontinuity at full templates (`tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero`, Theorem 3.1), failure of lower semicontinuity and Hausdorff continuity at $s = (0, 1, 1, \dots)$ (`not_tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero_limitTemplate` and `not_tendsto_hausdorffDist_fixedTemplateMandelbrot_zero_limitTemplate`, Theorem 3.2), periodic approximation family (`periodicApproxTemplate`), isometric $\mathbb{C}^2$-slice identification (`quadFixedTemplateMandelbrot`, `hausdorffSemidist_fixedTemplateMandelbrot_two_eq`, `hausdorffDist_fixedTemplateMandelbrot_two_eq`, `tendsto_hausdorffSemidist_quadFixedTemplateMandelbrot_zero`), and unconditional non-degenerate joint witness (`exists_nondegenerate_fixedTemplateMandelbrot_and_semicontinuity_witness`).

## Paper-to-Lean Correspondence (`arXiv:2206.03605v1`)

| Source Reference (`main.tex`) | Mathematical Statement | Lean Declaration (`Papers.arxiv_2206_03605`) |
|:--- |:--- |:--- |
| Section 1, lines 56–70 | Unicritical step maps $f_{c_i, d_i}(z) = z^{d_i} + c_i$ and compositions $Q^{s, c, \mathrm{deg}}_{m, n}$ | `unicriticalStepMap`, `templateStepMap`, `templateComp` |
| Section 1, lines 74–90 | Shift $\sigma^{\circ m}(s)$, $\mathcal{A}^s_{\infty, m}$, $\mathcal{K}^s_m$, and $\mathcal{J}^s_m = \partial \mathcal{K}^s_m$ | `templateShift`, `iteratedBasinInf`, `iteratedFilledJulia`, `iteratedJulia` |
| Section 1, line 102 | Normality locus characterization $\mathbb{C} \setminus \mathcal{J}^s_m$ | `compl_iteratedJulia_eq_extendedNormalLocus` |
| Section 1, Lemma 1.1 (`completelyinvariant`) | Complete invariance of $\mathcal{A}^s_{\infty, m}$, $\mathcal{K}^s_m$, and $\mathcal{J}^s_m$ under $Q^{s,c,\mathrm{deg}}_{m,n}$ | `complete_invariance` |
| Section 1, lines 123–129 | Fixed-template Mandelbrot set $\mathcal{M}^s$ and its closedness | `fixedTemplateMandelbrot`, `isClosed_fixedTemplateMandelbrot` |
| Section 1, Lemma 1.2 (`CharacterizingM`) | Six equivalent connectedness and critical-orbit criteria for $(c, \mathrm{deg}) \in \mathcal{M}^s$ | `characterizing_fixedTemplateMandelbrot` |
| Section 2, line 161 | Full templates $s : \mathbb{N} \to \{0, \dots, D - 1\}$ | `IsFullTemplate` |
| Section 2, line 167 | Unboundedness of $\mathcal{M}^s$ when $s$ is not full | `not_isBounded_fixedTemplateMandelbrot_of_not_isFullTemplate` |
| Section 2, Lemma 2.1 (`boundedness1`) | $\mathcal{K}^s_m \subseteq \overline{D}(0, 2)$ for every $(c, \mathrm{deg}) \in \mathcal{M}^s$ and $m \ge 0$ | `iteratedFilledJulia_subset_closedBall_two_of_mem_fixedTemplateMandelbrot` |
| Section 2, Lemma 2.2 (`boundedness2`) | Compactness of $\mathcal{M}^s \subseteq \overline{D}(0, 2)^D \times \{2, \dots, d\}^D$ for full $s$ | `fixedTemplateMandelbrot_subset_closedDiscParamBox_two`, `isCompact_fixedTemplateMandelbrot` |
| Section 3, lines 211–227 | Template metric $\lVert s - \tilde{s} \rVert$, product metric, and Hausdorff semidistance | `templateDist`, `dist_param_eq`, `param_hausdorffDist_eq_max_hausdorffSemidist` |
| Section 3, Theorem 3.1 (`usc`) | $\lim_{N \to \infty} d(\mathcal{M}^{s^N}, \mathcal{M}^s) = 0$ for full templates $s$ | `tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero` |
| Section 3, Theorem 3.2 (`counterexample`) | $d(\mathcal{M}^s, \mathcal{M}^{s^N}) \not\to 0$ and $d_H(\mathcal{M}^s, \mathcal{M}^{s^N}) \not\to 0$ at $s = (0, 1, 1, \dots)$ | `not_tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero_limitTemplate`, `not_tendsto_hausdorffDist_fixedTemplateMandelbrot_zero_limitTemplate`, `periodicApproxTemplate`, `not_tendsto_hausdorffSemidist_periodicApproxTemplate_zero`, `not_tendsto_hausdorffDist_periodicApproxTemplate_zero` |
| Section 3, Remark (line 309) | Isometric $\mathbb{C}^2$-slice identification $\mathcal{M}^s = \mathcal{M}^s_{\mathbb{C}^2} \times \{(2, 2)\}$ | `quadFixedTemplateMandelbrot`, `fixedTemplateMandelbrot_two_eq_prod`, `hausdorffSemidist_fixedTemplateMandelbrot_two_eq`, `hausdorffDist_fixedTemplateMandelbrot_two_eq`, `tendsto_hausdorffSemidist_quadFixedTemplateMandelbrot_zero`, `not_tendsto_hausdorffSemidist_quadFixedTemplateMandelbrot_zero_limitTemplate`, `not_tendsto_hausdorffDist_quadFixedTemplateMandelbrot_zero_limitTemplate` |
| Section 3, Lemma 3.3 (`lemma_from_hell`) | Attracting/repelling fixed points $\alpha, \beta$ and uniform perturbation stability $D(x, \delta) \subseteq \tilde{\mathcal{A}}^s_\infty$ for $x \ge \beta + \sqrt{\varepsilon_1}$ | `isAttractingFixedPt_alphaParam`, `isRepellingFixedPt_betaParam`, `exists_ball_subset_basinInf_of_le_real`, `exists_ball_subset_iteratedBasinInf_of_le_real` |
| Non-vacuity witness | Simultaneous non-degenerate mixed-degree and semicontinuity witness | `exists_nondegenerate_fixedTemplateMandelbrot_and_semicontinuity_witness` |

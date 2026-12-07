# Approaching the Soundness Barrier: A Near Optimal Analysis of the Cube versus Cube Test

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Unconditional Lean 4 formalization of Dor Minzer and Kai Zheng, *"Approaching the Soundness Barrier: A Near Optimal Analysis of the Cube versus Cube Test"* (`arXiv:2211.09341`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, `native_decide`, or custom axioms.

## Source & Attribution

- **Title**: *Approaching the Soundness Barrier: A Near Optimal Analysis of the Cube versus Cube Test*
- **Author(s)**: Dor Minzer, Kai Zheng
- **Copyright**: Copyright © 2022 Dor Minzer, Kai Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.09341 (`arXiv:2211.09341v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The formalization builds on Mathlib (`MvPolynomial`, `AffineSubspace`, `SimpleGraph`, finite-dimensional linear algebra) and `Cslib.Code.reedMuller` (`Cslib.Foundations.CodingTheory.ReedMuller`), establishing every definition, lemma, and theorem of `main4.tex` in `namespace Papers.arxiv_2211_09341` and exporting them via `Papers/arxiv_2211_09341.lean`:

- `SubspaceCounting.lean`: $q$-numbers (`qNum`), `LinSubspace`, `AffSubspace`, exact cardinality formulas, and quotient/point-fiber equivalences.
- `BipartiteSampling.lean`: biregular bipartite graphs, second singular value (`secondSingularValue`), weighted and indicator edge sampling (`lm: edge sampling`), uniform blow-up invariance, and constant-codegree closed forms.
- `LineToGlobal.lean`: univariate/multivariate degree characterization via restrictions to all affine lines over arbitrary finite fields.
- `RubinfeldSudan.lean`: Rubinfeld–Sudan robust low-degree testing theorem (`thm:RSu`) over arbitrary and prime finite fields, with Frobenius counterexample over $\mathbb{F}_9$ to literal integer steps on non-prime fields.
- `Grassmann.lean`: Grassmann and affine Grassmann graphs, exact Rayleigh spectral bounds, repaired edge-expansion lemma (`lm: expansion`), and $2$-spread counterexample over $\mathbb{F}_3^4$.
- `InclusionGraphs.lean`: biregularity and strict singular-value bounds for all six subspace inclusion graphs $G_1, \dots, G_6$ (`lm: singular value`).
- `Defs.lean`: polynomial restrictions on affine subspaces, Schwartz–Zippel lemmas (on subspaces, on planes through a point, and off a line), subspace tables, agreement tests, excellence (`def: excellent`), and plurality functions.
- `MeasureBumps.lean`: second-moment cube sampling (`lem:var_analysis`) and measure bump-up bounds (`lm: bump up`).
- `LocalAgreement.lean`: repaired `lm: pxsig` via $G_2$ spectral transfer and local plurality agreement (`lm: local agree`).
- `PxsigCounterexample.lean`: counterexample to the literal formulation of `lm: pxsig` over $\mathbb{F}_2^6$.
- `LineSampling.lean`: bad-line fraction and line-interpolation failure probability bounds via $G_1$.
- `CloseToDegD.lean`: low-degree proximity of cube-supported functions (`lm: close to d`).
- `LocalPoly.lean`: local polynomial extraction (`lm: gxsigma close`, `lm: gxsigma`) and the $\mathcal{F}_{x,\sigma}/\mathcal{D}_{x,\sigma}$ decomposition.
- `DistD.lean`: uniform tuple distribution $\mathcal{D}$, symmetry involutions (`lm: D symmetry`), and exact marginals.
- `PassNonExcellent.lean`: pruning non-excellent tuples (`lm: pass nonexcellent`).
- `Pruning.lean`: pruning disagreeing tuples (`lm: pass dxsig`, `lm: pass fxsig`).
- `PairwiseConsistency.lean`: uneven-pair bound (`lm: uneven F`) and local polynomial consistency (`lm: equal g`).
- `MainTheorem.lean`: main soundness theorem (`th: main`) for both distinct-cube and independent-pair plane tests, plus a joint non-vacuity witness on a non-constant linear table.
- `RelatedTests.lean`: multi-step Grassmann inclusion contraction and repaired agreement-test comparison (`th: related tests`).
- `RelatedTestsCounterexample.lean`: affine-linear counterexample over $\mathbb{F}_3^6$ to the literal multiplicative lower bound of `th: related tests`.

## Main Results

All 23 compiled items in `main4.tex` are formalized under `namespace Papers.arxiv_2211_09341`:

| Source item (`main4.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem `th: related tests` (L187–192) | `related_tests`, `related_tests_literal_counterexample` | `RelatedTests.lean`, `RelatedTestsCounterexample.lean` |
| Theorem `th: main` (L195–197) | `cube_vs_cube_soundness`, `cube_vs_cube_soundness_indep`, `cube_vs_cube_soundness_nonvacuous` | `MainTheorem.lean` |
| Definition $\mathrm{Gras}(k, \ell)$ (L330–332) | `grassmannGraph` | `Grassmann.lean` |
| Definition $\mathrm{AffGras}(k, \ell)$ (L333–335) | `affineGrassmannGraph` | `Grassmann.lean` |
| Lemma `lm: expansion` (L347–353) | `grassmann_expansion`, `grassmann_expansion_literal_counterexample` | `Grassmann.lean` |
| Lemma `lm: edge sampling` (L374–378) | `bipartite_edge_sampling`, `bipartite_edge_sampling_weighted` | `BipartiteSampling.lean` |
| Lemma `lm: singular value` (L381–392) | `secondSingularValue_G1` – `secondSingularValue_G6` | `InclusionGraphs.lean` |
| Definition `def: excellent` (L401–410) | `IsExcellent`, `seqLineDisagreeProb`, `lineDisagreeProb` | `Defs.lean` |
| Lemma `lm: pxsig` (L422–424) | `pxsig_repair`, `pxsig_of_not_excellent`, `pxsig_literal_counterexample` | `LocalAgreement.lean`, `PxsigCounterexample.lean` |
| Definition $f_{x,\sigma}$ (L428–430) | `pluralityFun` | `Defs.lean` |
| Lemma `lm: local agree` (L434–440) | `local_agree`, `local_agree_of_nonempty` | `LocalAgreement.lean` |
| Theorem `thm:RSu` (L471–477) | `rubinfeld_sudan_general`, `rubinfeld_sudan_prime`, `rubinfeld_sudan_nonprime_counterexample` | `RubinfeldSudan.lean` |
| Lemma `lm: close to d` (L480–482) | `close_to_deg_d` | `CloseToDegD.lean` |
| Lemma `lm: gxsigma close` (L537–539) | `gxsigma_close` | `LocalPoly.lean` |
| Lemma `lm: gxsigma` (L546–548) | `gxsigma_exists`, `localPoly_spec`, `mu_disagreeCubes_le` | `LocalPoly.lean` |
| Lemma `lm: pass fxsig` (L601–605) | `pass_fxsig` | `Pruning.lean` |
| Lemma `lm: pass nonexcellent` (L611–615) | `pass_nonexcellent` | `PassNonExcellent.lean` |
| Lemma `lm: pass dxsig` (L656–660) | `pass_dxsig` | `Pruning.lean` |
| Lemma `lm: D symmetry` (L695–700) | `distD_symmetry` | `DistD.lean` |
| Lemma `lm: bump up` (L742–744) | `bump_up`, `bump_up_strict` | `MeasureBumps.lean` |
| Lemma `lem:var_analysis` (L748–754) | `var_analysis` | `MeasureBumps.lean` |
| Lemma `lm: uneven F` (L806–810) | `uneven_F` | `PairwiseConsistency.lean` |
| Lemma `lm: equal g` (L881–883) | `equal_g` | `PairwiseConsistency.lean` |

## Formalization Notes

During formalization of `arXiv:2211.09341` (`main4.tex`), four compiled statements required minor boundary or additive-error refinements to hold literally as stated; in each case the main proof goes through intact with the sharpened formulation, and we include both a compiling counterexample to the literal wording and the repaired theorem under standard Lean axioms:

1. **Lemma `lm: expansion` (`main4.tex:347–353`, `arXiv:2211.09341`)**: The literal lower bound $1 - \Phi(A) \ge \mu(A) - \frac{1}{q^{n-k+1} - 2}$ exceeds the actual spectral gap of the Grassmann graph $\mathrm{Gras}(k, k-1)$, whose smallest normalized eigenvalue is $-\frac{1}{q [n-k]_q} \approx -\frac{1}{q^{n-k}}$. Over $\mathbb{F}_3^4$ ($q = 3, n = 4, k = 2$), a $2$-spread $A$ of size $10$ is a coclique with $1 - \Phi(A) = 0$ and $\mu(A) = \frac{1}{13} > \frac{1}{25} = \frac{1}{q^{n-k+1} - 2}$ (`Papers.arxiv_2211_09341.grassmann_expansion_literal_counterexample`). The sharp spectral lower bound $1 - \Phi(A) \ge \mu(A) - \frac{1}{q [n-k]_q}$ (`Papers.arxiv_2211_09341.grassmann_expansion`) is proved unconditionally and suffices for every downstream step.
2. **Theorem `thm:RSu` (`main4.tex:471–477`, `arXiv:2211.09341`)**: The recalled Rubinfeld–Sudan statement tests integer-multiple neighborhoods $N_{y, h} = \{y + i(h - y) \mid 0 \le i \le d + 1\}$ over a general finite field $\mathbb{F}_q$ with $q$ large. Over a non-prime finite field such as $\mathbb{F}_9 = \mathrm{GaloisField}(3, 2)$ ($p = 3 > d + 1$ with $d = 1$), the Frobenius map $f(x) = x^3$ agrees with a degree-$\le 1$ polynomial on every integer-step neighborhood $N_{y, h}$ ($\delta = 0$) yet does not belong to $\mathrm{RM}_9(1, 1)$ (`Papers.arxiv_2211_09341.rubinfeld_sudan_nonprime_counterexample`). The literal integer-step statement holds over prime fields $\mathbb{F}_p$ with $d + 1 < p$ (`Papers.arxiv_2211_09341.rubinfeld_sudan_prime`), while over arbitrary finite fields $\mathbb{F}_q$ ($d < q - q/p$) replacing integer steps with distinct nonzero field elements $\beta : \mathrm{Fin}(d+1) \to \mathbb{F}_q^\times$ yields the unconditional theorem `Papers.arxiv_2211_09341.rubinfeld_sudan_general`, which is used directly in `CloseToDegD.lean`.
3. **Lemma `lm: pxsig` (`main4.tex:422–424`, `arXiv:2211.09341`)**: For a non-excellent pair $(x, \sigma)$ with $\mu_x(\mathcal{C}_{x,\sigma}) \ge \varepsilon / 5$, the paper asserts $\gamma \mu_x(\mathcal{C}_{x,\sigma}) \le p_{x,\sigma}$. Because $p_{x,\sigma}$ samples $C_2$ from all cubes containing $\ell$ whereas the excellence test samples $C_2$ from $\mathcal{C}_{x,\sigma}$ containing $\ell$, the local density of $\mathcal{C}_{x,\sigma}$ on disagreeing lines can fall below $\mu_x(\mathcal{C}_{x,\sigma})$. Over $\mathbb{F}_2^6$ ($n = 6, d = 1$), an explicit cube table gives a non-excellent pair $(x, \sigma)$ with $\mu_x(\mathcal{C}_{x,\sigma}) \ge \varepsilon / 5$ and $p_{x,\sigma} < \gamma \mu_x(\mathcal{C}_{x,\sigma})$ (`Papers.arxiv_2211_09341.pxsig_literal_counterexample`). Using the second singular value $\lambda(G_2) < 1/q$, we prove the repaired inequality $\mu_x(\mathcal{C}_{x,\sigma}) \cdot \Pr_{\text{seq}}[T(C_1)|_\ell \ne T(C_2)|_\ell] \le p_{x,\sigma} + 1/q$ (`Papers.arxiv_2211_09341.pxsig_repair`, `Papers.arxiv_2211_09341.pxsig_of_not_excellent`); the extra $1/q$ term is absorbed cleanly into the $\varepsilon / 20$ error budget of `pass_nonexcellent`.
4. **Theorem `th: related tests` (`main4.tex:187–192`, `arXiv:2211.09341`)**: The stated multiplicative lower bound $(1 - o(1)) \alpha_{k r k}(T) \le \alpha_{k r' k}(T)$ omits an additive $-d/q$ Schwartz–Zippel correction: for $F = \mathbb{F}_3, n = 6, k = 3, r = 0, r' = 2, d = 1$ (satisfying $2k \le n$), every table has $\alpha_{303}(T) \ge 1/3$ by Cauchy–Schwarz, whereas averaging over affine-linear cube tables yields a table $T$ with $\alpha_{323}(T) < \frac{1}{5} \alpha_{303}(T)$ (`Papers.arxiv_2211_09341.related_tests_literal_counterexample`). Moreover, the upper bound exponent $-(k - 2 r' + r + 1)$ becomes vacuous when $2 r' > k + r$ (e.g., $k = 3, r = 0, r' = 2$). Iterating `grassmann_downOp_sq_le` together with Schwartz–Zippel yields the sharp two-sided bound $\alpha_{k r k}(T) - d/q \le \alpha_{k r' k}(T) \le \alpha_{k r k}(T) + q^{-(k - r')}$ for all $0 \le r < r' < k < n$ (`Papers.arxiv_2211_09341.related_tests`).

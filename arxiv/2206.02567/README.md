# A Monotonous Intuitionistic Fuzzy TOPSIS Method under General Linear Orders via Admissible Distance Measures

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below cite the compiled source `TFS-2022-0555R2.tex`
of `arXiv:2206.02567v3`.

### 1. Monotonicity Step for Shen et al.'s Similarity Function (Section 4, lines 833–840)

- **Source statement**: In Section 4 (`TFS-2022-0555R2.tex:833–840`, `arXiv:2206.02567v3`), for an
  arbitrary fixed $\beta \in \tilde{\mathbb{I}}$, the prose asserts that
  $\mathcal{G}(\alpha) = 1 - d_{\mathrm{Sh}}(\alpha, \beta)$ satisfies condition (2) of
  Theorem 4.3 ($\alpha_1 \subset \alpha_2 \implies \mathcal{G}(\alpha_1) \le
  \mathcal{G}(\alpha_2)$) and invokes Theorem 4.3 to conclude that
  $\mathcal{G}$ is not injective.
- **Note**: For a fixed reference point $\beta$ that is not the maximum $\langle 1, 0
  \rangle$, the function $\alpha \mapsto 1 - d_{\mathrm{Sh}}(\alpha, \beta)$ is not nondecreasing
  with respect to Atanassov's partial order $\subset$. For example, when $\beta = \langle 0, 1
  \rangle = \bot$, one has $\bot \le \top = \langle 1, 0 \rangle$, whereas
  $\mathcal{G}(\bot) = 1 - d_{\mathrm{Sh}}(\bot, \bot) = 1 > 0 = 1 - d_{\mathrm{Sh}}(\top, \bot)
  = \mathcal{G}(\top)$.
- **Formal counterexample**: `Papers.arxiv_2206_02567.not_monotone_one_sub_distShen_bot` and
  `Papers.arxiv_2206_02567.not_monotone_one_sub_distShen` in
  `Papers/arxiv_2206_02567/ScoreNonexistence.lean`.
- **Amended proof of the conclusion**: The target conclusion—that $\alpha \mapsto
  d_{\mathrm{Sh}}(\alpha, \beta)$ is not injective for any fixed $\beta \in \tilde{\mathbb{I}}$,
  and more generally that no continuous distance measure distinguishes all pairs of IFVs from a
  fixed reference point—holds unconditionally without invoking monotonicity, because no continuous
  map $\tilde{\mathbb{I}} \to \mathbb{R}$ is injective
  (`Papers.arxiv_2206_02567.no_continuous_injective_real`,
  `Papers.arxiv_2206_02567.no_continuous_distance_separates_all`, and
  `Papers.arxiv_2206_02567.exists_ne_distShen_eq`).

### 2. Parameter $\lambda$ in Eq. (16) (Section 6, lines 1384–1409)

- **Source statement**: Eq. (16) (`TFS-2022-0555R2.tex:1384–1394`,
  `arXiv:2206.02567v3`) writes $\varrho_{A,B}^{(\lambda)}(\alpha, \beta)$ with the $\lambda = 1$
  coefficients $\frac{1}{2}(1 + \lvert \overline{A}(\alpha) - \overline{A}(\beta) \rvert)$ and
  $\frac{1}{2}\lvert \overline{B}(\alpha) - \overline{B}(\beta) \rvert$, and lines 1396–1409
  then state that specializing $A = K_{\gamma_1}$ and $B = K_{\gamma_2}$ yields Eq. (17), whose
  coefficients are $\frac{1}{1+\lambda}(1 + \lambda E_{\gamma_1})$ and
  $\frac{1}{1+\lambda} E_{\gamma_2}$.
- **Note**: For $\lambda > 1$, the literal right-hand side of Eq. (16)
  is independent of $\lambda$ and disagrees with Eq. (17). For instance, with
  $\gamma_1 = 1/2$, $\gamma_2 = 1$, $\lambda = 2$, $\alpha = \langle 0, 1 \rangle$, and
  $\beta = \langle 1/2, 1/2 \rangle$, the literal formula in Eq. (16) gives $3/4$, whereas
  Eq. (17) gives $2/3$.
- **Formal counterexample**: `Papers.arxiv_2206_02567.erratum_rho_equ_2_vs_3` in
  `Papers/arxiv_2206_02567/AdmissibleMetrics.lean`.
- **Amended formula**: Defining `Papers.arxiv_2206_02567.metricAgg` with coefficients
  $\frac{1}{1+\lambda}(1 + \lambda \lvert \overline{A}(\alpha) - \overline{A}(\beta) \rvert)$ and
  $\frac{1}{1+\lambda}\lvert \overline{B}(\alpha) - \overline{B}(\beta) \rvert$ agrees with
  Eq. (16) at $\lambda = 1$ and specializes identically to Eq. (17) for all $\lambda \ge 1$
  (`Papers.arxiv_2206_02567.metricAgg_linearAgg_eq`).

### 3. Unit-Distance Characterization in Theorem 6.2(2) for $\varrho_{A,B}^{(\lambda)}$ (Section 6, lines 1431–1439)

- **Source statement**: Theorem 6.2(2) (`TFS-2022-0555R2.tex:1431–1439`,
  `arXiv:2206.02567v3`) states that for $\lambda \ge 1$ and
  $\rho \in \{\varrho^{(\lambda)}, \tilde{\varrho}^{(\lambda)}, \varrho_{A,B}^{(\lambda)}\}$,
  $\rho(\alpha, \beta) = 1$ if and only if
  $(\alpha, \beta) \in \{(\langle 0, 1 \rangle, \langle 1, 0 \rangle),
  (\langle 1, 0 \rangle, \langle 0, 1 \rangle)\}$, where $A$ and $B$ satisfy the hypotheses of
  Proposition 2.1.
- **Note**: While Theorem 6.2(2) holds unconditionally for
  $\varrho^{(\lambda)}$ and $\tilde{\varrho}^{(\lambda)}$, it fails for $\varrho_{A,B}^{(\lambda)}$
  (under both the literal $\lambda = 1$ formula and the repaired $\lambda$-parametric formula)
  when $\overline{A}$ attains $0$ or $1$ outside $\{\bot, \top\}$. For example, $A = K_0$ and
  $B = K_1$ are continuous binary aggregation functions forming a separating pair on $[0, 1]^2$,
  yet $\overline{K_0}(\langle 0, 0 \rangle) = 0$ and $\overline{K_0}(\langle 1, 0 \rangle) = 1$,
  so $\varrho_{K_0, K_1}^{(\lambda)}(\langle 0, 0 \rangle, \langle 1, 0 \rangle) = 1$ for every
  $\lambda \ge 1$, even though $\langle 0, 0 \rangle \notin \{\langle 0, 1 \rangle,
  \langle 1, 0 \rangle\}$.
- **Formal counterexample**: `Papers.arxiv_2206_02567.erratum_thm_metric_1_part2_agg` in
  `Papers/arxiv_2206_02567/AdmissibleMetrics.lean`.
- **Formalized statement**: Unconditionally, $\varrho_{A,B}^{(\lambda)}(\alpha, \beta) = 1$ if and
  only if $(\overline{A}(\alpha) = 0 \land \overline{A}(\beta) = 1) \lor
  (\overline{A}(\alpha) = 1 \land \overline{A}(\beta) = 0)$
  (`Papers.arxiv_2206_02567.metricAgg_eq_one_iff_evalAgg`). Under the boundary-extremality
  hypothesis $(\forall x, \overline{A}(x) = 0 \iff x = \bot) \land
  (\forall x, \overline{A}(x) = 1 \iff x = \top)$—which for $A = K_{\gamma_1}$ is equivalent to
  $0 < \gamma_1 < 1$—the unit-distance characterization of Theorem 6.2(2) holds
  (`Papers.arxiv_2206_02567.metricAgg_eq_one_iff` and
  `Papers.arxiv_2206_02567.metricLinear_eq_one_iff`). Note that Parts (1), (3), (4), (5) of
  Theorem 6.2, the denominator positivity in Remark 4(1) (Section 6, lines 1531–1536, following
  Eq. (24); fourth remark overall, unlabeled in the TeX source), and the TOPSIS monotonicity theorem
  (Theorem 6.4) for $\varrho_{A,B}^{(\lambda)}$ all hold without this extra hypothesis.

## Source & Attribution

- **Title**: *A Monotonous Intuitionistic Fuzzy TOPSIS Method under General Linear Orders via Admissible Distance Measures*
- **Author(s)**: Xinxing Wu, Zhiyi Zhu, Chuan Chen, Guanrong Chen, Peide Liu
- **Copyright**: Copyright © 2022 Xinxing Wu, Zhiyi Zhu, Chuan Chen, Guanrong Chen, Peide Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.02567 (`arXiv:2206.02567v3`); DOI: https://doi.org/10.1109/TFUZZ.2022.3205435; arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, propositions, theorems, counterexamples,
and proposed-method numerical evaluations in Sections 2–7 of `arXiv:2206.02567v3`
(`TFS-2022-0555R2.tex`), built on shared intuitionistic fuzzy set
and binary aggregation carriers (`IntuitionisticFuzzy.AIFS`, `IntuitionisticFuzzy.IFV`,
`IntuitionisticFuzzy.IsAIFSSimilarity`, and `BinaryAggregation`). All declarations in
`Papers/arxiv_2206_02567/` live inside `namespace Papers.arxiv_2206_02567` and are proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
`sorry`s and no additional axioms.

Third-party comparative table entries cited from external papers in Tables 8 and 10
and the numerical sensitivity plots (Figures 1–2) are outside the scope of this formalization;
all five proposed TOPSIS metric configurations reported in Tables 8 and 10 are verified with exact
rational relative closeness degrees and strict rankings.

Three localized statement or proof discrepancies identified in `arXiv:2206.02567v3` are
documented in `## Formalization Notes` together with compiling counterexamples and repaired
theorems.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Results Formalized |
|:--- |:--- |:--- |
| Section 2 | `Papers.arxiv_2206_02567.Orders` | IF-admissible orders (`IsIFAdmissibleOrder`), Xu–Yager `leXY` (Definition 2.4), Zhang–Xu `zhangXuL` and `leZX` (Definition 2.5), aggregation-generated order `leAgg` (Proposition 2.1), linear family `linearAgg` ($K_\gamma$), pointwise orders (Definition 2.8), admissible similarity axioms (Definitions 2.7 and 2.9). |
| Section 2 Eqs. (2)–(11) & Section 3 | `Papers.arxiv_2206_02567.SimilarityDrawbacks` | Three-parameter normalized Hamming, Euclidean, and Minkowski distances and classical similarity formulas; counterexamples refuting `(S4)` for Szmidt's Euclidean similarity (Example 1), Xu's Minkowski similarity for every $\alpha > 1$ (Example 2), and Xu–Chen's modified Euclidean similarity (Example 3). |
| Section 4 | `Papers.arxiv_2206_02567.ScoreNonexistence` | Strict monotonicity (Theorem 4.2) and non-injectivity (Example 4, giving a counterexample to Theorem 4.1) of $S_{CK}$; nonexistence of continuous injective monotone score functions (Theorem 4.3) and continuous injections $\tilde{\mathbb{I}} \to \mathbb{R}$; non-injectivity of continuous distances; Shen et al. distance $d_{\mathrm{Sh}}$ and infinite equidistant locus (Example 5). |
| Section 5 | `Papers.arxiv_2206_02567.ClassicalTopsisLimitations` | Li (2014) IF TOPSIS and counterexamples to Atanassov monotonicity for IFV weights (Example 6) and positive normalized real weights (Example 7); Chen et al. (2016a) IF TOPSIS and counterexample to `leXY` monotonicity (Example 8). |
| Section 6 (metrics) | `Papers.arxiv_2206_02567.AdmissibleMetrics` | General lexicographic parametric metric `lexParamMetric`; concrete metrics `metricWu`, `metricXY`, `metricZX`, `metricAgg`, `metricLinear`; Theorems 6.1 and 6.2 (with formalization notes counterexamples and adjusted formulations); weighted admissible similarity measures on `AIFS`. |
| Section 6 (TOPSIS) | `Papers.arxiv_2206_02567.TopsisMonotonicity` | Proposed IF TOPSIS normalization, ideal points, similarities, and closeness degrees; nonzero denominator (Remark 4(1), lines 1531–1536); monotonicity theorems under `leXY` (Theorem 6.3), `leZX`, `leAgg`, `linearAgg` (Theorem 6.4), and Atanassov's order; exact continuation examples (Examples 9 and 10). |
| Section 7 | `Papers.arxiv_2206_02567.IllustrativeExamples` | Supplier selection (Example 11, Tables 7–8) and project manager selection (Example 12, Tables 9–10): exact ideal points, exact rational closeness degrees, and strict rankings for all five proposed TOPSIS metric configurations. |

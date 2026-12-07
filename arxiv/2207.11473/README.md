# New Characterizations of the Gamma Distribution via Independence of Two Statistics by Using Anosov's Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gwo Dong Lin and Jordan M. Stoyanov, *New Characterizations of the Gamma Distribution via Independence of Two Statistics by Using Anosov's Theorem* (`arXiv:2207.11473v1`, `arXiv:2207.11473v1`).

## Source & Attribution

- **Title**: *New Characterizations of the Gamma Distribution via Independence of Two Statistics by Using Anosov's Theorem*
- **Author(s)**: Gwo Dong Lin, Jordan M. Stoyanov
- **Copyright**: Copyright © 2022 Gwo Dong Lin, Jordan M. Stoyanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.11473 (`arXiv:2207.11473v1`, `arXiv:2207.11473v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All proofs in this formalization are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Introduction & Classical Result)**: Shape–scale Gamma laws (`ProbabilityTheory.IsGammaLaw`) and densities (`gammaDensity`, `IsGammaDensity`, `IsGammaDensityOnIoi`), Pitman–Marsaglia ratio independence, and the moment-free and smoothness-free Lukacs–Hwang–Hu characterization of Gamma distributions for sample size $n \ge 2$ via independence of the sample mean $\overline{X}_n$ and sample coefficient of variation $S_n / \overline{X}_n$.
- **Section 2 (Feasible Definite Statistics)**: The ordered zero-sum cone $\mathbf{A} \subset \mathbb{R}^n$ (`orderedZeroSumCone`), homogeneous feasible definite functions (`IsFeasibleDefinite`) and statistics (`feasibleStatistic`), homogeneity power reduction from degree $p > 0$ to degree $1$, and non-representability of the sample mean $\overline{X}_n$.
- **Section 3 (Theorem 1 & Corollaries 1–7)**:
  - **Theorem 1** (`theorem1`, `theorem1_isGammaDensityOnIoi`): for sample size $n \ge 3$ from a distribution $F$ with positive continuous density on $(0, \infty)$ and any degree-$1$ feasible definite function $U$, independence of $\overline{X}_n$ and $Z_n / \overline{X}_n$ holds if and only if $F$ is a Gamma distribution.
  - **Corollaries 1–7**: characterizations of the Gamma family via independence of $\overline{X}_n$ from normalized sample range $R_n / \overline{X}_n$ (Corollary 1), monotonic linear L-statistics (Corollary 2), weighted $L^p$ central deviations (Corollary 3), weighted pairwise absolute differences (Corollary 4), Gini's mean difference $G_n / \overline{X}_n$ (Corollary 5), positive-definite quadratic forms (Corollary 6), and bilinear power deviations (Corollary 7), together with their explicit algebraic specializations.
- **Section 4 (Anosov's Theorem, Ramifications & Auxiliary Lemmas)**:
  - Anosov's normal characterization theorem on the $(n - 2)$-dimensional torus $\Phi$ (`anosov_theorem`), Studentized-domain normal ramification (`theorem_A`), multiplicative Gamma ramification on $\mathbf{B}_{n-2}$ (`theorem_B`, `theorem_B_subtype`), and Remark 3's twice-differentiable ODE specialization and converse (`remark3_ode_of_contDiffOn`, `remark3_isGammaDensityOnIoi_of_ode`).
  - Compactness sandwich bounds and almost-sure positive bounds for $Z_n / S_n$ (`lemma1_ae_bounds`), exact evaluation of the normalization integral $I_{n-2} = \frac{2\pi^{(n-1)/2}}{n!\,\Gamma((n-1)/2)}$ (`lemma2_integral_studentizedDomain`), orthogonal Helmert contrast matrix and Studentized profile $\tilde{\lambda}(t)$ (`helmertMatrix`, `lambdaTilde`), Studentized order-statistic transformations $T_1^*$, $(T_1^*)^{-1}$, $T_2^*$, $(T_2^*)^{-1}$, exact bijections between the open chambers $\mathbf{D}_n^{*,\circ}$ and $\mathbf{R}_n^{*,\circ}$, and Jacobian change-of-variables formulas (`lintegral_orderedPosDomain_eq_lintegral_studentizedRange`, `integral_orderedPosDomain_eq_integral_studentizedRange`, Lemma 3).
- **Section 5 (Proof of Theorem 1)**: Full measure-theoretic necessity proof via order-statistic joint density, Lemma 3 change of variables, marginal joint density factorization on $(0, \infty) \times (0, v_0)$, $v \to 0^+$ limit for the sample-mean marginal density, construction of the normalized base distribution $G$ on $\mathbf{B}_{n-2}$, and reduction to Theorem B.
- **Section 6 (Two-Sample Smoothness-Free Results & Open Conjectures)**: Smoothness-free characterizations for $n = 2$ (`corollary1_fin_two_without_smoothness`, `corollary5_fin_two_without_smoothness`) and canonical open-conjecture predicates (`ProbabilityTheory.LinStoyanovRangeGammaConjecture`, `ProbabilityTheory.LinStoyanovGiniGammaConjecture`) for the smoothness-free $n \ge 3$ questions (Conjectures 1 and 2).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `ProbabilityTheory.LinStoyanovRangeGammaConjecture` (`PaperLib.Probability.Distributions.GammaCharacterization`) — Section 6, Conjecture 1 (`main.tex:748–752`). Used by: `Papers.arxiv_2207_11473.conjecture1_characterization_of_conjecture`.
  - `ProbabilityTheory.LinStoyanovGiniGammaConjecture` (`PaperLib.Probability.Distributions.GammaCharacterization`) — Section 6, Conjecture 2 (`main.tex:754–758`). Used by: `Papers.arxiv_2207_11473.conjecture2_characterization_of_conjecture`.

## Module Map

- `Papers/arxiv_2207_11473.lean`: Root umbrella module importing all paper components.
- `Papers/arxiv_2207_11473/AnosovRamifications.lean`: Density predicates, Anosov torus and Studentized domain, Anosov's theorem, Theorems A and B, and Remark 3 ODE analysis.
- `Papers/arxiv_2207_11473/FeasibleDefinite.lean`: Feasible definite functions/statistics, Lemma 1 bounds, and the seven base-function families.
- `Papers/arxiv_2207_11473/HelmertProfile.lean`: Orthogonal Helmert matrix, Studentized profile $\tilde{\lambda}(t)$, and monotonicity characterizations.
- `Papers/arxiv_2207_11473/StudentizedTransform.lean`: Studentized transformations $T_1^*, T_2^*$ and inverses, domains/ranges, interior bijections, and null boundary theorems.
- `Papers/arxiv_2207_11473/StudentizedJacobian.lean`: Fréchet derivatives, Jacobian determinants $|J_1^*|, |J_2^*|$, and Lemma 3 change of variables.
- `Papers/arxiv_2207_11473/StudentizedNormalization.lean`: Lemma 2 normalization integral $I_{n-2}$ and normalized base density $\tilde{g}$.
- `Papers/arxiv_2207_11473/MainCharacterization.lean`: Theorem 1, Corollaries 1–7, Section 6 results and conjecture formulations, and joint non-vacuity witnesses.
- `Papers/arxiv_2207_11473/Witnesses.lean`: Unconditional non-degenerate joint-hypothesis non-vacuity witnesses for Anosov's theorem, Theorems A and B, Remark 3, Corollaries 1–7, and the Section 6 two-sample characterizations.
- `PaperLib/Probability/Distributions/GammaCharacterization.lean`: Reusable library foundations for Gamma laws, sample range, Gini's mean difference (`sampleGiniMeanDiff`), Pitman–Marsaglia ratio independence, the Lukacs–Hwang–Hu theorem, and the Lin–Stoyanov open conjectures.

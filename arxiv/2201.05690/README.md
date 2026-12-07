# A Short Proof of Ledoit–Péché's RIE Formula for Covariance Matrices (`arXiv:2201.05690v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Florent Benaych-Georges, *"A short proof of Ledoit-Péché's RIE formula for covariance matrices"* (`arXiv:2201.05690v5`), inside `namespace Papers.arxiv_2201_05690`.

## Formalization Notes

Source paper: Florent Benaych-Georges, *A short proof of Ledoit-Péché's RIE formula for covariance matrices*, `arXiv:2201.05690v5` (submitted 2022-01-14, revised 2023-04-30, https://arxiv.org/abs/2201.05690).

The main result of the paper (Theorem 1.1 and Equation (5)) and all appendix results (Stieltjes inversion in Equation (10), Stein's formula in Proposition 2.1 and Corollary 2.2, and Gaussian Poincaré / Lipschitz concentration in Proposition 2.3) hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). During formalization, two minor statement discrepancies in auxiliary formulas of `arXiv:2201.05690v5` were identified and accompanied by machine-checked counterexamples and adjusted formulations.

### 1. Stieltjes-Ratio Formula at Repeated Empirical Eigenvalues (Section 1, Equation (4))

- **Compiled statement (`arXiv:2201.05690v5`, Section 1, Equation (4))**:
  For an orthonormal eigenbasis $\mathbf{u}_1, \dots, \mathbf{u}_n$ of the empirical covariance matrix $\mathbf{E}$ with eigenvalues $\lambda_1, \dots, \lambda_n$ and $\hat{\lambda}_k := \mathbf{u}_k' \Sigma \mathbf{u}_k$, the paper states that for any $\varepsilon > 0$ such that $[\lambda_k - \varepsilon, \lambda_k + \varepsilon] \cap \{\lambda_1, \dots, \lambda_n\} = \{\lambda_k\}$,
  $$\hat{\lambda}_k = \lim_{\eta \to 0} \frac{\int_{\lambda_k - \varepsilon}^{\lambda_k + \varepsilon} \operatorname{Im} L(x + \mathrm{i}\eta)\,\mathrm{d}x}{\int_{\lambda_k - \varepsilon}^{\lambda_k + \varepsilon} \operatorname{Im} G(x + \mathrm{i}\eta)\,\mathrm{d}x}.$$
- **Note**:
  The set-equality hypothesis $[\lambda_k - \varepsilon, \lambda_k + \varepsilon] \cap \{\lambda_1, \dots, \lambda_n\} = \{\lambda_k\}$ isolates the *value* $\lambda_k$ from distinct eigenvalues, but allows $\lambda_k$ itself to have multiplicity $m_k = \#\{j \in \{1,\dots,n\} : \lambda_j = \lambda_k\} \ge 2$ (for instance at the null eigenvalue $\lambda_k = 0$ whenever $T < n$, or at any degenerate positive sample eigenvalue when $T \ge n$). Both the Radon–Nikodym derivative of $\sum_{j=1}^n (\mathbf{u}_j' \Sigma \mathbf{u}_j)\,\delta_{\lambda_j}$ with respect to $\sum_{j=1}^n \delta_{\lambda_j}$ at $\lambda_k$ and the Stieltjes ratio limit depend only on $\mathbf{E}$ and $\Sigma$, and evaluate to the eigenspace average
  $$\frac{1}{\#\{j : \lambda_j = \lambda_k\}} \sum_{j : \lambda_j = \lambda_k} \mathbf{u}_j' \Sigma \mathbf{u}_j,$$
  which differs from $\hat{\lambda}_k = \mathbf{u}_k' \Sigma \mathbf{u}_k$ whenever $\Sigma$ is non-isotropic on the $\lambda_k$-eigenspace of $\mathbf{E}$.
- **Counterexamples on genuine carriers (`Papers/arxiv_2201_05690/ErrataWitnesses.lean`)**:
  - `Papers.arxiv_2201_05690.stieltjes_ratio_counterexample_repeated_eigenvalue`: for $n = 3$, $T = 1$, strictly positive-definite $\Sigma = \mathrm{diag}(1, 2, 3)$, and $\mathbf{E} = \mathrm{diag}(1, 0, 0)$, the eigenvalue $\lambda_2 = \lambda_3 = 0$ satisfies $[\lambda_2 - \tfrac{1}{2}, \lambda_2 + \tfrac{1}{2}] \cap \{1, 0\} = \{0\}$, yet the Stieltjes ratio converges to $\tfrac{5}{2} \ne 2 = \mathbf{u}_2' \Sigma \mathbf{u}_2$.
  - `Papers.arxiv_2201_05690.stieltjes_ratio_counterexample_nonsingular_sampleCovariance`: for $n = 2$, $T = 2$, strictly positive-definite $\Sigma = \mathrm{diag}(2, 1)$, and strictly positive-definite $\mathbf{E} = \tfrac{1}{2} I_2$, the Stieltjes ratio at $\lambda_1 = \tfrac{1}{2}$ with $\varepsilon = \tfrac{1}{2}$ converges to $\tfrac{3}{2} \ne 2 = \mathbf{u}_1' \Sigma \mathbf{u}_1$.
- **Formalized repairs (`Papers/arxiv_2201_05690/OptimalRIE.lean`, `Papers/arxiv_2201_05690/DenominatorAndSpectralBridge.lean`)**:
  - General multiplicity formula (valid without extra assumptions): `Papers.arxiv_2201_05690.tendsto_intervalIntegral_im_empWeightedL_div_empStieltjesG` and `Papers.arxiv_2201_05690.rnDeriv_empWeightedMeasure_apply`.
  - Simple-eigenvalue specialization ($\forall j,\, \lambda_j = \lambda_k \Rightarrow j = k$, recovering $\hat{\lambda}_k$ literally): `Papers.arxiv_2201_05690.tendsto_intervalIntegral_im_empWeightedL_div_empStieltjesG_of_simple` and `Papers.arxiv_2201_05690.rnDeriv_empWeightedMeasure_apply_of_simple`.

### 2. Vanishing Aspect Ratio $q = n / T \to 0$ in Lemma 1.4 (Section 1)

- **Compiled statement (`arXiv:2201.05690v5`, Section 1, Lemma 1.4)**:
  As $n, T \to \infty$ in such a way that $q = n / T$ stays bounded above and $\|\Sigma\|$ stays bounded above, there exists $C > 0$ such that with probability tending to $1$,
  $$\|\mathbf{E}\| \le q\,\|\Sigma\|\,C \qquad \text{and} \qquad \operatorname{Tr}\mathbf{E} \ge \operatorname{Tr}\Sigma / C.$$
- **Note**:
  The proof bounds $T \|\mathbf{E}\| = \|\Sigma^{1/2} \mathbf{Y}\mathbf{Y}' \Sigma^{1/2}\| \le \|\Sigma\| \cdot C_0 (n + T)$, which divides by $T$ to give $\|\mathbf{E}\| \le C_0 (q + 1) \|\Sigma\|$ rather than $q \|\Sigma\| C$. Assuming only that $q = n / T$ is bounded *above* permits $q = n / T \to 0$ as $n, T \to \infty$ (for example $T = n^2$ with $\Sigma = I_n$), in which case $\|\mathbf{E}\| \to \|\Sigma\| = 1$ in probability while $q \|\Sigma\| C = (n / T) C \to 0$ for every fixed $C > 0$. In the proof of Theorem 1.1, $\|\mathbf{E}\|$ appears only in the denominator $2x^2 + 2\|\mathbf{E}\|^2 + \eta^2$ of Equation (8) under an upper bound $q \le B_q$, where $(q + 1)\|\Sigma\| C \le (B_q + 1) B_\Sigma C$ suffices unconditionally, so Theorem 1.1 itself requires no additional assumption on $q$ from below.
- **Counterexample on genuine carriers (`Papers/arxiv_2201_05690/ErrataWitnesses.lean`, `Papers/arxiv_2201_05690/OperatorNormAndTrace.lean`)**:
  - `Papers.arxiv_2201_05690.sampleCovariance_opNorm_ratio_counterexample` (and `Papers.arxiv_2201_05690.not_exists_const_opNorm_sampleCovariance_le_ratio_when_vanishing`): with $n_k = k + 1$, $T_k = (k + 1)^2$, and strictly positive-definite $\Sigma_k = I_{n_k}$, all hypotheses of Lemma 1.4 hold ($n_k, T_k \to \infty$, $n_k / T_k \le 1$, $\|\Sigma_k\| \le 1$), yet no constant $C > 0$ satisfies $\mathbb{P}(\|\mathbf{E}_k\| \le (n_k / T_k)\|\Sigma_k\| C \;\wedge\; \operatorname{Tr}\mathbf{E}_k \ge \operatorname{Tr}\Sigma_k / C) \to 1$.
- **Formalized repairs (`Papers/arxiv_2201_05690/OperatorNormAndTrace.lean`)**:
  - Universal $(q + 1)$ bound (valid for all $n, T \to \infty$, used in the proof of Theorem 1.1): `Papers.arxiv_2201_05690.tendsto_prob_opNorm_and_trace_sampleCovariance`.
  - Literal $q \|\Sigma\| C$ bound under a positive lower bound $0 < c_q \le n / T$: `Papers.arxiv_2201_05690.tendsto_prob_opNorm_and_trace_sampleCovariance_of_ratio_pos`.

## Source & Attribution

- **Title**: *A short proof of Ledoit-Péché's RIE formula for covariance matrices*
- **Author(s)**: Florent Benaych-Georges
- **Copyright**: Copyright © 2022 Florent Benaych-Georges (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.05690 (`arXiv:2201.05690v5`, submitted 2022-01-14, revised 2023-04-30); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, remarks, appendix propositions/corollaries, and the main theorem of `arXiv:2201.05690v5` are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms, megatheorems, or open-conjecture hypotheses.

Two minor statement discrepancies in auxiliary formulas of `arXiv:2201.05690v5` — the multiplicity averaging in the finite-sample Stieltjes-ratio formula (Equation (4)) at repeated empirical eigenvalues, and the vanishing-aspect-ratio regime $q = n / T \to 0$ in Lemma 1.4 — are documented with machine-checked counterexamples and amended statements in `## Formalization Notes` and [`ErrataWitnesses.lean`](Papers/arxiv_2201_05690/ErrataWitnesses.lean). Neither discrepancy affects Theorem 1.1.

## Module Map

- [`Papers/arxiv_2201_05690.lean`](Papers/arxiv_2201_05690/): Umbrella module re-exporting all paper modules.
- [`OptimalRIE.lean`](Papers/arxiv_2201_05690/OptimalRIE.lean): Frobenius norm (Equation (2)), orthogonal conjugation invariance, eigenbasis estimators, finite-sample optimal RIE minimization (Equations (1) and (3)), empirical resolvent $\mathbf{G}(z) = (z I_n - \mathbf{E})^{-1}$, normalized traces $G(z)$ and $L(z)$, and Stieltjes-ratio limits (Equation (4)).
- [`StieltjesInversion.lean`](Papers/arxiv_2201_05690/StieltjesInversion.lean): Signed-measure Stieltjes transform $g_\mu(z)$ (Equation (9)) and weak / continuity-interval Stieltjes inversion (Equation (10)).
- [`GaussianStein.lean`](Papers/arxiv_2201_05690/GaussianStein.lean): Multivariate Gaussian Stein integration-by-parts formula (Proposition 2.1) and quadratic matrix corollary (Corollary 2.2, Equation (11), real and complex).
- [`GaussianConcentration.lean`](Papers/arxiv_2201_05690/GaussianConcentration.lean): Gaussian Poincaré inequality (Equation (12), real and complex) and Lipschitz sub-Gaussian tail concentration (Equation (13), Proposition 2.3).
- [`OperatorNormAndTrace.lean`](Papers/arxiv_2201_05690/OperatorNormAndTrace.lean): Gaussian matrix law reduction $\mathbf{X} \stackrel{d}{=} \Sigma^{1/2}\mathbf{Y}$, universal Wishart operator-norm tail bound, sample-covariance trace mean and variance bounds, and both amended forms of Lemma 1.4.
- [`ResolventBoundAndDerivative.lean`](Papers/arxiv_2201_05690/ResolventBoundAndDerivative.lean): Positive-semidefinite trace inequality $|\operatorname{Tr}(AB)| \le \|A\|\operatorname{Tr}(B)$ (`[FloRomain1, Lem. B.2]`), auxiliary trace $H(z) = T^{-1}\operatorname{Tr}(\mathbf{G}(z)\mathbf{E}) = z G(z) - q$, deterministic norm bounds, and full/columnwise Fréchet derivatives of the sample-covariance resolvent (Section 1, proof of Theorem 1.1).
- [`ResolventMasterEquation.lean`](Papers/arxiv_2201_05690/ResolventMasterEquation.lean): Exact Gaussian Stein expectation identity for $\mathbb{E}\operatorname{Tr}(\mathbf{G}\mathbf{E})$ and $\mathbb{E}[H(z)]$ (Section 1, proof of Theorem 1.1) together with the quantitative $O(T^{-2})$ Stein bias bound.
- [`ResolventConcentration.lean`](Papers/arxiv_2201_05690/ResolventConcentration.lean): Complex Gaussian Poincaré $L^2$ concentration bounds for $L(z)$, $G(z)$, and $H(z)$ (Section 1, proof of Theorem 1.1).
- [`DenominatorAndSpectralBridge.lean`](Papers/arxiv_2201_05690/DenominatorAndSpectralBridge.lean): Empirical spectral measures, Stieltjes-transform identification, and Radon–Nikodym density (Section 1, Equation (4)); imaginary-part lower bound (Equation (8)) and high-probability RIE denominator bound $|1 - q + z G(z)| > c$; and Remark 1.2 cleaned-eigenvalue formula (Equation (6)).
- [`MainTheorem.lean`](Papers/arxiv_2201_05690/MainTheorem.lean): Master resolvent equation $H(z) = L(z) + L(z) H(z) + o_{\mathbb{P}}(1)$ (Equation (7)), main Ledoit–Péché RIE theorem $L(z) = 1 - (1 - q + z G(z))^{-1} + o_{\mathbb{P}}(1)$ (Theorem 1.1, Equation (5)), single-space `TendstoInMeasure` corollary, Remark 1.3 scale-invariance and eigenvalue-mean order generalization, and intended-domain non-vacuity witness.
- [`ErrataWitnesses.lean`](Papers/arxiv_2201_05690/ErrataWitnesses.lean): Counterexamples on genuine carriers for Equation (4) (at repeated eigenvalues) and Lemma 1.4 (when $q = n / T \to 0$).
- `## Formalization Notes`: Detailed mathematical discussion of the two auxiliary statement discrepancies and their formalized repairs.

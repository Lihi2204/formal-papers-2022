# Low Probability States, Data Statistics, and Entropy Estimation (`arXiv:2207.00962v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies were identified in `PRE.tex`
(`arXiv:2207.00962v1`) and verified in `Papers/arxiv-2207.00962/SourceErrata.lean`:

1. **Upper product limit in the marginal evidence (`PRE.tex`, Section 2.3, Eq. (17), line 223)**
   - *Source text*: prints $\prod_{l=1}^{K_1} (\alpha + l d)$ in the numerator of $p(\mathbf{n} \mid \alpha, d)$.
   - *Mathematical issue*: the Pitman–Yor exchangeable partition probability function has $K_1 - 1$ rising-factorial factors $l = 1, \dots, K_1 - 1$, as correctly used in Appendix A.1 (Eq. (27), line 361: $\sum_{l=1}^{K_1-1} \log(\alpha + l d)$).
   - *Counterexample and repair*: `evidence_upper_limit_counterexample` shows that at $N = 1, K_1 = 1, n_1 = 1, \alpha = 1, d = 1/2$, the printed formula evaluates to $3/2 \ne 1 = p_{1/2, 1}(\{1\})$, while `evidence_upper_limit_repair` verifies the exact EPPF identity with the upper limit $K_1 - 1$.

2. **Omitted $(K_1 - 1)\log d$ term in the Section 3 log-likelihood (`PRE.tex`, Section 3, Eq. (18), lines 237–239)**
   - *Source text*: rewrites $\sum_{l=1}^{K_1-1} \log(\alpha + l d)$ as $\log\Gamma(\alpha/d + K_1) - \log\Gamma(\alpha/d + 1)$ without the additive term $(K_1 - 1)\log d$.
   - *Mathematical issue*: Appendix A.1 (Eq. (28), lines 369–373) and Eq. (20) (line 251) correctly retain $(K_1 - 1)\log d$, whereas Eq. (18) omits it.
   - *Counterexample and repair*: `logLikelihood_missing_log_d_counterexample` shows that at $K_1 = 2, \alpha = 1, d = 1/2$, $\log\Gamma(\alpha/d + K_1) - \log\Gamma(\alpha/d + 1) = \log 3 \ne \log(3/2) = \sum_{l=1}^{K_1-1} \log(\alpha + l d)$, and `logLikelihood_missing_log_d_repair` restores $(K_1 - 1)\log d$.

## Source & Attribution

- **Title**: *Low probability states, data statistics, and entropy estimation*
- **Author(s)**: Damián G. Hernández, Ahmed Roman, Ilya Nemenman
- **Copyright**: Copyright © 2022 Damián G. Hernández, Ahmed Roman, Ilya Nemenman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.00962 (`arXiv:2207.00962v1`); DOI: https://doi.org/10.1103/PhysRevE.108.014101; arXiv physics.data-an (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization covers the analytical derivations and mathematical bounds of Hernández, Roman, and Nemenman (`arXiv:2207.00962v1`, `PRE.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or custom megatheorems.

**Scope boundaries**: Empirical simulations, synthetic distribution sampling (`Fig. 2`), numerical BIC phase-diagram plots (`Fig. 3`), and numerical evaluation of the Archer–Pillow mixing prior `p(γ) = exp(-10/(1-γ))` / `exp(-7γ/100)` (`Fig. 4`) are computational/numerical observations in the source preprint and are outside the formal theorem scope; the formalization establishes the exact combinatorial, special-function, non-asymptotic approximation, limit, and affine-linearity theorems underlying them.

## Module Map

- [`Papers/arxiv-2207.00962.lean`](Papers/arxiv_2207_00962/Umbrella.lean): root umbrella module exporting the formalization under `Papers.arxiv_2207_00962`.
- [`OccupancyStats.lean`](Papers/arxiv_2207_00962/OccupancyStats.lean): empirical frequency PMF $\hat{q}_x = n_x / N$, ML Shannon entropy estimator $S_0$, occupancy thresholds $K_m$, maximum occupancy $m_f$, total coincidences $\Delta = N - K_1$, dispersion statistics $Q_j$ and $Q_{\max} = (\Delta - K_2) / 2$, summation-by-parts identity (Eq. (19)), and sharp combinatorial phase-diagram bounds (`0 ≤ Δ/N ≤ 1`, `0 ≤ K₂/K₁ ≤ 1`, `K₂ ≤ Δ`, and `Q₁ ≤ Q_{\max}`).
- [`LikelihoodApprox.lean`](Papers/arxiv_2207_00962/LikelihoodApprox.lean): Pitman–Yor marginal log-likelihood $\mathcal{L}(\mathbf{n} \mid \alpha, d)$ (Eq. (27)), exact exponential identity with `pitmanYorEPPF`, Gamma-ratio identity (Eq. (28)), coincidence decomposition via $K_2 \log(1 - d) + Q(d)$ (Eqs. (29), (30), (20), (33)), full power-series expansion $Q(0) - Q(d) = \sum_{j=1}^\infty Q_j d^j / j$ (Eq. (31)), non-asymptotic remainder bound $0 \le Q(0) - Q_1 d - Q(d) \le \frac{d^2}{2 - d} Q_2$, and the Dirichlet Process $d \to 0^+$ limit.
- [`EntropyApprox.lean`](Papers/arxiv_2207_00962/EntropyApprox.lean): rigorous digamma and trigamma bounds (`abs_mul_log_sub_digamma_le`, `inv_le_polygamma_one_le_inv_sub_one`, `abs_digamma_sub_taylor_le`), coincidence expansion of $N(S_0 - \log N)$ (Eqs. (34), (36)), exact and approximate Pitman–Yor posterior mean entropies $\langle S \mid \mathbf{n}, \alpha, d \rangle$ and $\langle S \mid \mathcal{K}, \alpha, d \rangle_a$ (Eqs. (13), (22), (37)–(41)), non-asymptotic error bound in terms of $\sum_{m \ge 3} K_m / m^2$, affine decomposition $\hat{S} = \delta S + b S_0$ (Eq. (25)) with $0 < b \le 1$, long-tail $\alpha = 0$ limit, and Dirichlet Process $d \to 0^+$ limits.
- [`SourceErrata.lean`](Papers/arxiv_2207_00962/SourceErrata.lean) and `## Formalization Notes`: explicit counterexamples and repairs for the indexing discrepancy in Eq. (17) and the missing $(K_1 - 1) \log d$ term in Eq. (18).

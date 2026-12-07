# Formalization of *The role of super-spreaders in modeling of SARS-CoV-2* (`arXiv:2212.04545v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `Stochastic_SEIR_IDM_final.tex` of `arXiv:2212.04545v1` (*The role of super-spreaders in modeling of SARS-CoV-2*, by F. Rousse, M. Carlsson, M. Ögren, and B. Kalischer Wellander).

### 1. Omitted `t = 0` Case and Horizon Symbol Typo in Theorem 5.1

- **Location**: `Stochastic_SEIR_IDM_final.tex`, Appendix A.4, Theorem 5.1, line 754 (see also Theorem 3.1, Section 3.1, lines 328–330).
- **Statement in source**:
  > *"Let $T$ be a fixed integer and assume that $i_d(t)<1/\alpha$ holds for all $t=1,\ldots,N$."*
- **Note**:
  1. The upper bound `$N$` in `$t=1,\ldots,N$` is a typographical slip for the fixed time horizon `$T$` (as `$N$` denotes the population size throughout the theorem and proof).
  2. Even after replacing `$N$` by `$T$`, the range `$t = 1,\ldots,T$` omits `$t = 0$` (`$i_d(0) = \varepsilon$`). The inductive proof at `$t = 0$` invokes Proposition 5.6 with `$i^* = i_d(0)$` to conclude that `$\mathbf{n}(0)$` converges in probability to `$\alpha i_d(0)$` rather than `$\min(\alpha i_d(0), 1)$` (line 880). When `$\alpha i_d(0) > 1$`, `$\mathbf{n}(0)$` converges in probability to `$1$`, whereas `$s_d(1) = s_d(0) - \alpha s_d(0) i_d(0) < 0$` while `$\mathbf{s}(1) \ge 0$` almost surely.
- **Counterexample**: Formalized in [`Convergence.lean`](Papers/arxiv_2212_04545/Convergence.lean) as `Papers.arxiv_2212_04545.theorem_t1_counterexample_t0`. Taking offspring distribution `$\nu = \delta_4$` (`$R_0 = 4$`, finite variance), `$\sigma = 0$`, `$\gamma = 3/4$` (`$\alpha = 3$`), and `$\varepsilon = 1/2$`, the discrete SEIR trajectory satisfies `$i_d(t) = \frac{1}{2}\left(\frac{1}{4}\right)^t \le \frac{1}{8} < \frac{1}{3} = \frac{1}{\alpha}$` for every `$t \ge 1$`, so the literal condition `$i_d(t) < 1/\alpha$` holds for all `$t \ge 1$`. However, at `$t = 0$` we have `$\alpha i_d(0) = 3/2 > 1$`, giving `$s_d(1) = -1/4 < 0$`, whereas `$\mathbf{s}(1) \ge 0$` identically; hence `$\mathbb{P}(|\mathbf{s}(1) - s_d(1)| \ge 1/8) = 1$` for every `$N \ge 1$`.
- **Formalization repair**: Both `theorem_t1` and `theorem_t0` in [`Convergence.lean`](Papers/arxiv_2212_04545/Convergence.lean) assume `∀ k < T, (γ * offspringMean ν) * iDet (γ * offspringMean ν) σ γ ε k ≤ 1`, covering `$k = 0, 1, \ldots, T - 1$`.

### 2. Minor Proof-Display Typos

- **Proposition 5.4, line 815**: The law-of-total-variance display writes `$\gamma\mathbb{V}ar(\mathbf{i}(t))\mathbb{E}(\mathbf{X})$` instead of `$\gamma^2\mathbb{V}ar(\mathbf{i}(t))\mathbb{E}(\mathbf{X})^2$`; the convergence argument in line 816 (`$\lim_{N\to\infty} \mathbb{V}ar(\mathbf{i}(t)) = 0$`) is unaffected, and [`CenteredMoment.lean`](Papers/arxiv_2212_04545/CenteredMoment.lean) (`pIntensityCenteredDiff_sq_integral_tendsto_zero`) directly proves `L²` convergence `𝔼[(p(t) - (γ R₀) i(t))²] → 0` (with the exact `$\gamma^2$` factor) to establish Proposition 5.4.
- **Lemma 5.3, line 797**: Chebyshev's inequality is written with the open interval `$(A_N - \epsilon, A_N + \epsilon)$` rather than its complement `$\mathbb{R} \setminus (A_N - \epsilon, A_N + \epsilon)$`; [`LimitLemmas.lean`](Papers/arxiv_2212_04545/LimitLemmas.lean) (`lemma_l1_iff`) proves the exact complement bound.
- **Proof of Theorem 5.1, line 856**: Writes `$i_d(t_0 + 1)$` for `$i_d(t + 1)$`.

## Source & Attribution

- **Title**: *The role of super-spreaders in modeling of SARS-CoV-2*
- **Author(s)**: F Rousse, M Carlsson, M Ogren, B Kalischer Wellander
- **Copyright**: Copyright © 2022 F Rousse, M Carlsson, M Ogren, B Kalischer Wellander (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.04545 (`arXiv:2212.04545v1`); DOI: https://doi.org/10.1016/j.idm.2022.10.003; Infectious Disease Modelling 7 (2022) 778-794
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the deterministic compartmental SEIR equations, offspring distributions, branching-process extinction and final-size equations, stochastic agent-based models, and all seven numbered theoretical results (Theorem 3.1, Theorem 5.1, Lemma 5.2, Lemma 5.3, Proposition 5.4, Lemma 5.5, and Proposition 5.6) from `arXiv:2212.04545v1` (`Stochastic_SEIR_IDM_final.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical simulation plots and empirical COVID-19 case-study figures in Sections 3.2–3.3 and Appendix A.3 are outside the scope of formal mathematical theorem statements.

All Lean declarations are confined to `namespace Papers.arxiv_2212_04545` and re-exported by [`Papers/arxiv_2212_04545.lean`](Papers/arxiv_2212_04545/).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Models.lean`](Papers/arxiv_2212_04545/Models.lean) | Continuous and discrete deterministic SEIR systems (`IsContinuousSEIR`, `discreteSEIR`), geometric infectious duration (`infectiousDurationPMF`), exact hypergeometric PMF, mean, and variance (`hypergeomPMF`, `hypergeom_mean`, `hypergeom_variance`), Agent-Based Model 1 (`abmStep`, `abmState`), and Agent-Based Model 2 (`abm2Step`). |
| [`Distributions.lean`](Papers/arxiv_2212_04545/Distributions.lean) | Offspring distributions (`threeGroupPMF`, `genParetoPDF`, `discGenParetoPMF`, `truncGenParetoPMF`), probability generating functions (`offspringPGF`), unique branching-process extinction probabilities (`existsUnique_extinctionProb`), and the final-size equation (`existsUnique_finalSize`). |
| [`LimitLemmas.lean`](Papers/arxiv_2212_04545/LimitLemmas.lean) | Convergence in probability on sequences of probability spaces (`TendstoInProbConst`), Lemma 5.2 (`lemma_l2_expectation`, `lemma_l2_variance`), Lemma 5.3 (`lemma_l1_iff`), Lemma 5.5 (`lemma_l3_expectation`, `lemma_l3`), and single-step transition independence (`abmState_apply_indep_own_x`). |
| [`ProductMeasure.lean`](Papers/arxiv_2212_04545/ProductMeasure.lean) | Finite-horizon product probability space `ABMSampleSpace` and `abmMeasure` for Agent-Based Model 1, together with i.i.d. offspring orthogonality identities (`tsum_iidPMF_centered_mul_eq_zero`). |
| [`OffDiagonal.lean`](Papers/arxiv_2212_04545/OffDiagonal.lean) | Centered contact-intensity difference `pIntensityCenteredDiff`, off-diagonal cross-term cancellation (`tsum_offDiag_cross_term_eq`), and single-agent perturbation state-difference bound (`expected_stateDiffCount_le`). |
| [`CenteredMoment.lean`](Papers/arxiv_2212_04545/CenteredMoment.lean) | Integrability and `L²` convergence to `0` of the centered contact intensity `p(t) - (γ R₀) i(t)` (`pIntensityCenteredDiff_sq_integrable`, `pIntensityCenteredDiff_sq_integral_tendsto_zero`). |
| [`Propositions.lean`](Papers/arxiv_2212_04545/Propositions.lean) | Proposition 5.4 (`proposition_p1`, convergence in probability of `p(t)` to `α i*`) and Proposition 5.6 (`proposition_p2`, convergence in probability of `n(t)` to `min (α i*) 1`). |
| [`TransitionMoments.lean`](Papers/arxiv_2212_04545/TransitionMoments.lean) | Conditional and unconditional expectation and variance asymptotics for the normalized compartment transitions `m_se`, `m_ei`, and `m_ir` (`mSEFrac_expectation_and_variance`, `mEIFrac_expectation_and_variance`, `mIRFrac_expectation_and_variance`). |
| [`Convergence.lean`](Papers/arxiv_2212_04545/Convergence.lean) | Main convergence theorems Theorem 5.1 (`theorem_t1`) and Theorem 3.1 (`theorem_t0`), inductive compartment convergence (`abm_tendstoInProbConst_compartments`), and the `t = 0` counterexample (`theorem_t1_counterexample_t0`). |

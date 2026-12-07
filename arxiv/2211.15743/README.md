# Formalization of *Towards Reliable Item Sampling for Recommendation Evaluation*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Towards Reliable Item Sampling for Recommendation Evaluation*
- **Author(s)**: Dong Li, Ruoming Jin, Zhenming Liu, Bin Ren, Jing Gao, Zhi Liu
- **Copyright**: Copyright © 2022 Dong Li, Ruoming Jin, Zhenming Liu, Bin Ren, Jing Gao, Zhi Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.15743 (`arXiv:2211.15743v3`); arXiv cs.IR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, derivations, estimators, and
algorithms in Sections 1–4 and Appendices A–H of `arXiv:2211.15743v3` (`main_arxiv.tex`
and `arxiv_text/*.tex`), proved completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms or `sorry` placeholders:

1. **Item-Sampling Evaluation Setup** (Section 2, `arxiv_text/overview.tex`; Appendix A–B,
   `arxiv_text/appendix.tex`): empirical global rank distribution $P(R)$, global and top-$K$
   metrics (`Recall@K`, `Recall_S@K`), conditional binomial rank distribution
   $P(r \mid R) = \mathrm{Bin}(r-1; n-1, (R-1)/(N-1))$, empirical sampled rank distribution
   $\tilde{P}(r)$, sampled metric estimator $\widehat{T}$, and a joint witness showing
   inconsistency in expectation ($\mathbb{E}[\mathrm{Recall}_S@1] \neq \mathrm{Recall}@1$).
2. **MSE Decomposition & Multinomial Variance Reduction** (Section 3, Section 3.1,
   `arxiv_text/estimator.tex`; Appendices C–E, `arxiv_text/appendix.tex`): unbiasedness
   $\mathbb{E}[\tilde{P}(r)] = P(r)$ and expectation of $\widehat{T}$, exact double-sum
   bias-variance decomposition of the MSE (`eq:last0`, matching the `v3` correction
   $\mathbb{E}[\widehat{T} - \mathbb{E} T]^2$), Jensen upper bounds on bias and stratum
   fluctuations, multinomial linear-combination mean and variance identities, and reduction of
   nonempty-stratum variance terms to $\frac{1}{M}\mathrm{Var}(\widehat{\mathcal{M}}(r)\mid R)$
   using `TauCeti`'s multinomial measure and categorical sampling laws.
3. **Closed-Form Estimator & Convexity** (Section 3.2, `arxiv_text/estimator.tex`; Appendix A
   & F, `arxiv_text/appendix.tex`): Frobenius and quadratic matrix form of
   $\mathcal{L} = \mathcal{L}_1 + \mathcal{L}_2$, positive semidefiniteness and global convexity
   (resolving the paper's non-convexity remark; see [Formalization Notes](#formalization-notes)),
   strict positive definiteness and invertibility for $N \ge 3$ and $M \ge 1$, unique global
   optimality of the closed-form solution
   $\mathbf{x}^* = (A^T D A - \frac{1}{M} A^T A + \frac{1}{M}\Lambda_1)^{-1} A^T D \mathbf{b}$,
   monotone $1/M$ decay of the variance penalty with increasing user count $M$, square-root
   matrix identities $(\sqrt{D}A)^T(\sqrt{D}A) = A^T D A$, and equivalence with the
   Krichene–Rendle Bias-Variance (BV) estimator under a uniform prior at $\gamma = N/M$.
4. **Adaptive Sampling & Heterogeneous-Sample-Size EM** (Section 4, `arxiv_text/adaptive.tex`,
   Algorithm 1; Appendices G–H, `arxiv_text/appendix.tex`): termination and invariants of the
   adaptive doubling loop for $n_{\max} = n_0 2^T$, Abel-summation identity relating the stage
   sampling costs $C_j$ to the total sampled items $\sum_j m_j n_j$, E-step posterior
   normalization, Jensen ELBO inequality, closed-form M-step optimality and simplex invariance,
   monotonic ascent of the observed-data log-likelihood, and a bridge to
   `Optimization.SimplexMixture` establishing log-likelihood concavity, KKT global MLE existence
   (including unconditionally for $N \ge 3$), KKT/EM fixed-point equivalence, and uniqueness under
   linear identifiability.

Section 5 (`arxiv_text/experiment.tex`) and Appendix I (`arxiv_text/appendix.tex`) present
empirical benchmark experiments on recommender datasets rather than mathematical theorems and
are outside the scope of formal proof. The `v3` revision corrected notation typos in `eq:last0`,
`eqn:last_1`, `eq:L1`, and `eq:eq_bv`, while two mathematical discrepancies remain in the
compiled `v3` source and are documented with verified counterexamples and exact repairs in
[Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers.arxiv-2211.15743`](Papers/arxiv_2211_15743/) | Root umbrella re-exporting all submodules |
| [`RankSamplingDefs`](Papers/arxiv_2211_15743/RankSamplingDefs.lean) | Global/top-$K$ metrics, conditional binomial rank PMF, losses |
| [`MultinomialMSE`](Papers/arxiv_2211_15743/MultinomialMSE.lean) | Multinomial moments, exact `eq:last0` MSE, stratum reduction, inconsistency & note witnesses |
| [`ClosedFormEstimator`](Papers/arxiv_2211_15743/ClosedFormEstimator.lean) | Matrix quadratic form, convexity/PD proofs, `mnEstimator`, $M$-scaling, BV comparison |
| [`AdaptiveEM`](Papers/arxiv_2211_15743/AdaptiveEM.lean) | Algorithm 1 trace, stage cost identity, EM ELBO/ascent, `SimplexMixture` KKT/MLE bridge |

## Formalization Notes

During formalization and `v3` verification of Dong Li, Ruoming Jin, Zhenming Liu, Bin Ren, Jing
Gao, and Zhi Liu, *Towards Reliable Item Sampling for Recommendation Evaluation*
(`arXiv:2211.15743v3`), we note that the authors' `v3` update (`main_arxiv.tex`) corrected the
earlier notation typos in `eq:last0` (`arxiv_text/estimator.tex:24`) and `eqn:last_1`
(`arxiv_text/appendix.tex:84-86`) (writing $\widehat{T}$ rather than $T$ inside the MSE) as
well as `-M(R)` -> `-\mathcal{M}(R)` in `eq:L1` and `eq:eq_bv`. Two mathematical discrepancies
remain in the compiled `v3` LaTeX source and are resolved with verified counterexamples and
exact statements in Lean 4:

### 1. Unoccupied Rank Strata in the Variance Reduction of $\mathcal{L}_2$

- **Source location**: `arxiv_text/estimator.tex:74-78` (`eq:L2`) and Section 3.1
  (`sec:analysisl2`, `arxiv_text/estimator.tex:89-107`); Appendix E (`arxiv_text/appendix.tex:115-145`,
  `sec:l2_re`, `sec:app_ls`).
- **Source statement**: The variance upper-bound term
  $$\mathcal{L}_2 = \sum_{R=1}^N P(R)\, \mathbb{E}\!\left[\left(\sum_{r=1}^n \tilde{P}(r\mid R)\widehat{\mathcal{M}}(r) - \sum_{r=1}^n P(r\mid R)\widehat{\mathcal{M}}(r)\right)^2\right]$$
  is rewritten unconditionally as
  $$\mathcal{L}_2 = \sum_{R=1}^N \frac{1}{M}\mathrm{Var}(\widehat{\mathcal{M}}(r)\mid R).$$
- **Discrepancy**: In Appendix E (`sec:l2_re`, `arxiv_text/appendix.tex:119-123`), substituting
  $\tilde{P}(r\mid R) = X_r / (M\cdot P(R))$ cancels $P(R)$ against $1 / P(R)$. Whenever no test
  user occupies global rank $R$, one has $P(R) = 0$ (which necessarily occurs whenever $M < N$,
  such as on the paper's `yelp` dataset with $M = 25{,}677$ and $N = 25{,}815$). At any
  unoccupied rank $R$, the $R$-th summand in the defining expression of $\mathcal{L}_2$ is $0$,
  whereas $\frac{1}{M}\mathrm{Var}(\widehat{\mathcal{M}}(r)\mid R)$ is strictly positive whenever
  $1 < R < N$ and $\widehat{\mathcal{M}}$ is non-constant.
- **Verified counterexample and repair**:
  - In [`MultinomialMSE.lean`](Papers/arxiv_2211_15743/MultinomialMSE.lean),
    `Papers.arxiv_2211_15743.erratum_strataVarianceLoss_lt_unweightedVarianceLoss` constructs
    an explicit test set with $M = 1$, $N = 3$, $n = 2$, $R_1 = 1$, and
    $\widehat{\mathcal{M}}(r) = r - 1$, where the exact strata-restricted sum is $0$ while
    the unweighted sum is $1/4$.
  - Under the standing assumptions, `strataSum_eq_strataVarianceLoss` establishes the exact
    identity $\mathcal{L}_2 = \frac{1}{M}\sum_{R : P(R) > 0} \mathrm{Var}(\widehat{\mathcal{M}}(r)\mid R)$,
    `strataVarianceLoss_eq_total_condVar_of_pos` recovers the stated equality when $P(R) > 0$
    for all $R$, and `mse_le_totalLoss` verifies that the unweighted expression still
    validly upper-bounds the MSE because every conditional variance term is nonnegative.

### 2. Convexity of the Surrogate Objective $\mathcal{L}$

- **Source location**: `arxiv_text/estimator.tex:84`, Section 3 (`sec:newestimator`, item
  **2. Algorithmic structure**).
- **Source statement**: The text remarks *"while the objective is not convex, we show that
  the objective can be expressed in a compact manner using matrices and we can find the
  optimal solution in a fairly straightforward manner."*
- **Discrepancy**: Although the matrix form (`eq:new_loss`) contains the subtracted term
  $-\frac{1}{M}\|A\mathbf{x}\|_F^2$, combining it with $\frac{1}{M}\|\sqrt{\Lambda_1}\mathbf{x}\|_F^2$
  gives
  $$\mathbf{x}^T\left(\frac{1}{M}\Lambda_1 - \frac{1}{M}A^T A\right)\mathbf{x} = \frac{1}{M}\sum_{R=1}^N \mathrm{Var}(\widehat{\mathcal{M}}(r)\mid R) \ge 0.$$
  Hence the quadratic matrix $Q = A^T D A + \frac{1}{M}(\Lambda_1 - A^T A)$ is always
  positive semidefinite (and strictly positive definite whenever $N \ge 3$ and $M \ge 1$), so
  $\mathcal{L}$ is globally convex (and strictly convex for $N \ge 3$, $M \ge 1$).
- **Verified counterexample and repair**:
  - In [`ClosedFormEstimator.lean`](Papers/arxiv_2211_15743/ClosedFormEstimator.lean), `quadMatrix_posSemidef` and
    `totalLoss_convexOn` prove global convexity of `totalLoss` for all $N \ge 2$, $n \ge 1$,
    and nonnegative weights $P$; `quadMatrix_posDef`, `totalLoss_strictConvexOn`, and
    `mnEstimator_isUniqueMin` establish strict convexity and unique global optimality when
    $N \ge 3$ and $M \ge 1$; and `erratum_convex_and_uniqueMin_witness` exhibits a concrete
    non-degenerate instance ($M = 2$, $N = 3$, $n = 2$) satisfying convexity, strict
    convexity, and unique global optimality simultaneously.

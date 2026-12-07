# The Stochastic Proximal Distance Algorithm (`arXiv:2210.12277v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results, algorithm identities, and statistical model derivations in *The Stochastic Proximal Distance Algorithm* by Haoyu Jiang and Jason Xu (`arXiv:2210.12277v4`).

## Formalization Notes

Read against `main.tex` (`arXiv:2210.12277v4`).

### 1. Polynomial-Stepsize Recurrence Bound (Lemma 4, `main.tex` lines 755–768)

#### Compiled Statement in `arXiv:2210.12277v4`

For $a_n = a_1 n^{-\alpha}$ and $b_n = b_1 n^{-\beta}$ with $\alpha > \beta$, $a_1, b_1, \beta > 0$, and $1 < \alpha < 1 + \beta$, define
$$
\delta_n \triangleq \frac{1}{a_n}\left(\frac{a_{n-1}}{b_{n-1}} - \frac{a_n}{b_n}\right).
$$
Lemma 4 states that if a positive sequence $y_n > 0$ satisfies $y_n \le (1 + b_n)^{-1} y_{n-1} + a_n$, then
$$
y_n \le 2\frac{a_1(1 + b_1)}{b_1} n^{-(\alpha - \beta)} + \exp(-\log(1 + b_1)\phi_\beta(n))\bigl[y_0 + (1 + b_1)^{n_0} A\bigr],
$$
where $A = \sum_{i=1}^\infty a_i$ and $n_0$ is any positive integer satisfying $\delta_{n_0} < 1$.

#### Note

1. **Harmonic regime ($\beta = 1$, $0 < b_1 < \alpha - 1$)**: When $\beta = 1$, $\prod_{i=m+1}^n (1 + b_1 i^{-1})^{-1} \sim (m/n)^{b_1}$, so the forced sum $\sum_{m=1}^n a_1 m^{-\alpha} (m/n)^{b_1}$ decays at rate $n^{-b_1}$ when $b_1 < \alpha - 1$ (slower than $n^{-(\alpha - 1)}$), and when $\alpha - 1 < b_1 < \frac{2(\alpha - 1)}{1 + 2(\alpha - 1)}$ its leading $n^{-(\alpha - 1)}$ coefficient is $\frac{a_1}{b_1 - (\alpha - 1)} > 2\frac{a_1(1 + b_1)}{b_1}$.
2. **Subharmonic regime ($\beta \in (0.5, 1)$) with $\delta_{n_0} \in (1/2, 1)$**: The inductive step in Toulis and Airoldi (2015, *Proximal Robbins–Monro Method*, `arXiv:1510.00967`) requires $\delta_n \le 1/2$ for all $n \ge n_0$ so that $(1 + b_n)^{-1}(1 - \delta_n)^{-1} \le 1$, rather than $\delta_{n_0} < 1$.

#### Counterexample and Formalization

- **Compiling counterexample (`Papers/arxiv-2210.12277/Errata.lean`)**: `exists_counterexample_lemma_toulis` constructs the exact recurrence sequence for $\alpha = 6/5$, $\beta = 1$, $a_1 = 1$, $b_1 = 1/4$, $n_0 = 10$, and $y_0 = 1$, where $\delta_{10} < 1$ holds while the asymptotic coefficient is $20 > 10 = 2 a_1(1 + b_1)/b_1$, so the claimed upper bound fails strictly for sufficiently large $k$.
- **Adjusted formulation (`Papers/arxiv-2210.12277/Recurrence.lean`)**: `toulis_rec_bound_subharmonic` proves the bound for $\beta \in (0, 1]$ under $\delta_n \le 1/2$ for all $n \ge n_0$, and `toulis_rec_bound_harmonic` proves an unconditional bound in the harmonic regime $\beta = 1$ across all $b_1 > 0$.

### 2. Invocation of Lemma 4 in the Proof of Theorem 2 (`main.tex` lines 868–872)

At line 871 of `main.tex`, the proof of Theorem 2 applies Lemma 4 with $\alpha = 2\gamma$ and $\beta = \gamma$. When $\gamma = 1$, we have $\alpha = 2 = 1 + \beta$ (the boundary of the strict condition $1 < \alpha < 1 + \beta$), and for $\mu / \rho_1 \le 1$ we have $\delta_n = \frac{n^2}{\mu/\rho_1}((n-1)^{-1} - n^{-1}) = \frac{n}{(n-1)\mu/\rho_1} > 1$ for every $n \ge 2$, so no integer $n_0$ satisfies $\delta_{n_0} < 1$.

Nevertheless, the statement of Theorem 2 itself (and consequently Theorem 3) remains completely valid across all $1/2 < \gamma \le 1$ and all $\mu, \rho_1 > 0$: `toulis_rec_bound_param` in `Recurrence.lean` and `expected_proj_dist_sq_bound` in `FiniteError.lean` establish the exact stated bound for $\gamma = 1$ by splitting the recurrence into its homogeneous and forced components and bounding the harmonic product directly.

### 3. Standing Domain Conventions

- Nonemptiness of the closed convex constraint set $C$ (Proposition 1) and strict positivity of the initial penalty $\rho_1 > 0$, sample size $n > 0$, and identifiability parameter $\mu > 0$ (Assumptions 1, 3, and 5) are standing domain hypotheses of the constrained estimation problem.
- Zero-indexed `ℕ` sequences `spdIterate step θ₀ ξ k` align with 1-indexed algorithm iterations $k = 1, 2, \dots$ in `main.tex` via `penaltySchedule ρ₁ γ (k + 1)` and `ξ (k + 1)`.

## Source & Attribution

- **Title**: *The Stochastic Proximal Distance Algorithm*
- **Author(s)**: Haoyu Jiang, Jason Xu
- **Copyright**: Copyright © 2022 Haoyu Jiang, Jason Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12277 (`arXiv:2210.12277v4`); arXiv stat.ML (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, and model identities in this formalization are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical simulation experiments and empirical dataset benchmarks in Section 5 and Appendix C of the preprint are outside the scope of formal theorem statements; all analytical update derivations, Woodbury matrix identities, and non-convexity checks in those sections are formalized.

## Module Map

- [`Papers/arxiv-2210.12277.lean`](Papers/arxiv_2210_12277/): umbrella module re-exporting all submodules inside `namespace Papers.arxiv_2210_12277`.
- [`Assumptions.lean`](Papers/arxiv_2210_12277/Assumptions.lean): polynomial penalty schedule $\rho_k = \rho_1 k^\gamma$ (`Assumption 1`), Robbins–Monro series divergence and square-summability, convex-coercive optimization setup (`Assumption 2`), componentwise convexity and $L$-smoothness (`Assumptions 3–4`), strong convexity at the optimum (`Assumption 5`), and existence/uniqueness of the constrained minimizer (`Proposition 1`).
- [`Recurrence.lean`](Papers/arxiv_2210_12277/Recurrence.lean): multiplicative-additive sequence growth bound (`Lemma 2`), repaired polynomial-stepsize contraction bounds across $1/2 < \gamma \le 1$, and asymptotic $\mathcal{O}(\cdot)$ decay rate lemmas (`Table 1`).
- [`ProximalDistance.lean`](Papers/arxiv_2210_12277/ProximalDistance.lean): squared-distance penalty objective, Majorization–Minimization (MM) distance majorization, scaled proximal operator stationarity equivalence, equivalence with Bertsekas's incremental proximal method, Moreau-envelope gradient representation, and implicit proximal descent bounds (`Lemma 1`).
- [`StochasticProcess.lean`](Papers/arxiv_2210_12277/StochasticProcess.lean): stochastic proximal distance iterate sequence (`Algorithm 1`), uniform i.i.d. index sampling, natural filtration adaptedness, finite-range integrability, conditional expectation factorization, and a concrete witness showing non-unbiasedness of stochastic implicit gradients.
- [`Convergence.lean`](Papers/arxiv_2210_12277/Convergence.lean): uniform $L^2$ iterate and gradient bounds (`Proposition 2`) and almost sure convergence of projected iterates $P_C(\bm{\theta}_k) \to \bm{\theta}_*$ via the Robbins–Siegmund almost-supermartingale convergence theorem (`Theorem 1`, `Lemma 3`).
- [`FiniteError.lean`](Papers/arxiv_2210_12277/FiniteError.lean): non-asymptotic parameter-error and objective-gap bounds (`Theorems 2 and 3`), asymptotic $\mathcal{O}(\cdot)$ rate regimes (`Table 1`), and without-replacement mini-batch transfer properties.
- [`Applications.lean`](Papers/arxiv_2210_12277/Applications.lean): closed-form unit-ball projection, indicator proximal map equivalence, non-convexity of exact sparsity and low-rank constraints, constrained linear/logistic/Huber/matrix regression losses and Woodbury identities, and a joint non-vacuity witness instantiating all standing hypotheses of Theorems 1–3.
- [`Errata.lean`](Papers/arxiv_2210_12277/Errata.lean): formal counterexample disproving the stated form of Lemma 4 in the harmonic regime ($\beta = 1$, $0 < b_1 < \alpha - 1$).

## Source Correspondence (`arXiv:2210.12277v4`)

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2210_12277`) |
|:--- |:--- |
| Problem (1) & MM surrogate (2), (4) | `finiteSumAvg`, `unconstrainedPenaltyObj`, `surrogateObj`, `unconstrainedPenaltyObj_le_surrogateObj` |
| Proximal & implicit gradient updates (5), (8) | `proxStep`, `eq_proxStep_iff_isMinOn`, `eq_proxStep_iff_implicit_grad`, `proxStep_satisfies_implicit_step` |
| Algorithm 1 & mini-batch transfer (`line 324`) | `spdIterate`, `IsUniformIIDSampling`, `hasConvexDiffComponents_miniBatch`, `hasUniformLipschitzGrad_miniBatch`, `finiteSumAvg_miniBatch_eq` |
| Implicit gradient bias (`lines 176–180`) | `condExp_implicit_grad_eq`, `exists_biased_implicit_grad_witness` |
| Incremental proximal & Moreau connections (9), `lines 200–207` | `bertsekas_incremental_eq_spd`, `moreauEnvelope_indicator_eq`, `gradient_moreauEnvelope_indicator_eq`, `convexProj_eq_sub_inv_smul_gradient_moreauEnvelope` |
| Assumption 1 & series (`line 227`) | `penaltySchedule`, `IsRobbinsMonroPenalty`, `not_summable_inv_penaltySchedule`, `summable_inv_sq_penaltySchedule` |
| Assumption 2 & Proposition 1 | `IsCoerciveReal`, `IsConvexCoerciveProblem`, `existsUnique_constrainedMin`, `constrainedMin` |
| Assumptions 3, 4, 5 | `HasConvexDiffComponents`, `HasUniformLipschitzGrad`, `IsStronglyConvexAtMin`, `strongConvexOn_isStronglyConvexAtMin` |
| Proposition 2 (a) & (b) | `expected_proj_dist_sq_le`, `expected_grad_proj_sq_le` |
| Theorem 1 & Lemma 3 | `ae_tendsto_proj_spdIterate` |
| Theorem 2 | `expected_proj_dist_sq_contraction_le`, `expected_proj_dist_sq_bound` |
| Theorem 3 | `expected_obj_gap_le_dist_sq`, `expected_obj_gap_bound` |
| Table 1 | `isBigO_expected_proj_dist_sq`, `isBigO_expected_obj_gap` |
| Lemma 1 (a) & (b) | `grad_norm_le_of_implicit_prox`, `norm_sub_sq_le_of_implicit_prox` |
| Lemma 2 | `seq_bound_of_mul_add_rec` |
| Lemma 4 | `exists_counterexample_lemma_toulis` (`Errata.lean`), `toulis_rec_bound_subharmonic`, `toulis_rec_bound_param` (`Recurrence.lean`) |
| Section 5 & Appendix B models, projections & Woodbury formulas | `convexProj_closedBall_one`, `proximalMap_indicatorEReal_eq_convexProj`, `not_convex_sparsityConstraint`, `not_convex_lowRankConstraint`, `linRegProxUpdate_eq_woodbury`, `woodbury_logistic_hessian_inv`, `huberDeriv_eq_min_abs_mul_sign`, `trace_transpose_mul_eq_sum`, `exists_joint_nonvacuity_witness` |

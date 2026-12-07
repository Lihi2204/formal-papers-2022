# Boosting as Frank-Wolfe (`arXiv:2209.10831v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ryotaro Mitsuboshi, Kohei Hatano, and Eiji Takimoto**,
*"Boosting as Frank-Wolfe"* ([arXiv:2209.10831v2](https://arxiv.org/abs/2209.10831)).

## Module Map

- [`Papers/arxiv-2209.10831.lean`](Papers/arxiv_2209_10831/): umbrella module exporting all
  formalized definitions and theorems under `namespace Papers.arxiv_2209_10831`.
- [`SimplexEntropy.lean`](Papers/arxiv_2209_10831/SimplexEntropy.lean): capped probability simplex $\mathcal{P}^m_\nu$,
  probability simplex $\mathcal{P}^n$, $\ell_1$/$\ell_\infty$ norms and Hölder duality, relative
  entropy $\Delta(\mathbf{d})$ from the uniform distribution, Lemma 3 (`lem:relative_entropy_bound`,
  $\max_{\mathbf{d} \in \mathcal{P}^m_\nu} \Delta(\mathbf{d}) \le \ln(m/\nu)$), Pinsker-type
  Bregman lower bound, $1$-strong convexity of $\Delta$ with respect to $\|\cdot\|_1$ (via
  `TauCeti.IsStronglyConvexWrt`), Fréchet smoothness and strong-convexity definitions
  (Definitions 1–2), Fenchel conjugate $f^\star$ (Definition 3), and binary classification payoff
  matrix / combined classifier identities.
- [`FenchelDuality.lean`](Papers/arxiv_2209_10831/FenchelDuality.lean): Lemma 1 (`lem:fenchel_conjugate_functions`),
  Theorem 1 (`thm:strong_duality`: weak duality, strong duality and dual attainment under the
  Borwein–Lewis algebraic-core qualification $\mathbf{0} \in \operatorname{core}(\operatorname{dom} g - A^\top \operatorname{dom} f)$,
  Rockafellar continuity qualification, and primal-dual subdifferential optimality equivalence),
  Lemma 4 (`lem:dual_problem`), Corollary 2 (`lem:smoothed_dual_problem`), and restricted-subset
  (`J_t`) primal-dual strong duality over $\operatorname{CH}(\mathcal{E}_t)$.
- [`SmoothedConjugate.lean`](Papers/arxiv_2209_10831/SmoothedConjugate.lean): existence and uniqueness of
  $\nabla \tilde{f}^\star(\boldsymbol{\theta}) = \arg\sup_{\mathbf{d} \in \mathcal{P}^m_\nu} (\mathbf{d}^\top \boldsymbol{\theta} - \frac{1}{\eta}\Delta(\mathbf{d}))$,
  exact values at $\boldsymbol{\theta} = \mathbf{0}$, quadratic optimality gap and $\eta$-Lipschitz
  continuity of $\nabla\tilde{f}^\star$, Fréchet differentiability and $\eta$-smoothness of
  $\tilde{f}^\star$ with respect to $\|\cdot\|_\infty$ (including `TauCeti.IsSmoothWrt`), and the
  uniform approximation bound $f^\star(-A\mathbf{w}) - \varepsilon/2 \le \tilde{f}^\star(-A\mathbf{w}) \le f^\star(-A\mathbf{w})$.
- [`FrankWolfeUnification.lean`](Papers/arxiv_2209_10831/FrankWolfeUnification.lean): feasible image $-A\mathcal{P}^n$,
  identification of `probSimplex` with `Convexity.StdSimplex`, C-ERLPBoost distribution update
  equivalence, linear minimization oracle equivalence
  $\arg\max_j (\mathbf{d}_t^\top A)_j \leftrightarrow \arg\min_{\boldsymbol{\theta} \in -A\mathcal{P}^n} \boldsymbol{\theta}^\top \nabla\tilde{f}^\star(\boldsymbol{\theta}_t)$
  (bridged to `Optimization.IsLinearMinOracle`), short-step correspondence, primal-dual zero-gap
  equivalences for ERLPBoost and LPBoost, and Theorem 2 (`boosting_algorithms_are_frank_wolfe`:
  C-ERLPBoost as Frank-Wolfe on $\tilde{f}^\star$ over $-A\mathcal{P}^n$, and ERLPBoost and
  LPBoost as Fully-Corrective Frank-Wolfe on $\tilde{f}^\star$ and $f^\star$, including
  $\mathbf{d}_t \in \partial f^\star(-A\mathbf{w}_t)$).
- [`GenericBoostingScheme.lean`](Papers/arxiv_2209_10831/GenericBoostingScheme.lean): formal specifications of
  Algorithms 1–3 (`alg:our_scheme`, `alg:lpb_subroutine`, `alg:ss_rule`), the ERLPBoost secondary
  rule, and the exact line-search rule; Lemma 2 (`lem:stopping_criterion`); Theorem 3
  (`thm:mlpboost_convergence_guarantee`: $\varepsilon_t \le 8\eta/(t+2)$ and
  $O(\frac{1}{\varepsilon^2}\ln\frac{m}{\nu})$ iteration complexity for classic step
  `TauCeti.frankWolfeStepSize` $\frac{2}{t+2}$, short-step, and line search for all $\varepsilon > 0$);
  and explicit Theorem 3 instantiations for C-ERLPBoost, ERLPBoost, and LPBoost-accelerated
  MLPBoost.
- [`PairwiseBoosting.lean`](Papers/arxiv_2209_10831/PairwiseBoosting.lean): formal specification of Algorithm 4
  (`alg:pairwise_rule`, Pairwise Frank-Wolfe over active support subsets $E_t \subseteq J_t$
  permitting drop steps), Corollary 1 (`pairwise_fw_convergence_rate`: gap monotonicity and
  $\varepsilon_t \le 8\eta/(k(t)+2)$ for all $\eta > 0$, plus `pairwise_fw_softMargin_guarantee`),
  and concrete non-degenerate $2 \times 2$ joint-hypothesis non-vacuity witnesses for Theorems 1–3,
  Lemma 2, Lemma 4, Corollary 1, and Corollary 2 (including $\eta < 3/4$).

## Scope

- Every compiled definition, lemma, theorem, corollary, algorithm specification, and proof in
  Sections 2–4 and Appendix A.1–A.2 of `arXiv:2209.10831v2` is formalized and proved with zero
  `sorry`s.
- Empirical benchmark sections (`experiment.tex` and `appendix/additional_experiment.tex`) contain
  no mathematical theorems and are not part of the formal mathematical development.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Boosting as Frank-Wolfe*
- **Authors**: Ryotaro Mitsuboshi, Kohei Hatano, Eiji Takimoto
- **Source**: [https://arxiv.org/abs/2209.10831](https://arxiv.org/abs/2209.10831) (`arXiv:2209.10831v2`)
- **Copyright**: Copyright © 2022 the author(s)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: Provided as-is without warranties of any kind (see CC BY 4.0, Section 5).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an
  AI-generated adapted work derived from the source preprint `arXiv:2209.10831v2`.
- **Non-Endorsement**: No endorsement of this formalization by the original authors or licensors
  is implied.

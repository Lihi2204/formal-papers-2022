# `arxiv-2206.05134`: Distributionally Robust End-to-End Portfolio Construction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source pinned: Giorgio Costa and Garud N. Iyengar, *Distributionally Robust End-to-End Portfolio
Construction*, `arXiv:2206.05134v1` (`MyBib.tex`).

1. **Extended-real codomain in Proposition 2.1, Item 1 (`MyBib.tex:542, 567`, `arXiv:2206.05134v1`)**
   - **Compiled claim**: Proposition 2.1 assumes $R : \mathbb{R} \to \mathbb{R}_+ \cup \{+\infty\}$
     is a closed convex function with $R(0) = 0$ and $R(X) = R(-X)$, and then asserts in Item 1
     that $f_{\bm{\epsilon}}(\cdot, \bm{p}) : \mathcal{Z} \to \mathbb{R}_+$ (i.e., finite-valued
     nonnegative real values for all $\bm{z} \in \mathcal{Z}$ and $\bm{p} \in \mathcal{Q}$).
   - **Discrepancy and counterexample**: When $R$ takes $+\infty$ outside a bounded interval—for
     instance, the indicator function $R(x) = 0$ for $|x| \le 1$ and $R(x) = +\infty$ for
     $|x| > 1$—every hypothesis of Proposition 2.1 holds (closed/lower semicontinuous, convex
     epigraph, $R \ge 0$, $R(0) = 0$, $R(-x) = R(x)$), yet for $T = 2$, $n = 1$,
     $\bm{\epsilon}_1 = (0)$, $\bm{\epsilon}_2 = (3)$, $\bm{z} = (1) \in \mathcal{Z}$, and
     $\bm{p} = (1/2, 1/2) \in \mathcal{Q}$, every $c \in \mathbb{R}$ satisfies either
     $|0 - c| > 1$ or $|3 - c| > 1$, so $h_{\bm{\epsilon}}(c, \bm{z}, \bm{p}) = +\infty$ for all
     $c \in \mathbb{R}$ and $f_{\bm{\epsilon}}(\bm{z}, \bm{p}) = +\infty \notin \mathbb{R}_+$.
     Formalized as `Papers.arxiv_2206_05134.prop_2_1_extended_real_counterexample` under standard
     Lean axioms.
   - **Formalization**: The four structural properties of Proposition 2.1 hold verbatim in
     $\mathbb{R}_+ \cup \{+\infty\}$ (epigraph convexity, nonnegativity, shift-invariance, and
     symmetry: `prop_2_1_ereal_convex_epigraph`, `prop_2_1_ereal_nonneg`,
     `prop_2_1_ereal_shift_invariant`, `prop_2_1_ereal_symmetric`), and finite-valuedness
     $f_{\bm{\epsilon}}(\bm{z}, \bm{p}) \in \mathbb{R}_+$ (together with `ConvexOn` in
     $\mathbb{R}_+$) holds whenever there exists $c \in \mathbb{R}$ with
     $R(\bm{\epsilon}_j^\top \bm{z} - c) < +\infty$ for all $j$ in the support of $\bm{p}$ (in
     particular, whenever $R : \mathbb{R} \to \mathbb{R}_+$ is finite-valued, as used implicitly
     in Corollary B.1 and Appendices C–D): `prop_2_1_ereal_finite_of_finite_dom`,
     `prop_2_1_ereal_finite_of_ne_top`, `prop_2_1_ereal_convexOn_toReal`,
     `prop_2_1_ereal_convexOn_portfolioSimplex`, and `prop_2_1_convexOn`.

2. **Perspective conjugate at $\lambda = 0$, zero-radius ($\delta = 0$) dual non-attainment, and finite-valued $R$ in Appendices C–D (`MyBib.tex:707-713, 1884-1892`, `arXiv:2206.05134v1`)**
   - **Compiled claim**: Equations `(5)` and `(12)` write the dual objective for $\lambda \ge 0$ in
     the form $\xi + \delta \lambda + \frac{\lambda}{T}\sum_{j=1}^T \phi^*\!\bigl((R(\bm{\epsilon}_j^\top \bm{z} - c) - \xi)/\lambda\bigr)$
     using the identity $(\lambda \phi)^*(w) = \lambda \phi^*(w/\lambda)$ for $\lambda \ge 0$,
     implicitly assume finite-valued $R : \mathbb{R} \to \mathbb{R}$ in arithmetic expressions
     such as $R(\bm{\epsilon}_j^\top \bm{z} - c) - \xi$, and formulate the dual problem as a `min`
     over $\lambda \ge 0, \xi \in \mathbb{R}$.
   - **Clarification and sharpness witness**: The identity $(\lambda \phi)^*(w) = \lambda \phi^*(w/\lambda)$
     holds for $\lambda > 0$ (`Optimization.posPerspConjugate_eq_mul_of_pos`,
     `Papers.arxiv_2206_05134.drDualRisk_eq_perspective_sum`), whereas at $\lambda = 0$ the
     Lagrangian dual requires the recession perspective conjugate
     $(0\phi)^*(w) = \sup_{s \ge 0,\, \phi(s) < \infty} s w$ (`Optimization.posPerspConjugate`,
     `Papers.arxiv_2206_05134.drDualRisk_zero_eq_of_domain`), which equals $0$ for $w \le 0$ and
     $+\infty$ for $w > 0$ when $[0, \infty) \subseteq \mathrm{dom}(\phi)$. Furthermore, while
     strong duality holds with dual attainment under Slater's condition $\delta > 0$
     (`Optimization.exists_isMinOn_phiDivDualObj_of_pos`,
     `Papers.arxiv_2206_05134.exists_isMinOn_drDualRisk_of_pos`), at $\delta = 0$ the dual
     infimum matches the primal optimum with zero gap
     (`Optimization.iSup_phiDivAmbiguityBall_eq_iInf_phiDivDualObj_of_zero`,
     `Papers.arxiv_2206_05134.drMinimax_eq_drDual_of_zero`) but need not be attained at any
     finite $(\lambda, \xi) \in \mathbb{R}_{\ge 0} \times \mathbb{R}$, as witnessed for squared
     Hellinger divergence on $T = 2$ by `Optimization.hellinger_zero_radius_nonattainment_witness`
     and `Papers.arxiv_2206_05134.drDualRisk_zero_radius_nonattainment_witness`. In accordance with
     the arithmetic in Appendices C–D, `drWorstCaseRisk`, `drDualRisk`, `drMinimaxObj`,
     `drDualObj`, and all Section 2.2.2 / Appendix C–D theorems take finite-valued `R : ℝ → ℝ`.

## Source & Attribution

- **Title**: *Distributionally Robust End-to-End Portfolio Construction*
- **Author(s)**: Giorgio Costa, Garud N. Iyengar
- **Copyright**: Copyright © 2022 Giorgio Costa, Garud N. Iyengar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.05134 (`arXiv:2206.05134v1`); arXiv q-fin.CP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, propositions, corollaries, convex-duality
derivations, tractable conic/linear reformulations, and end-to-end training objectives from
Giorgio Costa and Garud N. Iyengar, *Distributionally Robust End-to-End Portfolio Construction*
(`arXiv:2206.05134v1`, compiled source `MyBib.tex`; the uncompiled
nested draft `DR E2E (Journal)/MyBib.tex` is ignored). Section 3's historical S&P 500 backtest
plots and synthetic Python/PyTorch/Cvxpylayers experiments (`figs/wealth_exp*.pdf`,
`figs/sr_bar_exp1.pdf`, and Tables 1–13) are empirical evaluations outside theorem-proving scope,
while all mathematical formulas defining the competing models, task losses, Algorithm 1 epoch
objective/update, and Appendix E hyperparameter initialization are formalized.

Reusable finite-support $\varphi$-divergence distributionally robust optimization theory
(nonnegative-domain Fenchel and perspective conjugates, ambiguity ball compactness/convexity,
weak/strong Lagrangian duality for $\delta > 0$ and $\delta = 0$, squared Hellinger RSOCP and
total variation LP reformulations, and the sharp maximum uniform Hellinger radius) is placed in
`PaperLib/Optimization/Stochastic/PhiDivergenceDRO/{Basic,Reformulations}.lean` with matching
1-to-1 TeX outlines.

## Modules

- **`Papers/arxiv_2206_05134/Defs.lean`**: portfolio simplex (`portfolioSimplex`), probability
  simplex (`probSimplex`), uniform nominal distribution (`uniformDist`), real and extended-real
  deviation risk measures (`deviationRisk`, `deviationRiskEReal`), error mean and covariance
  (`errorMean`, `errorCovariance`), ambiguity ball (`ambiguitySet`), and nominal/DR objectives
  (`nominalObj`, `drWorstCaseRisk`, `drDualRisk`, `drMinimaxObj`, `drDualObj`).
- **`Papers/arxiv_2206_05134/DeviationRisk.lean`**: Proposition 2.1 (real-valued and extended-real
  convexity, nonnegativity, shift-invariance, symmetry; extended-real counterexample and finiteness
  repair; see `## Formalization Notes`), Corollary B.1 (portfolio error variance as quadratic deviation risk,
  positive semidefiniteness of $\Sigma_{\bm{\epsilon}}(\bm{p})$, derivative optimality), and a
  concrete two-asset/two-scenario witness.
- **`Papers/arxiv_2206_05134/DualLayer.lean`**: Appendix C minimax exchange via Sion's theorem
  (`drWorstCaseRisk_eq_iInf_iSup`), closed-form perspective dual expression for $\lambda > 0$
  (`drDualRisk_eq_perspective_sum`) and recession evaluation at $\lambda = 0$
  (`drDualRisk_zero_eq_of_domain`), strong Lagrangian duality and attainment for $\delta > 0$
  (`exists_isMinOn_drDualRisk_of_pos`, `drDualRisk_strong_duality_of_pos`) and zero-radius duality
  for $\delta = 0$ (`drDualRisk_strong_duality_of_zero`), joint epigraph convexity of `drDualRisk`
  and `drDualObj`, full equivalence between the DR minimax problem `(3)` and dualized minimization
  problem `(4)` (with dual objective `(5)` / `(12)`), and explicit positive-radius and zero-radius
  witnesses (`drDualLayer_nonvacuity_witness`, `drDualRisk_zero_radius_nonattainment_witness`).
- **`Papers/arxiv_2206_05134/TractableReformulations.lean`**: Appendix D.1 squared Hellinger
  divergence identity, conjugate, hyperbolic/SOCP cone equivalence, and RSOCP reformulations
  (`drDualObj_hellinger_eq_sInf_rsocp`, `drLayer_hellinger_inner_eq_sInf_rsocp`,
  `drLayer_hellinger_full_eq_sInf_rsocp`), Appendix E sharp maximum uniform Hellinger radius
  $2(1 - 1/\sqrt{T})$ and initialization bounds, Appendix D.2 total variation divergence identity,
  conjugate, and LP reformulations (`drDualObj_variation_eq_sInf_lp`,
  `drLayer_variation_inner_eq_sInf_lp`, `drLayer_variation_full_eq_sInf_lp`), and a two-scenario
  attainment witness.
- **`Papers/arxiv_2206_05134/EndToEndSystem.lean`**: Section 2.1 linear prediction layer and
  prediction errors (`linearPrediction`, `predictionErrors`, Fréchet derivative in $\theta$),
  Section 2.3 MSE, scale-invariant Sharpe-ratio, and combined task losses (`mseLoss`,
  `sharpeRatioLoss`, `combinedTaskLoss`), Section 3.1 competing systems (`equalWeightPortfolio`,
  `baseObj`, vertex optimality), Algorithm 1 epoch loss and gradient update (`epochTaskLoss`,
  `SystemParams`, `gradDescentUpdate`), Appendix E $\hat{\gamma}_j$ initialization, and a concrete
  end-to-end witness.

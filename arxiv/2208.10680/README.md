# Formalization of `arXiv:2208.10680v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Marques Alves, *"Projective splitting with backward, half-forward and
proximal-Newton steps"*, `arXiv:2208.10680v2` (`math.OC`, 2022), proved in
`namespace Papers.arxiv_2208_10680` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
M. Marques Alves, *"Projective splitting with backward, half-forward and proximal-Newton steps"*,
`arXiv:2208.10680v2` (`main.tex`).

### 1. Lemma 2.4 (, `main.tex` lines 719–734)

- **Source statement**: Let $T : \mathcal{H} \rightrightarrows \mathcal{H}$ be a maximal monotone
  operator on a real Hilbert space $\mathcal{H}$, let $D : \mathcal{H} \to \mathcal{H}$ be a
  continuously differentiable operator, let $(s^k)$ and $(u^k)$ be bounded sequences in
  $\mathcal{H}$, and let $(\rho^k)$ be a bounded sequence of positive real numbers. Lemma 2.4
  asserts that the sequence $(x^k)$ defined by
  $x^k = J_{\rho^k(T + D_{(u^k)})}(s^k)$, where $D_{(u)}(x) = D(u) + D'(u)(x - u)$ is the first-order
  Taylor linearization from `\eqref{eq:lin.app}`, is bounded.
- **Observation**: Lemma 2.4 is placed in the general preliminaries of Section 2 before the
  standing smooth-operator hypotheses of Section 3 (`\eqref{eq:prop.smooth}` in Assumption `(A5)`,
  namely monotonicity of $D$ and $m$-Lipschitz continuity of $D'$) are introduced. The proof of
  Lemma 2.4 invokes both properties implicitly:
  1. Line 741 cites `2012-Rockafellar-Dontchev-book` to assert that $T + D_{(u^k)}$ is maximal
     monotone so that its resolvent $J_{\rho^k(T + D_{(u^k)})}$ is everywhere single-valued and
     nonexpansive; this requires $D'(u^k)$ to be monotone, i.e., $D$ to be monotone.
  2. Line 740 invokes Lemma 2.3 to bound $r^k = a + D_{(u^k)}(w)$ uniformly in
     $k$ over the bounded sequence $(u^k)$; in infinite-dimensional Hilbert spaces, mere continuous
     Fréchet differentiability (`ContDiff ℝ 1 D`) does not imply boundedness of $(D(u^k))$ or
     $(D'(u^k))$ on bounded sets without Lipschitz continuity of $D'$ (or boundedness on bounded
     sets).
- **Verified counterexamples (`Papers/arxiv_2208_10680/LinearizedResolventCounterexamples.lean`)**:
  - `Papers.arxiv_2208_10680.lemma_bound_counterexample_nonmonotone`: on $\mathcal{H} = \mathbb{R}$
    with maximal monotone $T = 0$, $D(x) = -x$ ($C^1$ with $0$-Lipschitz derivative), bounded
    sequences $s^k = 1$, $u^k = 0$, and $\rho^k = 1 - (k + 2)^{-1} \in (0, 1)$, every set-valued
    resolvent $J_{\rho^k(T + D_{(u^k)})}(s^k) = \{k + 2\}$ is single-valued yet $(x^k) = (k + 2)$ is
    unbounded.
  - `Papers.arxiv_2208_10680.lemma_bound_counterexample_nonlipschitz_fderiv`: on the separable
    infinite-dimensional Hilbert space $\mathcal{H} = \ell^2(\mathbb{N}; \mathbb{R})$ with maximal
    monotone $T = 0$, bounded sequences $s^k = 0$, $\rho^k = 1$, and unit-norm basis vectors
    $u^k = e_k$, there exists a continuously Fréchet-differentiable monotone operator
    $D : \ell^2(\mathbb{N}; \mathbb{R}) \to \ell^2(\mathbb{N}; \mathbb{R})$ satisfying
    $D(u^k) = (k + 1) e_k$ and $D'(u^k) = 0$, so that every resolvent
    $J_{\rho^k(T + D_{(u^k)})}(s^k) = -(k + 1) e_k$ is single-valued yet unbounded.
- **Amended formalization (`Papers/arxiv_2208_10680/SmoothPerturbation.lean`)**:
  `Papers.arxiv_2208_10680.isBounded_range_resolvent_opAdd_linearization` states Lemma 2.4 with
  the explicit hypotheses `IsMonotoneOperator D` and `LipschitzWith m (fderiv ℝ D)` from Section 3's
  standing Assumption `(A5)`, which hold at every downstream call site in Sections 4 and 5 (including
  the case $D = 0, m = 0$ in Lemma 4.3(b)).

## Source & Attribution

- **Title**: *Projective splitting with backward, half-forward and proximal-Newton steps*
- **Author(s)**: M. Marques Alves
- **Copyright**: Copyright © 2022 M. Marques Alves (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.10680 (`arXiv:2208.10680v2`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, algorithms, lemmas, propositions, corollaries, and theorems from Sections 1–5 of
`arXiv:2208.10680v2` are formalized on real Hilbert spaces and canonical monotone-operator and
weak-topology carriers (`MonotoneOperator.IsMaximalMonotone`, `MonotoneOperator.resolvent`,
`MonotoneOperator.linearization`, `Metric.IsFejerMonotone`, `WeakSpace ℝ E`, `WithLp 2`, and
`PiLp 2`), verified solely under standard Lean axioms with zero custom axioms or external
megatheorems:

- **Composite four-operator monotone inclusion (Sections 1 & 3)**: multi-block inclusion
  $0 \in \sum_{i=1}^{n-1} G_i^*(A_i + B_i + C_i + D_i)(G_i z) + (A_n + B_n + C_n + D_n)(z)$ with
  maximal monotone $A_i$, $\ell_i$-Lipschitz monotone $B_i$, extended $\beta_i$-cocoercive $C_i$
  ($\beta_i \in (0, \infty]$), and $C^1$ monotone $D_i$ with $m_i$-Lipschitz Fréchet derivative,
  together with the Kuhn–Tucker extended solution set $\mathcal{S}$ in the $\gamma$-weighted product
  Hilbert space $\boldsymbol{\mathcal{H}}$.
- **Generic separation-projection method, graph projections & smooth perturbations (Section 2)**:
  Lemma 2.1 (`SepProjTrace` boundedness, weak convergence, and
  $\limsup_{k \to \infty} \varphi_k(p^k) \le 0$), Lemma 2.2 (closed-form orthogonal projections onto
  $\mathrm{gra}(G)$ and $\mathrm{gra}(G)^\perp$), Lemma 2.3 (quadratic Taylor remainder bound for
  $D_{(u)}$), and Lemma 2.4 (boundedness of linearized resolvent sequences, paired with the boundary
  counterexamples documented in `## Formalization Notes`).
- **Convergence analysis of the main projective splitting algorithm (Section 4)**: Lemma 4.1
  (three-point inner-product inequality on $\mathrm{Gr}(A_i)$), Proposition 4.2 (specialization of
  the generic separation-projection method and boundedness of $(z^k, w^k)$), Lemma 4.3 (uniform
  positivity and boundedness of $(\rho_i^k)$, $(x_i^k)$, and $(y_i^k)$), Lemma 4.4 (two-sided
  Lipschitz step bounds on non-smooth blocks), Proposition 4.5 (quadratic lower bounds on
  $\Delta_i^k$ and $\varphi_k(p^k)$), Lemma 4.6 (bounded separator gradients and strong asymptotic
  regularity $G_i z^k - x_i^k \to 0$, $w_i^k - y_i^k \to 0$, $\sum_i G_i^* y_i^k \to 0$,
  $x_i^k - G_i x_n^k \to 0$), and Theorem 4.7 (`AlgMainTrace.weak_convergence`,
  `AlgMainTrace.weak_convergence_components`, and `exists_weakly_convergent_algMainTrace`), plus an
  infinite-dimensional 3-block $\ell^2(\mathbb{N}; \mathbb{R})$ non-stationary instantiation.
- **Proximal-Newton subproblem & bracketing-bisection procedure (Section 5)**: Lemma 5.1,
  Corollary 5.2, Proposition 5.3, Lemmas 5.4–5.7 (including the geometric bracketing invariants of
  Figure 1), well-definedness and finite termination for the two-stage bracketing-bisection
  procedure (Proposition 5.8), and unconditional constructive trace realization
  (`exists_algMainTrace_with_stepBounds`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2208_10680.lean` | Top-level umbrella re-exporting all modules of the formalization |
| `Papers/arxiv_2208_10680/WeightedProduct.lean` | Extended-real cocoercivity (`invBeta`, `IsExtCocoercive`) and $\gamma$-weighted Hilbert product spaces (`WeightedHilbertProd`, `ExtendedSpace`, `BlockSpace`) |
| `Papers/arxiv_2208_10680/Defs.lean` | Composite four-operator problem `CompositeInclusion`, extended solution set $\mathcal{S}$, `SplittingThresholds`, `AlgMainTrace`, and `StepBounds` |
| `Papers/arxiv_2208_10680/SmoothPerturbation.lean` | Lemma 2.3, amended Lemma 2.4, maximal monotonicity of $T + D_{(u)}$, and Brézis–Crandall–Pazy perturbation for $A_i + B_i + C_i + D_i$ |
| `Papers/arxiv_2208_10680/LinearizedResolventCounterexamples.lean` | Genuine-carrier counterexamples on $\mathbb{R}$ and $\ell^2(\mathbb{N}; \mathbb{R})$ for the standalone statement of Lemma 2.4 |
| `Papers/arxiv_2208_10680/SeparationProjection.lean` | Continuous affine Riesz gradients, generic separation-projection method (Lemma 2.1), and graph subspace projections (Lemma 2.2) |
| `Papers/arxiv_2208_10680/ExtendedSolutionSet.lean` | Maximal monotonicity of $T_b$ and $R \times S$, closedness and convexity of $\mathcal{S}$, and Lemma 4.1 |
| `Papers/arxiv_2208_10680/SeparatorBounds.lean` | Affine separator decomposition (Proposition 4.2(b,c)), Lemma 4.4, and per-block $\Delta_b^k$ lower bounds (Proposition 4.5(a,b)) |
| `Papers/arxiv_2208_10680/IterateBoundedness.lean` | Proposition 4.2(a,d,e,f), Lemma 4.3(a–d), Proposition 4.5(c,d), and Lemma 4.6(a–c) |
| `Papers/arxiv_2208_10680/WeakConvergence.lean` | Theorem 4.7 weak convergence, end-to-end constructive convergence, and 3-block $\ell^2(\mathbb{N}; \mathbb{R})$ instantiation |
| `Papers/arxiv_2208_10680/ResolventDisplacement.lean` | Linearized resolvent displacement map $\psi(\rho) = \rho \|J_{\rho(A + D_{(u)})}(u + \rho v) - u\|$ (Lemma 5.1, Corollary 5.2) |
| `Papers/arxiv_2208_10680/ScalingGaugeBisection.lean` | Subhomogeneous scaling gauges, Lemmas 5.4–5.7, and Figure 1 bracketing-bisection invariants |
| `Papers/arxiv_2208_10680/ProximalNewtonSubproblem.lean` | Proximal-Newton line-search subproblems (Problem A, Problem B, and Proposition 5.3) |
| `Papers/arxiv_2208_10680/BracketingProcedure.lean` | Two-stage bracketing-bisection procedure, Proposition 5.8 finite termination, and constructive `AlgMainTrace` realization |

# Multivariate Permutation Entropy, a Cartesian Graph Product Approach (`arXiv:2203.00550v1`)

## Formalization Notes

All references below are to the compiled LaTeX source `Graph_product_Final.tex` (`arXiv:2203.00550v1`):

1. **Section II-C (, line 173) — Walk-neighborhood mean vs. adjacency-matrix power formula**:
   Line 173 writes
   $$y_i^{kL} = \frac{1}{|\mathcal{N}_{kL}(i)|} \sum_{j \in \mathcal{N}_{kL}(i)} x_j = \frac{1}{|\mathcal{N}_{kL}(i)|} (\mathbf{A}^{kL}\mathbf{X})_i.$$
   While the two expressions coincide when $k L \in \{0, 1\}$ or when at most one directed walk of length $k L$ connects any pair of vertices (for example, on the directed path $\vec{P}_n$ or any out-forest), on general graphs — including Cartesian box products such as $\vec{P}_3 \square K_2$ at $k L = 2$ — multiple distinct walks of length $k L$ can share the same endpoints, so $(\mathbf{A}^{kL}\mathbf{X})_i$ weights each reachable vertex $j \in \mathcal{N}_{kL}(i)$ by walk multiplicity rather than $1$. Following the primary definition in `InformationTheory.graphWalkMean`, our formalization uses the unweighted neighborhood-set mean $|\mathcal{N}_{kL}(i)|^{-1} \sum_{j \in \mathcal{N}_{kL}(i)} x_j$, and establishes the exact walk-multiplicity condition $(A_D^r)_{v, w} \le 1$ together with the $\vec{P}_3 \square K_2$ separation witness in `InformationTheory.graphWalkMean_eq_adjMatrix_pow_mulVec_div` and `InformationTheory.graphWalkMean_orientedPath_three_boxProd_top_indicator`.

2. **Section III (lines 187 and 205) — Index notation for $\vec{P}_n$ and $\mathcal{V}(\mathcal{G}_{\mathbf{U}})$**:
   - Line 187 states that $\vec{P}_n$ has vertices $\{1, 2, \dots, n\}$ and arcs $(i, i + 1)$ for $1 \le i \le k - 1$ (a typographical slip for $1 \le i \le n - 1$).
   - Line 205 writes $\mathcal{V}(\mathcal{G}_{\mathbf{U}}) = \mathcal{V}(\vec{P}_n \square I_p) = \mathcal{V}(\vec{P}_n) \times \mathcal{V}(I_p) = \mathbb{Z}_n \times \mathbb{Z}_p$ as shorthand for the finite index product $\{1, \dots, n\} \times \{1, \dots, p\}$ without cyclic wraparound on the directed path $\vec{P}_n$.
   The formalization represents the vertex sets via `Fin n` and `Fin p` with `Digraph.orientedPath n`.

3. **Section IV, Proposition 1(2) (, line 257) — Index symbol in single-sample reduction**:
   Proposition 1 introduces $\mathbf{U} = \{u_{t, s}\}_{t = 1, 2, \dots, n}^{s = 1, 2, \dots, p}$ with $n$ time samples and $p$ channels, and item (1) treats $p = 1$ (single channel). Item (2) writes *"If $s = 1$, then $\mathrm{MPE}_G(\mathbf{U}) = \mathrm{PE}_G$"*, using the channel index symbol $s$ in place of the sample count $n = 1$ (a single time slice across $p$ channels). Theorem `Papers.arxiv_2203_00550.multivariatePermEntropy_single_sample` formalizes the exact reduction at $n = 1$.

## Source & Attribution

- **Title**: *Multivariate permutation entropy, a Cartesian graph product approach*
- **Author(s)**: John Stewart Fabila-Carrasco, Chao Tan, Javier Escudero
- **Copyright**: Copyright © 2022 John Stewart Fabila-Carrasco, Chao Tan, Javier Escudero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00550 (`arXiv:2203.00550v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, constructions, reductions, and asymptotic
results of `arXiv:2203.00550v1` completely under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`):

- **Baseline permutation entropies** (`Papers/arxiv_2203_00550/Baselines.lean`):
  - Single-scale block multivariate permutation entropy $\mathrm{MMPE}(U, m, L)$ (Morabito et al., 2012),
    including joint channel-pattern frequencies $\pi_{s, \pi}$, marginal decomposition
    $P(\pi) = \sum_s \pi_{s, \pi}$, channel-average decomposition, $[0, 1]$ bounds, positive affine
    invariance, constant-signal vanishing, and channel-permutation symmetry.
  - Two-dimensional delay-embedding permutation entropy $\mathrm{PE}_{2\mathrm{D}}(U, m_1, m_2, L_1, L_2)$
    (Morel & Humeau-Heurtier, 2021), including admissible window counts, $[0, 1]$ bounds, positive
    affine invariance, and constant-signal vanishing.
- **Cartesian box-product signal digraphs and $\mathrm{MPE}_G$** (`Papers/arxiv_2203_00550/SignalGraph.lean`):
  - Definition 1: $\mathcal{G}_{\mathbf{U}} = \vec{P}_n \square I_p$ and its
    default complete-interaction instance $\vec{P}_n \square K_p$, with adjacency, looplessness,
    outdegree/indegree additivity, arc count $(n - 1) p + n |\mathcal{E}(I_p)|$, and active-vertex
    characterizations.
  - Example 1: concrete verification for $n = 7, p = 4$ with
    $K_4$ ($28$ vertices, $108$ directed arcs) and with the undirected path $P_4$ ($28$ vertices,
    $66$ directed arcs).
  - Definition 2: graph-product multivariate permutation entropy
    $\mathrm{MPE}_G(U, m, L) = \mathrm{PE}_{\vec{P}_n \square I_p}(U, m, L)$, with $[0, 1]$ bounds,
    positive affine invariance, constant-signal vanishing, channel-digraph isomorphism invariance,
    and channel-permutation symmetry.
- **Reductions, asymptotics, and dynamical-system benchmarks** (`Papers/arxiv_2203_00550/Properties.lean`):
  - Proposition 1(1): exact reduction $\mathrm{MPE}_G(U, m, L) = \mathrm{PE}(U_{\cdot, 0}, m, L)$
    when $p = 1$ ($m \ge 1$, loopless $I_1$).
  - Proposition 1(2): exact reduction $\mathrm{MPE}_G(U, m, L) = \mathrm{PE}_{I_p}(U_{0, \cdot}, m, L)$
    for a single time slice $n = 1$.
  - Proposition 1(3): exact reduction $\mathrm{MPE}_G(U, m, L) = \mathrm{MMPE}(U, m, L)$
    when $I_p = \bot$ ($p$ isolated channels, $m \ge 1$).
  - Proposition 1(4): reduction to $\mathrm{PE}_{\vec{P}_n \square \vec{P}_p}$ on
    the $(n \times p)$ directed grid when $I_p = \vec{P}_p$, together with an explicit witness
    showing why $\mathrm{MPE}_G(U) \approx \mathrm{PE}_{2\mathrm{D}}$ is approximate rather than an
    exact identity.
  - Proposition 1(5): for identical channels $U(t, s) = x(t)$ at $(m, L) = (2, 1)$,
    exact ordinal-pattern agreement on all $p(n - 1)$ interior vertices for every loopless $I_p$,
    the quantitative $1 / n$ pattern-frequency boundary bound when $I_p$ is sink-free, and
    asymptotic convergence $|\mathrm{MPE}_G(U_n, 2, 1) - \mathrm{PE}(x_n, 2, 1)| \to 0$ as
    $n \to \infty$.
  - Section V-A: discrete-time Hénon map trajectory construction, recurrence laws,
    $[0, 1]$ entropy bounds, and a concrete coupling-sensitivity separation witness between
    $\mathrm{MPE}_G$ and $\mathrm{MMPE}$. Empirical simulation tables and plots in Section V
    (Lorenz ODE numerical experiments) are not numerical theorems and are outside scope.

## Section-to-Module Mapping

| Source Section (`Graph_product_Final.tex`) | Lean Module |
|:--- |:--- |
| Section II-B, Table I | `Papers/arxiv_2203_00550/Baselines.lean` |
| Section III, Definition 1, Example 1 | `Papers/arxiv_2203_00550/SignalGraph.lean` |
| Section IV, Definition 2, Table I | `Papers/arxiv_2203_00550/SignalGraph.lean` |
| Section IV, Proposition 1, Section V-A | `Papers/arxiv_2203_00550/Properties.lean` |
| Root export module | `Papers/arxiv_2203_00550.lean` |

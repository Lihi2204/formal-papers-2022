# Existence and Uniqueness of Solutions to Bogomol'nyi-Prasad-Sommerfeld Equations on Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuanyang Hu, *"Existence and uniqueness of solutions to Bogomol'nyi-Prased-Sommerfeld equations on graphs"*, `arXiv:2202.09546` (`arXiv:2202.09546v2`, 2024).

## Formalization Notes

Source formalized: Yuanyang Hu, *"Existence and uniqueness of solutions to Bogomol'nyi-Prased-Sommerfeld equations on graphs"*, `arXiv:2202.09546` (`arXiv:2202.09546v2`, `BPSairxiv.tex`, submitted February 19, 2022, updated February 6, 2024).

### 1. Componentwise Vortex Bound in Theorem 2.1 and Lemma 3.2 for $l \ge 2$

- **Compiled source location (`arXiv:2202.09546v2`, `BPSairxiv.tex`)**:
  - Section 2, Theorem 2.1 (`BPSairxiv.tex:132–134`): states that the first BPS system Eq. (3) (`BPSairxiv.tex:117–119`) admits a unique solution if and only if $\max_{1 \le j \le l} \{N_j\} < \frac{l + 1}{4\pi} |V|$.
  - Section 3, Lemma 3.2 (`BPSairxiv.tex:227–229`, and `BPSairxiv.tex:330` of its proof): states that if $\max_{1 \le j \le l} \{N_j\} < \frac{l + 1}{4\pi} |V|$, then Eq. (3) admits a solution, deducing on line 330 from Eq. (11) (`BPSairxiv.tex:201–203`) that $K_i > 0$ for $i = 1, \dots, l$.
- **Mathematical note**:
  Integrating Eq. (8) (`BPSairxiv.tex:174–176`) over $V$ yields Eq. (11):
  $$
    \int_V e^{u_j^0 + v_j}\,d\mu = |V| - 4\pi N_j + \frac{4\pi}{l + 1} \sum_{i=1}^l N_i =: K_j, \qquad j = 1, \dots, l.
  $$
  Since $\int_V e^{u_j}\,d\mu > 0$ for any solution, positivity $K_j > 0$ for every $j \in \{1, \dots, l\}$ is necessary, and the variational proof of Lemma 3.2 establishes that $K_j > 0$ for every $j \in \{1, \dots, l\}$ is also sufficient. Summing $K_i > 0$ shows $\frac{4\pi}{l + 1} \sum_{i=1}^l N_i < l |V|$, so $K_j > 0$ for all $j$ indeed implies the necessary bound $\max_{1 \le j \le l} N_j < \frac{l + 1}{4\pi} |V|$ of Lemma 3.1 (`BPSairxiv.tex:179–181`).

  When all vortex counts coincide ($N_1 = \dots = N_l$, and in particular when $l = 1$), $K_j = |V| - \frac{4\pi}{l + 1} N_j$, so $\max_{1 \le j \le l} N_j < \frac{l + 1}{4\pi} |V|$ is equivalent to $K_j > 0$ for all $j$. For $l \ge 2$ with unequal vortex counts, however, $\max_{1 \le j \le l} N_j < \frac{l + 1}{4\pi} |V|$ does not imply $K_j > 0$ for all $j$:
  - On the connected finite complete graph $G = K_3$ (`⊤ : SimpleGraph (Fin 3)`) with constant positive vertex measure $\mu(x) = 10/3$ ($|V| = 10$), unit symmetric edge weights $w_{xy} = 1$, $l = 2$, positive vortex counts $(N_1, N_2) = (2, 1)$, and pairwise distinct vortex vertices $p_{1,1} = 0$, $p_{1,2} = 1$, $p_{2,1} = 2$, every standing and local assumption of Section 2 holds and $\max\{N_1, N_2\} = 2 < \frac{3 \cdot 10}{4\pi} = \frac{15}{2\pi}$, yet $K_1 = 10 - 8\pi + \frac{4\pi}{3}(2 + 1) = 10 - 4\pi < 0$, so system Eq. (3) admits no solution.
  - Note also that system Eq. (3) is the specialization $N = l$, $g^2 = 2l$, $e^2 = 2(l + 1)$, $\theta^2 = 1$ of the second BPS system Eq. (4) (`BPSairxiv.tex:122–129`), for which Theorem 2.2 (`BPSairxiv.tex:136–143`) gives the matching componentwise condition $N_j < \frac{|V|}{4\pi} + \frac{1}{l + 1} \sum_{i=1}^l N_i$ (compare also X. Han, *Ann. Henri Poincaré* 15 (2014), 2467–2487, Theorem 1.1).
- **Lean formalization (`Papers/arxiv_2202_09546/FirstBPSSystem.lean`)**:
  - **Counterexample**: `Papers.arxiv_2202_09546.firstBPS_max_bound_not_sufficient_counterexample` verifies on $K_3$ with $\mu \equiv 10/3$, $w \equiv 1$, $l = 2$, $N = (2, 1)$, and distinct vortex points that all standing assumptions and $N_j < \frac{2 + 1}{4\pi}|V|$ hold while no solution exists.
  - **Necessary bound of Lemma 3.1**: `Papers.arxiv_2202_09546.firstBPS_lt_of_exists_solution` and `Papers.arxiv_2202_09546.firstBPS_sup_lt_of_exists_solution` prove the paper's stated necessary inequality $\max_{1 \le j \le l} N_j < \frac{l + 1}{4\pi} |V|$ unconditionally.
  - **Sharp amended Lemma 3.2 and Theorem 2.1**: `Papers.arxiv_2202_09546.exists_firstBPSSolution_of_bound` and `Papers.arxiv_2202_09546.existsUnique_firstBPSSolution_iff` prove that a unique solution exists if and only if $N_j < \frac{|V|}{4\pi} + \frac{1}{l + 1} \sum_{i=1}^l N_i$ for every $j \in \{1, \dots, l\}$, and `Papers.arxiv_2202_09546.existsUnique_firstBPSSolution_iff_of_const_vortex` and `Papers.arxiv_2202_09546.existsUnique_firstBPSSolution_fin1_iff` recover the paper's formula whenever $N_1 = \dots = N_l$ or $l = 1$.

### 2. Explicit Hypotheses and Notation Conventions

- **Nonzero gauge couplings ($e \ne 0$, $g \ne 0$)**: In Section 2 and Section 4 of `BPSairxiv.tex`, the ratio $(g/e)^2$ in Theorem 2.2 (`BPSairxiv.tex:136–143`), positive definiteness of the coupling matrix $H$ (`BPSairxiv.tex:409`), the explicit inverse $H^{-1}$ in Eq. (49) (`BPSairxiv.tex:469`), and $1/g^2, 1/e^2$ (`BPSairxiv.tex:483`) implicitly require $e \ne 0$ and $g \ne 0$ (`BPSairxiv.tex:129`). In the Lean formalization (`Papers/arxiv_2202_09546/SecondBPSSystem.lean`), `he : e ≠ 0` and `hg : g ≠ 0` are stated explicitly as hypotheses in Theorem 2.2 (`existsUnique_secondBPSSolution_iff`) and Lemmas 4.1–4.2 (`secondBPS_bound_of_exists_solution`, `exists_secondTransformedSolution_of_bound`, and related results).
- **Graph connectedness**: The standing connectedness assumption of Section 2 (`G.Connected`, `BPSairxiv.tex:96`) is stated explicitly as a hypothesis in Lemma 2.4 (`poincare_inequality`, `BPSairxiv.tex:158–161`).
- **Edge-weight support and vortex-site generality**: `graphLaplacian`, `graphGradient`, and `carrDuChamp` sum only over adjacent pairs `G.Adj x y`, so symmetric positivity on edges suffices without requiring `w x y = 0` on non-edges (`BPSairxiv.tex:98–99`). Similarly, the main characterizations `existsUnique_firstBPSSolution_iff` and `existsUnique_secondBPSSolution_iff` hold for arbitrary `N : Fin l → ℕ`, `n : Fin N → ℕ`, and `p` without needing positivity of multiplicities or distinctness of vortex sites (`BPSairxiv.tex:120, 129`), while the $K_3$ counterexample and non-vacuity witnesses explicitly verify positivity and pairwise distinctness.
- **Cholesky index typo in `BPSairxiv.tex:250`**: The piecewise definition of the lower-triangular Cholesky matrix $B$ in `BPSairxiv.tex:250` prints $i < j$ instead of $j < i$ for the nonzero subdiagonal entries, whereas $B^{-1}$ (`BPSairxiv.tex:257–263`) and Eqs. (18)–(20) (`BPSairxiv.tex:281–296`) use the lower-triangular convention $j < i$; `firstCholeskyMatrix` follows $j < i$ and verifies $B B^T = A$.
- **Notation alignment with `arXiv:2202.09546v2`**: The constant parameter $\theta$ in Eq. (4) and Theorem 2.2 (`BPSairxiv.tex:123, 129, 138`) is formalized under the identifier `v`, and the coupling matrix $H$ together with its upper-triangular Cholesky decomposition $H = S^T S$ (Eq. (40), `BPSairxiv.tex:410–412`) are formalized as `secondCouplingMatrix` and `secondCholeskyMatrix`.

## Source & Attribution

- **Title**: *Existence and uniqueness of solutions to Bogomol'nyi-Prased-Sommerfeld equations on graphs*
- **Author(s)**: Yuanyang Hu
- **Copyright**: Copyright © 2022 Yuanyang Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.09546 (`arXiv:2202.09546` / `arXiv:2202.09546v2`); arXiv math.AP (2022, updated 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, main theorems, and constrained variational results of `arXiv:2202.09546v2` (Sections 2–4) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems. All paper-specific declarations reside in `namespace Papers.arxiv_2202_09546`.

## Mathematical Overview & Module Mapping

Let $G = (V, E)$ be a connected finite simple graph (`SimpleGraph V` with `[Fintype V]` and `G.Connected`) equipped with a positive vertex measure $\mu : V \to (0, \infty)$ of total volume $|V| = \sum_{x \in V} \mu(x)$ and symmetric positive edge weights $w_{xy} = w_{yx} > 0$ on edges, with discrete Laplacian
$$
  \Delta u(x) = \frac{1}{\mu(x)} \sum_{y \sim x} w_{yx}\bigl(u(y) - u(x)\bigr)
$$
and weighted Dirac mass $\delta_p(x)$ normalized so that $\int_V u\,\delta_p\,d\mu = u(p)$.

| Paper Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Section 2 (Eqs. (1)–(2), Lemmas 2.3–2.4) | `Papers/arxiv_2202_09546/WeightedGraphSobolev.lean` | Volume $|V|$, weighted integral $\int_V u\,d\mu$, Dirac mass $\delta_p$, discrete gradient $\nabla f(x)$, Laplacian $\Delta u$, carré du champ $\Gamma(u,v)$, gradient length $|\nabla u|$, discrete Green identities, Sobolev Hilbert space $W^{1,2}(V)$ (`GraphSobolev`), precompactness (`sobolev_exists_subseq_tendsto`), Poincaré inequality (`poincare_inequality`), zero-mean Poisson solvability (`greenBackground`), and Cholesky exponential variational solver. |
| Section 2 & Section 3 (Eq. (3), Theorem 2.1, Eqs. (7)–(27), Lemmas 3.1–3.2) | `Papers/arxiv_2202_09546/FirstBPSSystem.lean` | First $l$-component BPS vortex system $\Delta u_j = e^{u_j} + \sum_{i=1}^l e^{u_i} - (l+1) + 4\pi \sum_{s=1}^{N_j} \delta_{p_{j,s}}$, lower-triangular Cholesky factorization $A = B B^T$, energy functional $I(\mathbf{q})$, necessary vortex bounds (`firstBPS_lt_of_exists_solution`, `firstBPS_sup_lt_of_exists_solution`), sharp existence and uniqueness (`existsUnique_firstBPSSolution_iff`), equal-vortex / $l = 1$ recovery (`existsUnique_firstBPSSolution_iff_of_const_vortex`, `existsUnique_firstBPSSolution_fin1_iff`), and $K_3$ counterexample and existence witnesses. |
| Section 2 & Section 4 (Eqs. (4)–(6), Theorem 2.2, Eqs. (34)–(82), Lemmas 4.1–4.2) | `Papers/arxiv_2202_09546/SecondBPSSystem.lean` | Second $N$-component $U(1) \times SU(N)$ BPS vortex system $\Delta u_i = \sum_{j=1}^N a_{ij}(e^{u_j} - \theta^2) + 4\pi \sum_{s=1}^{n_i} \delta_{p_{i,s}}$ (with $\theta$ formalized as `v`), closed-form inverse $H^{-1}$, recursive upper-triangular Cholesky factorization $H = S^T S$ for all $e \ne 0, g \ne 0$, energy functional $J(\mathbf{v})$, sharp necessary and sufficient characterization (`existsUnique_secondBPSSolution_iff`), constrained minimization with vanishing Lagrange multipliers (`secondLagrangeMultipliers_eq_zero`, `exists_constrainedMinimizer_secondEnergyFunctional`), and $K_3$ non-vacuity witness (`existsUnique_secondBPSSolution_k3_example`). |

## Main Formalized Results

1. **Sobolev Precompactness & Discrete Poincaré Inequality (Lemmas 2.3–2.4)**:
   - `sobolev_isCompact_closure_of_isBounded` and `sobolev_exists_subseq_tendsto`: every bounded sequence in $W^{1,2}(V)$ (`GraphSobolev`) admits a convergent subsequence in $W^{1,2}(V)$.
   - `poincare_inequality`: on any connected finite weighted graph, there exists $C > 0$ depending only on $(G, \mu, w)$ such that $\int_V u^2\,d\mu \le C \int_V |\nabla u|^2\,d\mu$ whenever $\int_V u\,d\mu = 0$.
2. **First Multi-Component BPS Vortex System (Theorem 2.1 & Lemmas 3.1–3.2)**:
   - `existsUnique_firstBPSSolution_iff`: the first BPS system admits a unique solution if and only if
     $$
       N_j < \frac{|V|}{4\pi} + \frac{1}{l + 1} \sum_{i=1}^l N_i \qquad \text{for all } j \in \{1, \dots, l\}.
     $$
   - When $N_1 = \dots = N_l$ (in particular for $l = 1$), this condition simplifies to $\max_{1 \le j \le l} N_j < \frac{l + 1}{4\pi} |V|$ (`existsUnique_firstBPSSolution_iff_of_const_vortex`, `existsUnique_firstBPSSolution_fin1_iff`). For $l \ge 2$ with unequal vortex counts, see `## Formalization Notes` and `firstBPS_max_bound_not_sufficient_counterexample`.
3. **Second $U(1) \times SU(N)$ BPS Vortex System & Constrained Minimization (Theorem 2.2, Lemmas 4.1–4.2 & Section 4)**:
   - `existsUnique_secondBPSSolution_iff`: for nonzero couplings $e \ne 0$ and $g \ne 0$, the second BPS system admits a unique solution if and only if (writing `v` for $\theta$)
     $$
       n_i < \frac{g^2 \theta^2}{8\pi N} |V| + \frac{1}{N}\left(1 - \frac{1}{N}\left(\frac{g}{e}\right)^2\right) \sum_{j=1}^N n_j \qquad \text{for all } i \in \{1, \dots, N\}.
     $$
   - `secondLagrangeMultipliers_eq_zero` and `exists_constrainedMinimizer_secondEnergyFunctional`: under the same vortex bound, all Lagrange multipliers along the exponential mass constraints $I_i(\mathbf{v}) = q_i$ vanish identically, and the constrained minimization problem attains a unique minimizer solving the Cholesky-transformed BPS system.

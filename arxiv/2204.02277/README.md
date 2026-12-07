# An Introduction to Complex Game Theory (`arXiv:2204.02277v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record compiled statement discrepancies identified during the formalization of Nick
Dimou, *An Introduction to Complex Game Theory* (`arXiv:2204.02277v2`,
`main.tex`), together with compiling Lean 4 counterexamples and
amended statements proved under standard Lean axioms.

### 1. Boundary characterization at $c = 0$ in Theorem 2.4 and Remark 2.6

- **Compiled location**: `main.tex` lines 120–147 (Theorem 2.4) and lines 155–165 (Remark 2.6).
- **Note**: Theorem 2.4 quantifies over arbitrary $c \in \mathbb{C}^m$ (matching its
  downstream invocation via Corollary 2.5 on $c = A^* z$ in Lemma 4.12, where $A^* z$ may vanish),
  while part (2) claims that every optimal feasible solution $z^0$ of $\min_{z \in S} \mathrm{Re}(c^* z)$
  lies in $\partial S$, dividing by $\|c\|^2$ on line 142. When $c = 0$ and $S \subseteq \mathbb{C}^m$
  ($m \ge 1$) is a convex polytope with nonempty interior, interior points of $S$ are optimal and
  do not belong to $\partial S$. The same holds for the maximization problem $(II)$ in Remark 2.6.
- **Counterexamples**:
  - `Papers.arxiv_2204_02277.exists_convexPolytope_isMinLPOptimal_not_mem_frontier`
    (`Papers/arxiv_2204_02277/GeometricPreliminaries.lean`): constructs the square polytope
    $S = \mathrm{co}\{1+i, 1-i, -1+i, -1-i\} \subset \mathbb{C}^1$ with $c = 0$ and $z^0 = 0 \in S^{\circ}$,
    which is optimal for $(I)$ with $z^0 \notin \partial S$.
  - `Papers.arxiv_2204_02277.exists_convexPolytope_isMaxLPOptimal_not_mem_frontier`
    (`Papers/arxiv_2204_02277/GeometricPreliminaries.lean`): analogous witness for $(II)$.
- **Amended statements**:
  - Part (1) (`exists_isMinLPOptimal_of_isPolytope`) and Corollary 2.5
    (`exists_extremePoint_isMinLPOptimal_of_isPolytope`) hold unconditionally for all
    $c \in \mathbb{C}^m$ (including $c = 0$), and likewise for $(II)$ in Remark 2.6.
  - Parts (2) and (3) are proved under the sharp nondegeneracy hypothesis $c \neq 0$
    (`mem_frontier_of_isMinLPOptimal`, `isSupportingHyperplane_of_isMinLPOptimal`,
    `mem_frontier_of_isMaxLPOptimal`, `isSupportingHyperplane_of_isMaxLPOptimal`).

### 2. Intermediate Player $II$ security-level expressions in Definitions 4.3 and 4.8

- **Compiled location**: `main.tex` line 368 (Definition 4.3)
  and line 422 (Definition 4.8).
- **Note**: Line 368 writes
  $$\overline{h} := \max_{i \in \mathcal{I}} \min_{j \in \mathcal{J}} (-\mathrm{Re}((d^i)^* A d^j)) = \min_{j \in \mathcal{J}} \max_{i \in \mathcal{I}} \mathrm{Re}((d^i)^* A d^j),$$
  and line 422 writes the analogous equality for $\overline{v}$. The middle expression omits an
  outer minus sign and reverses the player quantifiers relative to the right-hand minimax
  expression; for example, on the constant $2 \times 2$ all-ones matrix $A = E$, the middle
  expression evaluates to $-1$ while the right-hand side evaluates to $+1$. Every subsequent result
  in Sections 4–9 uses the minimax right-hand expressions.
- **Counterexamples**:
  - `Papers.arxiv_2204_02277.exists_pureUpperValue_ne_sup_inf_neg` and
    `Papers.arxiv_2204_02277.exists_mixedUpperValue_ne_sSup_sInf_neg`
    (`Papers/arxiv_2204_02277/SecurityLevels.lean`).
- **Amended statements**:
  - `pureUpperValue` and `mixedUpperValue` (`Papers/arxiv_2204_02277/Defs.lean`) formalize the
    minimax right-hand definitions, and `pureUpperValue_eq_neg_sup_inf_neg` and
    `mixedUpperValue_eq_neg_maximinValue_neg` (`Papers/arxiv_2204_02277/SecurityLevels.lean`)
    establish the corrected identities
    $\overline{h} = -\max_{j \in \mathcal{J}} \min_{i \in \mathcal{I}} (-\mathrm{Re}((d^i)^* A d^j))$
    and $\overline{v} = -\sup_{w \in S^n_\beta} \inf_{z \in S^m_\alpha} (-\mathrm{Re}(z^* A w))$.

### 3. Intermediate conic homogenization $(P6)/(D6)$ and $A$ vs. $A^*$ in $(P^*)/(D^*)/(\tilde{P})/(\tilde{D})$

- **Compiled location**: `main.tex` lines 605, 678, 690, 700 (proof
  of Theorem 5.2) and lines 1147, 1157, 1168, 1178 (Section 8 Step 4).
- **Note**:
  1. In the intermediate cone problems $(P6)$ (line 605) and $(D6)$ (line 678), the constraints
     $\mathrm{Re}(z'^* A w) \ge 1$ for all $w \in \hat{\mathcal{T}}$ and
     $\mathrm{Re}(z^* A w') \le 1$ for all $z \in \hat{\mathcal{S}}$ retain the constant $1$
     instead of the homogenized right-hand sides $\mathrm{Re}(e^* w)$ and $\mathrm{Re}(e^* z)$
     used in $(P^*)$ and $(D^*)$. Because $0 \in \hat{\mathcal{T}}$, literal $(P6)$ has empty
     feasible set ($\mathrm{Re}(z'^* A \cdot 0) = 0 < 1$).
  2. In the display equations for $(P^*), (D^*), (\tilde{P}), (\tilde{D})$ (lines 690, 700, 1147,
     1157, 1168, 1178), the dual-cone constraints write $A z' - e \in (\hat{\mathcal{T}})^*$ and
     $-A^* w' + e \in (\hat{\mathcal{S}})^*$, interchanging $A$ and $A^*$ relative to the ambient
     dimensions $A \in \mathbb{C}^{m \times n}$, $z' \in \mathbb{C}^m$, $w' \in \mathbb{C}^n$
     (which require $A^* z' - e \in \mathbb{C}^n$ and $-A w' + e \in \mathbb{C}^m$, matching
     $(P1)$ on line 540, $(D1)$ on line 618, and the block matrix $M$ on line 1186).
- **Counterexample**:
  - `Papers.arxiv_2204_02277.not_exists_literal_P6_feasible`
    (`Papers/arxiv_2204_02277/MinimaxTheorem.lean`): proves that for every $A, \alpha, \beta$ with
    $0 \le \beta$, no $z' \in \hat{\mathcal{S}}$ satisfies $\mathrm{Re}(z'^* A w) \ge 1$ for all
    $w \in \hat{\mathcal{T}}$.
- **Amended statements**:
  - `IsPrimalConicFeasible`, `IsDualConicFeasible` (`Defs.lean`) and `IsRelaxedPrimalFeasible`,
    `IsRelaxedDualFeasible` (`Basic.lean`) use the dimensionally consistent homogenized
    constraints $A^* z' - e \in (\hat{\mathcal{T}})^*$ and $-A w' + e \in (\hat{\mathcal{S}})^*$.
  - With this homogenization, $(P5) \leftrightarrow (P^*)$ and $(D5) \leftrightarrow (D^*)$ hold
    exactly (`isPrimalConicFeasible_iff_forall_mixedStrategySet`,
    `isDualConicFeasible_iff_forall_mixedStrategySet`), completing the constructive conic-duality
    proof of Theorem 5.2 (`mixedLowerValue_eq_mixedUpperValue`, `exists_isComplexNashEquilibrium`,
    which itself requires no modification) and the 4-block complex LCP equivalence in Section 8
    Step 4 (`isComplexLCPSolution_step4_iff`, `GameSolution.lean`).

### 4. Submatrix equalizing solutions and the elimination condition in Remark 7.6, Section 8 Step 3, and Example 8.1

- **Compiled location**: `main.tex` lines 1105–1107 (Remark 7.6),
  lines 1138–1141 (Section 8 Step 3), and lines 1216–1260 (Example 8.1).
- **Note**: Remark 7.6 and Section 8 Step 3 state that solving the complex equalizing
  systems (7.5)/(7.6) (equivalently (8.1)/(8.2) with argument bounds (8.3)) on a post-elimination
  submatrix $A'$ automatically ensures the Section 6 elimination condition on every eliminated row
  or column of the original matrix $A$. While solving (7.5)/(7.6) on the **full** matrix $A$ forces
  $\mathrm{Im}((z)^* A e^j)$ (resp. $\mathrm{Im}((e^i)^* A w)$) to be constant across all columns
  (resp. rows) of $A$, solving only on a reduced submatrix $A'$ imposes no constraint on an
  eliminated column or row. In Example 8.1, with
  $$A = \begin{pmatrix} 2 & 1 + i & 5 + 2i \\ 3 + i & 3 & 4 - i \end{pmatrix}, \qquad \alpha = \frac{\pi}{4}, \qquad \beta = \frac{5\pi}{12},$$
  the third column is indeed weakly dominated by the first column, and
  $\overline{z^0} = (\frac{2}{5} + \frac{i}{5}, \frac{3}{5} - \frac{i}{5})^T$,
  $w^0 = (\frac{4}{5} + \frac{3}{5}i, \frac{1}{5} - \frac{3}{5}i)^T$ form an equalizing complex
  Nash equilibrium of the $2 \times 2$ reduced game $G_{\mathcal{C}}(A')$ with value
  $v_{A'} = \frac{12}{5}$. However, on the eliminated third column,
  $\mathrm{Im}((\overline{z^0})^* A e^3) = 0 \neq \frac{4}{5} = \mathrm{Im}((\overline{z^0})^* A e^1)$,
  so $(\overline{z^0}, (w^0_1, w^0_2, 0))$ is not a complex Nash equilibrium of $G_{\mathcal{C}}(A)$
  (against Player $II$'s pure strategy $d_{1,3} = (\frac{1}{2} + b_2 i, 0, \frac{1}{2} - b_2 i) \in S^3_{5\pi/12}$
  with $b_2 = \frac{2 + \sqrt{3}}{2}$, Player $I$'s payoff drops to
  $\frac{29 - 4\sqrt{3}}{10} < \frac{12}{5}$), and the true value of $G_{\mathcal{C}}(A)$ satisfies
  $v_A < \frac{12}{5}$.
- **Counterexamples**:
  - `Papers.arxiv_2204_02277.im_dotProduct_example81Matrix_col2_ne_col0`
    (`Papers/arxiv_2204_02277/GameSolution.lean`): proves failure of the column elimination
    condition on column 3.
  - `Papers.arxiv_2204_02277.not_isComplexNashEquilibrium_example81Matrix`
    (`Papers/arxiv_2204_02277/GameSolution.lean`): disproves the claimed Nash equilibrium on the
    full $2 \times 3$ game.
  - `Papers.arxiv_2204_02277.gameValue_example81Matrix_lt`
    (`Papers/arxiv_2204_02277/GameSolution.lean`): proves $v_A < \frac{12}{5}$ for the full
    $2 \times 3$ game.
- **Amended statements**:
  - Full-matrix Remark 7.6: `col_elimination_cond_of_solvesComplexSystemI`,
    `col_pair_elimination_cond_of_solvesComplexSystemI`,
    `row_elimination_cond_of_solvesComplexSystemII`, and
    `row_pair_elimination_cond_of_solvesComplexSystemII`
    (`Papers/arxiv_2204_02277/EqualizingStrategies.lean`).
  - Guarded Section 8 Step 3 submatrix lifting (assuming the Section 6 elimination condition on the
    eliminated column or row): `isComplexNashEquilibrium_insertNth_col_of_solvesUnconstrainedSystems`
    and `isComplexNashEquilibrium_insertNth_row_of_solvesUnconstrainedSystems`
    (`Papers/arxiv_2204_02277/GameSolution.lean`).
  - Verified Example 8.1 computations: `pureLowerValue_example81Matrix`
    ($\underline{h} = \frac{7 - \sqrt{3}}{4}$), `pureUpperValue_example81Matrix`
    ($\overline{h} = 3$), `colWeaklyDominatedByCol_example81Matrix`,
    `solvesUnconstrainedSystems_example81Submatrix`, and
    `isComplexNashEquilibrium_example81Submatrix` (exact equilibrium and value $v_{A'} = \frac{12}{5}$
    on the $2 \times 2$ reduced game $G_{\mathcal{C}}(A')$).

## Source & Attribution

- **Title**: *An Introduction to Complex Game Theory*
- **Author(s)**: Nick Dimou
- **Copyright**: Copyright © 2022 Nick Dimou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.02277 (`arXiv:2204.02277v2`); DOI: https://doi.org/10.48550/arXiv.2204.02277; arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete Lean 4 formalization of Nick Dimou, *An Introduction to Complex Game Theory* (`arXiv:2204.02277v2`, `main.tex`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or `sorry`s.

All declarations live in `namespace Papers.arxiv_2204_02277`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Fin m → ℂ`, `Matrix (Fin m) (Fin n) ℂ`, `Complex.arg`, `Convex.IsPolytope`, `TauCeti.complexToRealEuclidean`, `ProperCone`, conic Slater/KKT strong duality in `PaperLib.Optimization.Conic.Duality`, and `GameTheory.IsNashEquilibriumOn` / `maximinValue` / `minimaxValue` in `PaperLib.Optimization.GameTheory.ZeroSum`).

Every compiled definition, proposition, lemma, theorem, corollary, remark, and example in Sections 2–9 of `arXiv:2204.02277v2` is formalized faithfully, including the constructive conic-duality proof of the Complex Minimax Theorem (Section 5) and the 4-block Complex Linear Complementarity Problem equivalence (Section 8 Step 4). Four statement discrepancies identified in the source preprint are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Sections / Contents |
|:--- |:--- |
| `Papers/arxiv_2204_02277.lean` | Public umbrella re-exporting all modules below |
| `Papers/arxiv_2204_02277/Defs.lean` | Sections 2–5 definitions: `realInner`, `dualCone`, `hyperplane`, `IsSupportingHyperplane`, `IsMinLPOptimal`, `IsMaxLPOptimal`, `IsComplexLCPSolution`, `mixedStrategySet` ($S^m_\alpha$), `pureStrategyVec` / `pureStrategySet` ($T^m_\alpha$), `ComplexNormalFormGame`, `matrixComplexNormalFormGame`, `complexPayoff`, security levels ($\underline{h}, \overline{h}, \underline{v}, \overline{v}, v_A$), equilibria, and conic programs $(P^*), (D^*)$ |
| `Papers/arxiv_2204_02277/Basic.lean` | Sections 6–9 definitions: Definitions 6.1–6.6 (weak/strict row, pair, and mixed domination), `eliminateRow`/`eliminateCol`, equalizing strategies and complex linear systems, Step 4 relaxed conic problems $(\tilde{P}), (\tilde{D})$ and 4-block complex LCP $(M, q, \gamma)$, and fair/square/skew-Hermitian/symmetric games |
| `Papers/arxiv_2204_02277/GeometricPreliminaries.lean` | Section 2: bipolar cone characterization, Theorem 2.1, Proposition 2.2, Theorem 2.3, Theorem 2.4 (with $c = 0$ counterexamples), Corollary 2.5, Remark 2.6, dual sector cones, and nontrivial complex LCP witness |
| `Papers/arxiv_2204_02277/StrategyPolytope.lean` | Section 3: complex sector-argument algebra, Theorem 3.1 (convexity, Propositions 1–2, exact $m^2$ extreme points), and Theorem 3.2 (constructive polytope decomposition of $S^m_\alpha$) |
| `Papers/arxiv_2204_02277/SecurityLevels.lean` | Section 4: Propositions 4.4–4.5, Corollary 4.6, Proposition 4.7, $2 \times 2$ pure duality-gap example, Weierstrass attainment and Definition 4.3/4.8 upper-value notes, Propositions 4.9–4.10, Corollary 4.11 with rectangularity, Lemma 4.12, Theorem 4.13, and Proposition 4.14 |
| `Papers/arxiv_2204_02277/MinimaxTheorem.lean` | Section 5: Lemma 5.1, full $(P1)$–$(P^*)$ and $(D1)$–$(D^*)$ reduction chain (with literal $(P6)$ counterexample), Slater KKT conic strong duality on zero-imaginary-sum subspaces, and Theorem 5.2 (Complex Minimax Theorem) |
| `Papers/arxiv_2204_02277/StrategyDomination.lean` | Section 6: domination hierarchy (Definitions 6.1–6.6), Remark 6.7 security bounds, Lemmas 6.8 and 6.10, and Theorems 6.9 and 6.11 (weak/strict, row/column elimination under the imaginary-part elimination condition) |
| `Papers/arxiv_2204_02277/EqualizingStrategies.lean` | Section 7: Lemma 7.2, Theorem 7.3, Proposition 7.4, Theorem 7.5 (including equation (7.7)), full-matrix Remark 7.6, and nonexistence of smallest equalizing arguments |
| `Papers/arxiv_2204_02277/GameSolution.lean` | Section 8: Step 3 unconstrained linear systems, Step 4 relaxed conic duality and 4-block complex LCP equivalence, and Example 8.1 (verified submatrix equilibrium together with counterexamples to unguarded lifting to the full $2 \times 3$ game) |
| `Papers/arxiv_2204_02277/SymmetricGames.lean` | Section 9: common-argument bridge, skew-Hermitian payoff antisymmetry, Proposition 9.6, Theorem 9.7 (optimal-strategy symmetry, equilibrium diagonalization, fairness $v = 0$), and concrete non-degenerate witnesses for symmetric games and smallest equalizing arguments |

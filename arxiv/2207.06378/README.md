# Linear Programming Constrained by Weighted Power Mean Fuzzy Relational Equalities (`arXiv:2207.06378v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following minor statement discrepancies in `arXiv:2207.06378v1` (`main.tex`) were identified and resolved during formalization. All items below are proved under standard Lean axioms.

### 1. Section 2, Theorem 3 (`main.tex:158`): Boundary Tie Condition for Minimality of $\underline{X}(i, j_0)$

- **Source statement**: For $S(a_i, b_i) \ne \emptyset$ and $j_0 \in J(i)$, Theorem 3 states unconditionally that $\underline{X}(i, j_0)$ is a minimal solution of $S(a_i, b_i)$.
- **Note**: In the proof (`main.tex:160`), if $x' \in S(a_i, b_i)$ satisfies $x' \le \underline{X}(i, j_0)$ and $x' \ne \underline{X}(i, j_0)$, then $x'_j = 0$ for all $j \ne j_0$ and $x'_{j_0} < \underline{X}(i, j_0)_{j_0}$. The proof concludes $\varphi(a_i, x') = \varphi(a_{i j_0}, x'_{j_0}) < b_i$, assuming $\varphi(a_{ij}, 0) = w^{1/p} a_{ij} < b_i$ for every $j \ne j_0$. When a boundary tie $a_{ij} = b_i / w^{1/p}$ occurs at some $j \ne j_0$ while $\underline{X}(i, j_0)_{j_0} > 0$, we have $\varphi(a_{ij}, 0) = b_i$, so $\underline{X}(i, j) = \mathbf{0} \in S(a_i, b_i)$ satisfies $\mathbf{0} \lneq \underline{X}(i, j_0)$.
- **Formalized resolution & counterexample**:
  - `Papers.arxiv_2207_06378.theorem3_isMinimal_rowMinSol` (in [`FeasibleRegion.lean`](Papers/arxiv_2207_06378/FeasibleRegion.lean)) includes the exact necessary and sufficient side condition `solveCoord w p (a j₀) b = 0 ∨ ∀ j ≠ j₀, (a j : ℝ) < (b : ℝ) / w ^ (1 / p)` (whose necessity and sufficiency are proved in `theorem3_isMinimal_rowMinSol_iff`).
  - `Papers.arxiv_2207_06378.theorem3_boundary_counterexample` constructs the concrete counterexample $n = 2$, $w = 1/2$, $p = 1$, $a = (1/2, 1)$, $b = 1/2$, $j_0 = 0$, where $S(a, b) \ne \emptyset$ and $0 \in J(a, b)$, yet $\underline{X}(i, 0) = (1/2, 0)$ is strictly above $\mathbf{0} = (0, 0) \in S(a, b)$.
  - Theorem 4 (`theorem4_rowFeasibleSet_eq_iUnion`) does not depend on minimality of $\underline{X}(i, j)$ and holds without side conditions.

### 2. Section 4, Corollary 3 (`main.tex:222`): Standing Feasibility Hypothesis $S(A, b) \ne \emptyset$

- **Source statement**: Corollary 3 states that if $\varphi(a_{i j_0}, x_{j_0}) < b_i$ for all $x \in S(A, b)$, then resetting $a_{i j_0}$ to $0$ is an equivalence operation ($S(A', b) = S(A, b)$).
- **Note**: When $S(A, b) = \emptyset$ (for instance, because $a_{i j_0} > b_i / w^{1/p}$), the hypothesis $\forall x \in S(A, b), \varphi(a_{i j_0}, x_{j_0}) < b_i$ holds vacuously, whereas resetting $a_{i j_0}$ to $0$ can enlarge the feasible region from $\emptyset$ to a nonempty set.
- **Formalized resolution & counterexample**:
  - `Papers.arxiv_2207_06378.corollary3_resetEntry_of_nonempty` (in [`SimplificationAndOptimization.lean`](Papers/arxiv_2207_06378/SimplificationAndOptimization.lean)) states Corollary 3 under the standing feasibility hypothesis `(feasibleSet w p A b).Nonempty` of Sections 3–5.
  - `Papers.arxiv_2207_06378.corollary3_unrepaired_counterexample` constructs the concrete $1 \times 2$ counterexample $w = 1/2$, $p = 1$, $A = [1\;\; 1/2]$, $b = [1/4]$, $i = 0$, $j_0 = 0$, where $S(A, b) = \emptyset$ so the strict inequality holds vacuously, yet resetting $a_{00} = 1$ to $0$ yields $S(A', b) \ne \emptyset$.
  - Both simplification rules (`lemma4_first_simplification` and `lemma5_second_simplification`) satisfy $a_{i j_0} \le b_i / w^{1/p}$ automatically and hold unconditionally without assuming $S(A, b) \ne \emptyset$.

### 3. Section 5, Corollary 4 (`main.tex:252`): Cross-Reference Numbering Typo

- **Source statement**: Corollary 4 refers to "$x^*$ as defined in Theorem 5".
- **Note**: Theorem 5 (`main.tex:198`) establishes the cell decomposition $S(A, b) = \bigcup_{e \in E} [\underline{X}(e), \overline{X}]$, whereas $x^*$ is defined in Theorem 6 (`main.tex:244`).
- **Formalized resolution**: `Papers.arxiv_2207_06378.corollary4_optSol_optimal` (in [`SimplificationAndOptimization.lean`](Papers/arxiv_2207_06378/SimplificationAndOptimization.lean)) directly uses `optSol` from Theorem 6 (`theorem6_optSol_lower_bound`).

## Source & Attribution

- **Title**: *A fast algorithm for the linear programming problem constrained with the Weighted power mean-Fuzzy Relational Equalities (WPM-FRE)*
- **Author(s)**: Amin Ghodousian, Sara Zal
- **Copyright**: Copyright © 2022 Amin Ghodousian, Sara Zal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.06378 (`arXiv:2207.06378v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and the complete $5 \times 7$ numerical example of `arXiv:2207.06378v1` (`main.tex`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given weight $w \in (0, 1)$, exponent $p > 0$, fuzzy matrix $A \in [0, 1]^{m \times n}$, fuzzy vector $b \in [0, 1]^m$, and cost vector $c \in \mathbb{R}^n$, the problem is
$$\min_{x \in [0, 1]^n} c^T x \quad \text{subject to} \quad (A \varphi x)_i = \max_{j \in \{1, \dots, n\}} \bigl(w a_{ij}^p + (1 - w) x_j^p\bigr)^{1/p} = b_i \quad (i = 1, \dots, m).$$

Every declaration in this formalization is isolated inside `namespace Papers.arxiv_2207_06378`, using `unitInterval` (`[0, 1]`), `Matrix`, `Finset`, `Set.Icc`, `Convex ℝ`, and `IsMinOn`.

## Module Structure

- [`Papers/arxiv_2207_06378.lean`](Papers/arxiv_2207_06378/): Root export module importing all four submodules.
- [`Basic.lean`](Papers/arxiv_2207_06378/Basic.lean): Weighted power mean operator `wpm`, row and matrix max-WPM compositions (`rowWpmComp`, `matWpmComp`), feasible sets (`rowFeasibleSet`, `feasibleSet`), and single-coordinate solvability analysis (`lemma1_empty_of_gt_div_rpow`, `lemma2_lt_of_lt_threshold`, `solveCoord`, `lemma3_unique_sol`).
- [`FeasibleRegion.lean`](Papers/arxiv_2207_06378/FeasibleRegion.lean): Index-set partition `rowUpperIdxSet` ($J^-(i)$), `rowInftyIdxSet` ($J^\infty(i)$), and `rowActiveIdxSet` ($J(i)$); single-equation feasibility (`theorem1_rowFeasibleSet_nonempty_iff`) and solution characterization (`corollary1_mem_rowFeasibleSet_iff`); unique row maximum `rowMaxSol` (`theorem2_isGreatest_rowMaxSol`) and minimal candidate solutions `rowMinSol` (`remark1_rowMaxSol_eq_rowMinSol`, `theorem3_isMinimal_rowMinSol`, `theorem3_isMinimal_rowMinSol_iff`, `theorem3_boundary_counterexample`, `theorem3_nondegenerate_witness`); single-equation union decomposition (`theorem4_rowFeasibleSet_eq_iUnion`); global upper bound `matMaxSol`, active choice selections `activeChoiceSet` / `activeChoiceFinset`, cell lower bounds `choiceMinSol`, closed convex cell decomposition (`theorem5_feasibleSet_eq_iUnion`, `cell_isClosed_and_convex`), and global feasibility criterion (`corollary2_feasibleSet_nonempty_iff`).
- [`SimplificationAndOptimization.lean`](Papers/arxiv_2207_06378/SimplificationAndOptimization.lean): Equivalence operations (`IsEquivOp`, `resetEntry`), the two simplification rules (`corollary3_resetEntry_of_nonempty`, `corollary3_unrepaired_counterexample`, `corollary3_nondegenerate_witness`, `lemma4_first_simplification`, `lemma5_second_simplification`), linear objective decomposition (`linearObj`, `negCostObj`, `posCostObj`), subproblem optimality (`matMaxSol_isMin_negCostObj`, `exists_choiceMinSol_isMin_posCostObj`), and global optimal solution construction (`optSol`, `theorem6_optSol_lower_bound`, `corollary4_optSol_optimal`, `exists_optSol_optimal`).
- [`NumericalExample.lean`](Papers/arxiv_2207_06378/NumericalExample.lean): Complete formalization of the Section 6 $5 \times 7$ numerical example ($w = 3/4, p = 3$), verifying $J^-(i) = \emptyset$, the exact sets $J(i)$ and $J^\infty(i)$, $|E| = 24$, feasibility via $\overline{X} \in S(A, b)$, reduction from $24$ to $2$ active selections via Lemmas 4 and 5, exact characterization of the two minimal solutions (`ex_minimal_solutions`), optimality of $\underline{X}(e_1)$ for $Z_2$ (`ex_choice1_isMin_posCostObj`), exact global optimality of $x^*$ from $e_1 = [2, 1, 6, 3, 4]$ (0-based `![1, 0, 5, 2, 3]`), and $|c^T x^* - (-15.4085)| < 10^{-4}$ (`ex_optObj_approx`).

## Source Statement Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Problem (1)–(2) (`main.tex:58–67`) | `wpm`, `rowWpmComp`, `matWpmComp`, `rowFeasibleSet`, `feasibleSet` |
| Lemma 1 (`main.tex:93`) | `lemma1_empty_of_gt_div_rpow` |
| Lemma 2 (`main.tex:100`) | `lemma2_lt_of_lt_threshold` |
| Lemma 3 (`main.tex:106`) | `solveCoord`, `lemma3_unique_sol` |
| Theorem 1 (`main.tex:116`) | `theorem1_rowFeasibleSet_nonempty_iff`, `rowFeasibleSet_nonempty_iff_idxSet` |
| Definition 1 (`main.tex:122`) | `rowUpperIdxSet`, `rowInftyIdxSet`, `rowActiveIdxSet` |
| Corollary 1 (`main.tex:130`) | `corollary1_mem_rowFeasibleSet_iff`, `mem_rowFeasibleSet_iff_solveCoord` |
| Definition 2 & Theorem 2 (`main.tex:140–144`) | `rowMaxSol`, `theorem2_isGreatest_rowMaxSol` |
| Definition 3, Remark 1 & Theorem 3 (`main.tex:150–158`) | `rowMinSol`, `remark1_rowMaxSol_eq_rowMinSol`, `theorem3_isMinimal_rowMinSol`, `theorem3_isMinimal_rowMinSol_iff`, `theorem3_boundary_counterexample`, `theorem3_nondegenerate_witness` |
| Theorem 4 (`main.tex:168`) | `theorem4_rowFeasibleSet_eq_iUnion` |
| Definitions 4–6 (`main.tex:182–190`) | `matMaxSol`, `activeChoiceSet`, `activeChoiceFinset`, `choiceMinSol` |
| Theorem 5 (`main.tex:198`) | `theorem5_feasibleSet_eq_iUnion`, `cell_isClosed_and_convex` |
| Corollary 2 (`main.tex:208`) | `corollary2_feasibleSet_nonempty_iff` |
| Definition 7 (`main.tex:218`) | `IsEquivOp`, `resetEntry` |
| Corollary 3 (`main.tex:222`) | `corollary3_resetEntry_of_nonempty`, `corollary3_unrepaired_counterexample`, `corollary3_nondegenerate_witness` (see `## Formalization Notes`) |
| Lemma 4 (`main.tex:226`) | `lemma4_first_simplification` |
| Lemma 5 (`main.tex:232`) | `lemma5_second_simplification` |
| Section 5 Subproblems $Z_1, Z_2$ (`main.tex:240`) | `matMaxSol_isMin_negCostObj`, `exists_choiceMinSol_isMin_posCostObj` |
| Theorem 6 (`main.tex:244`) | `optSol`, `theorem6_optSol_lower_bound` |
| Corollary 4 (`main.tex:252`) | `corollary4_optSol_optimal`, `exists_optSol_optimal` |
| Section 6 Example (`main.tex:258–278`) | `exA`, `exB`, `exC`, `ex_activeChoiceFinset_card`, `ex_simplification_equiv`, `ex_minimal_solutions`, `ex_choice1_isMin_posCostObj`, `ex_optSol_optimal`, `ex_optObj_approx` |

# DPMS: An ADD-Based Symbolic Approach for Generalized MaxSAT Solving

Lean 4 formalization of Anastasios Kyrillidis, Moshe Y. Vardi, and Zhiwei Zhang, *"DPMS: An ADD-Based Symbolic Approach for Generalized MaxSAT Solving"* (`arXiv:2205.03747v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Table 1 (`DPMS.tex:314`, ) — ADD Size Bound for Linear Pseudo-Boolean Constraints**:
   - **Compiled source statement**: Row 4 of Table 1 (`DPMS.tex:314`) lists the reduced ADD size of a linear pseudo-Boolean constraint $\sum_{i=1}^l w_i x_i \ge \theta$ as $O(M \cdot l)$, where $l$ is the number of variables in the constraint and $M = \max_i |w_i|$ is the largest coefficient magnitude.
   - **Note**: Every cardinality constraint $\sum_{i=1}^l x_i \ge k$ is a linear pseudo-Boolean constraint with unit weights $w_i = 1$ ($M = 1$). Under an $O(M \cdot l)$ bound, unit-weight constraints would admit $O(l)$-node reduced ADDs. However, for the majority constraint $\sum_{i=0}^{2m-1} x_i \ge m$ ($l = 2m$, $M = 1$, $m \ge 1$), every pair $(i, s)$ with $0 \le i < m$ and $0 \le s \le i$ produces a distinct internal branch node at variable $i$ with residual threshold $m - s$, giving a tight lower bound of $\frac{m(m+1)}{2} + 2 = \Omega(l^2)$ distinct subdiagrams.
   - **Compiling counterexample**:
     - `PaperLib.Data.AlgebraicDecisionDiagram.Constraints.dagSize_cardNatADD_majority_ge` and `exists_pb_dagSize_gt_linear_bound` (with `pbNatADD_const_one_eq_cardNatADD` and concrete $m = 4$ witness `majority_m4_benchmark_witness` showing `dagSize ≥ 12 > 8 = 1 * (2 * 4)`).
     - `Papers.arxiv_2205_03747.exists_pbConstraint_dagSize_gt_linear_bound` and `Papers.arxiv_2205_03747.majority_pbConstraint_m4_witness` in `Papers/arxiv_2205_03747/ExtensionsAndBenchmarks.lean`, constructing explicit unit-weight `ConstraintOn` instances `ConstraintOn.ofPB Finset.univ (fun _ ↦ 1) m 1` with `M = 1` and `l = 2 * m` variables whose compiled reduced ADDs exceed `C * (1 * l)` for every constant `C : ℕ`.
   - **Sharp amended bound**: After branching on the first $i$ variables ($0 \le i < l$) with $|w_j| \le M$, the remaining threshold $\theta - \sum_{j=0}^{i-1} w_j x_j$ lies in $[\theta - iM, \theta + iM]$, which contains $2iM + 1$ integers. Summing over $0 \le i < l$ together with the two terminal leaves yields the tight bound
     $$2 + \sum_{i=0}^{l-1} (2iM + 1) = 2 + l + M \cdot l(l - 1) \le 2 + (2M + 1)l^2 = O(M \cdot l^2),$$
     proved in `PaperLib.Data.AlgebraicDecisionDiagram.Constraints.dagSize_pbADD_le` / `dagSize_pbADD_le_sq` and `Papers.arxiv_2205_03747.dagSize_compileConstraintADD_ofPB_le`.

## Source & Attribution

- **Title**: *DPMS: An ADD-Based Symbolic Approach for Generalized MaxSAT Solving*
- **Author(s)**: Anastasios Kyrillidis, Moshe Y. Vardi, Zhiwei Zhang
- **Copyright**: Copyright © 2022 Anastasios Kyrillidis, Moshe Y. Vardi, Zhiwei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.03747 (`arXiv:2205.03747v1`); arXiv cs.AI (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes all mathematical definitions, propositions, algorithms, and theorems from the compiled preprint (`DPMS.tex`, `arXiv:2205.03747v1`) under standard Lean axioms:

- **Pseudo-Boolean calculus & problem formulations (Section 3)**: Boolean assignments, sub-assignments, pseudo-Boolean addition, variable elimination (`max` / `min`), `argmax` / `argmin`, discrete Boolean derivatives, irrelevance, sign indicators, weighted hybrid constraints (CNF clauses, XOR parity, cardinality, and linear pseudo-Boolean inequalities), and MaxSAT, Min-MaxSAT, and MinSAT definitions.
- **Project-join trees & graded trees (Sections 4.1 & 4.3)**: Early optimization (`prop:earlyMaximization`), project-join trees, bottom-up node valuations (`defn:valuation`), MaxSAT correctness (`theo:correctness`), `(X, Y)`-graded project-join trees for Min-MaxSAT and Max-MinSAT, and canonical star and two-level graded tree constructions.
- **Reduced ordered ADDs & symbolic algorithms (Sections 4.2 & 4.4)**: Reusable reduced ordered ADD foundation (`PaperLib.Data.AlgebraicDecisionDiagram.{Basic,Operations,Constraints}`) establishing Bryant–Bahar canonicity, essential variables, exponential size bounds, and constraint DAG size bounds ($O(l)$ for CNF clauses and XOR, $O(l^2)$ for cardinality, $O(M \cdot l^2)$ for linear pseudo-Boolean constraints, and $\Omega(l^2)$ for majority constraints), together with constraint compilation bridges, maximizer propositions (`prop:maximizer`, `prop:argmaxAndDerivative`), active-ADD and reverse-stack invariants, MaxSAT correctness (`theo:maximizerAlg`), and Min-MaxSAT Skolem function synthesis.
- **Complexity & branch-and-bound pruning (Sections 4.5, 4.6 & 5)**: Node variable support, tree width, bipartite incidence-graph treewidth upper bound, `O(k * 2^k * |f|)` complexity bounds (`theo:treewidth`), extended-real (`EReal`) bound pruning, and exact width `k` for Experiment 1 chain hybrid formulas.

Empirical solver runtimes from Section 5 (hardware benchmarks of external solvers) are outside mathematical theorem proving; for Experiment 1, the synthetic chain hybrid formula family and its exact tree width `k` are formalized. See `## Formalization Notes` for a mathematical statement discrepancy in Table 1 regarding pseudo-Boolean constraint ADD size bounds.

## Module Structure

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `PaperLib.Data.AlgebraicDecisionDiagram.Basic` | ADD carrier, reduction, canonicity, size | `AlgebraicDecisionDiagram`, `IsReduced`, `eq_of_isReduced_of_eval_eq`, `mem_vars_iff_essential`, `dagSize_le_two_pow_sub_one` |
| `PaperLib.Data.AlgebraicDecisionDiagram.Operations` | ADD synthesis, composition, elimination, calculus | `apply`, `compose`, `elimMax`, `elimMin`, `deriv`, `sgnBool`, `compose_sgnBool_deriv_eq_elimMax`, `compileOnFinset` |
| `PaperLib.Data.AlgebraicDecisionDiagram.Constraints` | Hybrid constraint ADD encodings & bounds | `clauseADD`, `xorADD`, `cardADD`, `pbADD`, `dagSize_cardNatADD_majority_ge`, `exists_pb_dagSize_gt_linear_bound` |
| `Papers.arxiv_2205_03747.Preliminaries` | Section 3.1–3.2 | `PbFun`, `pbElimMax`, `pbElimMin`, `pbDeriv`, `pbSgn`, `ConstraintOn`, `ConjunctiveFormula`, `maxSATVal`, `minMaxSATVal` |
| `Papers.arxiv_2205_03747.ProjectJoinTree` | Sections 4.1 & 4.3 | `early_maximization`, `ProjectJoinTree`, `IsProjectJoinTree`, `nodeValuation`, `root_nodeValuation_eval_false_eq_maxSATVal`, `IsGradedProjectJoinTree`, `root_gradedNodeValuation_eq_minMaxSATVal` |
| `Papers.arxiv_2205_03747.ADDExecution` | Sections 4.2 & 4.4 (Alg. 2, `prop:maximizer`, `prop:argmaxAndDerivative`) | `compileConstraintADD`, `pbMaximizer_step`, `pbArgmax_iff_pbSgn_pbDeriv`, `computeValuationADD`, `eval_computeValuationADD` |
| `Papers.arxiv_2205_03747.MaximizerSynthesis` | Sections 4.2–4.4 (Algs. 1 & 3, `theo:maximizerAlg`, Skolem synthesis) | `activeADDList_sum_invariant`, `constructMaximizer_stack_invariant`, `dpmsSolve_correct`, `dpmsSolveFormula_correct`, `graded_dpms_minMaxSAT_correct` |
| `Papers.arxiv_2205_03747.TreewidthComplexity` | Section 4.5 (`theo:treewidth`) | `nodeVars`, `nodeSize`, `treeWidth`, `incidenceGraph_treewidth_le`, `subtreeWork_le`, `dpmsWork_le_of_nonempty_clauses`, `graded_dpmsWork_le_of_nonempty_clauses` |
| `Papers.arxiv_2205_03747.ExtensionsAndBenchmarks` | Sections 3.2, 4.6 & 5 (Exp. 1), Table 1 counterexample | `pruneBelowADD_iSup_eq_max`, `pruneCostAboveADD_iInf_eq_min`, `treeWidth_chainProjectJoinTree_eq`, `chainHybrid_width3_witness`, `exists_pbConstraint_dagSize_gt_linear_bound` |

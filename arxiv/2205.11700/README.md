# Modeling Asymptotic Complexity Using ACL2 (`arXiv:2205.11700`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Modeling Asymptotic Complexity Using ACL2*
- **Author(s)**: William D. Young
- **Copyright**: Copyright © 2022 William D. Young (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.11700 (`arXiv:2205.11700v1`); DOI: https://doi.org/10.4204/EPTCS.359.9; EPTCS 359, 2022, pp. 83-98
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete formalization of the mathematical definitions, concrete execution traces, functional correctness proofs, and asymptotic complexity theorems in the compiled LaTeX source of `arXiv:2205.11700` (through `\end{document}`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Module Structure & Source Mapping

| Module | Paper Sections | Key Declarations |
| :--- | :--- | :--- |
| [`Papers.arxiv_2205_11700.Language`](Papers/arxiv_2205_11700/Language.lean) | Sections 3.1–3.2 | `Value`, `Env`, `Expr`, `exeval`, `exeval_arith_example`, `Status`, `Stmt`, `run`, `run_steps_add`, `run_seq_ok` |
| [`Papers.arxiv_2205_11700.Asymptotics`](Papers/arxiv_2205_11700/Asymptotics.lean) | Section 1, Section 4.2 | `IsBigOPosInt`, `poly_example_isBigOPosInt`, `poly_example_isBigO`, `acl2Log2`, `ilog2`, `acl2Log2_eq_ilog2_add_one`, `FunctionLogarithmic1`, `FunctionLogarithmic2`, `costIsBigO_logb_of_le_add_mul_acl2Log2` |
| [`Papers.arxiv_2205_11700.BinarySearchSpec`](Papers/arxiv_2205_11700/BinarySearchSpec.lean) | Section 3.3, Section 4.1 | `binarysearch`, `BSState`, `recursiveBSHelper`, `recursiveBS`, `recursiveBS2Helper`, `recursiveBS2`, `recursiveBS_eq_recursiveBS2`, `recursiveBS2_searches`, `recursiveBSHelper_calls_le`, `recursiveBSHelper_succ_calls_le` |
| [`Papers.arxiv_2205_11700.BinarySearch`](Papers/arxiv_2205_11700/BinarySearch.lean) | Sections 3.3, 4.1, 4.2 | `binarysearch_bridge`, `binarysearch_returning_bridge`, `binarysearch_returning_bridge_of_mem`, `binarysearch_correct`, `binarysearch_trace_found`, `binarysearch_trace_notFound`, `binarysearch_trace_timeout`, `binarysearch_steps_le_unconditional`, `binarysearch_steps_le_all`, `binarysearch_logarithmic_lemma`, `binarysearch_logarithmic_nonvacuity`, `worstCaseBinarySearchSteps_isBigO`, `binarysearch_costIsBigO` |
| [`Papers.arxiv_2205_11700.BinarySearchAlt`](Papers/arxiv_2205_11700/BinarySearchAlt.lean) | Section 4.3 | `binarysearchAlt`, `BSAltState`, `recursiveBSAltHelper`, `recursiveBSAlt_eq_recursiveBS2`, `binarysearchAlt_bridge`, `binarysearchAlt_correct`, `binarysearchAlt_path_dependence`, `binarysearchAlt_steps_le_all`, `binarysearchAlt_logarithmic_lemma`, `binarysearchAlt_logarithmic_nonvacuity`, `worstCaseBinarySearchAltSteps_isBigO`, `binarysearchAlt_costIsBigO` |
| [`Papers.arxiv_2205_11700`](Papers/arxiv_2205_11700/) | Umbrella re-export | Re-exports all five modules |

## Main Results

- **Imperative semantics & traces**: Models ACL2 association-list environments (`lookupEnv`, `storeEnv`), strict type-checked expression evaluation `exeval`, and the clocked interpreter `run`, verifying the paper's expression example (`(+ x (* y 10)) = 57` in 5 steps) and all three binary search traces (`77` steps when found, `91` steps when absent, and `33` steps on `count = 1` timeout).
- **Functional correctness & bridge**: Establishes `binarysearch_bridge` relating imperative execution steps directly to recursive call counts (`(25 or 13) + 26 * calls`), proves `recursiveBS_eq_recursiveBS2` and `recursiveBS2_searches`, and combines them in `binarysearch_correct`.
- **Logarithmic complexity & upstream integration**: Proves `binarysearch_logarithmic_lemma` (`FunctionLogarithmic2` with `c = 51`, `n₀ = 26`) together with a concrete length-32 non-vacuity witness (`binarysearch_logarithmic_nonvacuity`), the hypothesis-free step bound `binarysearch_steps_le_all`, Mathlib's `Asymptotics.IsBigO` bound `worstCaseBinarySearchSteps_isBigO`, and the `CslibFrontier` `Cslib.CostIsBigO` bound `binarysearch_costIsBigO`.
- **Branch-order sensitivity**: Models the Section 4.3 variant `binarysearchAlt` testing `key < lst[mid]` before `key == lst[mid]`, proves its path-dependent step formula `(31 or 13) + 20 * leftCalls + 26 * rightCalls` (contrasted explicitly against `binarysearch` in `binarysearchAlt_path_dependence`), and establishes `binarysearchAlt_logarithmic_lemma` (`c = 51`, `n₀ = 26`), `binarysearchAlt_logarithmic_nonvacuity`, and `binarysearchAlt_costIsBigO`.

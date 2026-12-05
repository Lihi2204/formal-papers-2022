# Adaptive Cut Selection in Mixed-Integer Linear Programming (`arXiv:2202.10962v3`)

Lean 4 formalization of the mathematical theory and cut-selection rules in *Adaptive Cut Selection
in Mixed-Integer Linear Programming* by Mark Turner, Thorsten Koch, Felipe Serrano, and Michael
Winkler (`arXiv:2202.10962v3`). All formalized theorems, lemmas, and corollaries are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Adaptive Cut Selection in Mixed-Integer Linear Programming*
- **Author(s)**: Mark Turner, Thorsten Koch, Felipe Serrano, Michael Winkler
- **Copyright**: Copyright © 2022 Mark Turner, Thorsten Koch, Felipe Serrano, Michael Winkler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.10962 (`arXiv:2202.10962v3`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content (`Sections 1, 3, 4` and `Appendix A`)**:
  - General MILP formulation, LP relaxation, mixed-integer feasible set, valid/separating linear
    cuts, integer support (`isp`), objective parallelism (`obp`), efficacy (`eff`), directed cutoff
    distance (`dcd`), convex-combination scoring rule, and four-weight SCIP cut-scoring rule.
  - Parametric 3-variable MILP family $\mathsf{P}(a, d)$, tetrahedron and integer vertex sets,
    candidate valid cuts ($\mathcal{GC}$, $\mathcal{ISC}^n$, $\mathcal{OPC}^n$), closed-form
    symbolic functions $\texttt{a}_{\mathrm{max}}(d)$, $\lambda_{lb}(a, d)$, and
    $\lambda_{ub}(a, d)$ from Appendix A, all 15 intermediate lemmas (`Lemmas A.1–A.15`), the
    single-cut pure cutting-plane process (`Equation (27)`), `Theorem 3.1` and its
    pairwise-disjoint interval refinement (`Equations (29)–(30)`), `Corollary 3.1.1`, and the
    summarized SCIP default cut selector (`Algorithm 1`).
- **Non-theorem empirical sections (`Sections 5–6` and `Appendix B`)**:
  - The graph convolutional neural network (GCNN) architecture, Batch REINFORCE training heuristic,
    and MIPLIB 2017 computational benchmarks contain no mathematical theorems or proofs and are not
    modeled as formal theorems.

## Module Structure

### Shared Integer-Programming Infrastructure (`PaperLib`)

- `PaperLib/Optimization/IntegerProgramming/SimplexTruncation.lean`: Linear minimization over
  finite convex hulls and exact extreme-point geometry of simplex/tetrahedron half-space
  truncations along edges from a separated vertex.
- `PaperLib/Optimization/IntegerProgramming/CutSelection.lean`: Canonical `LinearCut` and
  `MixedIntegerLP` carriers on `Matrix.halfspacePolyhedron` and `mixedIntPoints`, together with
  Euclidean `L²`-normalized cut quality measures (`integerSupport`, `objectiveParallelism`,
  `efficacy`, `directedCutoffDistance`, `simpleCutScore`, `scipCutScore`).

### Paper Formalization (`Papers/arxiv-2202.10962/`, `namespace Papers.arxiv_2202_10962`)

- `Papers/arxiv-2202.10962.lean`: Top-level umbrella re-exporting all paper modules.
- `Papers/arxiv-2202.10962/Defs.lean`: Definitions of `mipInstance a d` and LP relaxation polytope
  (`Equation (7)`), candidate cuts `goodCut`, `intSupCut`, `objParalCut`, `deepObjParalCut`
  (`Equations (9)–(11)`), truncated vertex sets (`Equations (13)–(15)`), and symbolic interval
  functions `maxA`, `lambdaLb`, `lambdaUb`, `shiftedMaxA`, `reverseShiftedMaxA`, and
  `lambdaInterval` (`Appendix A`).
- `Papers/arxiv-2202.10962/Polytope.lean`: Proofs of `Lemma A.1` (`mipInstance_intFeasibleSet_eq`),
  `Lemma A.2` (`extremePoints_addCut_*_lpFeasibleSet`), `Lemma A.3`
  (`deepObjParalCut_separates_intSupCut_newFacet`), and `Lemma A.4`
  (`intSupCut_succ_separates_objParalCut_newFacet`).
- `Papers/arxiv-2202.10962/LPOptimality.lean`: Proofs of `Lemma A.12` (`isLPOptimal_vFrac`),
  `Lemma A.13` (`isLPOptimal_v110_addCut_goodCut`), `Lemma A.14`
  (`exists_isLPOptimal_addCut_intSupCut`), and `Lemma A.15`
  (`exists_isLPOptimal_addCut_objParalCut`), plus the persistent strictly fractional point
  `(1/4, 2, 1/4)`.
- `Papers/arxiv-2202.10962/Region.lean`: Proofs of `Lemma A.5` (`mem_goodCutLambdaSet_iff_scores`),
  `Lemma A.6` (`isGreatest_maxA`), `Lemma A.7` (`goodCutLambdaSet_eq_Icc`, `goodCutRegion_eq`),
  `Lemma A.8` (`lambdaUb_maxA_eq_lambdaLb_maxA`, `simpleCutScore_eq_at_maxA`), `Lemma A.9`
  (`continuousOn_lambdaUb_maxA`, `lambdaUb_maxA_zero_lt_one`), `Lemma A.10`
  (`lambdaUb_sub_lambdaLb_pos`, `lambdaUb_eq_lambdaLb_iff`), and `Lemma A.11`
  (`lambdaInterval_shiftedMaxA_subset`, `lambdaUb_sub_lambdaLb_shiftedMaxA_pos`).
- `Papers/arxiv-2202.10962/CuttingPlane.lean`: Formalization of the single-cut pure cutting-plane
  process (`cuttingPlaneCutsUpTo`, `SolvesToIntOptimality`, `cutsAdded`), exact cut-addition
  dichotomy (`Equation (27)`), and `solvesToIntOptimality_iff_mem_lambdaInterval`.
- `Papers/arxiv-2202.10962/MainTheorem.lean`: Proofs of `Equation (28)`
  (`exists_d_lambdaUb_maxA_eq`), `Theorem 3.1` (`adaptive_cut_selection_main_theorem`),
  pairwise-disjoint interval construction (`Equations (29)–(30)`,
  `adaptive_cut_selection_disjoint_intervals`), `Corollary 3.1.1`
  (`corollary_no_lambda_solves_family`), and SCIP default cut selector `Algorithm 1`
  (`scipDefaultCutSelector`).

## Verification

```bash
lake build --no-ansi -q \
  PaperLib.Optimization.IntegerProgramming.SimplexTruncation \
  PaperLib.Optimization.IntegerProgramming.CutSelection \
  'Papers.arxiv_2202_10962'
lake exe runLinter --no-build \
  PaperLib.Optimization.IntegerProgramming.SimplexTruncation \
  PaperLib.Optimization.IntegerProgramming.CutSelection \
  'Papers.arxiv_2202_10962'
lake exe axioms --module 'Papers.arxiv_2202_10962'
```

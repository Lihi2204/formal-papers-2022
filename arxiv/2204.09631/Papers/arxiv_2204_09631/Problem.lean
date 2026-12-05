module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang and Cosmin G. Petra,
"An optimization algorithm for nonsmooth nonconvex problems with upper-C^2 objective",
arXiv:2204.09631 (arXiv:2204.09631v1), https://arxiv.org/abs/2204.09631. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2204_09631.ProblemCore
public import Papers.arxiv_2204_09631.BundleSubproblem

/-!
# Problem Formulations, Clarke KKT Optimality, and Simplified Bundle Subproblem

Umbrella module re-exporting `Papers.«arxiv-2204.09631».ProblemCore` and
`Papers.«arxiv-2204.09631».BundleSubproblem` so downstream consumers of
`Papers.«arxiv-2204.09631».Problem` receive all problem formulations, box geometry, Clarke KKT
necessity theorems, upper-$C^2$ and constraint-Hessian assumptions, bundle subproblem KKT
equivalence, $\ell_1$ merit and line-search criteria, and trajectory semantics.

## Main declarations

- `Papers.«arxiv-2204.09631».ProblemCore`: `Papers.«arxiv-2204.09631».zeroBox`,
  `Papers.«arxiv-2204.09631».convex_zeroBox`, `Papers.«arxiv-2204.09631».isCompact_zeroBox`,
  `Papers.«arxiv-2204.09631».norm_le_vecL1Norm`,
  `Papers.«arxiv-2204.09631».abs_dotProduct_le_norm_mul_vecL1Norm`,
  `Papers.«arxiv-2204.09631».GeneralUpperC2Problem`, `Papers.«arxiv-2204.09631».BoxEqProblem`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.IsClarkeKKTAt`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.IsClarkeKKTPoint`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.IsCalmAt`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.isClarkeKKTPoint_of_isCalmAt`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.isCalmAt_of_isLocalMinOn_hasLICQ`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.isClarkeKKTPoint_of_isLocalMinOn_hasLICQ`.
- `Papers.«arxiv-2204.09631».BundleSubproblem`: `Papers.«arxiv-2204.09631».IsUpperC2OnBox`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.HasBoundedConstraintHessian`,
  `Papers.«arxiv-2204.09631».bundleQuadModelX`, `Papers.«arxiv-2204.09631».bundleQuadModel`,
  `Papers.«arxiv-2204.09631».IsBundleSubproblemFeasible`,
  `Papers.«arxiv-2204.09631».IsBundleSubproblemOpt`,
  `Papers.«arxiv-2204.09631».IsBundleSubproblemKKT`,
  `Papers.«arxiv-2204.09631».isBundleSubproblemOpt_iff_exists_kkt`,
  `Papers.«arxiv-2204.09631».isClarkeKKTAt_of_bundleSubproblemKKT_zero`,
  `Papers.«arxiv-2204.09631».bundleL1Merit`, `Papers.«arxiv-2204.09631».bundlePredChange`,
  `Papers.«arxiv-2204.09631».bundleStepPredChange`, `Papers.«arxiv-2204.09631».bundleRatio`,
  `Papers.«arxiv-2204.09631».bundleStepRatio`,
  `Papers.«arxiv-2204.09631».IsBundleLineSearchStep`,
  `Papers.«arxiv-2204.09631».IsAltBundleLineSearchStep`,
  `Papers.«arxiv-2204.09631».isBundleLineSearchStep_of_alt`,
  `Papers.«arxiv-2204.09631».BundleThresholds`, `Papers.«arxiv-2204.09631».BundleTrajectory`,
  `Papers.«arxiv-2204.09631».IsBundleRun`.

## Source correspondence

Anchored to `arXiv:2204.09631v1` (formalized under standard Lean axioms):
- `Sections_journal/Introduction.tex` (`\eqref{eqn:opt0}`).
- `Sections_journal/Twostage.tex` (`\eqref{eqn:opt-ms-simp}`, `\eqref{eqn:opt-ms-simp-KKT}`).
- `Sections_journal/Algorithm2.tex` (`\label{assp:upperC2}`, `\label{assp:boundedHc}`,
  `\eqref{eqn:opt-rc-appx-x}`–`\eqref{eqn:line-search-cond-alt}`, `\label{alg:simp-bundle}`,
  `\eqref{alg:finite-steps}`, `\label{lem:line-search-alt}`).
-/

@[expose] public section

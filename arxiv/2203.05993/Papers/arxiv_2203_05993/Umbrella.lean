module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Niklas Wulkow, "Measuring dependencies between
variables of a dynamical system using fuzzy affiliations", arXiv:2203.05993v1,
https://arxiv.org/abs/2203.05993v1. Original paper copyright (c) 2022 Niklas Wulkow, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2203_05993.BarycentricCoordinates
public import Papers.arxiv_2203_05993.ConditionalExpectation
public import Papers.arxiv_2203_05993.DependencyMeasures
public import Papers.arxiv_2203_05993.DynamicalExamples

/-!
# Measuring Dependencies Between Variables of a Dynamical System Using Fuzzy Affiliations

Top-level umbrella module for the Lean 4 formalization of Niklas Wulkow, *Measuring dependencies
between variables of a dynamical system using fuzzy affiliations* (`arXiv:2203.05993v1`, 11 March
2022), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero
additional axioms or external megatheorems.

## Scope

All mathematical definitions, lemmas, propositions, and extremal characterizations in the compiled
preprint `arXiv:2203.05993v1` are formalized across four submodules (and the two open `K_Y < K_X`
maximizer conjectures in `DependencyAnalysis.tex`, `\label{sec:dependency}`, are completely
resolved):

1. `Papers.«arxiv-2203.05993».BarycentricCoordinates` (`SPA.tex`, `\label{sec:method}`):
   probability-simplex and column-stochastic compactness, SPA I reconstruction (`Matrix.spaOneLoss`,
   `Matrix.IsSPAOneMinimizer`, `Matrix.exists_isFixedLandmarkSPAMinimizer`), lossless representation
   for `D < K` (`Matrix.exists_lossless_spaOne_of_gt_dim`) and non-uniqueness for `1 ≤ D, 1 < K`
   (`Matrix.exists_ne_isSPAOneMinimizer_of_one_lt`), unique Hilbert-space reference-coordinate
   barycentric projection (`Matrix.barycentricProj`, `Matrix.existsUnique_barycentricProj`),
   autonomous and coupled barycentric dynamics (`Matrix.barycentricStep`,
   `Matrix.coupledBarycentricStep`), SPA II transition-matrix estimation (`Matrix.spaTwoLoss`,
   `Matrix.IsSPATwoMinimizer`, `Matrix.exists_isSPATwoMinimizer`), and the `D = 2, K = 4`
   unit-square landmark witness (`Matrix.squareLandmarks`).
2. `Papers.«arxiv-2203.05993».DependencyMeasures` (`DependencyAnalysis.tex`,
   `\label{sec:dependency}`, and `Appendix.tex`, `\label{sec:proofs}`): Schatten-1 nuclear norm and
   orthogonal SVD rank-one expansion (`Matrix.nuclearNorm_eq_sum_min_singularValues`,
   `Matrix.rank_eq_card_pos_singularValues`, `Matrix.exists_svd_eq_sum_smul_vecMulVec_rank`),
   average statistical row variance and relative directional difference (`Matrix.avgRowVariance`,
   `Matrix.schattenDepMatrix`, `Matrix.varianceDepMatrix`, `Matrix.relDepDiff`), permutation and
   row-deletion characterizations (`Matrix.IsPermMatrix`, `Matrix.HasPermSubmatrixOfRowDeletion`),
   all `K_Y ≥ K_X` and rectangular extrema of Schatten-1 norm and average row variance, and the
   complete resolution of the `K_Y < K_X` maximizer conjectures via balanced `{0, 1}`
   column-stochastic matrices (`Matrix.IsBalancedBinaryColStochastic`).
3. `Papers.«arxiv-2203.05993».ConditionalExpectation` (`SPA.tex`, `\label{rem:condexp}`, and
   `Appendix.tex`, `\label{sec:App_condexp}`, `\label{sec:differences}`): constant-column action,
   empirical target mean and Pythagorean Frobenius optimality (`Matrix.empiricalTargetMean`,
   `Matrix.norm_lagTargetMatrix_sub_replicateCol_sq`), finite-`T` prediction collapse, a
   rank-deficient counterexample and sharp spanning-excitation repair for asymptotic convergence,
   measure-theoretic population `L²(P)` optimality under `IndepFun`
   (`Matrix.expectedBarycentricVec`, `Matrix.integral_norm_sub_mulVec_sq_of_indepFun`), and
   separation between vanishing lag-`1` empirical cross-covariance (`Matrix.empiricalLagCrossCov`)
   and maximal SPA II dependency on quadratic dynamics (`Matrix.quadTransitionMatrix`).
4. `Papers.«arxiv-2203.05993».DynamicalExamples` (`NumericalExamples.tex`, `\label{sec:examples}`,
   and `BasketballExample.tex`): exact state-space and barycentric formulations and structural
   directional/autonomy properties of the coupled two-species Sugihara logistic system
   (`Matrix.sugiharaLogisticStep`), the three-level metastable diffusion hierarchy and its
   Euler–Maruyama discretization (`Matrix.eulerMaruyamaHierarchyTraj`), the block-upper-triangular
   multidimensional `AR(q)` process (`Matrix.coupledARTraj`), and the `2 × 7` basketball half-court
   landmark geometry and multi-event SPA II loss decomposition (`Matrix.basketballLandmarks`,
   `Matrix.spaTwoLoss_concatEventMatrices_sq`). Numerical Matlab Monte Carlo summary tables and
   empirical SportVU NBA tracking matrices reported in Section 4 and Appendix A.4 are empirical
   simulation/dataset outputs rather than mathematical theorems and are outside the formal theorem
   scope.

## Main declarations

* Re-exports `Papers.«arxiv-2203.05993».BarycentricCoordinates`,
  `Papers.«arxiv-2203.05993».DependencyMeasures`,
  `Papers.«arxiv-2203.05993».ConditionalExpectation`, and
  `Papers.«arxiv-2203.05993».DynamicalExamples`.
* `Matrix.isMaxOn_quadTransitionMatrix`: end-to-end corollary showing that the unique SPA II
  minimizer `Matrix.quadTransitionMatrix` for the zero-lag-covariance quadratic system
  `Y_{t + 1} = X_t²` simultaneously achieves the strict positive maximum `1 / 3` of
  `Matrix.avgRowVariance` and the maximum `1 + √2` of `Matrix.nuclearNorm` over all `2 × 3`
  column-stochastic matrices.

## Source correspondence

* `main.tex` (`arXiv:2203.05993v1`), importing `SPA.tex`
  (`\label{sec:method}`), `DependencyAnalysis.tex` (`\label{sec:dependency}`),
  `NumericalExamples.tex` (`\label{sec:examples}`), `BasketballExample.tex`, and `Appendix.tex`
  (`\label{sec:App_condexp}`, `\label{sec:proofs}`, `\label{sec:differences}`).

See `README.md#formalization-notes` for documented statement notes in `arXiv:2203.05993v1`
(rectangular Schatten-1 minimum `√(K_X / K_Y)` vs. `1` in `\label{lem:schattenminimizer}`, strict
gap `nuclearNorm A ≤ √(n * m) < m` for `1 ≤ n < m` in `\label{lem:maxschatten_m}`, spanning
excitation in `\label{sec:App_condexp}`, and the `K_X ≤ 2 K_Y` threshold in
`\label{lem:schattenminimalKY<KX}` and `\label{lem:variancemaximizer_KY<KX}`).
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2203_05993

/-- End-to-end synthesis on the nonlinear quadratic system `Y_{t + 1} = X_t²`: although the lag-`1`
empirical cross-covariance vanishes (`empiricalLagCrossCov quadExampleX quadExampleY 5 = 0`), the
unique SPA II minimizer `Matrix.quadTransitionMatrix` is a balanced `{0, 1}` column-stochastic
`2 × 3` matrix achieving `avgRowVariance quadTransitionMatrix = 1 / 3 > 0` and maximizing both
`Matrix.nuclearNorm` and `Matrix.avgRowVariance` over `Matrix.colStochasticSet (Fin 2) (Fin 3)`. -/
theorem isMaxOn_quadTransitionMatrix :
    empiricalLagCrossCov quadExampleX quadExampleY 5 = 0 ∧
      IsBalancedBinaryColStochastic quadTransitionMatrix ∧
      avgRowVariance quadTransitionMatrix = 1 / 3 ∧
      IsMaxOn nuclearNorm (colStochasticSet (Fin 2) (Fin 3)) quadTransitionMatrix ∧
      IsMaxOn avgRowVariance (colStochasticSet (Fin 2) (Fin 3)) quadTransitionMatrix := by
  have hbal : IsBalancedBinaryColStochastic quadTransitionMatrix := by
    rw [isBalancedBinaryColStochastic_iff]
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · rw [mem_zeroOneSet_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> simp
    · rw [mem_colStochasticSet_iff]
      refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp
      · fin_cases j <;> simp [Fin.sum_univ_two]
    · fin_cases i
      · left
        norm_num [Fin.sum_univ_three]
      · right
        norm_num [Fin.sum_univ_three]
  have hvar : avgRowVariance quadTransitionMatrix = 1 / 3 := by
    have hmul := mul_avgRowVariance_eq quadTransitionMatrix (by omega : 1 ≤ 2) (by omega : 1 < 3)
    norm_num [Fin.sum_univ_two, Fin.sum_univ_three] at hmul
    linarith
  exact ⟨empiricalLagCrossCov_quadExample_eq_zero, hbal, hvar,
    (isMaxOn_nuclearNorm_colStochasticSet_iff_balanced (by omega) (by omega) hbal.2.1).mpr hbal,
    (isMaxOn_avgRowVariance_colStochasticSet_iff_balanced (by omega) (by omega) hbal.2.1).mpr hbal⟩

end Papers.arxiv_2203_05993

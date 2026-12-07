# Frieze Matrices and Friezes with Coefficients (`arXiv:2207.04120v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results of Juan Pablo Maldonado, *"Frieze matrices and
friezes with coefficients"* (`arXiv:2207.04120v3`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Frieze matrices and friezes with coefficients*
- **Author(s)**: Juan Pablo Maldonado
- **Copyright**: Copyright © 2022 Juan Pablo Maldonado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.04120 (`arXiv:2207.04120v3`, submitted 2022-07-08, updated 2023-10-20); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Namespace & Exports

All paper-specific declarations reside in `namespace Papers.arxiv_2207_04120` and are re-exported
by `Papers/arxiv_2207_04120.lean`.

## Module Structure & Source Correspondence

| Paper Section / Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Core carriers (Definition 2.1 frieze matrices, `T_M`, Conway–Coxeter friezes, infinite friezes, `0`-friezes) | `Papers/arxiv_2207_04120/Defs.lean` | `IsFriezeMatrix`, `subdiagX`, `subdiagY`, `triangulatedForm`, `ConwayCoxeterFrieze`, `InfiniteFrieze`, `ZeroFrieze` |
| Section 2 & Section 3: Equation (1), Lemma 2.2, Proposition 2.3, auxiliary matrices $M_0, \dots, M_{n-1}$, Remark 3.1, Equation (3), Lemma 3.2 | `Papers/arxiv_2207_04120/FriezeMatrix.lean` | `IsFriezeMatrix.ext_subdiag`, `IsFriezeMatrix.ptolemy`, `IsFriezeMatrix.ptolemy_domain`, `elimMatrix`, `elimMatrix_eq_sum`, `IsFriezeMatrix.elimMatrix_lemma_mk`, `IsFriezeMatrix.elimMatrix_pred_eq_triangulatedForm`, `IsFriezeMatrix.triangulatedForm_spec` |
| Section 2: Example 2.4, Theorem 2.5, Proposition 2.8, Proposition 2.9 | `Papers/arxiv_2207_04120/FriezeDeterminant.lean` | `IsFriezeMatrix.det_eq`, `IsFriezeMatrix.det_eq_of_two_le`, `IsFriezeMatrix.apply_eq_sum`, `IsFriezeMatrix.triangulatedForm_zero_diamond`, `IsFriezeMatrix.triangulatedForm_diag_rel`, `exampleFriezeMatrixFour`, `exampleFriezeMatrixSix`, `not_isFriezeMatrix_printedExampleMatrixSix` |
| Section 2: Corollary 2.6, `[CC1, CC2]` strip periodicity, and bridge to canonical `Combinatorics.ClassicalFrieze` | `Papers/arxiv_2207_04120/ConwayCoxeterCorollary.lean` | `ConwayCoxeterFrieze.HasOrder.hasStripPeriod`, `det_fundamentalMatrix_of_ne_zero`, `det_fundamentalMatrix_of_isPositiveOfOrder`, `classicalFundamentalMatrix`, `det_classicalFundamentalMatrix`, `ConwayCoxeterFrieze.toClassicalFrieze`, `classicalFriezeToConwayCoxeter` |
| Section 2: Order-`8` counterexample and positive witnesses for Corollary 2.6 | `Papers/arxiv_2207_04120/ConwayCoxeterCounterexample.lean` | `counterexampleOrderEightFrieze`, `det_fundamentalMatrix_counterexampleOrderEight`, `det_fundamentalMatrix_counterexampleOrderEight_ne`, `not_forall_hasOrder_det_fundamentalMatrix`, `squareConwayCoxeterFrieze` |
| Section 2: Corollary 2.7 | `Papers/arxiv_2207_04120/BaurMarshCorollary.lean` | `minor2`, `baurMarshMatrix`, `baurMarshUpperMatrix`, `indeterminateMatrix`, `det_baurMarshMatrix`, `det_baurMarshUpperMatrix`, `det_baurMarshMatrix_indeterminate_three_ne`, `not_det_baurMarshMatrix_forall`, `baurMarshCounterexampleThree` |
| Supplementary extension: Infinite friezes with coefficients, diagonals, cones, cone matrices $M^\pm(k, n)$, and standalone $0$-friezes | `Papers/arxiv_2207_04120/InfiniteFriezeBasic.lean` | `InfiniteFrieze.ext_coeff`, `InfiniteFrieze.ptolemy`, `InfiniteFrieze.seDiagonal`, `InfiniteFrieze.swDiagonal`, `InfiniteFrieze.cone`, `InfiniteFrieze.coneMatrixPos`, `InfiniteFrieze.coneMatrixNeg`, `ZeroFrieze.entry_eq_prod`, `ZeroFrieze.initEquiv` |
| Supplementary extension: Cone determinants, $\mathcal{T}_k(\mathcal{F})$, cone-triangulation compatibility, and periodic / non-periodic infinite frieze witnesses | `Papers/arxiv_2207_04120/ZeroFrieze.lean` | `InfiniteFrieze.det_coneMatrixPos`, `InfiniteFrieze.det_coneMatrixNeg`, `InfiniteFrieze.kthZeroFrieze`, `InfiniteFrieze.triangulatedForm_coneMatrixPos_eq_kthZeroFrieze`, `InfiniteFrieze.triangulatedForm_coneMatrixNeg_eq_kthZeroFrieze`, `figureOneInfiniteFrieze`, `periodicRationalInfiniteFrieze`, `nonPeriodicMinorInfiniteFrieze` |

## Formalization Notes

Three minor source discrepancies in `arXiv:2207.04120v3` (`FriezeMatricesAndFriezesWithCoefficients.tex`) were identified and resolved with explicit Lean counterexamples and exact evaluations:

1. **Example 2.4**:
   In the displayed $6 \times 6$ matrix $M$ generated by $x = (1, -2, 6, 2, 1)$ and $y = (2, 1, -1, \sqrt{5})$, the last column prints $(5 - \frac{\sqrt{5}}{2},\, \frac{-7}{2} + \frac{\sqrt{5}}{4},\, 3 - \frac{\sqrt{5}}{2},\, \sqrt{5},\, 1,\, 0)$.
   Solving the generalized diamond rule ($E_{2,3,4,5}$) with $m_{3,4}=6$, $m_{4,5}=2$, $m_{5,6}=1$, $m_{3,5}=-1$, and $m_{4,6}=\sqrt{5}$ uniquely determines $m_{3,6} = -3 - \frac{\sqrt{5}}{2}$; propagating upward gives $m_{2,6} = -\frac{1}{2} + \frac{\sqrt{5}}{4}$ and $m_{1,6} = -1 - \frac{\sqrt{5}}{2}$.
   In Lean, `Papers.arxiv_2207_04120.not_isFriezeMatrix_printedExampleMatrixSix` proves that the literally printed $6 \times 6$ matrix `Papers.arxiv_2207_04120.printedExampleMatrixSix` violates the `(2, 4)` (1-based `(3, 5)`) generalized diamond rule, while `Papers.arxiv_2207_04120.exampleFriezeMatrixSix` (`Papers/arxiv_2207_04120/FriezeDeterminant.lean`) formalizes the true frieze matrix (`det = -384 - 192√5`).

2. **Off-diagonal non-vanishing / positivity in Corollary 2.6**:
   Section 2 defines an integer frieze pattern $\mathcal{F} = (f_{i,j})_{j \ge i}$ allowing arbitrary integers and finite order $k$ by $f_{i,i+k-1} = 1$, and Corollary 2.6 states $\det(M_{\mathcal{F}}) = -(-2)^{k-2}$ for any finite integer frieze pattern of order $k$.
   By contrast, the cited result of Broline–Crowe–Isaacs (`[BroCI]`) assumes a positive Conway–Coxeter frieze pattern ($f_{i,j} > 0$ for $1 \le j - i \le k - 1$).
   Without off-diagonal non-vanishing, $M_{\mathcal{F}}$ need not be a frieze matrix in the sense of Definition 2.1.
   In Lean, `Papers.arxiv_2207_04120.counterexampleOrderEightFrieze` (`Papers/arxiv_2207_04120/ConwayCoxeterCounterexample.lean`) constructs an $8$-periodic integer frieze pattern of minimal order $k = 8$ ($\ge 3$) whose fundamental matrix is not a frieze matrix (`not_isFriezeMatrix_counterexampleOrderEight`) and satisfies $\det(M_{\mathcal{F}}) = 144 \neq -64 = -(-2)^{8-2}$ (`det_fundamentalMatrix_counterexampleOrderEight_ne`, yielding `not_forall_hasOrder_det_fundamentalMatrix`).
   The repaired theorems `Papers.arxiv_2207_04120.det_fundamentalMatrix_of_ne_zero`, `Papers.arxiv_2207_04120.det_fundamentalMatrix_of_isPositiveOfOrder`, and `Papers.arxiv_2207_04120.det_classicalFundamentalMatrix` (`Papers/arxiv_2207_04120/ConwayCoxeterCorollary.lean`) prove $\det(M_{\mathcal{F}}) = -(-2)^{k-2}$ under off-diagonal non-vanishing and for all positive Conway–Coxeter friezes (witnessed on `squareConwayCoxeterFrieze`, `triangleFrieze`, `quadFriezeZero`, and `pentagonFrieze`).

3. **Lower- vs. upper-triangular sign convention in Corollary 2.7**:
   Section 2 defines $A = (A_{ij})$ with $A_{ij} = \Delta_{ij}$ for $i \ge j$ and $A_{ij} = \Delta_{ji} = -\Delta_{ij}$ for $i < j$ (the negation $A = -A^{\mathrm{BM}}$ of the upper-minor matrix in Baur–Marsh `[BM]`), and Corollary 2.7 states $\det(A) = -(-2)^{n-2}\Delta_{1n}\prod_{i=1}^{n-1}\Delta_{i(i+1)}$.
   Because $A_{1,n}$ and $A_{i,i+1}$ lie strictly above the diagonal, applying Theorem 2.5 gives $\det(A) = (-1)^n \det(A^{\mathrm{BM}}) = -2^{n-2}\Delta_{1n}\prod_{i=1}^{n-1}\Delta_{i(i+1)}$, which differs by $-1$ for odd $n \ge 3$.
   In Lean, `Papers.arxiv_2207_04120.det_baurMarshMatrix_indeterminate_three_ne`, `Papers.arxiv_2207_04120.not_det_baurMarshMatrix_forall`, and the $2 \times 3$ rational witness `Papers.arxiv_2207_04120.baurMarshCounterexampleThree` (`Papers/arxiv_2207_04120/BaurMarshCorollary.lean`) refute the unadjusted $-(-2)^{n-2}$ formula for $A$, while `Papers.arxiv_2207_04120.det_baurMarshMatrix` and `Papers.arxiv_2207_04120.det_baurMarshUpperMatrix` prove both universal determinant identities over any commutative ring for all $n > 0$.

In addition, `Papers/arxiv_2207_04120/InfiniteFriezeBasic.lean` and `Papers/arxiv_2207_04120/ZeroFrieze.lean` provide supplementary formalizations of infinite friezes with coefficients, entry cones, cone frieze matrices $M^\pm(k, n)$, and $0$-friezes $\mathcal{T}_k(\mathcal{F})$ extending the results of `arXiv:2207.04120v3`.

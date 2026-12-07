# Formalization of `arXiv:2208.12375`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Totally non-negativity of a family of change-of-basis matrices* by David Galvin and Yufei Zhang (`arXiv:2208.12375v2`), proved under standard Lean axioms.

## Formalization Notes

Discrepancies recorded while formalizing `main.tex` (*Totally non-negativity of a family of change-of-basis matrices*, by David Galvin and Yufei Zhang, `arXiv:2208.12375v2`). Neither affects the validity of Claim 2.5 or Theorem 1.8.

### 1. Third pivot omitted in text description of Figure 7 (`main.tex:505`)

For $\mathbf{a} = (3, 8, 7, 5, 2, 7)$ and $\mathbf{e} = (2, 1, 3, 7, 3, 4)$ (Example 1.6), `main.tex:505` states that Algorithm 2.4 "outputs the final network that is illustrated in Figure 7" ($A_2$, obtained after pivoting at $[3, 1]$ and $[5, 3]$). However, in Figure 7 ($A_2$, `main.tex:447-472`), entry $[5, 5]$ (`0`-indexed `(4, 4)`) equals $2 - 2 = 0$, and Algorithm 2.4 (`main.tex:495-497`) pivots on the first non-positive entry encountered in column $k$ whenever it equals $0$. Thus at step $k = 5$ (`0`-indexed `4`), Algorithm 2.4 performs a third pivot at $[5, 5]$, updating $A_2$ to $A_3 = A_2^{\mathrm{p}}(5, 5) \ne A_2$ (replacing $[6, 5] = 1$ with $0$ and $[6, 6] = 5$ with $6$).

- **Impact**: None on the algorithm verdict or path matrix; all entries of $A_2$ are already nonnegative, and $M(A_3) = M(A_2) = M_{\mathbf{e} \to \mathbf{a}}$.
- **Lean verification**: `Papers.arxiv_2208_12375.pivotAlgReport_goodExample` and `Papers.arxiv_2208_12375.pivotAlgReport_goodExample_thirdPivot` in `Papers/arxiv_2208_12375/WorkedExamples.lean` verify `A₂ 4 4 = 0`, `A₃ ≠ A₂` (`A₂ 5 4 = 1`, `A₃ 5 4 = 0`, `A₂ 5 5 = 5`, `A₃ 5 5 = 6`), `pivotAlgReport a e = .tnn A₃`, `pivotAlgReport a e ≠ .tnn A₂`, and `gridPathMatrix A₃ = gridPathMatrix A₂`.

### 2. Arithmetic typo in Figure 8 (`main.tex:507-528`)

For $\mathbf{a} = (11, 8, 3, 1)$ and $\mathbf{e} = (10, 9, 2, 1)$ (Example 1.7), Figure 8 displays the initial array $A(\mathbf{a}, \mathbf{e})$ both symbolically (left) and numerically (right). At `1`-indexed position $[4, 2]$ (`0`-indexed `(3, 1)`), the symbolic array writes $a_2 - e_3 = 8 - 2$, whereas the numerical array prints `7` in place of `6`.

- **Impact**: None on the algorithm trace or theorems; Algorithm 2.4 halts at column $k = 2$, row $m = 2$ on the negative entry $8 - 10 = -2$ before inspecting $[4, 2]$.
- **Lean verification**: `Papers.arxiv_2208_12375.origArray_badExample_finFour` and `Papers.arxiv_2208_12375.origArray_badExample_entry_three_one` in `Papers/arxiv_2208_12375/WorkedExamples.lean` verify on `ℝ` that `origArray ![11, 8, 3, 1] ![10, 9, 2, 1] 3 1 = 6` and `origArray ![11, 8, 3, 1] ![10, 9, 2, 1] 3 1 ≠ 7`.

## Source & Attribution

- **Title**: *Totally non-negativity of a family of change-of-basis matrices*
- **Author(s)**: David Galvin, Yufei Zhang
- **Copyright**: Copyright © 2023 David Galvin, Yufei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.12375 (`arXiv:2208.12375v2`, 2023; first submitted 2022); DOI: https://doi.org/10.1016/j.laa.2023.07.009 (*Linear Algebra and its Applications*, 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, algorithm, complexity bound, lemma, observation, claim, main theorem, remark specialization, and worked example in `main.tex` (`arXiv:2208.12375v2`) is formalized inside `namespace Papers.arxiv_2208_12375` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms. Where the paper states order-theoretic results for real sequences `a, e : Fin n → ℝ`, the Lean development proves them polymorphically over any strict ordered commutative ring `R` (`[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]`) and provides explicit specializations on `ℝ`.

## Main Results

- **Polynomial bases and change-of-basis matrix (`BasisChange.lean`, `BasisChangeFormulas.lean`, `CombinatorialSequences.lean`)**:
  - `fallingBasisPoly` and `fallingBasis`: for any commutative ring `R` and `a : Fin n → R`, the polynomials $p_0(x) = 1$, $p_k(x) = \prod_{i=1}^k (x - a_i)$ form an `R`-basis of `Polynomial.degreeLT R (n + 1)`.
  - `basisChangeMatrix R a e`: the `(n + 1) × (n + 1)` change-of-basis matrix $M_{\mathbf{e} \to \mathbf{a}}$ expanding the $\mathbf{e}$-basis in the $\mathbf{a}$-basis (`fallingBasisPoly_eq_sum_basisChangeMatrix`, `basisChangeMatrix_def`, `basisChangeMatrix_eq_iff`), together with its lower-unitriangularity, recurrence (1) (`basisChangeMatrix_succ_succ`, plus boundary extension `basisChangeMatrix_succ_succ_snoc` handling the dummy $a_{n+1}$ multiplying $M(m-1, n) = 0$ at $k = n$), subset-product formula (`basisChangeMatrix_eq_sum_powersetCard`), and complete/elementary symmetric polynomial identity (`basisChangeMatrix_eq_sum_hsymm_mul_esymm`, plus boundary extension `basisChangeMatrix_eq_sum_hsymm_mul_esymm_snoc` at $k = m = n$).
  - Combinatorial specializations: binomial coefficients (`basisChangeMatrix_choose`), unsigned Stirling numbers of the first kind (`basisChangeMatrix_stirlingFirst`), Stirling numbers of the second kind (`basisChangeMatrix_stirlingSecond`), unsigned Lah numbers (`basisChangeMatrix_lahNumber`), rook numbers of Ferrers boards (`basisChangeMatrix_ferrersRook`, `basisChangeMatrix_ferrersRook_of_le`), and central factorial numbers (`algebraMap_centralFactorialSecond_two_mul`, `centralFactorialSecond_two_mul`).
- **Planar grid networks and pivot invariance (`PlanarNetwork.lean`, `PlanarCrossing.lean`, `PivotOperations.lean`, `PivotInvariance.lean`)**:
  - `planarGrid`, `gridWeights`, and `gridPathMatrix`: the directed acyclic planar grid network, edge weight assignment, and path matrix $M(A)$, paired with the planar path-crossing decomposition and Lindström–Gessel–Viennot minor identity (`det_submatrix_gridPathMatrix`, `isTotallyNonneg_gridPathMatrix`).
  - `gridPathMatrix_origArray`: Lemma 2.2, $M(A(\mathbf{a}, \mathbf{e})) = M_{\mathbf{e} \to \mathbf{a}}$.
  - `IsTriangleInstance`, `pivotArray`, and `gridPathMatrix_pivotArray`: Lemma 2.3, invariance of the path matrix under pivoting at any zero-headed triangle instance $A(\mathbf{f}, \mathbf{g})$.
- **Restricted growth sequences and the intermediate pivot algorithm (`RestrictedGrowth.lean`, `RestrictedGrowthEquiv.lean`, `PivotAlgorithm.lean`, `NegativeWitness.lean`, `PivotCoupling.lean`)**:
  - `IsWeaklyRestrictedGrowth`, `removeFirstGE`, `resGrowthState`, `IsRestrictedGrowth`, and `resGrowthOps_le`: the weakly increasing criterion, Algorithm 1.4, and its $O(n^2)$ comparison bound.
  - `isRestrictedGrowth_iff_isWeaklyRestrictedGrowth` and `exists_neg_entry_of_not_isWeaklyRestrictedGrowth`: coincidence of restricted growth with weakly restricted growth when `Monotone a`, and existence of a negative entry of $M_{\mathbf{e} \to \mathbf{a}}$ when weakly restricted growth fails.
  - `pivotAlgReport`, `IsTriangleInstance.pivotArray_subtriangle`, and `det_submatrix_gridPathMatrix_lt_zero_of_negWitness`: Algorithm 2.4, Observation 3.1, and the $O(n^2)$ backward-marking construction of consecutive source/sink sets witnessing a strictly negative minor.
  - `resGrowth_pivotAlg_coupling` and `pivotAlgReport_tnn_iff_isRestrictedGrowth`: exact step-by-step coupling between Algorithm 1.4 and Algorithm 2.4.
- **Headline theorems and worked examples (`MainTheorem.lean`, `WorkedExamples.lean`)**:
  - `claim_alg_works` (Claim 2.5): correctness and $O(n^3)$ / $O(n^2)$ operation bounds for Algorithm 2.4 across all four items of Claim 2.5.
  - `resGrowthNetwork`, `resGrowthNetworkOps_le`, `resGrowthNetwork_eq_of_isRestrictedGrowth`, and `resGrowthNetwork_witness_of_not_isRestrictedGrowth`: Section 3.2 $O(n^2)$ construction of the final nonnegative planar network directly from the list states of Algorithm 1.4 when `IsRestrictedGrowth a e`, and recovery of the negative-minor witness when `¬ IsRestrictedGrowth a e`.
  - `thm_mainGZ` and `thm_mainGZ_real` (Theorem 1.8): $M_{\mathbf{e} \to \mathbf{a}}$ is totally nonnegative if and only if $\mathbf{e}$ is a restricted growth sequence relative to $\mathbf{a}$.
  - `thm_mainGP` (Theorem 1.3): Galvin–Pacurar characterization for weakly increasing $\mathbf{a}$.
  - Worked numerical examples (`WorkedExamples.lean`): `basisChangeMatrix_goodExample`, `basisChangeMatrix_badExample`, `pivotAlgReport_goodExample`, `origArray_badExample_finFour`, `pivotAlgReport_badExample`, `negWitness_badExample`, `negWitness_figSignPat`, and joint non-vacuity checks `pivotAlgorithm_joint_nonvacuity` and `mainTheorem_joint_nonvacuity`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2208_12375.lean` | Top-level umbrella module exporting the formalization |
| `Papers/arxiv_2208_12375/BasisChange.lean` | Falling-product polynomial bases `fallingBasis` and `basisChangeMatrix` |
| `Papers/arxiv_2208_12375/BasisChangeFormulas.lean` | Subset-product and complete/elementary symmetric polynomial formulas |
| `Papers/arxiv_2208_12375/CombinatorialSequences.lean` | Binomial, Stirling, Lah, Ferrers rook, and central factorial specializations |
| `Papers/arxiv_2208_12375/PlanarNetwork.lean` | Acyclic planar grid digraph `planarGrid` and path matrix `gridPathMatrix` |
| `Papers/arxiv_2208_12375/PlanarCrossing.lean` | Planar path-crossing bijection and Lindström–Gessel–Viennot specialization |
| `Papers/arxiv_2208_12375/PivotOperations.lean` | Initial array `origArray`, triangle instances, and `pivotArray` |
| `Papers/arxiv_2208_12375/PivotInvariance.lean` | Pivot invariance `gridPathMatrix_pivotArray` and `6 × 6` pivot figures |
| `Papers/arxiv_2208_12375/RestrictedGrowth.lean` | `IsWeaklyRestrictedGrowth`, `IsRestrictedGrowth`, and $O(n^2)$ operation bound |
| `Papers/arxiv_2208_12375/RestrictedGrowthEquiv.lean` | Equivalence under `Monotone a` and negative-entry existence |
| `Papers/arxiv_2208_12375/PivotAlgorithm.lean` | Intermediate column-scanning pivot algorithm `pivotAlgReport` and $O(n^3)$ bound |
| `Papers/arxiv_2208_12375/NegativeWitness.lean` | $O(n^2)$ backward-marking consecutive negative-minor witness |
| `Papers/arxiv_2208_12375/PivotCoupling.lean` | Step-by-step coupling between `resGrowthState` and `pivotAlgState` |
| `Papers/arxiv_2208_12375/MainTheorem.lean` | `claim_alg_works`, `resGrowthNetwork`, `thm_mainGZ`, `thm_mainGZ_real`, `thm_mainGP` |
| `Papers/arxiv_2208_12375/WorkedExamples.lean` | Worked numerical examples and joint non-vacuity witnesses |

See `## Formalization Notes` for two minor source discrepancies documented in `main.tex`: the omitted third pivot at `[5, 5]` on Figure 7 (`main.tex:505`) and the `[4, 2]` arithmetic typo (`8 - 2 = 6` vs. `7`) in Figure 8 (`main.tex:523`).

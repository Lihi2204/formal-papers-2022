# Subdifferential set of the joint numerical radius of a tuple of matrices (`arXiv:2201.03055v2`)

Lean 4 formalization of Priyanka Grover and Sushil Singla, *Subdifferential set of the joint
numerical radius of a tuple of matrices* (`arXiv:2201.03055v2`,
`Subdifferential_of_the_joint_numerical_radius.tex`). All definitions, theorems, propositions, and
proofs are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Note on a minor typographical discrepancy in `Subdifferential_of_the_joint_numerical_radius.tex`
(Priyanka Grover and Sushil Singla, *Subdifferential set of the joint numerical radius of a tuple
of matrices*, `arXiv:2201.03055v2`):

### 1. Unit sphere vs. unit ball in the Section 2 Hilbert-space subspace orthogonality result

- **Printed statement**: The unnumbered Section 2 prose paragraph following Theorem 2.1 in
  `Subdifferential_of_the_joint_numerical_radius.tex` (corresponding to the commented-out `bound`
  theorem in the source TeX) assumes that for $A \in \mathscr{B}(\mathcal{H}, \mathcal{K})$,
  the norm-attaining set $\{x \in \mathcal{H} : \|Ax\| = \|A\|\}$ is the "unit ball" of a
  finite-dimensional subspace $\mathcal{H}_1 \subseteq \mathcal{H}$.
- **Note**: Whenever $A \ne 0$, the origin $0 \in \mathcal{H}_1$ belongs to the closed unit
  ball $\{x \in \mathcal{H}_1 : \|x\| \le 1\}$, yet $\|A0\| = 0 \ne \|A\|$. Thus
  $\{x \in \mathcal{H} : \|Ax\| = \|A\|\}$ cannot equal the closed unit ball of $\mathcal{H}_1$; the
  intended hypothesis is that it equals the unit sphere $\{x \in \mathcal{H}_1 : \|x\| = 1\}$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_2201_03055.normAttainingSet_ne_subspace_closedBall` in
    [`OperatorNormOrthogonality.lean`](Papers/arxiv_2201_03055/OperatorNormOrthogonality.lean).
  - Formalized theorem: `Papers.arxiv_2201_03055.exists_orthog_witness_of_finiteDim_normAttaining`
    in [`OperatorNormOrthogonality.lean`](Papers/arxiv_2201_03055/OperatorNormOrthogonality.lean), instantiated on a
    nontrivial operator on $\mathbb{C}^3$ in
    `Papers.arxiv_2201_03055.orthog_witness_fin3_nonvacuous`.

## Source & Attribution

- **Title**: *Subdifferential set of the joint numerical radius of a tuple of matrices*
- **Author(s)**: Priyanka Grover, Sushil Singla
- **Copyright**: Copyright © 2022 Priyanka Grover, Sushil Singla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.03055 (`arXiv:2201.03055v2`); DOI: https://doi.org/10.1080/03081087.2022.2119194; Linear Multilinear Algebra 71 (2023), no. 17, 2709-2718
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2201_03055.lean`](Papers/arxiv_2201_03055/): Root umbrella module importing all
  project components under `namespace Papers.arxiv_2201_03055`.
- [`Basic.lean`](Papers/arxiv_2201_03055/Basic.lean): `MatrixTuple n d` (`ℓ²` Frobenius Hilbert space of `d`-tuples of
  `n × n` complex matrices), `matrixSubdifferential`, `tupleSubdifferential`,
  `jointNumericalRadius` ($\omega(\boldsymbol{A})$), seminorm/norm/continuity/attainment API,
  the Baklouti–Feki double-sphere supremum characterization (eq. (2.1)), and rank-one
  self-adjoint operators `rankOneSelf` ($x \bar{\otimes} x = x x^{\mathsf{H}}$).
- [`SubdifferentialCalculus.lean`](Papers/arxiv_2201_03055/SubdifferentialCalculus.lean): Affine-composition chain rule
  (Proposition 2.1), compact upper-semicontinuous Danskin subdifferential theorem
  (Proposition 2.2), right-hand directional derivative support formula (eq. (1.1)), and
  the singleton subdifferential of the complex modulus away from zero.
- [`JointNumericalRadius.lean`](Papers/arxiv_2201_03055/JointNumericalRadius.lean): Subdifferential and right-hand
  directional derivative of the joint numerical radius (Theorem 1.1(i)–(ii)), Birkhoff–James
  orthogonality in $(\mathbb{M}_n(\mathbb{C})^d, \omega)$ (Theorem 1.2), characterization of
  $\omega(\boldsymbol{A} + \boldsymbol{\lambda B}) \ge \omega(\boldsymbol{A})$ for all
  $\boldsymbol{\lambda} \in \mathbb{C}^d$ (Theorem 1.3), norm parallelism in
  $(\mathbb{M}_n(\mathbb{C})^d, \omega)$ (Section 3, Remark 2), a directional-derivative sanity
  check for eq. (1.1), and a non-degenerate `2 × 2` two-matrix witness.
- [`OperatorNormOrthogonality.lean`](Papers/arxiv_2201_03055/OperatorNormOrthogonality.lean): Joint operator norm on
  $\mathbb{M}_n(\mathbb{C})^d$, Birkhoff–James orthogonality for tuples with Carathéodory bound
  $1 \le h \le 2d + 1$ (Theorem 2.1), Hilbert-space subspace orthogonality with bound
  $1 \le h \le 2\dim(\mathcal{W}) + 1$ (unnumbered Section 2 prose result), and the unit-sphere
  clarification counterexample and witness.

## Formalized Results

| Source Item (`Subdifferential_of_the_joint_numerical_radius.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, eq. (1.1) | `Papers.arxiv_2201_03055.tendsto_rightSlope_matrix_eq_sSup_subdifferential`, `Papers.arxiv_2201_03055.eq_one_one_right_deriv_rhs_counterexample` |
| Section 1, Theorem 1.1(i) (eq. (1.3)) | `Papers.arxiv_2201_03055.tupleSubdifferential_jointNumericalRadius_eq_convexHull` |
| Section 1, Theorem 1.1(ii) | `Papers.arxiv_2201_03055.tendsto_rightSlope_jointNumericalRadius_eq_sSup` |
| Section 1, Theorem 1.2 | `Papers.arxiv_2201_03055.isJointNumericalRadiusOrthogonal_iff` |
| Section 1, Theorem 1.3 (eq. (1.5)) | `Papers.arxiv_2201_03055.forall_jointNumericalRadius_add_tupleScalarMul_ge_iff` |
| Section 2, Proposition 2.1 | `Papers.arxiv_2201_03055.subdifferential_matrix_comp_affine_eq`, `Papers.arxiv_2201_03055.subdifferential_innerₗ_comp_affine_eq` |
| Section 2, Proposition 2.2 | `Papers.arxiv_2201_03055.subdifferential_matrix_sup_compact_usc_eq_convexHull`, `Papers.arxiv_2201_03055.subdifferential_innerₗ_sup_compact_usc_eq_convexHull` |
| Section 2, eq. (2.1) | `Papers.arxiv_2201_03055.jointNumericalRadius_eq_sSup_sphere_sum` |
| Section 2, Theorem 2.1 (eq. (2.8)) | `Papers.arxiv_2201_03055.forall_jointOpNorm_add_opTupleScalarMul_ge_iff` |
| Section 2, unnumbered Hilbert-space subspace orthogonality result | `Papers.arxiv_2201_03055.exists_orthog_witness_of_finiteDim_normAttaining`, `Papers.arxiv_2201_03055.normAttainingSet_ne_subspace_closedBall` |
| Section 3, Remark 2 | `Papers.arxiv_2201_03055.isJointNumericalRadiusParallel_iff` |

## Scope

- All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) with zero custom axioms and zero `sorry`s.
- Section 3, Remark 1 is a brief prose pointer to Wójcik (*J. Aust. Math. Soc.* 103 (2017), Lemma
  3.1) for compact perturbations of bounded operators between reflexive Banach spaces and does
  not introduce a standalone formal theorem statement in `Subdifferential_of_the_joint_numerical_radius.tex`.
- One minor typographical discrepancy in `Subdifferential_of_the_joint_numerical_radius.tex` is
  documented with a compiling counterexample and formalized theorem statement in
  `## Formalization Notes`.

# Subdifferential set of the joint numerical radius of a tuple of matrices (`arXiv:2201.03055v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Priyanka Grover and Sushil Singla, *Subdifferential set of the joint
numerical radius of a tuple of matrices* (`arXiv:2201.03055v2`,
`Subdifferential_of_the_joint_numerical_radius.tex`). All definitions, theorems, propositions, and
proofs are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Notes on two minor discrepancies in `Subdifferential_of_the_joint_numerical_radius.tex`
(Priyanka Grover and Sushil Singla, *Subdifferential set of the joint numerical radius of a tuple
of matrices*, `arXiv:2201.03055v2`):

### 1. Unit sphere vs. unit ball in the Section 2 Hilbert-space subspace orthogonality result

- **Printed statement**: The unnumbered Section 2 prose paragraph following Theorem 2.1 in
  `Subdifferential_of_the_joint_numerical_radius.tex` (lines 261 & 265, corresponding to the
  commented-out `bound` theorem at line 263) assumes that for
  $A \in \mathscr{B}(\mathcal{H}, \mathcal{K})$, the norm-attaining set
  $\{x \in \mathcal{H} : \|Ax\| = \|A\|\}$ is the "unit ball" of a finite-dimensional subspace
  $\mathcal{H}_1 \subseteq \mathcal{H}$.
- **Note**: Whenever $A \ne 0$, the origin $0 \in \mathcal{H}_1$ belongs to the closed unit
  ball $\{x \in \mathcal{H}_1 : \|x\| \le 1\}$, yet $\|A0\| = 0 \ne \|A\|$. Thus
  $\{x \in \mathcal{H} : \|Ax\| = \|A\|\}$ cannot equal the closed unit ball of $\mathcal{H}_1$; the
  intended hypothesis is that $\{x \in \mathcal{H} : \|x\| = 1,\, \|Ax\| = \|A\|\}$ equals the
  unit sphere $\{x \in \mathcal{H}_1 : \|x\| = 1\}$. Under this hypothesis, convex combinations of
  unit vectors in $\mathcal{H}_1$ can always be replaced (via spectral decomposition of the
  induced finite-dimensional positive operator) by convex combinations of orthonormal vectors in
  $\mathcal{H}_1$ of length $h \le \dim(\mathcal{H}_1)$, and compactness on $\mathcal{H}_1$
  extends the characterization from finite-dimensional subspaces $\mathcal{W}$ to arbitrary
  subspaces $\mathcal{W} \subseteq \mathscr{B}(\mathcal{H}, \mathcal{K})$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_2201_03055.normAttainingSet_ne_subspace_closedBall` in
    [`OperatorNormOrthogonality.lean`](Papers/arxiv_2201_03055/OperatorNormOrthogonality.lean).
  - Formalized theorems:
    `Papers.arxiv_2201_03055.exists_orthog_witness_of_finiteDim_normAttaining` (orthonormal
    witnesses with $1 \le h \le 2\dim(\mathcal{W})+1$ and $h \le \dim(\mathcal{H}_1)$) in
    [`OperatorNormOrthogonality.lean`](Papers/arxiv_2201_03055/OperatorNormOrthogonality.lean),
    `Papers.arxiv_2201_03055.exists_orthog_witness_of_normAttaining` (arbitrary subspace
    $\mathcal{W}$ with orthonormal witnesses and $1 \le h \le \dim(\mathcal{H}_1)$) and
    `Papers.arxiv_2201_03055.exists_orthog_witness_of_normAttaining_finrank`
    ($h \le \dim(\mathcal{H})$ when $\mathcal{H}$ is finite-dimensional) in
    [`HilbertSpaceExtensions.lean`](Papers/arxiv_2201_03055/HilbertSpaceExtensions.lean),
    instantiated on a nontrivial operator on $\mathbb{C}^3$ in
    `Papers.arxiv_2201_03055.orthog_witness_fin3_nonvacuous`.

### 2. Single vector vs. sequence of unit vectors in infinite-dimensional Section 3 Remark 2

- **Printed statement**: The trailing sentence of Section 3, Remark 2 in
  `Subdifferential_of_the_joint_numerical_radius.tex` (line 277) states that the finite-dimensional
  single-unit-vector characterization of norm parallelism in $(\mathbb{M}_n(\mathbb{C})^d, \omega)$
  "also holds for $\boldsymbol{A}, \boldsymbol{B} \in \mathscr{B}(\mathcal{H}, \mathcal{H}^d)$ for
  a Hilbert space $\mathcal{H}$," citing Mehrazin–Amyari–Zamani Theorem 2.2.
- **Note**: In infinite-dimensional Hilbert spaces, $\omega(\boldsymbol{A})$ need not be attained
  at a unit vector, so norm parallelism does not in general yield a single unit vector
  $x \in \mathcal{H}$ satisfying
  $\left|\sum_{k=1}^d \overline{\langle x | B_k x \rangle}\langle x | A_k x \rangle\right| = \omega(\boldsymbol{A})\omega(\boldsymbol{B})$
  (for example, on $\ell^2(\mathbb{N})$ with $d = 1$ and
  $A_1 = B_1 = \operatorname{diag}(1 - 1/(n+1))_{n \ge 0}$, we have
  $\omega(\boldsymbol{A} + \boldsymbol{B}) = 2 = \omega(\boldsymbol{A}) + \omega(\boldsymbol{B})$,
  yet $|\langle x | A_1 x \rangle| < 1$ for every unit vector $x \in \ell^2(\mathbb{N})$).
  The sharp infinite-dimensional characterization (which appears in commented-out form at
  `Subdifferential_of_the_joint_numerical_radius.tex:286`) characterizes norm parallelism by the
  existence of a sequence of unit vectors $(x_m)_{m \ge 0}$ in $\mathcal{H}$ such that
  $\left|\sum_{k=1}^d \overline{\langle x_m | B_k x_m \rangle}\langle x_m | A_k x_m \rangle\right| \to \omega(\boldsymbol{A})\omega(\boldsymbol{B})$
  as $m \to \infty$.
- **Lean formalization**:
  - Counterexample on $\ell^2(\mathbb{N})$:
    `Papers.arxiv_2201_03055.exists_opTupleParallel_no_single_unit_vector` and
    `Papers.arxiv_2201_03055.exists_bhHdParallel_no_single_unit_vector` in
    [`HilbertSpaceExtensions.lean`](Papers/arxiv_2201_03055/HilbertSpaceExtensions.lean).
  - Sharp sequence characterization:
    `Papers.arxiv_2201_03055.isOpTupleJointNumericalRadiusParallel_iff_tendsto_seq` and
    `Papers.arxiv_2201_03055.isJointNumericalRadiusParallelBHHd_iff_tendsto_seq` in
    [`HilbertSpaceExtensions.lean`](Papers/arxiv_2201_03055/HilbertSpaceExtensions.lean).

## Source & Attribution

- **Title**: *Subdifferential set of the joint numerical radius of a tuple of matrices*
- **Author(s)**: Priyanka Grover, Sushil Singla
- **Copyright**: Copyright © 2022 Priyanka Grover, Sushil Singla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.03055 (`arXiv:2201.03055v2`); DOI: https://doi.org/10.1080/03081087.2022.2119194; Linear Multilinear Algebra 71 (2023), no. 17, 2709-2718
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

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
- [`SpectralOrthonormal.lean`](Papers/arxiv_2201_03055/SpectralOrthonormal.lean): Spectral orthonormalization of finite convex
  combinations of unit vectors in a finite-dimensional subspace (`exists_orthonormal_combo_of_unit_combo`).
- [`OperatorNormOrthogonality.lean`](Papers/arxiv_2201_03055/OperatorNormOrthogonality.lean): Joint operator norm on
  $\mathbb{M}_n(\mathbb{C})^d$, Birkhoff–James orthogonality for tuples with Carathéodory bound
  $1 \le h \le 2d + 1$ (Theorem 2.1), Hilbert-space subspace orthogonality with orthonormal
  witnesses and bounds $1 \le h \le \min(2\dim(\mathcal{W}) + 1, \dim(\mathcal{H}_1))$
  (unnumbered Section 2 prose result), and the unit-sphere clarification counterexample and witness.
- [`HilbertSpaceExtensions.lean`](Papers/arxiv_2201_03055/HilbertSpaceExtensions.lean): Arbitrary-subspace Hilbert-space
  orthogonality (`exists_orthog_witness_of_normAttaining`,
  `exists_orthog_witness_of_normAttaining_finrank`), infinite-dimensional joint numerical radius and
  norm parallelism in $\mathscr{B}(\mathcal{H}, \mathcal{H}^d)$, the $\ell^2(\mathbb{N})$
  single-vector counterexample, and the sharp sequence-of-unit-vectors characterization for
  Section 3 Remark 2.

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
| Section 2, unnumbered Hilbert-space subspace orthogonality result | `Papers.arxiv_2201_03055.exists_orthog_witness_of_finiteDim_normAttaining`, `Papers.arxiv_2201_03055.exists_orthog_witness_of_normAttaining`, `Papers.arxiv_2201_03055.exists_orthog_witness_of_normAttaining_finrank`, `Papers.arxiv_2201_03055.normAttainingSet_ne_subspace_closedBall` |
| Section 3, Remark 2 | `Papers.arxiv_2201_03055.isJointNumericalRadiusParallel_iff`, `Papers.arxiv_2201_03055.isOpTupleJointNumericalRadiusParallel_iff_tendsto_seq`, `Papers.arxiv_2201_03055.isJointNumericalRadiusParallelBHHd_iff_tendsto_seq`, `Papers.arxiv_2201_03055.exists_opTupleParallel_no_single_unit_vector`, `Papers.arxiv_2201_03055.exists_bhHdParallel_no_single_unit_vector` |

## Scope

- All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) with zero custom axioms and zero `sorry`s.
- Section 3, Remark 1 is a brief prose pointer to Wójcik (*J. Aust. Math. Soc.* 103 (2017), Lemma
  3.1) for compact perturbations of bounded operators between reflexive Banach spaces and does
  not introduce a standalone formal theorem statement in `Subdifferential_of_the_joint_numerical_radius.tex`.
- Two minor discrepancies in `Subdifferential_of_the_joint_numerical_radius.tex` are documented
  with compiling counterexamples and sharp formalized theorem statements in
  `## Formalization Notes`.

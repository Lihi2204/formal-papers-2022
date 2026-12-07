# A Distance Formula for Tuples of Operators (`arXiv:2206.01503`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Priyanka Grover and Sushil Singla, *A distance formula for tuples of
operators* (`arXiv:2206.01503`, *Linear Algebra Appl.* 2022, DOI `10.1016/j.laa.2022.06.002`).

## Formalization Notes

The notes below record mathematical discrepancies identified between the compiled LaTeX source
(`main.tex` for Priyanka Grover and Sushil Singla, *A distance
formula for tuples of operators*, `arXiv:2206.01503`, *Linear Algebra Appl.* 2022, DOI
`10.1016/j.laa.2022.06.002`) and the formalized theorems proved under standard Lean axioms.

### 1. Chō's Convexity Implication (`main.tex:135, 353, 383`) and Commuting `3 × 3` Matrices in Remark 2 (`main.tex:383, 387`)

- **Compiled source claim**: At `main.tex:135`, `353`, and `383`, the paper cites Chō (*Glas. Mat.
  Ser. III* 23 (1988), 339–343, Theorem 1) for the statement that convexity of the joint numerical
  range $W(\boldsymbol{A})$ implies convexity of the joint maximal numerical range
  $W_0(\boldsymbol{A})$. In Remark 2 (`main.tex:383`), the paper combines this with Lau–Li–Poon
  (*Studia Math.*, Proposition 2.3 and Theorem 3.4) to assert that the variance-distance formula
  Equation (3) holds for commuting $2 \times 2$ and $3 \times 3$ matrices, and asks at
  `main.tex:387` whether Equation (3) holds for every commuting operator tuple.
- **Note**: For tuples of $d \ge 2$ operators under the column-operator norm
  $\|\boldsymbol{A}\| = \|\sum_{j=1}^d A_j^* A_j\|^{1/2}$:
  1. Convexity of $W(\boldsymbol{A})$ does **not** imply convexity of $W_0(\boldsymbol{A})$.
     `Papers.arxiv_2206_01503.choCounterexampleTuple` (`Examples.lean`) constructs the $3 \times 3$
     pair $A_0 = \mathrm{diag}(0, -1, -1/2)$, $A_1 = E_{1,0}$, whose joint numerical range
     $W(\boldsymbol{A})$ is a closed Euclidean ball (`convex_jointNumericalRange_choCounterexampleTuple`)
     while $W_0(\boldsymbol{A})$ is the non-convex boundary circle/sphere
     (`not_convex_jointMaximalNumericalRange_choCounterexampleTuple`).
  2. Remark 2's claim for commuting $3 \times 3$ matrices (`main.tex:383`) does not hold in
     general, settling Remark 2's open question (`main.tex:387`) in the negative.
     `Papers.arxiv_2206_01503.commutingThreeByThreeCounterexample` and
     `distScalarTuple_sq_gt_supTupleVariance_commuting_three_by_three` (`Remarks.lean`) exhibit a
     commuting pair $A_0 A_1 = A_1 A_0$ in $M_3(\mathbb{C})$ (with $A_0$ rank-one nilpotent and
     $A_1$ a scalar-shifted rank-one idempotent) satisfying
     $\boldsymbol{A}^* \boldsymbol{A} = \mathrm{diag}(1111242825, 1111242825, 294902825)$,
     unique best scalar approximation $\boldsymbol{z}^0 = \boldsymbol{0}$, non-convex
     $W_0(\boldsymbol{A}^0)$, and strict inequality
     $\sup_{\|x\|=1} \mathrm{var}_x(\boldsymbol{A}) < \mathrm{dist}(\boldsymbol{A}, \mathbb{C}^2 \boldsymbol{I})^2$.
- **Sharp resolution in the formalization**:
  - **Lemma 3 and Theorem 6** (`convex_normAttainingNumericalRange_of_isDoublyCommuting`,
    `distScalarTuple_sq_eq_supTupleVariance_of_isDoublyCommuting` in `DoublyCommuting.lean`) hold
    unconditionally as stated and are proved directly via Bolotnikov–Rodman tensor-slot normal
    forms, Lemma 4, Lemma 5, and Equation (6) without Chō's implication.
  - **Corollary 10** (`distScalarTuple_sq_eq_supTupleVariance_toeplitz` in `GeneralTuples.lean`)
    holds unconditionally as stated and is proved directly from convexity of $W_0(T_{\boldsymbol{\varphi}})$
    for Toeplitz tuples (`HardyToeplitz.convex_jointMaximalNumericalRange_toeplitz`).
  - **Remark 2 for commuting `2 × 2` matrices**
    (`convex_normAttainingNumericalRange_fin_two_of_commute`,
    `distScalarTuple_sq_eq_supTupleVariance_fin_two_of_commute` in `Remarks.lean`) holds
    unconditionally by splitting on $\dim_{\mathbb{C}} E \in \{1, 2\}$ for the maximal eigenspace
    $E$ and using Lau–Li–Poon convexity (`Matrix.convex_jointNumericalRange_fin_two_of_commute`)
    when $E = \mathbb{C}^2$.

### 2. Ambient Projection vs. Compression to the Maximal Eigenspace (`main.tex:129`)

- **Compiled source claim**: At `main.tex:129`, the source writes
  $\mathcal{V}(\boldsymbol{A}) = W(P\boldsymbol{A}P)$, where $P$ is the orthogonal projection of
  $\mathscr{H}$ onto $E = \{x : \boldsymbol{A}^* \boldsymbol{A} x = \|\boldsymbol{A}\|^2 x\}$.
- **Note**: Viewed as operators on the ambient space $\mathscr{H}$, any unit vector
  $x \in E^\perp$ satisfies $P x = 0$, so $\boldsymbol{0} \in W(P\boldsymbol{A}P)$ whenever
  $E \ne \mathscr{H}$ even when $\boldsymbol{0} \notin \mathcal{V}(\boldsymbol{A})$.
  `Papers.arxiv_2206_01503.ambientCompressionWitness` ($A_0 = \mathrm{diag}(2, 0)$ on
  $\mathbb{C}^2$) and `ambientCompressionWitness_proj_zero_mem_W_not_V` (`Examples.lean`) prove
  $0 \in W(P A_0 P)$ while $0 \notin \mathcal{V}(A_0)$.
- **Sharp resolution**: The equality holds for the compression to $E$ itself,
  $\mathcal{V}(\boldsymbol{A}) = W(P \boldsymbol{A}|_E)$, proved in
  `ContinuousLinearMap.normAttainingNumericalRange_eq_jointNumericalRange_compression` and
  `normAttainingNumericalRange_matrix_eq_compression` (`DoublyCommuting.lean`).

### 3. Compactness Scope in Remark 1 (`main.tex:374-379`)

- **Compiled source claim**: Remark 1 (`main.tex:374-379`, citing Singla, *Linear Algebra Appl.*
  629 (2021), Theorem 1.3) states without compactness or norm-attainment assumptions that
  $\|\boldsymbol{A} - \boldsymbol{z}\boldsymbol{I}\| \ge \|\boldsymbol{A}\|$ for all
  $\boldsymbol{z} \in \mathbb{C}^d$ if and only if there exist positive weights
  $\sum_{j \in \mathcal{J}} s_j = 1$ and an at most countable orthonormal set
  $\{x_j : j \in \mathcal{J}\}$ of norm-attaining eigenvectors for $\boldsymbol{A}^*\boldsymbol{A}$
  satisfying $\sum_{j \in \mathcal{J}} s_j \langle x_j | A_i x_j \rangle = 0$.
- **Note**: While sufficiency holds on arbitrary complex Hilbert spaces
  (`isBirkhoffJamesOrthogonalToScalars_of_countable_eigenvectors`), necessity fails for non-compact
  operators on infinite-dimensional Hilbert spaces because $\|\boldsymbol{A}\|$ need not be attained
  by any unit vector. `Papers.arxiv_2206_01503.remark1DiagonalOp`
  ($\mathrm{diag}((-1)^n(1 - 1/(n+2)))$ on $\ell^2(\mathbb{N}, \mathbb{C})$) and
  `remark1_noncompact_counterexample` (`Remarks.lean`) verify
  `IsBirkhoffJamesOrthogonalToScalars` while $\|T x\| < \|T\| = 1$ for every unit vector $x$.
- **Sharp resolution**: The full equivalence holds whenever every component $A_j$ is compact
  (`isBirkhoffJamesOrthogonalToScalars_iff_countable_orthonormal_of_compact`) and in particular for
  all finite complex matrix tuples (`isBirkhoffJamesOrthogonalToScalars_iff_countable_orthonormal_matrix`
  in `Remarks.lean`).

### 4. Dimension Hypothesis in Tsing's Constrained Identity (`main.tex:384-386`)

- **Compiled source claim**: At `main.tex:384-386` (Remark 2), the identity
  $\{\langle \boldsymbol{A} x | \boldsymbol{y} \rangle : \|x\| = \|\boldsymbol{y}\| = 1,\ \forall j,\ \langle x | y_j \rangle = 0\} = \{z \in \mathbb{C} : |z|^2 \le \mathrm{var}_x(\boldsymbol{A}) \text{ for some } \|x\| = 1\}$
  is stated for commuting matrix tuples without restricting the matrix size $n$.
- **Note**: When $n = 1$ (`Fin 1`), the left-hand set is empty
  (`orthogPairInnerSet_fin_one_empty` in `Remarks.lean`), whereas the right-hand set is $\{0\}$.
- **Sharp resolution**: `orthogPairInnerSet_eq_variance_sublevel_of_commute` (`Remarks.lean`)
  establishes the identity under the explicit dimension hypothesis `2 ≤ Fintype.card n` (with
  `1 < Module.rank ℂ H` stated explicitly on the constrained orthogonal-pair supremum identities at
  `main.tex:288` and Theorem 7(iii) at `main.tex:299-300`).

## Source & Attribution

- **Title**: *A distance formula for tuples of operators*
- **Author(s)**: Priyanka Grover, Sushil Singla
- **Copyright**: Copyright © 2022 Priyanka Grover, Sushil Singla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.01503 (`arXiv:2206.01503v1`); DOI:
  https://doi.org/10.1016/j.laa.2022.06.002; *Linear Algebra and its Applications* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Verification Scope

All definitions, intermediate lemmas, main theorems, concrete examples, remarks, and formalization notes
counterexamples in `Papers.arxiv_2206_01503` and its supporting `PaperLib` modules are proved
with zero `sorry`s entirely **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with no custom or external axioms.

The standing scope conditions and mathematical discrepancies identified in
`main.tex` are addressed explicitly in the formalized statements
(see `## Formalization Notes` for verified counterexamples and repairs):

- Constrained orthogonal-pair identities (`main.tex:288`, Theorem 7(iii) at `main.tex:299-300`, and
  Tsing's set identity in Remark 2 at `main.tex:384-386`) carry the explicit dimension condition
  `1 < Module.rank ℂ H` (`2 ≤ Fintype.card n`) together with `[Nonempty ι]` so orthogonal pairs
  exist.
- Remark 1's necessity direction (`main.tex:374-379`) is formalized for componentwise compact
  operator tuples and finite complex matrix tuples (the general infinite-dimensional necessity fails
  without norm attainment, as shown by `remark1_noncompact_counterexample`).
- Remark 2's variance-distance claim (`main.tex:383`) is proved unconditionally for commuting
  $2 \times 2$ matrix tuples (`distScalarTuple_sq_eq_supTupleVariance_fin_two_of_commute`), while
  `commutingThreeByThreeCounterexample` disproves the $3 \times 3$ case (and Remark 2's open
  question at `main.tex:387`).
- Lemma 3, Theorem 6, and Corollary 10 hold unconditionally as stated in the paper, proved directly
  from Bolotnikov–Rodman normal forms and Toeplitz maximal-numerical-range convexity without using
  Chō's false implication (`W(A)` convex implies `W₀(A)` convex).

## Module Map

- **`Papers/arxiv_2206_01503.lean`**: Top-level module re-exporting all modules of the paper.
- **`Papers/arxiv_2206_01503/Defs.lean`**: Scalar-tuple shifts (`scalarTuple`, `shiftScalar`),
  tuple variance (`tupleVariance`, `supTupleVariance`), distance to scalar tuples
  (`distScalarTuple`), introductory universal upper bound Equation (4)
  (`supTupleVariance_le_distScalarTuple_sq`), existence and uniqueness of `bestScalarApprox` and
  `centeredTuple`, Birkhoff–James orthogonality (`IsBirkhoffJamesOrthogonalToScalars`),
  constrained orthogonal-pair sets (`orthogPairInnerSet`, `supOrthogPairNorm`), and
  `matrixTupleCLM` / `rankOneMatrix`.
- **`Papers/arxiv_2206_01503/GeneralTuples.lean`**: Unconditional $d = 1$ variance-distance and
  orthogonal-pair formulas (`main.tex:248-255, 287-290`), Theorem 7 (`distScalarTuple_tfae`),
  Proposition 8 (`norm_columnOp_sq_add_norm_sq_le_shiftScalar`,
  `isBirkhoffJamesOrthogonalToScalars_iff_zero_mem`), Corollary 9
  (`supTupleVariance_eq_distScalarTuple_sq_of_convex`), and Corollary 10 for finite Toeplitz tuples
  on `TauCeti.HardySpace` (`distScalarTuple_sq_eq_supTupleVariance_toeplitz`, instantiated on the
  non-commuting unilateral shift pair `(S, S^*)`).
- **`Papers/arxiv_2206_01503/DoublyCommuting.lean`**: Ziętak's PSD dual density matrix theorem and
  Theorem 1 (`exists_isZietakDualWitness_iff_isBirkhoffJamesOrthogonalToScalars`,
  `isBirkhoffJamesOrthogonalToScalars_iff_zero_mem_convexHull`), maximal-eigenspace compression
  (`normAttainingNumericalRange_matrix_eq_compression`), Corollary 2
  (`isBirkhoffJamesOrthogonalToScalars_iff_exists_normAttaining`), Lemma 4
  (`normAttainingNumericalRange_tensorSlotMatrix`), Lemma 5
  (`normAttainingNumericalRange_blockDiagonal'`), Equation (6)
  (`normAttainingNumericalRange_eq_convexHull_tensorSlot`), Lemma 3
  (`convex_normAttainingNumericalRange_of_isDoublyCommuting`), and Theorem 6 for doubly commuting
  matrices and finite-dimensional Hilbert-space operators
  (`distScalarTuple_sq_eq_supTupleVariance_of_isDoublyCommuting`,
  `exists_unit_tupleVariance_eq_distScalarTuple_sq_of_isDoublyCommuting`,
  `distScalarTuple_sq_eq_supTupleVariance_of_isDoublyCommuting_clm`).
- **`Papers/arxiv_2206_01503/Examples.lean`**: Example 1 (`pauliTuple`, `pauliPaddedTuple`,
  `pairExample1`, `exists_supTupleVariance_lt_distScalarTuple_sq_of_two_le` for every $d \ge 2$),
  Example 2 (`example2Tuple`, `not_convex_jointMaximalNumericalRange_centered_example2Tuple`,
  `supTupleVariance_example2Tuple_eq_dist_sq`), and formalization notes witnesses (`choCounterexampleTuple`,
  `ambientCompressionWitness`, `ambientCompressionWitness_zero_mem_W_not_V`,
  `ambientCompressionWitness_proj_zero_mem_W_not_V`).
- **`Papers/arxiv_2206_01503/Remarks.lean`**: Remark 1 countable orthonormal theorems (general
  sufficiency, compact/matrix equivalences, and non-compact $\ell^2(\mathbb{N})$ counterexample),
  Remark 2 commuting $2 \times 2$ convexity and variance-distance equality, commuting $3 \times 3$
  counterexample (`commutingThreeByThreeCounterexample`), Tsing's identity for commuting matrices
  ($n \ge 2$) and $n = 1$ emptiness witness, and Remark 4 three-way equivalence (`remark4_tfae`).

### Supporting General-Purpose Library Modules

- **`PaperLib.Analysis.InnerProductSpace.MaximalNumericalRange`**: Operator tuple joint
  numerical range $W(\boldsymbol{A})$, joint maximal numerical range $W_0(\boldsymbol{A})$,
  norm-attaining numerical range $\mathcal{V}(\boldsymbol{A})$, maximal-eigenspace compression,
  compactness, and $\mathcal{V}(\boldsymbol{A}) = W_0(\boldsymbol{A})$ for compact/finite-dim
  tuples.
- **`PaperLib.Analysis.InnerProductSpace.StampfliConvexity`**: Single-operator maximal
  numerical range convexity, Stampfli's scalar center, Bhatia–Šemrl maximizing sequence, and
  orthogonal-pair distance identity.
- **`PaperLib.Analysis.Fourier.ToeplitzNumericalRange`**: Shift calculus and convexity of
  $W_0(T_{\boldsymbol{\varphi}})$ for finite tuples of Toeplitz operators on `TauCeti.HardySpace`.
- **`PaperLib.Analysis.Matrix.TensorSlotMatrix`**, **`PaperLib.Analysis.Matrix.TensorSlotRange`**,
  and **`PaperLib.Analysis.Matrix.BolotnikovRodman`**: Simultaneous unit eigenvectors for commuting
  families, commuting $2 \times 2$ convexity, tensor-slot products and Dash's product formula,
  block-diagonal numerical range laws, and the Bolotnikov–Rodman normal form for doubly commuting
  matrices and finite-dimensional operators.

# Column Competent Tensors and Tensor Complementarity Problem (`arXiv:2204.03449`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four mathematical discrepancies observed when formalizing A. Dutta, R. Deb, and A. K. Das, *"Column competent tensors and tensor complementarity problem"* (`arXiv:2204.03449v1`, compiled LaTeX source `Competent-1.tex`). Every counterexample and amended theorem below is formally verified in [`Papers/arxiv_2204_03449/ExamplesAndErrata.lean`](Papers/arxiv_2204_03449/ExamplesAndErrata.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 3, Proposition 3.1 (`Competent-1.tex`, lines 542–551)

#### Source Statement and Proof Step
In `Competent-1.tex` (lines 542–551), Proposition 3.1 states:
> Let $\mathcal{A} \in T_{m,n}$ be a $Z$-tensor and $x \in \mathbb{R}^n$. Assume $x_i (\mathcal{A} x^{m-1})_i = 0, \forall i \in [n]$, $\mathcal{A} |x|^{m-1} \geq 0$ and $\mathcal{A} x^{m-1} \leq 0$. Then $\mathcal{A}$ is column competent tensor.

In the accompanying proof (line 549), when $m$ is even, it is stated that $\mathcal{A} x^{m-1} \geq \mathcal{A} |x|^{m-1}$ because $\mathcal{A}$ is a $Z$-tensor.

#### Note
1. **Quantifier scope on $x$**: In the statement as written, $x \in \mathbb{R}^n$ is a fixed vector rather than universally quantified over all $x \in \mathbb{R}^n$ satisfying $x_i (\mathcal{A} x^{m-1})_i = 0$. Taking the $Z$-tensor $\mathcal{A} \in T_{3,2}$ of Example 3.4 ($a_{122} = -1$ in 1-based indexing, i.e., `ex_3_4_tensor` with $a_{011} = -1$ and $0$ elsewhere) and $x = (0, 0)^T$ satisfies $x_i (\mathcal{A} x^2)_i = 0$, $\mathcal{A} |x|^2 \geq 0$, and $\mathcal{A} x^2 \leq 0$, yet $\mathcal{A}$ is not column competent (witnessed by $x' = (0, 5)^T$, for which $\mathcal{A} (x')^2 = (-25, 0)^T \neq 0$).
2. **Even-order inequality in the proof**: For a $Z$-tensor $\mathcal{A} \in T_{m,n}$, off-diagonal entries are nonpositive, while diagonal entries $a_{i\dots i}$ are unconstrained. When $m$ is even ($m - 1$ odd) and $x_i < 0$, the diagonal term has $x_i^{m-1} = -|x_i|^{m-1} < |x_i|^{m-1}$, so $(\mathcal{A} x^{m-1})_i$ can be strictly smaller than $(\mathcal{A} |x|^{m-1})_i$. Specifically, for the $Z$-tensor $\mathcal{A} = \mathcal{I}_2 \in T_{2,2}$ and $x = (-1, 0)^T$, one has $\mathcal{A} |x| = (1, 0)^T \geq 0$ and $\mathcal{A} x = (-1, 0)^T \leq 0$, yet $(\mathcal{A} x)_1 = -1 < 1 = (\mathcal{A} |x|)_1$ (1-based). Instead, for any $Z$-tensor $\mathcal{A}$ with $2 \leq m$, whenever $x_i = 0$ the diagonal term vanishes and every off-diagonal term satisfies $a_{i i_2 \dots i_m} \leq 0$ and $x_{i_2} \cdots x_{i_m} \leq |x_{i_2}| \cdots |x_{i_m}|$, giving $(\mathcal{A} |x|^{m-1})_i \leq (\mathcal{A} x^{m-1})_i \leq 0$ and hence $(\mathcal{A} x^{m-1})_i = 0$ (while for $x_i \neq 0$, $x_i (\mathcal{A} x^{m-1})_i = 0$ directly gives $(\mathcal{A} x^{m-1})_i = 0$).

#### Lean Verification
- `prop_3_1_free_x_counterexample`: verifies that `ex_3_4_tensor` is a $Z$-tensor and $x = (0, 0)^T$ satisfies all pointwise hypotheses while `¬ ex_3_4_tensor.IsColumnCompetent`.
- `prop_3_1_even_ineq_counterexample`: verifies on `CubicTensor.identity 2 2` at $x = (-1, 0)^T$ that $\mathcal{I}_2$ is a $Z$-tensor, $\mathcal{I}_2 |x| \geq 0$, $\mathcal{I}_2 x \leq 0$, and $(\mathcal{I}_2 x)_0 < (\mathcal{I}_2 |x|)_0$.
- `prop_3_1_repaired_pointwise`: proves that for fixed $x \in \mathbb{R}^n$ and $2 \leq m$, if $\mathcal{A}$ is a $Z$-tensor with $x_i (\mathcal{A} x^{m-1})_i = 0$, $\mathcal{A} |x|^{m-1} \geq 0$, and $\mathcal{A} x^{m-1} \leq 0$, then $\mathcal{A} x^{m-1} = 0$.
- `prop_3_1_repaired_columnCompetent`: proves that if $2 \leq m$, $\mathcal{A}$ is a $Z$-tensor, and every $x \in \mathbb{R}^n$ satisfying $x_i (\mathcal{A} x^{m-1})_i = 0$ ($\forall i$) also satisfies $\mathcal{A} |x|^{m-1} \geq 0$ and $\mathcal{A} x^{m-1} \leq 0$, then $\mathcal{A}$ is column competent.

---

### 2. Section 3, Proposition 3.2 (`Competent-1.tex`, lines 573–585)

#### Source Statement
In `Competent-1.tex` (lines 573–578), Proposition 3.2 states:
> Suppose $\mathcal{A} \in T_{m,n}$ is column competent tensor with $\mathcal{A} \in P_0$. Then for $0 \neq x \geq 0$, $\begin{pmatrix} x \\ 0 \end{pmatrix}$ is the solution of $\mathrm{TCP}(0, \mathcal{A})$.

#### Note
The complementarity hypothesis $x_i (\mathcal{A} x^{m-1})_i = 0$ for all $i \in [n]$ (which is explicitly assumed in the next result, Proposition 3.3, lines 587–592) is omitted from the hypotheses. Without $x_i (\mathcal{A} x^{m-1})_i = 0$, $x$ need not solve $\mathrm{TCP}(0, \mathcal{A})$: for $\mathcal{A} = \mathcal{I}_2 \in T_{2,2}$ (which is both column competent and a $P_0$-tensor) and $x = (1, 0)^T \neq 0$ with $x \geq 0$, one has $(\mathcal{A} x)_1 = 1$ (1-based) and $x_1 (\mathcal{A} x)_1 = 1 \neq 0$, so $x \notin \mathrm{SOL}(0, \mathcal{A})$.

#### Lean Verification
- `prop_3_2_counterexample`: verifies on `CubicTensor.identity 2 2` and $x = (1, 0)^T$ that $\mathcal{I}_2$ is column competent and a $P_0$-tensor, $x \neq 0$, $x \geq 0$, and `¬ (CubicTensor.identity 2 2).IsTCPSolution 0 ![1, 0]`.
- `prop_3_2_repaired`: proves that adding `hmul : ∀ i, x i * A.vecContract x i = 0` yields `A.IsTCPSolution 0 x ∧ A.vecContract x = 0` (matching Proposition 3.3, `prop_3_3_tcpSolution_zero`).

---

### 3. Subsection 3.1, Example 3.6 (`Competent-1.tex`, lines 735–749)

#### Source Statement
In `Competent-1.tex` (lines 735–749), Example 3.6 considers $\mathcal{A} \in T_{3,2}$ from Example 3.1 ($a_{111} = a_{211} = 0$ and $a_{ijk} = 1$ otherwise, so $(\mathcal{A} x^2)_1 = (\mathcal{A} x^2)_2 = 2 x_1 x_2 + x_2^2$ in 1-based indexing) and writes its $3 \times 3$ auxiliary matrix as
$$\bar{A}_{\text{printed}} = \begin{pmatrix} 0 & 1 & 1 \\ 0 & 1 & 1 \\ 0 & 0 & 0 \end{pmatrix}.$$

#### Note
With $y = (x_1^2, x_2^2, x_1 x_2)^T$, the defining relation $(\mathcal{A} x^2)_i = (\bar{A} y)_i$ sums $a_{i j k}$ over all $(j, k)$ whose multiset is $\{1, 2\}$, giving $a_{112} + a_{121} = 2$ and $a_{212} + a_{221} = 2$ in the third column. Thus the exact auxiliary matrix is
$$\bar{A} = \begin{pmatrix} 0 & 1 & 2 \\ 0 & 1 & 2 \\ 0 & 0 & 0 \end{pmatrix}.$$
At $x = (1, 1)^T$, $y = (1, 1, 1)^T$ gives $(\bar{A}_{\text{printed}} y)_1 = 2 \neq 3 = (\mathcal{A} x^2)_1$ (1-based). Both $\bar{A}$ and $\bar{A}_{\text{printed}}$ fail to be column competent at $y = (0, 0, 1)^T$ (giving $\bar{A} y = (2, 2, 0)^T \neq 0$ and $\bar{A}_{\text{printed}} y = (1, 1, 0)^T \neq 0$), so the illustrative conclusion of Example 3.6 holds with the corrected matrix.

#### Lean Verification
- `ex_3_6_auxMatrix_eq`: proves that reindexing `auxMatrix` of `ex_3_1_tensor` to `Fin 3 × Fin 3` equals `Matrix.of ![![0, 1, 2], ![0, 1, 2], ![0, 0, 0]]`.
- `ex_3_6_printedMatrix_ne_vecContract`: proves `(ex_3_6_printedMatrix *ᵥ y) 0 ≠ ex_3_1_tensor.vecContract ![1, 1] 0` at $x = (1, 1)^T$ ($2 \neq 3$).
- `ex_3_6_auxMatrix_not_isColumnCompetent` and `ex_3_6_printedMatrix_not_isColumnCompetent`: prove both matrices fail `IsColumnCompetent`, witnessed by $y = (0, 0, 1)^T$.

---

### 4. Subsection 3.1, Theorem 3.10 Proof Step and Block Dimension (`Competent-1.tex`, lines 779–816)

#### Source Text and Proof Step
In `Competent-1.tex`:
1. Line 779 writes $A = (M(\mathcal{A}) \;\; B)$ with $B \in \mathbb{R}^{(N-n) \times (N-n)}$ (and line 805 writes the bottom-left zero block of $\bar{A}$ as $O_{n,n}$).
2. In the necessity proof of Theorem 3.10 (lines 796–816), to show that column competence of $\bar{A} = \begin{pmatrix} M(\mathcal{A}) & B \\ O & O \end{pmatrix}$ implies $B = O$, the proof tests only the single vector $y = \begin{pmatrix} 0_{n,1} \\ e_{(N-n),1} \end{pmatrix}$ where $e_{(N-n),1} = (1, \dots, 1)^T$, asserting that if $B \neq O$ then $(\bar{A} y)_{1..n} = (B e)_{n,1} \neq O_{n,1}$.

#### Note
1. **Block dimension**: Since $M(\mathcal{A}) \in \mathbb{R}^{n \times n}$ and $A \in \mathbb{R}^{n \times N}$, the top-right block $B$ has dimension $n \times (N - n)$ (matching $(B e)_{n,1}$ on line 812), and the bottom-left zero block has dimension $(N - n) \times n$.
2. **Necessity proof step for $B = O$**: When $N - n \geq 2$, a nonzero $n \times (N - n)$ matrix $B$ can have zero row sums ($B e_{(N-n),1} = 0$ while $B \neq O$), so testing $y = (0_n, e_{N-n})^T$ alone does not rule out $B \neq O$. For example, take $\mathcal{A} \in T_{4,2}$ ($n = 2$, $N = \binom{4+2-2}{2-1} = 4$, $N - n = 2$) with $a_{1112} = 1$, $a_{1122} = -1$ in 1-based indexing (0-based `thm_3_10_proof_step_tensor` with $a_{0001} = 1$, $a_{0011} = -1$, and $0$ elsewhere). Then $M(\mathcal{A}) = 0$, $B = \begin{pmatrix} 1 & -1 \\ 0 & 0 \end{pmatrix} \neq 0$, and $\bar{A}$ is not column competent (witnessed by $y = (0, 0, 1, 0)^T$), yet $y = (0_2, (1, 1)^T)^T$ satisfies $y_i (\bar{A} y)_i = 0$ ($\forall i$) and $\bar{A} y = 0$. Testing standard basis vectors $e_j$ for each off-diagonal column $j \in [N] \setminus [n]$ instead yields $B_{\cdot j} = 0$ directly (as proved in `Matrix.isColumnCompetent_fromBlocks_zero_left` and `thm_3_10_auxMatrix_isColumnCompetent_iff`).

#### Lean Verification
- `thm_3_10_proof_step_tensor`: concrete tensor $\mathcal{A} \in T_{4,2}$ with `auxDim 4 2 = 4` (`thm_3_10_proof_step_auxDim`).
- `thm_3_10_proof_step_majorizationMatrix`: verifies $M(\mathcal{A}) = 0$.
- `thm_3_10_proof_step_offDiag_ne_zero`: verifies $B \neq 0$.
- `thm_3_10_proof_step_auxMatrix_not_isColumnCompetent`: verifies $\bar{A}$ is not column competent.
- `thm_3_10_proof_step_allOnes_mulVec_zero`: verifies $\bar{A} y = 0$ for $y = (0_2, (1, 1)^T)^T$.

## Source & Attribution

- **Title**: *Column competent tensors and tensor complementarity problem*
- **Author(s)**: A. Dutta, R. Deb, A. K. Das
- **Copyright**: Copyright © 2022 A. Dutta, R. Deb, A. K. Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.03449 (`arXiv:2204.03449v1`, submitted 2022-04-07; LaTeX source `Competent-1.tex`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, machine-checked Lean 4 formalization of A. Dutta, R. Deb, and A. K. Das, *"Column competent tensors and tensor complementarity problem"* (`arXiv:2204.03449v1`, compiled LaTeX source `Competent-1.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, theorems, propositions, lemmas, corollaries, and examples from Sections 1–3 (including Subsection 3.1 on the auxiliary linear complementarity problem and local $\omega$-uniqueness, Examples 3.1–3.6, and the cited Section 2 characterizations of Shao–You 2016 and Xu 1999) are formalized. Routine standing order and dimension assumptions (`2 ≤ m` or `0 < m` where $x^{m-1}$ or $m - 1$ appears, and `1 ≤ n` in the auxiliary monomial indexing) are stated explicitly; Theorems 3.4 and 3.13 formalize the paper's conclusions more generally for positive order (`0 < m`) and arbitrary `2 ≤ m` respectively without needing even order. Four mathematical discrepancies in the preprint (Propositions 3.1 and 3.2, the printed auxiliary matrix in Example 3.6, and the block dimension and necessity proof step of Theorem 3.10) are documented with formal counterexamples and amended theorems in `## Formalization Notes`.

## Module Structure

- [`Papers/arxiv_2204_03449.lean`](Papers/arxiv_2204_03449/): Umbrella export module for the paper formalization.
- [`PaperLib/Optimization/Complementarity/ColumnCompetent.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Complementarity/ColumnCompetent.lean): Reusable foundations for column competent matrices (`Matrix.IsColumnCompetent`), Xu's (1999) local $w$-uniqueness and finiteness theorem (`Matrix.isColumnCompetent_tfae`), tensor complementarity problems (`CubicTensor.IsTCPSolution`, `CubicTensor.IsOmegaSolution`, `CubicTensor.IsLocallyOmegaUnique`), column competent and column adequate tensors (`CubicTensor.IsColumnCompetent`, `CubicTensor.IsColumnAdequate`), nondegenerate and $R$/$R_0$ tensors (`CubicTensor.IsNondegenerate`, `CubicTensor.IsRTensor`, `CubicTensor.IsR0Tensor`), Shao–You's (2016) row-diagonal factorization (`CubicTensor.IsRowDiagonal`, `CubicTensor.majorizationMatrix`), and general invariance/inheritance/uniqueness theorems.
- [`Papers/arxiv_2204_03449/Preliminaries.lean`](Papers/arxiv_2204_03449/Preliminaries.lean): Section 2 cones (`nonnegCone`, `posCone`), componentwise operations (`absVec`, `entryPow`), row subtensors (`rowSubtensor`), Shao's general product (`shaoProd`), Song–Qi principal subtensors (`principalSubtensorByFinset`), Section 2 kernel example (`sec2KernelTensor`), TCP feasibility/solvability (`IsStrictlyTCPFeasible`, `IsTCPSolvable`), and cited Theorems 2.1 and 2.2 (`thm_2_1_rowDiagonal_iff_eq_leftMatrixMul_identity`, `thm_2_2_xu_matrix_tfae`).
- [`Papers/arxiv_2204_03449/ColumnCompetent.lean`](Papers/arxiv_2204_03449/ColumnCompetent.lean): Section 3 (Part 1) principal subtensor inheritance (`thm_3_1_principalSubtensor`, `thm_3_1_principalSubtensorByFinset`), diagonal scaling and conjugation (`thm_3_2_diagonal_scaling`, `cor_3_1_diagonal_conj`), permutation similarity (`thm_3_3_perm_similarity`), positive semidefinite column adequacy (`thm_3_4_isColumnAdequate_of_isPosSemidef`), zero TCP solutions (`prop_3_3_tcpSolution_zero`), Hadamard kernel characterization (`thm_3_5_kerHadamard_eq_ker`), nondegenerate tensor implications (`prop_3_4_isR0Tensor_of_isNondegenerate`, `thm_3_6_isColumnCompetent_of_isNondegenerate`), and row-diagonal characterizations (`lem_3_1_rowDiagonal_even`, `cor_3_2_rowDiagonal_of_majorizationMatrix`).
- [`Papers/arxiv_2204_03449/AuxiliaryMatrix.lean`](Papers/arxiv_2204_03449/AuxiliaryMatrix.lean): Subsection 3.1 modified graded lexicographic auxiliary matrix construction (`auxDim`, `OffDiagMonomial`, `auxIndexEquiv`, `monomialVec`, `auxOffDiagBlock`, `auxMatrix`, `auxVec`), lifting theorems between $\mathrm{TCP}(q, \mathcal{A})$ and $\mathrm{LCP}(\bar{q}, \bar{A})$ (`thm_3_7_tcpSolution_to_auxLCP`, `lem_3_2_auxLCP_to_tcpSolution`), column competence and finiteness theorems (`thm_3_8_isColumnCompetent_of_auxMatrix`, `thm_3_9_finite_omegaSolutionSet_of_auxLCP`, `thm_3_10_auxMatrix_isColumnCompetent_iff`), TFAE characterizations (`thm_3_11_even_rowDiagonal_tfae`, `thm_3_12_even_auxBlockZero_tfae`, `thm_3_13_auxBlockZero_finite_tfae`), and local $\omega$-uniqueness corollaries (`cor_3_3_locallyOmegaUnique_of_even_rowDiagonal`, `cor_3_4_locallyOmegaUnique_of_even_auxBlockZero`).
- [`Papers/arxiv_2204_03449/ExamplesAndErrata.lean`](Papers/arxiv_2204_03449/ExamplesAndErrata.lean): Concrete formalizations of Examples 3.1–3.6 (`ex_3_1_tensor` through `ex_3_6_printedMatrix`), non-symmetric intended-domain witnesses (`nondegEvenRowDiagTensor` and non-row-diagonal `nonRowDiagAuxZeroTensor`), and formal counterexamples and amended statements for Propositions 3.1 and 3.2, Example 3.6, and the Theorem 3.10 proof step.

## Section-to-Module Mapping

| Paper Section / Result | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Sec. 2: Cones, $\lvert x \rvert$, $x^{[m]}$, $R_i(\mathcal{A})$ | `nonnegCone`, `posCone`, `absVec`, `entryPow`, `rowSubtensor` | `Preliminaries.lean` |
| Sec. 2: Shao general product $\mathcal{A} \cdot \mathcal{B}$ | `shaoProd`, `shaoProd_matrixToCubicTensor_eq_rightMatrixMul`, `matrixToCubicTensor_shaoProd_eq_leftMatrixMul` | `Preliminaries.lean` |
| Sec. 2: Def. 2.1, kernel example, Defs. 2.2–2.12 | `principalSubtensorByFinset`, `sec2KernelTensor`, `IsStrictlyTCPFeasible`, `IsTCPSolvable` | `Preliminaries.lean` |
| Sec. 2: Theorem 2.1 (Shao–You 2016) | `thm_2_1_rowDiagonal_iff_eq_leftMatrixMul_identity` | `Preliminaries.lean` |
| Sec. 2: Theorem 2.2 (Xu 1999) | `thm_2_2_xu_matrix_tfae` | `Preliminaries.lean` |
| Sec. 3: Definition 3.1, Example 3.1 | `CubicTensor.IsColumnCompetent`, `ex_3_1_tensor`, `ex_3_1_isColumnCompetent` | `ColumnCompetent.lean`, `ExamplesAndErrata.lean` |
| Sec. 3: Theorem 3.1 | `thm_3_1_principalSubtensor`, `thm_3_1_principalSubtensorByFinset` | `ColumnCompetent.lean` |
| Sec. 3: Theorem 3.2, Corollary 3.1 | `thm_3_2_diagonal_scaling`, `cor_3_1_diagonal_conj` | `ColumnCompetent.lean` |
| Sec. 3: Theorem 3.3 | `thm_3_3_perm_similarity` | `ColumnCompetent.lean` |
| Sec. 3: Examples 3.2 & 3.3, Theorem 3.4 | `ex_3_2_tensor`, `ex_3_3_tensor`, `thm_3_4_isColumnAdequate_of_isPosSemidef` | `ColumnCompetent.lean`, `ExamplesAndErrata.lean` |
| Sec. 3: Proposition 3.1, Example 3.4 | `prop_3_1_repaired_pointwise`, `prop_3_1_repaired_columnCompetent`, `ex_3_4_tensor` | `ExamplesAndErrata.lean` |
| Sec. 3: Proposition 3.2, Proposition 3.3 | `prop_3_2_repaired`, `prop_3_3_tcpSolution_zero` | `ExamplesAndErrata.lean`, `ColumnCompetent.lean` |
| Sec. 3: Theorem 3.5, Proposition 3.4, Theorem 3.6, Example 3.5 | `thm_3_5_kerHadamard_eq_ker`, `prop_3_4_isR0Tensor_of_isNondegenerate`, `thm_3_6_isColumnCompetent_of_isNondegenerate`, `ex_3_5_tensor` | `ColumnCompetent.lean`, `ExamplesAndErrata.lean` |
| Sec. 3: Lemma 3.1, Corollary 3.2 | `lem_3_1_rowDiagonal_even`, `cor_3_2_rowDiagonal_of_majorizationMatrix` | `ColumnCompetent.lean` |
| Sec. 3.1: Auxiliary matrix setup | `auxDim`, `OffDiagMonomial`, `auxIndexEquiv`, `monomialVec`, `auxMatrix`, `auxVec` | `AuxiliaryMatrix.lean` |
| Sec. 3.1: Theorem 3.7, Lemma 3.2 | `thm_3_7_tcpSolution_to_auxLCP`, `lem_3_2_auxLCP_to_tcpSolution` | `AuxiliaryMatrix.lean` |
| Sec. 3.1: Theorem 3.8, Example 3.6 | `thm_3_8_isColumnCompetent_of_auxMatrix`, `ex_3_6_auxMatrix_eq`, `ex_3_6_auxMatrix_not_isColumnCompetent` | `AuxiliaryMatrix.lean`, `ExamplesAndErrata.lean` |
| Sec. 3.1: Def. 3.2, Theorem 3.9, Theorem 3.10 | `CubicTensor.IsLocallyOmegaUnique`, `thm_3_9_finite_omegaSolutionSet_of_auxLCP`, `thm_3_10_auxMatrix_isColumnCompetent_iff` | `AuxiliaryMatrix.lean` |
| Sec. 3.1: Theorem 3.11, Corollary 3.3 | `thm_3_11_even_rowDiagonal_tfae`, `cor_3_3_locallyOmegaUnique_of_even_rowDiagonal` | `AuxiliaryMatrix.lean` |
| Sec. 3.1: Theorem 3.12, Theorem 3.13, Corollary 3.4 | `thm_3_12_even_auxBlockZero_tfae`, `thm_3_13_auxBlockZero_finite_tfae`, `cor_3_4_locallyOmegaUnique_of_even_auxBlockZero` | `AuxiliaryMatrix.lean` |

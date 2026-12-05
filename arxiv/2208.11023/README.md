# Formalization of `arXiv:2208.11023`

Lean 4 formalization of **Grassmann Tensors and their Applications in Multiview Geometry**
(arXiv metadata title: *Grassmann Tensors and their applications in geometry*) by Changqing Xu,
Kaijie Xu, Jun Wang, and Jingxuan Bai (`arXiv:2208.11023`, 2022-08-23).

## Scope

All sound definitions, examples, lemmas, propositions, theorems, and corollaries in Sections 1–3 of
`main.tex` are formalized inside `namespace Papers.arxiv_2208_11023`
and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axioms or external assumptions.

Two terminal key theorems in Section 3 — Theorem 3.6 (compiled as Theorem 3.5) and
Theorem 3.9 (compiled as Theorem 3.8) — are false as stated in `arXiv:2208.11023`
and are formally disproved under all stated hypotheses (see `## Refuted Key Results` below),
alongside their valid algebraic companions. Seven further literal claims and proof steps in Sections
1–3 have verified counterexamples and sharp repairs; see [Formalization Notes](#formalization-notes) for all nine
discrepancies (the mode-1 matrix contraction $A \times_{(1)} B = A^\top B$ and the idempotence
claim $\mathcal{L}^2 = \mathcal{L}$ in Section 1, the final equality in Example 2.7, the symmetric
case of Corollary 2.9, the non-symmetric case of Corollary 2.10, the point-incidence contraction
claim in Corollary 3.3, the unscaled Gram–Schmidt Plücker equality after Theorem 3.4, the
reflection and complex unit-norm claims in Theorem 3.5, and the polytope boundary characterization
in Theorem 3.8).

## Refuted Key Results

The following two terminal theorems of `arXiv:2208.11023` do not hold as stated under the paper's
hypotheses and are formally disproved under standard Lean axioms alone:

- **Theorem 3.6** (compiled as Theorem 3.5; `main.tex:659–661`, `arXiv:2208.11023v1`):
  For orthonormal $X, Y \in \mathbb{R}^4$, the Plücker matrix $P[X, Y] = X Y^\top - Y X^\top$ is
  not a reflection across $Y$ (nor across any subspace $W \le \mathbb{R}^4$, since reflections are
  involutions whereas $P^2 X = -X \neq X$); moreover, the complex eigenvectors $X \pm i Y$ in its
  proof have norm $\sqrt{2} \neq 1$. Disproved by
  `Papers.arxiv_2208_11023.not_pluckerMatrix_eq_reflection` and
  `Papers.arxiv_2208_11023.not_complex_eigenvectors_unit_norm` (`MultiviewGeometry.lean`),
  alongside the repaired algebraic theorems `pluckerMatrix_mulVec_left_of_orthonormal`,
  `pluckerMatrix_mulVec_right_of_orthonormal`, `pluckerMatrix_mulVec_of_orthogonal`,
  `pluckerMatrix_sq_mulVec_on_span`, and `pluckerMatrix_complex_eigenvectors` (see
  [Formalization Notes](#formalization-notes), item 8). Downstream results not formalized (depend on refuted Theorem 3.5):
  none.

- **Theorem 3.9** (compiled as Theorem 3.8; `main.tex:725–732`, `arXiv:2208.11023v1`):
  For a bounded polytope $W(A, \mathbf{b}) = \{\mathbf{x} \in \mathbb{R}^d : A^\top \mathbf{x} \le \mathbf{b}\}$
  with $\operatorname{rank}(A) = r > 1$ and column basis $\{\mathbf{a}^{i_1}, \ldots, \mathbf{a}^{i_r}\}$,
  the condition $(\mathbf{a}^{i_1} \wedge \cdots \wedge \mathbf{a}^{i_r}) \mathbf{x} = 0$
  characterizes the homogeneous kernel $\ker(A^\top)$, not the topological or intrinsic boundary of
  $W$ (refuted on the compact square $W = [-1, 1]^2 \subset \mathbb{R}^2$ with $\operatorname{rank}(A) = 2$).
  Disproved by `Papers.arxiv_2208_11023.not_th3_9_frontier_eq_grassmann_zero`
  (`MultiviewGeometry.lean`), alongside the repaired kernel characterization
  `Papers.arxiv_2208_11023.thm3_9_repaired` (see [Formalization Notes](#formalization-notes), item 9). Downstream
  results not formalized (depend on refuted Theorem 3.8): none.

## Module Map

| Module | Source Coverage |
| :--- | :--- |
| `Papers/arxiv-2208.11023.lean` | Umbrella module re-exporting all five submodules. |
| `Papers/arxiv-2208.11023/Defs.lean` | Section 1: multi-way tensors (`SizedTensor`, `UniformTensor`), `matrixTensorEquiv`, symmetry/antisymmetry, homogeneous polynomials (`eq1-1`), positive (semi)definiteness, subset and concatenated outer products (`eq1-2`, `eq1-3`, `eq:rk1t`), Example 1.1 (`exm2-1`, `eq1-5`), paired-symmetric matrix powers (`eq1-6`), block and single-mode contractions (`eq1-7`, `eq1-8`) with `modeMatrixProd_two_zero_eq_transpose_mul` and counterexample `not_modeMatrixProd_two_zero_eq_transpose_mul`, alternation operator `ℒ` (`eq1-9`), Grassmann tensors (`eq1-10`), `E₂` (`eq2-4`), Plücker matrices (`eq:Pluckline1`), and `not_alternatingOp_idem_fin_two`. |
| `Papers/arxiv-2208.11023/GrassmannProperties.lean` | Section 2 (Part 1): Lemma 2.1 (`le2-1`), Theorem 2.2 (`th2-2`, `eq2-1`), subtensors and leading principal subtensors, linear-independence criterion, Corollaries 2.3–2.6 (`co2-3`, `co2-4`, `co2-5`, `co2-6`), generalized sign function, and the Levi-Civita tensor `ℋ`. |
| `Papers/arxiv-2208.11023/WedgeAlgebra.lean` | Section 2 (Part 2): tensor–vector wedge product (`eq2-5`), Example 2.5 (`exm2-5`) and counterexample `not_exm2_5_homogPoly_eq_sum_cube`, shuffle permutations, general tensor wedge product (`eq2-8`), and associativity of vector wedges (Proposition 2.6, `pro2-6`, `eq2-6`). |
| `Papers/arxiv-2208.11023/MatrixWedge.lean` | Section 2 (Part 3) & Section 3 Lemma 3.8: associativity of `tensorWedge`, matrix–matrix wedge expansions (`eq2-9`, `eq2-10`), repaired Corollary 2.7 (`co2-7`) and counterexample `not_tensorWedge_idMatTensor_self_eq`, repaired Corollary 2.8 (`co2-8`, `eq2-11`) and counterexample `not_blockContract_tensorWedge_idMatTensor_eq`, commutation tensor `𝒦ₙ`, Lemma 2.10 (`le2-10`), Lemma 3.8 (`le3-8`, `eq3-10`), and the last-mode contraction expansion of Grassmann tensors. |
| `Papers/arxiv-2208.11023/MultiviewGeometry.lean` | Section 3: epipolar constraint in tensor form (`eq3-1`, `eq3-2`), Proposition 3.1 (`p3-1`), Theorem 3.2 (`th3-2`), repaired Corollary 3.3 (`co3-3`) with counterexample `not_co3_3_point_incidence_iff_contract_zero`, Theorem 3.5 (`th3-5`, `eq3-5`), Gram–Schmidt Plücker scaling (`eq3-9`) with counterexample `not_exists_orthonormal_pluckerMatrix_eq`, refuted Theorem 3.6 (`th3-6`) with disproofs `not_pluckerMatrix_eq_reflection` and `not_complex_eigenvectors_unit_norm`, Proposition 3.7 (`p3-7`), half-space polytopes (`eq3-16`), and refuted Theorem 3.9 (`th3-9`, `eq3-17`) with disproof `not_th3_9_frontier_eq_grassmann_zero` and kernel repair `thm3_9_repaired`. |

## Source & Attribution

- **Title**: *Grassmann Tensors and their applications in geometry*
- **Author(s)**: Changqing Xu, Kaijie Xu, Jun Wang, Jingxuan Bai
- **Copyright**: Copyright © 2022 Changqing Xu, Kaijie Xu, Jun Wang, Jingxuan Bai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.11023v1 (`arXiv:2208.11023v1`); arXiv math.AG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All line numbers refer to the compiled LaTeX source `main.tex`
of Changqing Xu, Kaijie Xu, Jun Wang, and Jingxuan Bai, *Grassmann Tensors and their Applications in
Multiview Geometry* (`arXiv:2208.11023v1`, 2022-08-23). Each entry below records a mathematical
statement in the compiled source that does not hold under the paper's stated assumptions, together
with the formalized counterexample and repaired theorem in `namespace Papers.arxiv_2208_11023`.

1. **Section 1, mode-1 contractive product (`main.tex:337–341`, equation `(1.8)`).**
   - *Source claim*: For $m = 2$, a square matrix $A \in \mathbb{R}^{n \times n}$, and
     $B \in \mathbb{R}^{n \times p}$, the text asserts $A \times_{(1)} B = A^\top B$.
   - *Discrepancy*: By equation `(1.8)`,
     $(A \times_{(1)} B)_{i_1, i_2} = \sum_{j=1}^n A_{j, i_2} B_{j, i_1} = (B^\top A)_{i_1, i_2} = (A^\top B)_{i_2, i_1}$,
     which is a $p \times n$ matrix equal to $B^\top A = (A^\top B)^\top$, not $A^\top B$.
     Even for square $2 \times 2$ real matrices $A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$
     and $B = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$, one has
     $(A \times_{(1)} B)_{0, 1} = (B^\top A)_{0, 1} = 0 \neq 1 = (A^\top B)_{0, 1}$.
   - *Counterexample*: `Papers.arxiv_2208_11023.not_modeMatrixProd_two_zero_eq_transpose_mul`
     (`Defs.lean`).
   - *Repairs*: `Papers.arxiv_2208_11023.modeMatrixProd_two_zero` and
     `Papers.arxiv_2208_11023.modeMatrixProd_two_zero_eq_transpose_mul`
     ($(A \times_{(1)} B)_{i_1, i_2} = (B^\top A)_{i_1, i_2} = (A^\top B)_{i_2, i_1}$).

2. **Section 1, alternation operator idempotence (`main.tex:344–353`, equation `(1.9)`).**
   - *Source claim*: With $\mathcal{L} := \sum_{\sigma \in \mathcal{P}_m} (-1)^{\tau(\sigma)} \sigma$,
     the text asserts $\mathcal{L}^2 = \mathcal{L}$.
   - *Discrepancy*: Without the normalization factor $1/m!$, the alternation operator satisfies
     $\mathcal{L}^2 = m! \, \mathcal{L}$. For $m = 2$, $n = 2$, and the rank-one tensor
     $T = e_0 \times e_1$, one has $\mathcal{L}(T)_{0,1} = 1$, hence
     $(\mathcal{L}(\mathcal{L}(T)))_{0,1} = 2 \cdot \mathcal{L}(T)_{0,1} = 2 \neq 1 = \mathcal{L}(T)_{0,1}$.
   - *Counterexample*: `Papers.arxiv_2208_11023.not_alternatingOp_idem_fin_two` (`Defs.lean`).
   - *Repair*: `Papers.arxiv_2208_11023.alternatingOp_comp_alternatingOp`
     ($\mathcal{L} \circ \mathcal{L} = m! \cdot \mathcal{L}$).

3. **Section 2, Example 2.7 homogeneous polynomial (source `Example 2.5`, compiled as `Example 2.7`; `main.tex:448–458`).**
   - *Source claim*: For nonzero $\mathbf{a} \in \mathbb{R}^n$ and $\mathcal{A} = I_n \wedge \mathbf{a}$,
     the example writes $\mathcal{A}\mathbf{x}^3 = \langle \mathbf{x}, \mathbf{x} \rangle \langle \mathbf{a}, \mathbf{x} \rangle = \sum_{i=1}^n a_i x_i^3$.
   - *Discrepancy*: The first equality $\mathcal{A}\mathbf{x}^3 = \langle \mathbf{x}, \mathbf{x} \rangle \langle \mathbf{a}, \mathbf{x} \rangle$
     is valid, but the second equality omits the cross terms $\sum_{i \neq j} a_j x_i^2 x_j$ and
     fails for $n \ge 2$. For $n = 2$, $\mathbf{a} = (1, 0)$, and $\mathbf{x} = (1, 1)$,
     $\mathcal{A}\mathbf{x}^3 = 2 \neq 1 = \sum_{i=1}^2 a_i x_i^3$.
   - *Counterexample*: `Papers.arxiv_2208_11023.not_exm2_5_homogPoly_eq_sum_cube` (`WedgeAlgebra.lean`).
   - *Repair*: `Papers.arxiv_2208_11023.homogPoly_tensorVecWedge_idMatTensor`
     ($\mathcal{A}\mathbf{x}^3 = (\mathbf{x} \cdot \mathbf{x})(\mathbf{a} \cdot \mathbf{x})$).

4. **Section 2, Corollary 2.9 symmetric-matrix case (source `Corollary 2.7`, compiled as `Corollary 2.9`; `main.tex:496–516`).**
   - *Source claim*: If $A \in \mathbb{R}^{n \times n}$ is either symmetric or rank-one, then
     $A \wedge A = 2(A \times A)$.
   - *Discrepancy*: By equation `(2.10)`,
     $(A \wedge A)_{i_1 i_2 i_3 i_4} = 2(A_{i_1 i_2} A_{i_3 i_4} - A_{i_1 i_3} A_{i_2 i_4} + A_{i_1 i_4} A_{i_2 i_3})$.
     Hence $A \wedge A = 2(A \times A)$ holds if and only if every $2 \times 2$ minor of $A$
     vanishes (over a field, $\operatorname{rank}(A) \le 1$). In the proof for symmetric
     $A = \sum_i \alpha_i \times \alpha_i$, the cross terms
     $(\alpha_i \times \alpha_i) \wedge (\alpha_j \times \alpha_j)$ ($i \neq j$) do not reduce to
     $2(\alpha_i \times \alpha_i \times \alpha_j \times \alpha_j)$. For the symmetric matrix
     $A = I_2$, $(I_2 \wedge I_2)_{0,1,0,1} = -2 \neq 0 = 2(I_2 \times I_2)_{0,1,0,1}$.
   - *Counterexample*: `Papers.arxiv_2208_11023.not_tensorWedge_idMatTensor_self_eq` (`MatrixWedge.lean`).
   - *Repairs*: `Papers.arxiv_2208_11023.tensorWedge_matrix_self_of_rank_le_one` (for
     $\operatorname{rank}(A) \le 1$) and `Papers.arxiv_2208_11023.tensorWedge_matrix_self_iff_minors_zero`
     (exact characterization via vanishing $2 \times 2$ minors).

5. **Section 2, Corollary 2.10 identity-wedge contraction (source `Corollary 2.8`, compiled as `Corollary 2.10`; `main.tex:518–530`, equation `(2.11)`).**
   - *Source claim*: For every matrix $X \in \mathbb{R}^{n \times n}$,
     $(I_n \wedge I_n) X = 2 \operatorname{Tr}(X) I_n$.
   - *Discrepancy*: The proof substitutes the invalid identity $I_n \wedge I_n = 2(I_n \times I_n)$
     from Corollary 2.9 (source Corollary 2.7). The exact contraction is
     $(I_n \wedge I_n) X = 2 \operatorname{Tr}(X) I_n - 2 X + 2 X^\top$, which equals
     $2 \operatorname{Tr}(X) I_n$ if and only if $X$ is symmetric. For $n = 2$ and
     $X = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$, $((I_2 \wedge I_2) X)_{0,1} = -2 \neq 0$.
   - *Counterexample*: `Papers.arxiv_2208_11023.not_blockContract_tensorWedge_idMatTensor_eq` (`MatrixWedge.lean`).
   - *Repairs*: `Papers.arxiv_2208_11023.blockContract_tensorWedge_idMatTensor` (exact formula
     $2 \operatorname{Tr}(X) I_n - 2 X + 2 X^\top$) and
     `Papers.arxiv_2208_11023.blockContract_tensorWedge_idMatTensor_of_isSymm` (for symmetric $X$).

6. **Section 3, Corollary 3.3 point-incidence condition (`main.tex:595–598`).**
   - *Source claim*: For three non-collinear points $\alpha_1, \alpha_2, \alpha_3 \in \mathbb{R}^4$
     determining a plane $\pi$, a point $\mathbf{x} \in \mathbb{R}^4$ lies on $\pi$ if and only if
     $\mathcal{A}\mathbf{x} = 0$, where $\mathcal{A} = \alpha_1 \wedge \alpha_2 \wedge \alpha_3$.
   - *Discrepancy*: By duality with Theorem 3.2, the contraction $\mathcal{A}\mathbf{x} = 0$
     characterizes the dual plane covector $\pi$ ($\alpha_i^\top \pi = 0$ for $i = 1, 2, 3$), not
     the points $\mathbf{x} \in \operatorname{span}(\alpha_1, \alpha_2, \alpha_3)$ on the plane.
     For $\alpha_1 = (0,0,0,1)$, $\alpha_2 = (1,0,0,1)$, $\alpha_3 = (0,1,0,1)$ (spanning $z = 0$),
     $\alpha_1$ lies on the plane yet $\mathcal{A}\alpha_1 \neq 0$, whereas $(0,0,1,0)$ does not
     lie on the plane yet $\mathcal{A}(0,0,1,0) = 0$. Point incidence is characterized instead by
     the wedge condition $\mathcal{A} \wedge \mathbf{x} = 0$.
   - *Counterexample*: `Papers.arxiv_2208_11023.not_co3_3_point_incidence_iff_contract_zero` (`MultiviewGeometry.lean`).
   - *Repairs*: `Papers.arxiv_2208_11023.cor3_3_plane_covector` (dual plane covector via
     $\mathcal{A}\pi = 0$) and `Papers.arxiv_2208_11023.cor3_3_point_incidence_wedge` (point
     incidence via $\mathcal{A} \wedge \mathbf{x} = 0$).

7. **Section 3, Gram–Schmidt remark after Theorem 3.4 (source `Theorem 3.5`, compiled as `Theorem 3.4`; `main.tex:646–657`, equation `(3.9)`).**
   - *Source claim*: Gram–Schmidt orthonormalization yields an orthonormal pair $\{X', Y'\}$ with
     exact equality $P[X, Y] = P[X', Y']$.
   - *Discrepancy*: Every orthonormal pair $\{X', Y'\}$ has $\|P[X', Y']\|_F^2 = 2$, while
     Gram–Schmidt gives $P[X, Y] = (\|X\| \|\bar{Y}\|) P[X', Y']$. Exact equality without the
     positive scalar factor $\|X\| \|\bar{Y}\|$ fails whenever $\|X\| \|\bar{Y}\| \neq 1$
     (e.g., $X = 2 e_0, Y = e_1 \in \mathbb{R}^4$, where $\|P[X, Y]\|_F^2 = 8 \neq 2$).
   - *Counterexample*: `Papers.arxiv_2208_11023.not_exists_orthonormal_pluckerMatrix_eq` (`MultiviewGeometry.lean`).
   - *Repairs*: `Papers.arxiv_2208_11023.gramSchmidt_pluckerMatrix_orthonormal` and
     `Papers.arxiv_2208_11023.gramSchmidt_pluckerMatrix_eq_smul`.

8. **Section 3, Theorem 3.5 reflection and complex unit-norm claims (source `Theorem 3.6`, compiled as `Theorem 3.5`; `main.tex:659–671`).**
   - *Source claim*: For orthonormal $X, Y \in \mathbb{R}^4$, the theorem asserts that
     $P = P[X, Y]$ is the reflection with respect to $Y$; the proof also states that
     $\alpha = X + i Y$ and $\beta = X - i Y$ are orthonormal.
   - *Discrepancy*: $P[X, Y] = X Y^\top - Y X^\top$ satisfies $P X = -Y$, $P Y = X$, $P^2 = -I$
     on $\operatorname{span}(X, Y)$, and $P = 0$ on $\operatorname{span}(X, Y)^\perp$. It is a
     quarter-turn rotation on $\operatorname{span}(X, Y)$ annihilating its orthogonal complement,
     not a reflection across any subspace $W$ (every reflection satisfies $R^2 = I$, whereas
     $P(P X) = -X \neq X$). Moreover, $\alpha = X + i Y$ and $\beta = X - i Y$ are orthogonal
     eigenvectors with eigenvalues $i$ and $-i$, but satisfy $\|\alpha\|^2 = \|\beta\|^2 = 2 \neq 1$.
   - *Counterexamples*: `Papers.arxiv_2208_11023.not_pluckerMatrix_eq_reflection` and
     `Papers.arxiv_2208_11023.not_complex_eigenvectors_unit_norm` (`MultiviewGeometry.lean`).
   - *Repairs*: `Papers.arxiv_2208_11023.pluckerMatrix_mulVec_left_of_orthonormal`,
     `pluckerMatrix_mulVec_right_of_orthonormal`, `pluckerMatrix_mulVec_of_orthogonal`,
     `pluckerMatrix_sq_mulVec_on_span`, and `pluckerMatrix_complex_eigenvectors`.

9. **Section 3, Theorem 3.8 polytope boundary characterization (source `Theorem 3.9`, compiled as `Theorem 3.8`; `main.tex:725–743`, equation `(3.17)`).**
   - *Source claim*: For a polytope $W = W(A, \mathbf{b}) = \{\mathbf{x} \in \mathbb{R}^d : A^\top \mathbf{x} \le \mathbf{b}\}$
     with $\operatorname{rank}(A) = r > 1$ and column basis $\{\mathbf{a}^{i_1}, \ldots, \mathbf{a}^{i_r}\}$,
     $\mathbf{x}$ lies on the boundary $\hat{W}$ of $W$ if and only if
     $(\mathbf{a}^{i_1} \wedge \cdots \wedge \mathbf{a}^{i_r})\mathbf{x} = 0$.
   - *Discrepancy*: The proof shows $(\mathbf{a}^{i_1} \wedge \cdots \wedge \mathbf{a}^{i_r})\mathbf{x} = 0 \iff A^\top \mathbf{x} = 0$,
     which characterizes the homogeneous kernel $\ker(A^\top)$, not the topological or intrinsic
     boundary of $W$. For the compact square $W = [-1, 1]^2 \subset \mathbb{R}^2$
     ($A = [e_0, -e_0, e_1, -e_1]$, $\mathbf{b} = (1, 1, 1, 1)^\top$, $\operatorname{rank}(A) = 2$),
     $0 \notin \partial W$ satisfies $(e_0 \wedge e_1) 0 = 0$, while $(1, 0) \in \partial W$
     satisfies $(e_0 \wedge e_1)(1, 0) \neq 0$.
   - *Counterexample*: `Papers.arxiv_2208_11023.not_th3_9_frontier_eq_grassmann_zero` (`MultiviewGeometry.lean`).
   - *Repair*: `Papers.arxiv_2208_11023.thm3_9_repaired` (indexed with positive rank $r + 1 \ge 1$,
     generalizing the paper's $\operatorname{rank}(A) > 1$:
     $(\mathbf{a}^{i_1} \wedge \cdots \wedge \mathbf{a}^{i_{r+1}})\mathbf{x} = 0 \iff A^\top \mathbf{x} = 0$).

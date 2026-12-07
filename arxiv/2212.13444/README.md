# Complementarity Problem With Nekrasov $Z$ tensor (`arXiv:2212.13444`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of R. Deb and A. K. Das, *Complementarity Problem With Nekrasov $Z$ tensor* (`arXiv:2212.13444`, 2022), proved in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on two minor discrepancies between the compiled LaTeX source (`main.tex`, `arXiv:2212.13444`) and the formalized mathematical statements.

### 1. Missing Summation and Off-Diagonal Restriction in Definition 2.8

- **Source location**: `main.tex` (`arXiv:2212.13444`), Section 2, Definition 2.8, line 338.
- **Note**: Definition 2.8 displays the condition for quasi-strict diagonal dominance of $\mathcal{T} \in \mathbb{C}^{[m,n]}$ with diagonal matrix $W = \operatorname{diag}(w_1,\dots,w_n)$ as
  $$|t_{i\cdots i}| w_i^{m-1} > |t_{i i_2 \cdots i_m}| w_{i_2} \cdots w_{i_m}, \quad \forall i \in [n],$$
  omitting both the summation over $(i_2,\dots,i_m)$ and the off-diagonal condition $(i_2,\dots,i_m) \neq (i,\dots,i)$ (with positivity $w_i > 0$ left implicit in Definition 2.8 and noted explicitly on line 424).
  1. Literally without $(i_2,\dots,i_m) \neq (i,\dots,i)$, setting $(i_2,\dots,i_m) = (i,\dots,i)$ yields $|t_{i\cdots i}| w_i^{m-1} > |t_{i\cdots i}| w_i^{m-1}$, which has no solution for any tensor of order $m > 0$ and dimension $n > 0$.
  2. Even with $(i_2,\dots,i_m) \neq (i,\dots,i)$ restored and $w_i > 0$, omitting the summation admits tensors that are not quasi-strictly diagonally dominant and not nonsingular $H$-tensors: for example, the symmetric $3 \times 3$ real $Z$-matrix $M = \begin{pmatrix} 1 & -0.6 & -0.6 \\ -0.6 & 1 & -0.6 \\ -0.6 & -0.6 & 1 \end{pmatrix}$ satisfies $|m_{ii}| w_i > |m_{ij}| w_j$ for all $j \neq i$ with $w = (1,1,1)$, yet is not quasi-strictly diagonally dominant and not a nonsingular $H$-tensor (breaking Theorem 2.1 under the sum-omitted formula).
- **Lean counterexamples**: `Papers.arxiv_2212_13444.erratum1_literal_formula_unsatisfiable` and `Papers.arxiv_2212_13444.erratum1_no_sum_counterexample` in `Papers/arxiv_2212_13444/Preliminaries.lean`.
- **Formalized statement**: `Papers.arxiv_2212_13444.def2_8_isQuasiStrictlyDiagDominant_iff` and `Papers.arxiv_2212_13444.thm2_1_isNonsingularHTensor_iff_isQuasiStrictlyDiagDominant`, requiring $w_i > 0$ and
  $$|t_{i\cdots i}| w_i^{m-1} > \sum_{(i_2,\dots,i_m) \neq (i,\dots,i)} |t_{i i_2 \cdots i_m}| w_{i_2} \cdots w_{i_m} \quad \forall i \in [n],$$
  under which Theorem 2.1 holds (`2 ≤ m`).

### 2. Numerical Truncation of $\Lambda_3(\mathcal{B})$ in Example 3.1

- **Source location**: `main.tex` (`arXiv:2212.13444`), Section 3, Example 3.1, line 412 (citing Example 3.3 of Zhang–Bu, 2018).
- **Note**: For the order-$4$, dimension-$4$ tensor $\mathcal{B}$ with $b_{2222} = 3.8$, $b_{3222} = -1$, and $\Lambda_2(\mathcal{B}) = 3.75$ (1-indexed), the text writes $\lambda_3(\mathcal{B}) = 0.98$. The exact value is
  $$\Lambda_3(\mathcal{B}) = |b_{3222}| \left(\left(\frac{\Lambda_2(\mathcal{B})}{|b_{2222}|}\right)^{1/3}\right)^3 = \frac{3.75}{3.8} = \frac{75}{76} \approx 0.986842 \neq 0.98,$$
  so $0.98$ is a two-decimal truncation of $75/76$. Since $75/76 < 3 = |b_{3333}|$, the conclusion that $\mathcal{B}$ is a Nekrasov $Z$-tensor remains true.
- **Lean verification**: `Papers.arxiv_2212_13444.erratum2_example3_1_lambda2_ne` and `Papers.arxiv_2212_13444.example3_1_nekrasovLambda` (using 0-indexed `Fin 4` coordinates `0..3`) in `Papers/arxiv_2212_13444/NekrasovZTensor.lean`.

## Source & Attribution

- **Title**: *Complementarity Problem With Nekrasov $Z$ tensor*
- **Author(s)**: R. Deb, A. K. Das
- **Copyright**: Copyright © 2022 R. Deb, A. K. Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.13444 (`arXiv:2212.13444v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical content in `main.tex` (Sections 1–3, lines 212–511 before `\section{Conclusion}` and `\end{document}`) is formalized inside `namespace Papers.arxiv_2212_13444`:

- **Section 1 (Introduction)** and **Section 2 (Preliminaries)**: linear and tensor complementarity problems (`LCP(M, q)` and `TCP(A, q)`), $Z$-matrices, Nekrasov and Nekrasov $Z$-matrices, tensor contractions and Shao's general tensor product, $P$-tensors, row subtensors, diagonal and quasi-strict diagonal dominance, eigenvalues and spectral radius, $Z$-tensors, $M$-tensors, comparison tensors, $H$-tensors, Nekrasov tensors, and Theorems 2.1–2.4 connecting Nekrasov tensors, nonsingular $H$-tensors, $P$-tensors, and compactness/nonemptiness of `TCP(A, q)` solution sets.
- **Section 3 (Main results)**: Nekrasov $Z$-tensors (Definition 3.1), the order-$4$, dimension-$4$ non-diagonally-dominant benchmark tensor (Example 3.1), inclusion of even-order positive-diagonal Nekrasov $Z$-tensors inside $P$-tensors (Theorem 3.1), explicit diagonal scaling `T W` to a diagonally dominant $Z$-tensor (Theorem 3.2), the rowwise decomposition `T = B⁺ + C` (Proposition 3.1 and Remarks 3.1–3.2), TCP existence and compactness (Remark 3.3), and joint non-vacuity verification across all main theorems on Example 3.1.

## Module Structure

| Module | Source Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2212_13444` | Umbrella | Re-exports `Preliminaries` and `NekrasovZTensor` |
| `Papers.arxiv_2212_13444.Preliminaries` | Sections 1–2 (`main.tex:212–397`) | `tcp_eq_iff`, `lcp_eq_iff`, `tcp_ofMatrix_iff_lcp`, `tcpSolutionSet_ofMatrix_eq_lcpSolutionSet`, `def2_1_*`–`def2_13_*`, `thm2_1_*`–`thm2_4_*`, `erratum1_*` |
| `Papers.arxiv_2212_13444.NekrasovZTensor` | Section 3 (`main.tex:401–511`) | `def3_1_isNekrasovZTensor_iff`, `example3_1Tensor`, `example3_1_*`, `erratum2_example3_1_lambda2_ne`, `thm3_1_*`, `thm3_2_*`, `decomposition_bPlus_add_cNonneg`, `prop3_1_*`, `remark3_1_*`–`remark3_3_*`, `example3_1_satisfies_main_theorems` |

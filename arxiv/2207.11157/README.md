# A Hybrid Numerical Algorithm for Evaluating n-th Order Tridiagonal Determinants

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *A Hybrid Numerical Algorithm for Evaluating n-th Order Tridiagonal Determinants* (`arXiv:2207.11157`).

## Source & Attribution

* **Title**: *A Hybrid Numerical Algorithm for Evaluating n-th Order Tridiagonal Determinants*
* **Authors**: Moawwad El-Mikkawy and AbdelRahman Karawia
* **Copyright**: Copyright © 2022 Moawwad El-Mikkawy and AbdelRahman Karawia (retained under the source license; no separate copyright line appears in the LaTeX source).
* **Source**: [https://arxiv.org/abs/2207.11157](https://arxiv.org/abs/2207.11157) (`arXiv:2207.11157`, dated 2022-07-22; source file `Paper.tex`).
* **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Disclaimer of Warranties**: The source work and this formalization are provided as-is and without warranties of any kind (Section 5 of CC BY 4.0, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2207_11157.lean` and `Papers/arxiv_2207_11157/*.lean`) and `README.md` are an AI-generated formalization adapted from the source preprint; all mathematical definitions, algorithms, theorems, and examples have been translated into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Covers all mathematical content of Sections 1–3 of `Paper.tex` (`arXiv:2207.11157v1`) with zero `sorry`s and no unproved hypotheses:

* **Section 1**: general tridiagonal representation (Eq. (1)), auxiliary pivot sequence `c` (Eq. (2)), two-term determinant evaluation (Item (i)), Doolittle and Crout bidiagonal LU factorizations and uniqueness (Item (ii)), symmetric positive-definiteness criterion (Item (iii)), and the `5 × 5` positive-definite example `A`.
* **Section 2**: leading principal minors and two-term/three-term recurrences (Eqs. (3)–(5)), symbolic `DETGTRI` over `RatFunc K` (Algorithm 1), iterative three-term recurrence (Algorithm 2), the hybrid numerical algorithm and full loop-invariant correctness proof (Algorithm 3), and the Remark showing Step 3 executes zero iterations for symmetric positive-definite matrices and strictly row or column diagonally dominant tridiagonal matrices.
* **Section 3**: mathematical assertions of Examples 3.1–3.5 (the `4 × 4` zero-pivot fallback example, the `n × n` and `9 × 9` discrete Laplacian table, the mod-6 periodic unit Toeplitz matrix, the linearly graded matrix with factorial/binomial closed form, and the `c₂ = 0` boundary-`1` / interior-`2` family with closed-form determinant).
* **Benchmarks and conclusion**: Section 3's Maple/MATLAB CPU timing tables (Tables 1–3) and runtime comparison plots (Figures 1–2) are empirical timing measurements outside the mathematical scope, and Section 4 contains only concluding prose.

## Module Organization

| Module | Contents | Source Reference |
| :--- | :--- | :--- |
| `Papers/arxiv_2207_11157.lean` | Root umbrella re-exporting all paper modules | `arXiv:2207.11157v1` |
| `Papers/arxiv_2207_11157/Defs.lean` | Tridiagonal representation, pivot vector `c`, two-term recurrence, Doolittle/Crout LU, positive-definiteness criterion, Section 1 matrix `A`, and `HybridPivotStep` | Section 1 (Eqs. (1)–(2), Items (i)–(iii), matrix `A`); Section 2 (Eqs. (3)–(4), Algorithm 3) |
| `Papers/arxiv_2207_11157/Algorithms.lean` | Three-term recurrence & Algorithm 2, and symbolic `DETGTRI` over `RatFunc K` (Algorithm 1) | Section 2 (Eq. (5), Algorithms 1–2) |
| `Papers/arxiv_2207_11157/HybridAlgorithm.lean` | Hybrid numerical algorithm (Algorithm 3) and positive-definite / strictly diagonally dominant Step-3 skipping criteria | Section 2 (Algorithm 3, Remark) |
| `Papers/arxiv_2207_11157/Examples.lean` | Formal proofs for Examples 3.1–3.5, pivot tables, zero-pivot fallbacks, and closed-form determinants | Section 3 (Examples 3.1–3.5) |

## Formalization Notes

None.

All compiled mathematical equations, algorithms, remarks, and example identities in `Paper.tex` (`arXiv:2207.11157v1`) hold under the paper's standard non-breakdown conventions (`c₁, …, c_{n-1} ≠ 0` in Eq. (2), Eq. (4), and unpivoted Doolittle/Crout LU factorizations, and `f₀ = 1` from Eqs. (4)–(5) when entering Step 3 of Algorithm 3 with `c₁ = 0`).

# Bounds via spectral radius-preserving row sum expansions (`arXiv:2202.13776`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joseph P. Stover, *Bounds via spectral radius-preserving row sum expansions* (`main.tex`, `arXiv:2202.13776v1`, dated 2022-02-25).

## Formalization Notes

The notes below record verified statement discrepancies in the compiled source `main.tex` (`arXiv:2202.13776v1`, dated 2022-02-25).

### 1. Typographical discrepancy in Section 3 radical expression (`main.tex`, line 492)

- **Source location**: Section 3, `main.tex`, lines 468–493 (`arXiv:2202.13776v1`).
- **Note**: For the `5 × 5` matrix
  $$M = \begin{bmatrix} 1 & 3 & 2 & 1 & 2 \\ 7 & 1 & 1 & 3 & 3 \\ 2 & 4 & 3 & 1 & 0 \\ 1 & 1 & 5 & 2 & 2 \\ 4 & 3 & 0 & 2 & 1 \end{bmatrix}$$
  and its `2 × 2` upward row-sum contraction along $\{1, 3, 5\}$ and $\{2, 4\}$ given on lines 485–489 as
  $$M^\uparrow = \begin{bmatrix} 5 & 5 \\ 11 & 4 \end{bmatrix},$$
  line 492 writes
  $$\rho(M) \le \rho(M^\uparrow) = \frac{9 + \sqrt{153}}{2} \approx 11.93.$$
  For $M^\uparrow = \begin{bmatrix} 5 & 5 \\ 11 & 4 \end{bmatrix}$, we have $\mathrm{tr}(M^\uparrow) = 9$ and $\det(M^\uparrow) = 20 - 55 = -35$, so
  $$\left(\frac{\mathrm{tr}(M^\uparrow)}{2}\right)^2 - \det(M^\uparrow) = \frac{81}{4} + 35 = \frac{221}{4}$$
  and the exact spectral radius is $\rho(M^\uparrow) = \frac{9 + \sqrt{221}}{2} \approx 11.933$ (matching the decimal approximation $11.93$ in the text), whereas $\frac{9 + \sqrt{153}}{2} \approx 10.685$ is strictly smaller than $\rho(M) \approx 10.995$.
- **Compiling Lean witness**: `Papers.arxiv_2202_13776.ex6_claimed_upper_bound_erratum` in `Papers/arxiv_2202_13776/Examples.lean` proves on the source's nonnegative `5 × 5` matrix `ex6M` and `2 × 2` upward contraction `ex6Up` that `perronRoot ex6Up ≠ (9 + Real.sqrt 153) / 2` and `(9 + Real.sqrt 153) / 2 < perronRoot ex6M`.
- **Formalized statement**: `Papers.arxiv_2202_13776.ex6_bounds` in `Papers/arxiv_2202_13776/Examples.lean` proves `perronRoot ex6Up = (9 + Real.sqrt 221) / 2` and `perronRoot ex6M ≤ (9 + Real.sqrt 221) / 2`.

## Source & Attribution

- **Title**: Bounds via spectral radius-preserving row sum expansions
- **Author**: Joseph P. Stover
- **Copyright**: Copyright © 2022 Joseph P. Stover (retained by the author under the CC BY 4.0 license)
- **Source**: [https://arxiv.org/abs/2202.13776](https://arxiv.org/abs/2202.13776) (`arXiv:2202.13776v1`, math.SP, 2022-02-25)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legalcode: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2202_13776.lean`, `Papers/arxiv_2202_13776/*.lean`, and `README.md`) is an AI-generated adapted work translating the definitions, theorems, proofs, and worked examples of `arXiv:2202.13776` into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Scope**: Complete formalization of Sections 1–3 of `main.tex`, including single-diagonal, column, simultaneous, and arbitrary-sequence row/column sum expansions, spectral radius preservation, downward and upward contraction sets and finiteness, the contraction-set min/max bounds, standard row/column sum bounds, explicit `2 × 2` contraction bounds, non-square block counterexamples, two-matrix comparisons across arbitrary dimensions, and all seven worked examples (with a repair and disproof witness for the line 492 radical typo noted in `## Formalization Notes`).

## Module Map

| Source section | Lean module | Key contents |
|:--- |:--- |:--- |
| Section 1 & Section 3 (Definition 3.1) | `Papers/arxiv_2202_13776/Defs.lean` | `perronRoot` helpers, row/column/simultaneous expansions, `downwardRowContraction` / `upwardRowContraction`, equitable lifts `downwardRowAdjust` / `upwardRowAdjust`, finite contraction sets `C_s^↓(M)` / `C_s^↑(M)` / `C^↓(M)` / `C^↑(M)`, and reachability relations |
| Section 1 & Section 2 (Theorem 2.1) | `Papers/arxiv_2202_13776/Preservation.lean` | Equitable-partition spectral radius invariance (`perronRoot_eq_of_isEquitablePartition`), algebraic eigenpair identities, Theorem 2.1 (`perronRoot_eq_of_isRowSumExpansion`), column/simultaneous/multi-step invariance, and non-square expansion sharpness witness |
| Section 3 (Theorem 3.2, Corollary 3.3, Corollary 3.4, Corollary 3.5) | `Papers/arxiv_2202_13776/Bounds.lean` | Single-step and multi-step contraction bounds, attained max/min bounds on `C^↓(M)` and `C^↑(M)` (`2 ≤ n`), standard row/column sum bounds, `2 × 2` quadratic contraction bounds, non-square contraction sharpness, and two-matrix comparisons |
| Sections 1 & 3 examples | `Papers/arxiv_2202_13776/Examples.lean` | All seven concrete examples (`ex1_*`–`ex7_*`) and the compiling counterexample `ex6_claimed_upper_bound_erratum` |
| Umbrella export | `Papers/arxiv_2202_13776.lean` | Public re-export of `Defs`, `Preservation`, `Bounds`, and `Examples` |

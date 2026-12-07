# Third-order $k$-Jacobsthal matrix sequence: Another way of demonstrating their properties

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gamaliel Cerda-Morales, *"Third-order $k$-Jacobsthal matrix sequence: Another way of demonstrating their properties"* (`arXiv:2202.03615v1`).

## Formalization Notes

The notes below record statement discrepancies observed while formalizing Gamaliel Cerda-Morales, *"Third-order $k$-Jacobsthal matrix sequence: Another way of demonstrating their properties"* (`arXiv:2202.03615v1`, `main.tex`).

### 1. Section 3, Theorem 3.1 (`main.tex` lines 498–511): Typographical Slip in the Auxiliary Sequence Clause

- **Source location**: `arXiv:2202.03615v1`, Section 3, first theorem (`main.tex`, line 510).
- **Printed statement**: Following the entrywise $3 \times 3$ matrix formula for $\mathrm{J}_{-n}(k)$ ($n \ge 1$), line 510 states
  $$T_{-n}^{(3)}(k) = (k - 1) T_{-(n-1)}^{(3)}(k) + k J_{-n}^{(3)}(k),$$
  with $T_{-(n-1)}^{(3)}(k)$ printed in place of $J_{-(n-1)}^{(3)}(k)$ on the right-hand side.
- **Comparison with the paper's definition and proof**: In Proposition 1.5 (`main.tex` line 184), the auxiliary sequence is defined by $T_m^{(3)}(k) = (k - 1) J_{m+1}^{(3)}(k) + k J_m^{(3)}(k)$, which at $m = -n$ reads
  $$T_{-n}^{(3)}(k) = (k - 1) J_{-(n-1)}^{(3)}(k) + k J_{-n}^{(3)}(k).$$
  The proof of Theorem 3.1 itself (`main.tex` lines 523–526 and line 535) explicitly writes and uses this intended non-recursive formula $T_{-n}^{(3)}(k) = (k - 1) J_{-(n-1)}^{(3)}(k) + k J_{-n}^{(3)}(k)$.
- **Counterexamples under standing assumptions (`Papers/arxiv_2202_03615/NegativeIndices.lean`)**:
  At the classical specialization $k = 2 > 0$ (satisfying $k \in \mathbb{R}$ and $k > 0$), $J_0^{(3)}(2) = 0$, $J_{-1}^{(3)}(2) = 0$, $J_{-2}^{(3)}(2) = \frac{1}{2}$, and $J_{-3}^{(3)}(2) = -\frac{1}{4}$:
  1. `Papers.arxiv_2202_03615.kJacobsthalAux_two_neg_three_ne_printed_rec` proves that for the paper's auxiliary sequence $T_m^{(3)}(2)$, $T_{-2}^{(3)}(2) = 1$ and $T_{-3}^{(3)}(2) = 0$, whereas $(2 - 1) T_{-2}^{(3)}(2) + 2 J_{-3}^{(3)}(2) = \frac{1}{2} \ne 0$.
  2. `Papers.arxiv_2202_03615.not_exists_aux_satisfying_printed_rec_and_inv_at_two` proves that no sequence $T : \mathbb{Z} \to \mathbb{R}$ can simultaneously satisfy the printed recurrence $T_{-m} = (2 - 1) T_{-(m-1)} + 2 J_{-m}^{(3)}(2)$ for all $m \ge 1$ and populate the middle column of $\mathrm{J}_{-1}(2) = (\mathrm{M}_{2,1}^{(3)})^{-1}$ at $n = 1$ (which requires $T_{-2} = 1$ and $T_{-3} = 0$).
- **Amended formalization**: `Papers.arxiv_2202_03615.kJacobsthalMatrix_neg_natCast_eq_entryMatrix` and `Papers.arxiv_2202_03615.kJacobsthalAux_neg_natCast` in `Papers/arxiv_2202_03615/NegativeIndices.lean` formalize Theorem 3.1 using the intended formula $T_{-n}^{(3)}(k) = (k - 1) J_{-(n-1)}^{(3)}(k) + k J_{-n}^{(3)}(k)$ from line 535 of the proof.

## Source & Attribution

- **Title**: *Third-order $k$-Jacobsthal matrix sequence: Another way of demonstrating their properties*
- **Author(s)**: Gamaliel Cerda-Morales
- **Copyright**: Copyright © 2022 Gamaliel Cerda-Morales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.03615 (`arXiv:2202.03615v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, corollary, and theorem in Sections 1–3 of `arXiv:2202.03615v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero unproven assumptions or external axioms. All paper-specific definitions, lemmas, and theorems reside in `namespace Papers.arxiv_2202_03615`.

One minor typographical discrepancy in the auxiliary `where`-clause of the first theorem of Section 3 (`main.tex` line 510) is documented in `## Formalization Notes`, accompanied by compiling counterexamples at $k = 2$ and the amended statement matching the author's proof.

## Section-to-Module Mapping

| Source section (`arXiv:2202.03615v1`) | Lean module | Mathematical contents |
|:--- |:--- |:--- |
| Section 1 (`main.tex` lines 67–355) | `Papers/arxiv_2202_03615/MatrixSequences.lean` | Classical sequences $J_n^{(3)}, K_n^{(3)}, j_n^{(3)}$, residue sequences $Z_n, Y_n$, cube roots $\omega_1, \omega_2$, Binet and decimation formulas (Eqs. (1)–(4)); two-sided scalar sequences $J_m^{(3)}(k), j_m^{(3)}(k)$ and auxiliary sequences $T_m^{(3)}(k), t_m^{(3)}(k)$ (Defs. 1.1–1.2); matrix sequences $\mathrm{M}_{k,n}^{(3)}, \mathrm{N}_{k,n}^{(3)}$ (Defs. 1.3–1.4); entrywise matrix power/product representations (Props. 1.5–1.6) and determinant formulas (Cor. 1.7, Eqs. (5)–(6)); shared integer-indexed matrix families $\mathrm{J}_m(k), \mathrm{j}_m(k)$ and explicit inverses. |
| Section 2 (`main.tex` lines 356–475) | `Papers/arxiv_2202_03615/CommutativeProperties.lean` | Addition and commutativity identities for $\mathrm{J}_m(k)$ and $\mathrm{j}_n(k)$ (Eqs. (7)–(9)); three-term linear and Laurent decompositions of $\mathrm{j}_n(k)$ in terms of shifted $\mathrm{J}_m(k)$ matrices (Prop. 2.2, Eqs. (10)–(11)); square, odd-index, and mixed addition-product identities $(\mathrm{j}_{n+1}(k))^2 = (\mathrm{j}_1(k))^2 \mathrm{J}_{2n}(k)$, $\mathrm{j}_{2n+1}(k) = \mathrm{J}_n(k)\mathrm{j}_{n+1}(k)$, and $\mathrm{j}_{m+n}(k) = \mathrm{j}_m(k)\mathrm{J}_n(k) = \mathrm{J}_m(k)\mathrm{j}_n(k)$ (Eqs. (12)–(13) and final theorem of Section 2). |
| Section 3 (`main.tex` lines 477–708) | `Papers/arxiv_2202_03615/NegativeIndices.lean` | Explicit inverse powers $(\mathrm{M}_{k,1}^{(3)})^{-1}, (\mathrm{M}_{k,1}^{(3)})^{-2}$ and negative-index backward recurrence; entrywise representation and inverse-power chain for $\mathrm{J}_{-n}(k)$ plus counterexamples at $k = 2$ for the line 510 print slip; two-sided and negative-index complex Binet formulas for $J_m^{(3)}(k)$ and $J_{-n}^{(3)}(k)$ (Eq. (14)); negative-index linear relation $j_{-n}^{(3)}(k) = 2 J_{-(n-1)}^{(3)}(k) + (1 - k) J_{-n}^{(3)}(k) + 2 J_{-(n+1)}^{(3)}(k)$; generating-matrix factorizations for $\mathrm{j}_{-n}(k)$, inverse formula $(\mathrm{j}_n(k))^{-1} = (\mathrm{j}_0(k))^{-1}\mathrm{j}_{-n}(k)(\mathrm{j}_0(k))^{-1}$ (Eqs. (15)–(16)), two-sided commutativity across $\mathbb{Z}$, and the classical $k = 2$ benchmark. |
| Umbrella | `Papers/arxiv_2202_03615.lean` | Public re-export of all three section modules. |

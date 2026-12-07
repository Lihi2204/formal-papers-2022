# A construction of Maximally Recoverable LRCs for small number of local groups

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manik Dhar and Sivakanth Gopi, *"A construction of Maximally Recoverable LRCs for small number of local groups"* (`arXiv:2212.12123v2`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Manik Dhar and Sivakanth Gopi, *"A construction of Maximally Recoverable LRCs for small number of local groups"* (`arXiv:2212.12123v2`, compiled source `MAIN.tex`).

### 1. Boundary Exponent Case $m = h + (g - 1)a - \lceil h / g \rceil = 0$

- **Source location**: `MAIN.tex` (`arXiv:2212.12123v2`), Section 1, Theorem 1.4 (lines 283–285) and Section 2, line 408.
- **Note**: Theorem 1.4 asserts without an explicit lower bound on the exponent that for $(n, r, h, a, g)$-MR-LRCs there exists an explicit construction over a field of size $O(n)^{h + (g - 1)a - \lceil h / g \rceil}$. In Section 2 (line 408), the proof sets $t = a + \lceil h / g \rceil$ and $m = h + g a - t = h + (g - 1)a - \lceil h / g \rceil$, and constructs the parity-check matrix over $\mathbb{F}_{q^m}$ of cardinality $q^m$.
  Whenever $m = 0$ — which occurs for all single-group codes ($g = 1$ with arbitrary $a, h \ge 0$, where $\lceil h / 1 \rceil = h$ yields $m = 0$) as well as whenever $a = 0$ and $h \in \{0, 1\}$ with any $g \ge 1$ — we have $O(n)^0 = 1$ and $q^0 = 1$. Since every field satisfies $0 \ne 1$ and therefore has cardinality at least $2$, $\mathbb{F}_{q^0}$ is not a field and no finite field of size at most $(C \cdot n)^0 = 1$ exists for any constant $C \in \mathbb{R}$, even though genuine $(n, r, h, a, g)$-MR-LRCs exist for these parameter tuples over fields of size $\ge 2$.
- **Lean counterexamples (`Papers/arxiv_2212_12123/Errata.lean`)**:
  - `Papers.arxiv_2212_12123.not_exists_field_card_le_pow_zero` and `Papers.arxiv_2212_12123.not_exists_field_card_eq_pow_zero` prove that whenever $h + (g - 1)a - \lceil h / g \rceil = 0$, no finite field $F$ can satisfy $|F| \le (C \cdot n)^0 = 1$ or $|F| = q^0 = 1$.
  - `Papers.arxiv_2212_12123.erratum_thm_mrsk_counterexample_single_group` instantiates a genuine $(3, 3, 1, 1, 1)$-MR-LRC over $\mathbb{F}_3$ (`isMRLRC_lrcCode_singleGroupZMod3`) and proves that for every $C \in \mathbb{R}$, no finite field $F$ and linear code $C_{\mathrm{code}} \le F^3$ satisfy `IsMRLRC C_code 1 3 1 1` together with $|F| \le (C \cdot 3)^{1 + (1 - 1)\cdot 1 - \lceil 1 / 1 \rceil}$.
  - `Papers.arxiv_2212_12123.erratum_thm_mrsk_counterexample_zero_local` instantiates a genuine $(4, 2, 1, 0, 2)$-MR-LRC over $\mathbb{F}_2$ (`isMRLRC_lrcCode_zeroLocalZMod2`) and proves that for every $C \in \mathbb{R}$, no finite field $F$ and linear code $C_{\mathrm{code}} \le F^4$ satisfy `IsMRLRC C_code 2 2 0 1` together with $|F| \le (C \cdot 4)^{1 + (2 - 1)\cdot 0 - \lceil 1 / 2 \rceil}$.
- **Amended statements (`Papers/arxiv_2212_12123/MainTheorem.lean`)**:
  - `Papers.arxiv_2212_12123.thm_mrsk` includes the non-degeneracy hypothesis $1 \le h + (g - 1)a - \lceil h / g \rceil$ (satisfied whenever $g \ge 2$ and either $a \ge 1$ or $h \ge 2$), establishing the existence of an explicit $(n, r, h, a, g)$-MR-LRC over a finite field $F$ with $|F| \le (2n)^{h + (g - 1)a - \lceil h / g \rceil}$.
  - `Papers.arxiv_2212_12123.thm_mrsk_unconditional` covers all parameter tuples $(n, r, h, a, g)$ (with $n = g r$, $g \ge 1$, $r \ge 1$, $a \le r$, and $g a + h \le n$) without restriction on $m$ by taking the extension degree over $\mathbb{F}_q$ to be $\max(1, h + (g - 1)a - \lceil h / g \rceil)$, yielding an explicit $(n, r, h, a, g)$-MR-LRC over a finite field $F$ with $|F| \le (2n)^{\max(1,\, h + (g - 1)a - \lceil h / g \rceil)}$.

## Source & Attribution

- **Title**: *A construction of Maximally Recoverable LRCs for small number of local groups*
- **Author(s)**: Manik Dhar, Sivakanth Gopi
- **Copyright**: Copyright © 2022 Manik Dhar, Sivakanth Gopi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.12123 (`arXiv:2212.12123v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This formalization covers all definitions, propositions, lemmas, and main results of `MAIN.tex` (`arXiv:2212.12123v2`), proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no custom axioms or external oracle assumptions:

- **Block-structured MR-LRCs and parity-check characterization**: models $(n, r, h, a, g)$-MR-LRCs directly via `TauCeti.LinearCode`, `CodingTheory.lrcParityCheckMatrix`, `CodingTheory.IsBlockMRLRC`, and `TauCeti.LinearCode.IsMRLRC`, formalizing Proposition 1.3 in `prop_parity`.
- **Dhar–Gopi Vandermonde–Gabidulin construction**: defines $t = a + \lceil h / g \rceil$, $m = h + g a - t$, and $m' = \max(1, m)$, partitions $g r$ distinct evaluation points $\{x_{i, j}\}$ in a base finite field $K$, forms the $a \times r$ local Vandermonde matrices $A_i$, the extension-field elements $\beta_{i, j} = \sum_{u = 0}^{m - 1} x_{i, j}^{t + u} b_u \in L$ in a $K$-basis $b$ of $L / K$ ($[L : K] = m'$), the $(t - a) \times r$ Vandermonde blocks $V_i$, and the $(h + a - t) \times r$ Moore/Gabidulin blocks $G_i = M_{h + a - t}(\beta_i)$, assembling $B_i = [V_i ; G_i]$ and the parity-check matrix $H$.
- **Moore matrices and Schur-complement block elimination**: proves rectangular Moore matrix column independence (`lem_gabidulin`), the Schur-complement column-elimination identity (`lem_schur_mul`), the heavy-group pigeonhole step (`exists_group_card_dgThreshold_le`), and the two-stage Schur-complement elimination (`linearIndependent_col_dgParityCheckMatrix`, `isUnit_dgParityCheckMatrix_submatrix`) relating $H(E)$ to the $(t + m) \times (t + m)$ Vandermonde matrix $F$ over $K$.
- **Field-size upper bound, locality, and minimum distance**: selects a prime $n < p \le 2n$ via Bertrand's postulate (`Nat.bertrand`) and a degree-$m'$ extension $L / \mathbb{F}_p$, proving the repaired main theorem `thm_mrsk` (`|L| ≤ (2n) ^ (h + (g - 1)a - ⌈h / g⌉)` whenever `1 ≤ h + (g - 1)a - ⌈h / g⌉`), the unconditional positive-degree extension theorem `thm_mrsk_unconditional` (`|L| ≤ (2n) ^ max 1 (h + (g - 1)a - ⌈h / g⌉)` for all valid $(n, r, h, a, g)$), and all-symbol $(r - a, a + 1)_a$ locality, dimension, and minimum-distance attainment (`cor_dgCode_locality_and_distance`).
- **Boundary case $m = 0$**: documents and provides a formal counterexample to the unguarded $m = 0$ case of Theorem 1.4 and line 408 ($\mathbb{F}_{q^0}$) in `## Formalization Notes` and `Papers/arxiv_2212_12123/Errata.lean`.

## Module Structure

- [`Papers/arxiv_2212_12123.lean`](Papers/arxiv_2212_12123/) — Top-level umbrella module re-exporting all submodules.
- [`Papers/arxiv_2212_12123/Defs.lean`](Papers/arxiv_2212_12123/Defs.lean) — Construction parameters ($t, m, m'$), local and global parity-check blocks ($A_i, V_i, G_i, B_i, H, C$), parity-check characterization (`prop_parity`), Moore/Gabidulin column independence (`lem_gabidulin`), Schur-complement identity (`lem_schur_mul`), Vandermonde invertibility, and heavy-group pigeonhole lemma (`exists_group_card_dgThreshold_le`).
- [`Papers/arxiv_2212_12123/BlockElimination.lean`](Papers/arxiv_2212_12123/BlockElimination.lean) — Heavy-group permutation, pivot/remainder erasure partition, unified right-elimination matrix $U$, simultaneous Schur-complement elimination on $H(E)$ and $F$, and full column-rank proof (`linearIndependent_col_dgParityCheckMatrix`, `isUnit_dgParityCheckMatrix_submatrix`).
- [`Papers/arxiv_2212_12123/MainTheorem.lean`](Papers/arxiv_2212_12123/MainTheorem.lean) — MR-LRC verification (`isBlockMRLRC_dgCode`, `isMRLRC_dgCode`, `isMRLRC_dgCode_fin`), prime-field construction (`exists_dgCode_field_bound`), main field-size theorem (`thm_mrsk`), unconditional extension theorem (`thm_mrsk_unconditional`), all-symbol locality and minimum-distance corollaries (`cor_dgCode_locality_and_distance`), and non-vacuity witnesses (`thm_mrsk_nonvacuity_witness`, `cor_dgCode_locality_and_distance_witness`).
- [`Papers/arxiv_2212_12123/Errata.lean`](Papers/arxiv_2212_12123/Errata.lean) — Compiling counterexamples (`erratum_thm_mrsk_counterexample_single_group`, `erratum_thm_mrsk_counterexample_zero_local`, `not_exists_field_card_le_pow_zero`, `not_exists_field_card_eq_pow_zero`) for the $m = 0$ boundary case.
- `## Formalization Notes` — Standalone summary of source discrepancies and repairs.

## Source-to-Lean Correspondence

| Compiled Source (`MAIN.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2212_12123`) |
|:--- |:--- |
| Section 1, Definition 1.1 & Eq. (1) (parity-check matrix $H$) | `dgParityCheckMatrix`, `dgCode`, `isParityCheckMatrix_dgCode` (`Defs.lean`) |
| Section 1, Definition 1.2 & Proposition 1.3 | `prop_parity` (`Defs.lean`) |
| Section 1, Theorem 1.4 (repaired with $m \ge 1$) | `thm_mrsk`, `thm_mrsk_unconditional`, `exists_dgCode_field_bound` (`MainTheorem.lean`) |
| Section 1, Theorem 1.4 ($m = 0$ boundary counterexamples) | `erratum_thm_mrsk_counterexample_single_group`, `erratum_thm_mrsk_counterexample_zero_local`, `not_exists_field_card_le_pow_zero` (`Errata.lean`) |
| Section 2, Lemma 2.1 (Moore matrix rank) | `lem_gabidulin` (`Defs.lean`) |
| Section 2, Lemma 2.2 (Schur complement) | `lem_schur_mul`, `isUnit_fromBlocks_iff_of_isUnit` (`Defs.lean`) |
| Section 2, Construction blocks ($t, m, A_i, \beta_{i, j}, V_i, G_i, B_i$) | `dgThreshold`, `dgExtDeg`, `dgEffectiveDeg`, `dgLocalMatrix`, `dgLocalMatrixExt`, `dgBeta`, `dgVandermondeBlock`, `dgGabidulinBlock`, `dgGlobalMatrix` (`Defs.lean`) |
| Section 2, Heavy-group pigeonhole & local MDS submatrices | `exists_group_card_dgThreshold_le`, `isUnit_dgLocalMatrix_submatrix`, `isUnit_dgLocalMatrixExt_submatrix` (`Defs.lean`) |
| Section 2, Block-elimination full-rank proof ($M_1 \dots M_5$, $F, F_1, F_2$) | `linearIndependent_col_dgParityCheckMatrix`, `isUnit_dgParityCheckMatrix_submatrix` (`BlockElimination.lean`) |
| Section 2, MR-LRC verification, locality/distance & non-vacuity witnesses | `isBlockMRLRC_dgCode`, `isMRLRC_dgCode`, `cor_dgCode_locality_and_distance`, `thm_mrsk_nonvacuity_witness`, `cor_dgCode_locality_and_distance_witness` (`MainTheorem.lean`) |

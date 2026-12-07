# Formalization of Ducey–Sherwood (`arXiv:2205.04660`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of:

> Joshua E. Ducey and Colby J. Sherwood,
> *A representation-theoretic computation of the rank of $1$-intersection incidence matrices:
> $2$-subsets vs. $n$-subsets*, `arXiv:2205.04660`,
> *Communications in Algebra* (DOI: `10.1080/00927872.2025.2539431`).

## Scope

Every compiled definition, lemma, theorem, and corollary in
`main.tex` (Sections 1–5) is formalized and proved completely
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axioms or `sorry`s. In particular, all symmetric-group representation theory
prerequisites—including the two-row standard polytabloid basis and hook-length dimension formula,
the two-row Specht filtration series, James's submodule theorem over arbitrary fields, and
James's Theorem 24.15 on composition factor multiplicities of $S^{(m-i, i)}$ for $i \le 2$—are
proved directly from first principles.

One minor index-set omission in the intermediate sum of Lemma 3.1, Part (2)
(`main.tex:216-223`) is formally refuted by a concrete
counterexample and repaired with the intended $1$-intersection condition; see
[Formalization Notes](#formalization-notes). All downstream theorems, including the complete $9$-row rank table
(Theorem 4.1) and the general subset-intersection bounds (Lemma 5.1, Corollary 5.1), hold verbatim.

## Module Map

### Paper Modules (`Papers/arxiv_2205_04660/`, `namespace Papers.arxiv_2205_04660`)

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2205_04660.lean` | Umbrella module re-exporting the full formalization |
| `Papers/arxiv_2205_04660/IncidenceMatrix.lean` | Subset-intersection matrices $W_{k,n}^i(m)$, complement symmetries ($W_{k,n}^0 = W_{k,m-n}^k$, $W_{2,n}^1 = W_{2,m-n}^1$), $FG_m$-intertwining realizations $\tau_{n,k}^i$ and $\rho_{n,2}$, characteristic-$2$ factorization $\rho_{n,2} = \psi_{1,2} \circ \psi_{n,1}$, Lemma 3.2, and polytabloid coefficients |
| `Papers/arxiv_2205_04660/PolytabloidMaps.lean` | Transported two-row $j$-polytabloids, Lemma 5.1, and Corollary 5.1 |
| `Papers/arxiv_2205_04660/ImageFiltration.lean` | Lemma 3.1 with Part (2) counterexample and repair, Theorem 3.1, and the Specht filtration $P^j / L^j$ of $\mathrm{im}(\rho_{n,2})$ |
| `Papers/arxiv_2205_04660/CharZeroOdd.lean` | Sections 4.1 ($\mathrm{char}(F) = 0, 2n < m$), 4.2 ($\mathrm{char}(F) = 0, 2n = m$), and 4.4 ($\mathrm{char}(F) = p > 2$, all four divisibility subcases) |
| `Papers/arxiv_2205_04660/CharTwo.lean` | Section 4.3 ($\mathrm{char}(F) = 2$: kernel containment, image of $\psi_{n,1}$, and all three subcases $m$ even / $n$ even, $m$ even / $n$ odd, and $m$ odd) |
| `Papers/arxiv_2205_04660/MainResult.lean` | Theorem 2.1, Main Theorem 4.1 (`theorem_4_1_rank_table`, `theorem_4_1_rank_W2n1`), complement-symmetry reduction (`theorem_4_1_rank_W2n1_compl`), and concrete non-vacuity witnesses on $\mathbb{Q}, \mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$ |

### Supporting Library Modules (`PaperLib/RepresentationTheory/Symmetric/TwoRowSpecht/`)

- `Basic.lean`: two-row tabloid bijection to $k$-subsets, permutation-module isomorphism,
  prefix polytabloids, and the Specht filtration.
- `StandardBasis.lean`: standard polytabloid basis and the two-row hook-length dimension formula.
- `SpechtSeries.lean`: downward and upward inclusion intertwining homomorphisms $\psi_{k,j}$ and
  $\psi^{\uparrow}_{j,k}$, tableau truncation, and successive Specht filtration quotients
  (Equation (2.1)).
- `SimpleHead.lean`: all-ones subrepresentation $\langle \mathbf{1} \rangle$ and complete
  submodule structure of $M^{(m-1, 1)}$ in all characteristics.
- `JamesSubmodule.lean`: characteristic-free James submodule theorem, non-vanishing of the tabloid
  form for $2i < m$, radical $R^{(m-i, i)}$, unique simple head $D^{(m-i, i)}$, and pairwise
  non-isomorphism.
- `OrthogonalTwo.lean`: adjointness of $\psi_{k,j}$ and $\psi^{\uparrow}_{j,k}$, explicit
  description of $(S^{(m-2, 2)})^{\perp}$ and $S^{(m-2, 2)}$ in all characteristics, and
  composition identities for $\psi_{2,1} \circ \psi^{\uparrow}_{1,2}$ and
  $\psi_{2,0} \circ \psi^{\uparrow}_{1,2}$.
- `CompositionFactors.lean`: complete classification of $R^{(m-2, 2)}$ in every characteristic and
  proof of James's Theorem 24.15 for $i \le 2$.

## Theorem Correspondence

| Paper Result (`main.tex`) | Lean Declaration |
| --- | --- |
| Equation (2.1) (L176–178) | `SymmetricGroup.spechtFiltrationQuotientEquivSpecht` |
| Theorem 2.1 (L184–193) | `Papers.arxiv_2205_04660.theorem_2_1_james_part1` .. `part5` |
| Lemma 3.1 (L204–231) | `Papers.arxiv_2205_04660.lem_maps1_part1_image`, `lem_maps1_part1`, `lem_maps1_part2_sum`, `lem_maps1_part2`, `lem_maps1_part2_unrestricted_counterexample`, `lem_maps1_part3` |
| Lemma 3.2 (L288–294) | `Papers.arxiv_2205_04660.lem_maps2_part1`, `lem_maps2_part2` |
| Theorem 3.1 (L303–309) | `Papers.arxiv_2205_04660.theorem_3_3_hook` |
| Theorem 4.1 (Section 4, L354–371) | `Papers.arxiv_2205_04660.theorem_4_1_rank_table`, `theorem_4_1_rank_W2n1`, `theorem_4_1_rank_W2n1_compl` |
| Lemma 5.1 (L512–518) | `Papers.arxiv_2205_04660.lem_maps3_mem_spechtFiltration`, `lem_maps3_inclusion` |
| Corollary 5.1 (Section 5, L534–539) | `Papers.arxiv_2205_04660.corollary_5_2`, `corollary_5_2_ringChar` |

## Source & Attribution

- **Title**: *A representation-theoretic computation of the rank of $1$-intersection incidence matrices: $2$-subsets vs. $n$-subsets*
- **Author(s)**: Joshua E. Ducey, Colby J. Sherwood
- **Copyright**: Copyright © 2025 Joshua E. Ducey, Colby J. Sherwood (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04660 (`arXiv:2205.04660v2`); DOI: https://doi.org/10.1080/00927872.2025.2539431; *Communications in Algebra*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source checked: `main.tex` (`arXiv:2205.04660`, Joshua E. Ducey and
Colby J. Sherwood, *A representation-theoretic computation of the rank of $1$-intersection incidence
matrices: $2$-subsets vs. $n$-subsets*).

### 1. Index-set omission in Lemma 3.1, Part (2) (`main.tex:216-223`, `main.tex:240-242`)

- **Compiled statement**: In Lemma 3.1, Part (2) (`main.tex:216-223`), the
  intermediate expression
  $$
    \rho_{n,2}(e_t^1) = \sum_{\{s\} \in \mathcal{A}} e_s^1 + \sum_{\{s'\} \in \mathcal{B}} e_{s'}^1
  $$
  describes $\mathcal{A}$ as "the $2$-subsets containing $a$ but not $b$" and $\mathcal{B}$ as
  "the $2$-subsets containing $b$ but not $a$", omitting the condition $|\{s\} \cap \{t\}| = 1$
  inherited from the definition of $\rho_{n,2}(\{t\}) = \sum_{|\{s\} \cap \{t\}| = 1} \{s\}$.
- **Discrepancy**: Without restricting $\mathcal{A}$ and $\mathcal{B}$ to $2$-subsets satisfying
  $|\{s\} \cap \{t\}| = 1$, the transposition $(a\; b)$ bijectively pairs every $2$-subset
  $\{s\} \in \mathcal{A}$ with $\{s'\} = (a\; b)\{s\} \in \mathcal{B}$ so that
  $e_{s'}^1 = -e_s^1$, making the unrestricted sum vanish identically even when
  $\rho_{n,2}(e_t^1) \ne 0$.
- **Formalized counterexample**: `Papers.arxiv_2205_04660.lem_maps1_part2_unrestricted_counterexample`
  (`Papers/arxiv_2205_04660/ImageFiltration.lean`) exhibits an explicit $(3, 2)$-tableau $t$ for
  $m = 5$, $n = 2$, $F = \mathbb{Q}$ for which the unrestricted sum over $\mathcal{A}$ and
  $\mathcal{B}$ equals $0$ while $\rho_{2,2}(e_t^1) \ne 0$.
- **Repair**: Restricting $\mathcal{A}$ and $\mathcal{B}$ to $2$-subsets satisfying
  $|\{s\} \cap \{t\}| = 1$ (as implicitly used in the proof when counting the terms in
  `main.tex:263`, giving $|\mathcal{A}| = m - n - 1$, $|\mathcal{B}| = n - 1$, and
  $|\mathcal{A}| - |\mathcal{B}| = m - 2n$) restores both the intermediate identity
  (`Papers.arxiv_2205_04660.lem_maps1_part2_sum`) and the main conclusion
  $\psi_{2,1}(\rho_{n,2}(e_t^1)) = (m - 2n) e_{\mathrm{trunc}_1(t)}$
  (`Papers.arxiv_2205_04660.lem_maps1_part2`). All downstream results in Sections 3–5 hold
  without modification.

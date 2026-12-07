# Bijective Approaches for Schmidt-Type Theorems (`arXiv:2207.14586v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hunter Waldron, *Bijective Approaches for Schmidt-Type Theorems*
(`arXiv:2207.14586v2`).

## Source & Attribution

- **Title**: *Bijective Approaches for Schmidt-Type Theorems*
- **Author(s)**: Hunter Waldron
- **Copyright**: Copyright © 2022 Hunter Waldron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.14586 (`arXiv:2207.14586`, version `arXiv:2207.14586v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, bijections, intermediate lemmas, propositions, theorems, corollaries, and concrete
partition examples in `arXiv:2207.14586v2` are formalized inside
`namespace Papers.arxiv_2207_14586` on shared carriers (`YoungDiagram`, `Nat.Partition`,
`Combinatorics.ColoredPartition`, `QAnalogue.qPochhammer`, `QAnalogue.qBinom`, and
`MvPowerSeries`) and verified under standard Lean axioms.

Where a literal phrase or intermediate display in `arXiv:2207.14586v2` omits a parameter bound or
contains a typographical slip (such as $n > 0$ for the first-part formula in Proposition 1.2,
$t \ge 2$ in Corollaries 1.11 and 1.12, the weight condition $|\mu| = n$ in Theorem 1.8, counting
$2$s rather than $1$s at even indices of Bessenrodt's map, the Section 2 conjugate diagram caption
$(5, 4, 2, 1)' \ne (4, 3, 2, 1, 1)$, appending $(\mu_i - 1)t + c_i$ rather than
$(t - 1)\mu_i + c_i$ in $\mathrm{C}_{t,r}^{-1}$, and two intermediate generating-function displays in
Section 4), `## Formalization Notes` below records the exact source location alongside a compiling
counterexample on genuine carriers and the proved statement.

## Formalization Notes

1. **Section 1, Corollary 1.11 (`final_draft.tex:312-319`) and Corollary 1.12
   (`corollary:opposite_schmidt`, `final_draft.tex:321-327`) — missing hypothesis
   $t \ge 2$ (`arXiv:2207.14586v2`)**:
   - *Source text*: Section 1 (`final_draft.tex:240`) sets the standing hypothesis that $t$ and $r$
     are positive integers ($t \ge 1$, $r \ge 1$). Corollary 1.11 states
     $$\sum_{\lambda \in \mathcal{P}} z^{\lambda_1}
       q^{|\lambda| - \lambda_r - \lambda_{t+r} - \lambda_{2t+r} - \cdots}
       = \frac{1}{(qz; q)_\infty (q^{r-1} z; q^{t-1})_\infty}$$
     without restricting $t$, and Corollary 1.12 adds only $r > 1$.
   - *Discrepancy at $t = 1$*: When $t = 1$, the subtracted indices $r, r+1, r+2, \dots$ remove
     every part from index $r$ onward, so the unskipped weight depends only on the first $r - 1$
     parts. In particular, at $t = 1, r = 2$ (satisfying $t \ge 1$ and $r > 1$) and $k = 1, n = 1$,
     every column partition $\lambda = (1^m)$ ($m \ge 1$) has $\lambda_1 = 1$ and unskipped sum
     $\lambda_1 = 1$, giving infinitely many partitions on the left-hand side of Corollary 1.12
     (and a non-summable $z^1 q^1$ fiber in Corollary 1.11, while $(q^{r-1}z; q^0)_\infty =
     (q^{r-1}z; 1)_\infty$—in particular $(qz; 1)_\infty$ at $r = 2$—also fails to converge as a
     formal power series), whereas there are only $2$ constrained $2$-colored partitions of $1$
     with $1$ part: $(1^1)$ and $(1^2)$.
   - *Counterexamples & formalization*:
     `Papers.arxiv_2207_14586.opposite_schmidt_t_one_counterexample` (`OppositeSchmidt.lean`) and
     `Papers.arxiv_2207_14586.unskipped_corollary_t_one_not_summable` (`UnskippedSeries.lean`);
     the sharp statements for all $t \ge 2$ are proved in
     `Papers.arxiv_2207_14586.unskipped_corollary_mul_eq_one`,
     `Papers.arxiv_2207_14586.unskipped_corollary_eq_invOfUnit` (`1 ≤ r`), and
     `Papers.arxiv_2207_14586.opposite_schmidt_card_eq` (`1 < r`).

2. **Section 1, Theorem 1.8 (`theorem:color_conjugate`, `final_draft.tex:252-260`) —
   omitted size condition $|\mu| = n$ on the right-hand side (`arXiv:2207.14586v2`)**:
   - *Source text*: Theorem 1.8 fixes $\lambda_r + \lambda_{t+r} + \lambda_{2t+r} + \cdots = n$ on
     the left-hand side, while line 257 describes $\mu$ on the right-hand side as "a $t$-colored
     partition with $k_r$ parts where each color $i$ appears $c_i(\lambda)$ times", omitting the
     words "of $n$" (compare the Remark at `final_draft.tex:264` and the construction of $\mu$ as
     the conjugate of $(\lambda_r, \lambda_{t+r}, \dots)$ at `final_draft.tex:584-585`).
   - *Discrepancy*: Without fixing the size of $\mu$ to $n$, at $t = 1, r = 1, k_1 = k_r = 1,
     n = 1, c_1 = 1$ the left-hand side has cardinality $1$ ($\lambda = (1)$), whereas any
     single-part $1$-colored partition $\mu = (m^1)$ ($m \ge 1$) has $1$ part and color count $1$,
     yielding infinitely many pairs $((), \mu)$.
   - *Counterexample & formalization*:
     `Papers.arxiv_2207_14586.colorConjugate_unsized_erratum_counterexample`
     (`ColorConjugate.lean`); the repaired bijection and enumeration identity with
     $\mu \in \mathcal{P}^t(n)$ are proved in
     `Papers.arxiv_2207_14586.colorConjugateRestrictedEquiv` and
     `Papers.arxiv_2207_14586.color_conjugate_card_eq`.

3. **Section 3 (`Mork's bijection`, `final_draft.tex:470-471`) — prose description of Bessenrodt's
   map at even indices (`arXiv:2207.14586v2`)**:
   - *Source text*: Line 471 writes that for $\mu \in \mathcal{O}$ and $i \ge 1$, Bessenrodt's map
     assigns to $\mathrm{B}(\mu)_{2i-1}$ the number of $2$s and $1$s in the $i$-th diagonal hook of
     $\mu$'s $2$-modular diagram, "and to $\mathrm{B}(\mu)_{2i}$ the number of $1$s".
   - *Discrepancy*: Bessenrodt's map (as verified in Table 1 at `final_draft.tex:136` and in the
     author's own proof immediately following at `final_draft.tex:476-480`) assigns to
     $\mathrm{B}(\mu)_{2i}$ the number of **$2$s** in that diagonal hook. For $\mu = (7) \in
     \mathcal{O}$, the unique diagonal hook of its $2$-modular diagram has entries $(2, 2, 2, 1)$
     (three $2$s and one $1$); counting $1$s produces $(4, 1)$ of size $5 \ne 7$, whereas counting
     $2$s produces $\mathrm{B}((7)) = (4, 3)$ of size $7$.
   - *Counterexample & formalization*:
     `Papers.arxiv_2207_14586.bessenrodt_prose_ones_counterexample` (`MorkBessenrodt.lean`);
     Bessenrodt's map counting $2$s at even indices and its identity $\mathrm{B} = \mathrm{M} \circ
     \mathrm{D}^{-1}$ are formalized in `Papers.arxiv_2207_14586.bessenrodtRowLen`,
     `Papers.arxiv_2207_14586.bessenrodtMap`, `Papers.arxiv_2207_14586.bessenrodtEquiv`, and
     `Papers.arxiv_2207_14586.bessenrodtMap_eq_morkMap_symm`.

4. **Section 4 (`The color-conjugate map`, `final_draft.tex:630`) — column-append formula in the
   prose description of $\mathrm{C}_{t,r}^{-1}$ (`arXiv:2207.14586v2`)**:
   - *Source text*: Line 630 describes $\mathrm{C}_{t,r}^{-1}(\nu, \mu)$ by setting
     $\lambda_i = \ell(\mu) + \nu_i$ for $1 \le i \le r - 1$ and, for $1 \le i \le \ell(\mu)$,
     appending $(t - 1)\mu_i + c_i$ cells to column $i$ of $\lambda$.
   - *Discrepancy*: Inverting the division-with-remainder encoding of $\mathrm{C}_{t,r}$ requires
     appending $(\mu_i - 1)t + c_i$ cells ($1$-based color $c_i \in \{1, \dots, t\}$), not
     $(t - 1)\mu_i + c_i$. On the worked example at `final_draft.tex:623` ($t = 3, r = 4$,
     $\lambda = (9, 7, 6, 5, 4, 4, 4, 4, 3, 2, 1)$) at column $5$ ($\mu_5 = 1, c_5 = 1$), column $5$
     has $4 - 3 = 1 = (1 - 1) \cdot 3 + 1$ cell below row $3$, whereas $(3 - 1) \cdot 1 + 1 = 3$.
   - *Counterexample & formalization*:
     `Papers.arxiv_2207_14586.colorConjugateInv_erratum_counterexample` (`ColorConjugate.lean`);
     the inverse map and two-sided bijection are proved in
     `Papers.arxiv_2207_14586.colorConjugateInv` and
     `Papers.arxiv_2207_14586.colorConjugateEquiv`.

5. **Section 4 (`final_draft.tex:637` and `final_draft.tex:732`) — two intermediate proof-display
   typographical slips (`arXiv:2207.14586v2`)**:
   - *Proof of Theorem 1.9 (`final_draft.tex:637`)*: The second auxiliary identity is written
     $\sum_{\lambda \in \mathcal{P}^t} z^{\lambda_1} q^{\ell(\lambda)} = (qz; q)_\infty^{-t}$
     instead of $\sum_{\mu \in \mathcal{P}^t} z^{\ell(\mu)} q^{|\mu|} = (qz; q)_\infty^{-t}$. At
     $t = 1$, the $z^2 q^1$ coefficient of $\sum_{\mu \in \mathcal{P}} z^{\mu_1} q^{\ell(\mu)}$ is
     $1$ ($\mu = (2)$), whereas the $z^2 q^1$ coefficient of $(qz; q)_\infty^{-1}$ is $0$
     (`Papers.arxiv_2207_14586.colorConjugate_eq8_erratum_counterexample` in
     `ColorConjugateSeries.lean`; the intended Euler identity is
     `Papers.arxiv_2207_14586.MvPowerSeries.hasSum_euler_colLen_mul_tprod`).
   - *Proof of Theorem 1.10 (`final_draft.tex:732`)*: Iterating $F(s, q, z) = (sqz; s)_t^{-1}
     F(s, q, s^t q z)$ $N$ times is displayed with upper product index $N$ ($\prod_{n=0}^N$, which
     has $N + 1$ factors) alongside $F(s, q, s^{Nt} q^N z)$, instead of $\prod_{n=0}^{N-1}$. At
     $t = 1, N = 1$, multiplying $F(s, q, z)$ by $\prod_{n=0}^1 (s^{n+1} q^{n+1} z; s)_1$ differs
     from $F(s, q, sqz)$ at $z^1 s^2 q^2$
     (`Papers.arxiv_2207_14586.mainSeriesOne_iter_erratum_counterexample` in `MainTheorem.lean`;
     the $N$-fold iteration over `Finset.range N` is
     `Papers.arxiv_2207_14586.mainSeriesOne_mul_prod_range`).

6. **Section 2 (`Preliminaries`, `final_draft.tex:381-399`) — conjugate partition caption
   (`arXiv:2207.14586v2`)**:
   - *Source text*: Lines 381–399 display two Young diagrams, $(5, 4, 2, 1)$ and $(4, 3, 2, 1, 1)$,
     whose caption (`final_draft.tex:397-398`) reads "The partitions $(5,4,2,1)$ and $(4,3,2,1,1)$
     are conjugates."
   - *Discrepancy*: The conjugate of $(5, 4, 2, 1)$ (of size $12$) is $(4, 3, 2, 2, 1)$, whereas
     $(4, 3, 2, 1, 1)$ has size $11$ (the true conjugate has $2$ cells in its fourth row, matching
     column $4$ of $(5, 4, 2, 1)$, whereas the drawn second figure has only $1$ cell in its fourth
     row).
   - *Verification & formalization*:
     `Papers.arxiv_2207_14586.YoungDiagram.conjugate_durfee_hook_figure_example`
     (`DiagramOps.lean`) verifies `(5, 4, 2, 1).transpose = (4, 3, 2, 2, 1)`, Durfee length `2`,
     hook length `6` at cell `(2, 1)` (`(1, 0)` in `0`-based indexing) of `(4, 3, 2, 1, 1)`, and
     `(5, 4, 2, 1).transpose ≠ (4, 3, 2, 1, 1)`.

7. **Section 1, Proposition 1.2 (`proposition:euler_refinement`, `final_draft.tex:111-115`) —
   implicit positivity condition $n > 0$ for the first-part identity (`arXiv:2207.14586v2`)**:
   - *Source text*: Proposition 1.2 states that if $\lambda$ is a partition of $n$ with distinct
     parts, first part $k$, and $\lambda_1 + \lambda_3 + \lambda_5 + \cdots = m$, and $\mu$ is
     its preimage under Bessenrodt's bijection, then $\mu$ has $2m - n$ parts and first part
     $1 + 2k + 2n - 4m$ (the proof at `final_draft.tex:488` uses $\mu^*_1 = (\mu_1 - 1)/2$,
     implicitly assuming $\lambda$ and $\mu$ are nonempty).
   - *Boundary behavior at $n = 0$*: For the empty partition $\lambda = ()$ ($n = 0$, $k = 0$,
     $m = 0$), the preimage is $\mu = ()$, which satisfies the part-count identity
     $\ell(\mu) = 0 = 2m - n$, whereas its first part is $0 \ne 1 = 1 + 2(0) + 2(0) - 4(0)$.
   - *Counterexample & formalization*:
     `Papers.arxiv_2207_14586.euler_refinement_zero` and
     `Papers.arxiv_2207_14586.euler_refinement_zero_counterexample` (`MorkBessenrodt.lean`);
     the unconditional part-count identity is proved for all $n \ge 0$ in
     `Papers.arxiv_2207_14586.euler_refinement_colLen`, and the full linear refinement for all
     $n > 0$ is proved in `Papers.arxiv_2207_14586.euler_refinement`,
     `Papers.arxiv_2207_14586.euler_refinement_rowLen_nat`, and
     `Papers.arxiv_2207_14586.euler_refinement_partition`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2207_14586/Basic.lean` | Strict and odd partition equivalences on `YoungDiagram`, `shiftLeft`, `dropRows` cardinality helpers, diagonal hook-length sum, `(t, r)`-Schmidt weights, unskipped weights, and bounded-weight finiteness. |
| `Papers/arxiv_2207_14586/DiagramOps.lean` | Row-splitting bijection `splitAtRowEquiv`, column-multiplicity bijection `colMultEquiv`, $m$-modular diagrams (`modularShape`, `modularEntry`), descending list representation of $t$-colored partitions, and colorwise conjugation `conjColorwise`. |
| `Papers/arxiv_2207_14586/GeneratingFunctions.lean` | Infinite monomial sums and infinite products in `MvPowerSeries.WithPiTopology`, the $q$-binomial rectangle identity (`sum_rect_eq_qBinom`), and $q$-binomial Cauchy and Euler product identities. |
| `Papers/arxiv_2207_14586/MorkBijection.lean` | Mork's bijection $\mathrm{M} : \mathcal{P} \simeq \mathcal{D}$ (`morkBijection`), Schmidt's theorem (Theorem 1.1), length-refined Schmidt theorem (Corollary 1.3), polynomial refinement identity, and Figure 1 example. |
| `Papers/arxiv_2207_14586/MorkBessenrodt.lean` | $2$-modular bijection $\mathrm{D} : \mathcal{P} \simeq \mathcal{O}$ (`diagramToOddEquiv`), Bessenrodt's bijection $\mathrm{B} = \mathrm{M} \circ \mathrm{D}^{-1}$ (`bessenrodtEquiv`), Proposition 1.2 (`euler_refinement`), Table 1, univariate Schmidt series, and Mork's bivariate product identities (Theorem 1.4). |
| `Papers/arxiv_2207_14586/MorkSumIdentity.lean` | Durfee square / Frobenius hook-length identities via `YoungDiagram.durfeeDecompEquiv` and Mork's modulo-$4$ bivariate sum identities (Theorem 1.5). |
| `Papers/arxiv_2207_14586/ColorConjugate.lean` | Color-conjugate bijection $\mathrm{C}_{t,r}$ (`colorConjugateEquiv`), refined color-conjugate enumeration theorem (Theorem 1.8), its $r = 1$ corollaries, Li–Yee theorem (Theorem 1.7), and worked examples. |
| `Papers/arxiv_2207_14586/ColorConjugateSeries.lean` | Color-slice decomposition `coloredPartitionSigmaEquiv`, color-conjugate generating function identities (Theorem 1.9), and Bridges–Uncu identities (Theorem 1.6). |
| `Papers/arxiv_2207_14586/MainTheorem.lean` | Recurrence for $f_n(q, s)$ (`fPoly_recurrence`), functional equation and $N$-fold iteration for $F(s, q, z)$, row-splitting reduction for $F_r(s, q, z)$, and the main three-variable $(z, s, q)$ product identity (Theorem 1.10). |
| `Papers/arxiv_2207_14586/UnskippedSeries.lean` | Cone-supported $(s \mapsto q, q \mapsto q^{-1})$ specialization and the unskipped-weight generating function identity (Corollary 1.11). |
| `Papers/arxiv_2207_14586/OppositeSchmidt.lean` | Opposite Schmidt $2$-colored partition theorem (Corollary 1.12) and explicit modified color-conjugate bijection (`oppositeSchmidtEquiv`). |

## Paper-to-Lean Correspondence

| Source item (`final_draft.tex`) | Lean declaration(s) |
| :--- | :--- |
| Theorem 1.1 (Schmidt) & $n = 5$ example | `schmidtEquiv`, `schmidt_card_eq`, `schmidt_card_eq_sum_distincts`, `schmidt_five_example`, `morkBijection_five_list_check`, `schmidt_gf_mul_tprod` |
| Proposition 1.2 (`proposition:euler_refinement`) & Table 1 (`table:bessenrodt`) | `euler_refinement`, `euler_refinement_rowLen_nat`, `euler_refinement_colLen`, `euler_refinement_partition`, `euler_refinement_zero`, `euler_refinement_zero_counterexample`, `bessenrodtPartitionEquiv`, `euler_refinement_seven_example`, `bessenrodt_table_seven`, `bessenrodt_table_seven_weights` |
| Corollary 1.3 (`corollary:schmidt_refinement`) & Remark polynomial identity | `schmidtRefinementAddEquiv`, `schmidt_refinement_card_eq_add`, `schmidt_refinement_card_eq_int`, `schmidt_refinement_card_eq`, `schmidt_refinement_partition_card_eq`, `schmidt_refinement_partition_card_eq_add`, `schmidt_refinement_partition_card_eq_int`, `schmidt_refinement_poly_eq` |
| Theorem 1.4 (`theorem:mork_product_identity`) | `mork_product_identity_1`, `mork_product_identity_1_invOfUnit`, `mork_product_identity_2`, `mork_product_identity_2_invOfUnit` |
| Theorem 1.5 (`theorem:mork_sum_identity`) | `morkEvenDurfeeEquiv`, `morkOddDurfeeEquiv`, `tsum_durfeeLen_eq`, `mork_sum_identity_1`, `mork_sum_identity_2`, `mork_sum_identity_1_field`, `mork_sum_identity_2_field` |
| Theorem 1.6 (`theorem:bridges_uncu`) | `bridges_uncu_1`, `bridges_uncu_1_invOfUnit`, `bridges_uncu_2`, `bridges_uncu_2_invOfUnit` |
| Theorem 1.7 (`theorem:li_yee`) | `liYeeEquiv`, `li_yee_card_eq`, `li_yee_fintype_card_eq`, `li_yee_card_eq_int` |
| Theorem 1.8 (`theorem:color_conjugate`) & Remark ($r = 1$ comparison) | `colorConjugateEquiv`, `colorConjugateRestrictedEquiv`, `color_conjugate_card_eq`, `color_conjugate_fintype_card_eq`, `color_conjugate_card_eq_of_le`, `schmidt_t_colored_card_eq`, `color_conjugate_r_one_card_eq`, `colorConjugate_vs_liYee_example` |
| Theorem 1.9 (`theorem:color_conjugate_identity`) | `color_conjugate_identity_1`, `color_conjugate_identity_1_invOfUnit`, `color_conjugate_identity_2`, `color_conjugate_identity_2_invOfUnit` |
| Theorem 1.10 (`theorem:main`) | `fPoly_recurrence`, `mainSeriesOne_mul_qPochhammer`, `mainSeriesOne_mul_prod_range`, `mainSeriesOne_mul_tprod`, `mainSeries_mul_qPochhammer_sub_one`, `main_theorem_mul_eq_one`, `main_theorem_eq_invOfUnit` |
| Corollary 1.11 (unskipped-weight series) | `unskipped_corollary_mul_eq_one`, `unskipped_corollary_eq_invOfUnit` |
| Corollary 1.12 (`corollary:opposite_schmidt`) & Remark | `oppositeSchmidtColors`, `opposite_schmidt_card_eq`, `opposite_schmidt_card_eq_fintype_card`, `oppositeSchmidtEquiv`, `opposite_schmidt_three_two_example` |
| Section 2 Preliminaries ($t$-colored partitions, conjugate/hook & $2$-modular diagrams, $q$-binomial rectangle sum) | `ColoredPartition.equivSortedList`, `ColoredPartition.card_coloredPartition_two_three`, `YoungDiagram.conjugate_durfee_hook_figure_example`, `YoungDiagram.modularShape`, `YoungDiagram.modularEntry`, `YoungDiagram.sum_modularEntry_row`, `YoungDiagram.twoModular_figure_example`, `MvPowerSeries.sum_rect_eq_qBinom` |
| Section 3 Mork's & Bessenrodt's bijections & Figure 1 (`figure:mork`) | `morkMap`, `morkInv`, `morkBijection`, `morkMap_figure_example`, `diagramToOddEquiv`, `bessenrodtMap`, `bessenrodtEquiv`, `bessenrodtMap_eq_morkMap_symm`, `card_bessenrodtEquiv` |
| Section 4 Color-conjugate map $\mathrm{C}_{t,r}$ & $(t, r) = (3, 4)$ example | `colorConjugateMap`, `colorConjugateInv`, `colorConjugateEquiv`, `colorConjugateEquiv_example` |
| Further work (generalized $m$-modular map & `3`-modular collision) | `generalizedBessenrodtRowLen`, `generalizedBessenrodtMap`, `generalizedBessenrodt_three_collision` |

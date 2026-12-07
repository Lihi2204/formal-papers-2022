# On the Maximum Induced Matching Number of a Stacked-Book Graph (`arXiv:2209.10855v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2209.10855v2`, studying the maximum induced matching number
$\mathrm{im}(G_{m,n})$ of stacked-book graphs $G_{m,n} = S_m \mathbin{\square} P_n$ (Cartesian
products of the $m$-vertex star graph $S_m$ and the $n$-vertex path graph $P_n$).

## Formalization Notes

All notes below refer to compiled statements in `main.tex`
(`arXiv:2209.10855v2`). Standard graph-theoretic domain conventions used tacitly in the paper
(such as $n \ge 1$ for $P_n$, $n \ge 3$ for $C_n$, and $m \ge 3$ for star graphs $S_m$ with unique
central vertex and $\mathrm{diam}(S_m) = 2$, stated explicitly in Section 3) are included directly
in theorem signatures without separate listing here.

1. **Theorem 2.3 (Section 2.2, $n = 4k + 1$ branch)**:
   - *Source statement*: Restating Marinescu-Ghemaci (`[M1]`, 2013) for $P_3 \mathbin{\square} P_n$,
     the middle branch writes $\mathrm{im}(P_3 \mathbin{\square} P_n) = \frac{3(n - 1)}{4}$ when
     $n = 4k + 1$ for a positive integer $k$.
   - *Discrepancy*: A $+ 1$ term was omitted in transcribing `[M1]`. Already at $k = 1$ ($n = 5$),
     $\frac{3(5 - 1)}{4} = 3$, whereas $\mathrm{im}(P_3 \mathbin{\square} P_5) = 4$ (matching the
     paper's own Section 3 evaluation $\mathrm{im}(G_{3,5}) = 2(3 - 1) = 4$ under
     $G_{3,5} \cong P_3 \mathbin{\square} P_5$).
   - *Counterexample and repair*: `thm3_unrepaired_counterexample` in
     `Papers/arxiv_2209_10855/InitialResults.lean` verifies
     `(pathGraph 3 □ pathGraph 5).inducedMatchingNumber = 4 ≠ 3 * (5 - 1) / 4`;
     `inducedMatchingNumber_pathGraph_three_boxProd` and
     `inducedMatchingNumber_pathGraph_three_boxProd_mod_four_eq_one` prove the exact formula
     $\frac{3(n - 1)}{4} + 1 = \frac{3n + 1}{4}$ for all $n = 4k + 1$ alongside the unchanged even
     and $n = 4k + 3$ branches.

2. **Lemma 3.1 (Section 3)**:
   - *Source statement*: States for a stacked-book graph $G_{m,n}$ that when $\mathrm{im}(G_{m,n})$
     is attained, the central vertices $v_1(1)$ and $v_1(2)$ of $S_m(1)$ and $S_m(2)$ "are not
     unsaturated."
   - *Discrepancy*: The accompanying proof works specifically in $G_{m,2}$ and derives a
     contradiction from assuming $v_1$ or $u_1$ *is* saturated, establishing that both central
     vertices *are unsaturated* (a prose double-negation slip) in $G_{m,2}$. Under the literal
     phrasing ("not unsaturated", i.e., saturated), the unique maximum induced matching of $G_{3,2}$
     leaves both $(0, 0)$ and $(0, 1)$ unsaturated; and even after resolving the double negation to
     "unsaturated", extending from $n = 2$ to general $n$ does not hold on $G_{3,4}$, where
     $\{s((0, 0), (0, 1)), s((1, 2), (1, 3)), s((2, 2), (2, 3))\}$ is a maximum induced matching of
     cardinality $3 = \mathrm{im}(G_{3,4})$ saturating both $(0, 0)$ and $(0, 1)$.
   - *Counterexamples and repair*: `lem1_double_negation_counterexample` (on `stackedBookGraph 3 2`)
     and `lem1_general_n_counterexample` (on `stackedBookGraph 3 4`) in
     `Papers/arxiv_2209_10855/SmallStacks.lean` verify both points, and
     `centers_unsaturated_of_isMaximumInducedMatching_two` proves the sharp $n = 2$ statement
     established by the paper's proof for all $m \ge 3$.

3. **Lemma 3.2 (Section 3)**:
   - *Source statement*: "Let $e_1$ be a member of $M$ of a graph $G$. Then some edge
     $e_2 \in E(G)$ also belongs to $M$ if there exists $v_1 \in e_1$ and $u_1 \in e_2$ such that
     $d(v_1, u_1) \ge 3$ and $v_2 \in e_1$ and $u_2 \in e_2$, such that $d(v_2, u_2) \ge 2$."
   - *Discrepancy*: For a fixed induced matching $M$ containing $e_1$, an edge $e_2$ satisfying the
     distance bounds need not belong to that specific $M$ (even when $M$ is a maximum induced
     matching, e.g. $M = \{s(0, 1), s(3, 4)\}$ on $P_6$ with $e_1 = s(0, 1)$ and $e_2 = s(4, 5)$),
     and $v_1, v_2$ (respectively $u_1, u_2$) must be the two distinct endpoints of $e_1$
     (respectively $e_2$, cf. $e_1 = s(0, 1), e_2 = s(2, 3)$ on $P_4$ with $v_1 = v_2 = 0$). What
     follows from the definition of induced matching—and is used in Section 3—is that $\{e_1, e_2\}$
     forms a $2$-edge induced matching of $G$.
   - *Counterexamples and repair*: `lem2_fixed_matching_counterexample` and
     `lem2_same_endpoint_counterexample` in `Papers/arxiv_2209_10855/Defs.lean` record both
     examples, and `isInducedMatching_pair_of_dist` (together with `isInducedMatching_pair_of_edist`)
     proves that $s(v_1, v_2) \neq s(u_1, u_2)$ and $\{s(v_1, v_2), s(u_1, u_2)\}$ is an induced
     matching whenever $d(v_1, u_1) \ge 3$ and $d(v_2, u_2) \ge 2$.

4. **Theorem 3.7 (General Odd-$n$ Lower Bound, Section 3, $n = 1$ boundary)**:
   - *Source statement*: States that for odd $n$, $\mathrm{im}(G_{m,n}) \ge \frac{mn + 3m - 8}{4}$
     when $n \equiv 1 \pmod 4$ (without writing $n \ge 3$ or $n \ge 5$, while Section 4 includes
     $n = 1$ in the range $n \in [1, 5]$).
   - *Discrepancy*: At $n = 1$, $G_{m,1} \cong S_m$ has $\mathrm{im}(G_{m,1}) = 1$, whereas
     $\frac{m + 3m - 8}{4} = m - 2 > 1$ for all $m \ge 4$ (e.g. $2$ at $m = 4$). For all odd
     $n \ge 3$ (so $n \ge 5$ when $n \equiv 1 \pmod 4$) and $m \ge 3$, the stated lower bound holds.
   - *Counterexample and repair*: `odd_lower_bound_n_eq_one_counterexample` in
     `Papers/arxiv_2209_10855/GeneralBounds.lean` checks `stackedBookGraph 4 1`, and
     `odd_stackedBookGraph_inducedMatchingNumber_ge` proves the bound for all $m \ge 3$ and odd
     $n \ge 3$.

## Source & Attribution

- **Title**: *On the Maximum Induced Matching Number of a Stacked-book graph*
- **Author(s)**: Tayo Charles Adefokun, Opeoluwa Lawrence Ogundipe, Deborah Olayide Ajayi
- **Copyright**: Copyright © 2022 Tayo Charles Adefokun, Opeoluwa Lawrence Ogundipe, Deborah Olayide Ajayi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.10855 (`arXiv:2209.10855v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None (the paper's two closing conjectures are formalized as `Prop` definitions `EvenStackedBookConjecture` and `OddStackedBookConjecture` and disproved unconditionally).

## Scope

All declarations in this formalization reside in `namespace Papers.arxiv_2209_10855` on top of
`SimpleGraph`, `SimpleGraph.starGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`,
`SimpleGraph.boxProd`, `SimpleGraph.IsInducedMatching`, and `SimpleGraph.inducedMatchingNumber`
from `Mathlib`, `TauCeti`, and `PaperLib`.

Every compiled theorem, lemma, and conjecture in `main.tex` (`arXiv:2209.10855v2`) is formalized:

- **Section 2 (`InitialResults.lean`)**:
  - Theorem 2.1: $\mathrm{im}(P_n) = \lceil (n - 1) / 3 \rceil$ for $n \ge 1$.
  - Theorem 2.2: $\mathrm{im}(C_n) = \lfloor n / 3 \rfloor$ for $n \ge 3$.
  - Theorem 2.3: Exact induced matching number of the $3 \times n$ grid $P_3 \mathbin{\square} P_n$
    for all $n \ge 1$ (repairing a transcription typo in the $n = 4k + 1$ branch of the cited
    formula; see [Formalization Notes](#formalization-notes)).
- **Section 3 (`Defs.lean`, `InitialResults.lean`, `SmallStacks.lean`, `FiveStacks.lean`,
  `GeneralBounds.lean`)**:
  - Theorem 3.1: $\mathrm{im}(S_m) = 1$ for $m \ge 2$.
  - Lemma 3.1 and Theorem 3.2: Center-unsaturation in $G_{m,2}$ (see
    [Formalization Notes](#formalization-notes)) and exact evaluation $\mathrm{im}(G_{m,2}) = m - 1$
    for $m \ge 2$.
  - Lemma 3.2, Lemma 3.3, and Theorem 3.3: Pairwise distance criterion for two-edge induced
    matchings (see [Formalization Notes](#formalization-notes)), middle-center obstruction in
    $G_{m,3}$, and exact evaluation $\mathrm{im}(G_{m,3}) = m - 1$ for $m \ge 3$.
  - Lemma 3.4 and Theorem 3.4: Middle-leaf non-containment in $G_{m,4}$ and exact evaluation
    $\mathrm{im}(G_{m,4}) = m$ for $m \ge 2$.
  - Lemma 3.5, Lemma 3.6, and Theorem 3.5: Middle-center cardinality bound $\le 2m - 3$,
    internal-center unsaturation, and exact evaluation $\mathrm{im}(G_{m,5}) = 2(m - 1)$ for
    $m \ge 3$.
  - Theorem 3.6 and Theorem 3.7: General lower bounds on $\mathrm{im}(G_{m,n})$ for all even
    $n \ge 2$ and all odd $n \ge 3$ (noting the $n = 1$ boundary in
    [Formalization Notes](#formalization-notes)).
  - Conjecture 3.1 and Conjecture 3.2: Both closing equality conjectures
    (`EvenStackedBookConjecture` and `OddStackedBookConjecture`) as `Prop` definitions, together
    with proofs of their small-$n$ ($n \in \{2, 4, 5\}$) and $m = 3$ special cases and explicit
    counterexamples (`(m, n) = (4, 8), (5, 14)` for even $n$ and `(m, n) = (4, 3), (6, 17)` for odd
    $n$) showing that the lower bounds can be strict for $m \ge 4$.

## Module Map

- `Papers/arxiv_2209_10855/Defs.lean`: finite star graph `finStarGraph`, stacked-book graph
  `stackedBookGraph`, factor/leaf/slice embeddings, grid isomorphism at $m = 3$, and the distance
  compatibility criterion (Lemma 3.2).
- `Papers/arxiv_2209_10855/InitialResults.lean`: exact induced matching numbers for $P_n$, $C_n$,
  $P_3 \mathbin{\square} P_n$, and $S_m$.
- `Papers/arxiv_2209_10855/SmallStacks.lean`: structural lemmas and exact induced matching numbers
  for $G_{m,2}$, $G_{m,3}$, and $G_{m,4}$.
- `Papers/arxiv_2209_10855/FiveStacks.lean`: structural lemmas and exact induced matching number
  for $G_{m,5}$.
- `Papers/arxiv_2209_10855/GeneralBounds.lean`: general even-$n$ and odd-$n$ lower bounds,
  formalization and resolution of the closing conjectures, and intended-domain summary.
- `Papers/arxiv_2209_10855.lean`: top-level re-export module.

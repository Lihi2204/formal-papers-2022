# Sum and Difference Sets in Generalized Dihedral Groups (`arXiv:2210.00669v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ruben Ascoli, Justin Cheigh, Guilherme Zeus Dantas e Moura, Ryan Jeong,
Andrew Keisling, Astrid Lilly, Steven J. Miller, Prakod Ngamlamai, and Matthew Phang,
*Sum and Difference Sets in Generalized Dihedral Groups*, `arXiv:2210.00669v1` (`2022-10-02`).

## Source & Attribution

- **Title**: *Sum and Difference Sets in Generalized Dihedral Groups*
- **Author(s)**: Ruben Ascoli, Justin Cheigh, Guilherme Zeus Dantas e Moura, Ryan Jeong, Andrew Keisling, Astrid Lilly, Steven J. Miller, Prakod Ngamlamai, Matthew Phang
- **Copyright**: Copyright © 2022 Ruben Ascoli, Justin Cheigh, Guilherme Zeus Dantas e Moura, Ryan Jeong, Andrew Keisling, Astrid Lilly, Steven J. Miller, Prakod Ngamlamai, Matthew Phang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.00669 (`arXiv:2210.00669`, staged `arXiv:2210.00669v1`); arXiv math.NT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, lemma, proposition, theorem, corollary, and appendix
proof from `MSTDpaper.tex` is formalized and proved with zero
`sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **No external axioms or conjecture hypotheses are assumed in any proved theorem**: the four
  open conjectures discussed in Section 1 (`MillerVissuetConjecture`, `HavilandCardConjecture`,
  `GenDihMSTDConjecture`, `GenDihCardMSTDConjecture`) are defined as reusable `Prop` predicates in
  `PaperLib`, along with verified implications (`genDihMSTDConjecture_implies_millerVissuetConjecture`,
  `genDihCardMSTDConjecture_implies_havilandCardConjecture`) and partial cases (`S2n2`, `S2n3`,
  `m > n`, `smallm`, `largen`, `evensmallerm`, and Section 3.2 corollaries).
- **Minor source discrepancies**: five local typographical/computational discrepancies
  identified in the source `.tex` (`MSTDpaper.tex:422-443`, `723-730`, `761-766`, `834-839`, and
  intermediate Appendix B sum counts at `963-973`) are documented with formal counterexamples and
  repaired proofs in [Formalization Notes](#formalization-notes); all main theorems and corollaries
  of the paper hold as stated and are formalized in full.
- **Experimental figure and numerical remarks**: `Figure fig:ex_A-A_vs_m` (`Ex_A-A_vs_m.pdf`,
  plotting $\mathbb{E}[|A-A|]$ against $m$ for $n = 10007$) and the accompanying numerical
  threshold remark ($m \approx 1.3875\sqrt{n}$) and Desmos/code URLs (`MSTDpaper.tex:389, 778-785`)
  are purely empirical plot/numerical commentary rather than mathematical claims.

## Module Map

- `Papers/arxiv_2210_00669.lean` (`Papers.arxiv_2210_00669`): Top-level export module.
- `Papers/arxiv_2210_00669/Defs.lean`: Subset families $\mathcal{S}_{2n, m}$ and $\mathcal{S}_{D, m}$
  (`dihedralCardSubsets`, `genDihCardSubsets`), $2$-torsion count `orderAtMostTwoCount` ($j$),
  constants `cjConst`, `c1Const`, `c2Const`, collisions and non-redundant collisions (`IsCollision`,
  `IsRedundantQuad`, `nonredundantCollisions`, `collisionHalfCount` $X_A$), and uniform
  expectation `expectationUniformFinset`.
- `Papers/arxiv_2210_00669/DirectAnalysis.lean`: Section 1 (Miller--Vissuet Theorem
  `thm:almost-all-balanced`, dihedral sumset/quotient decompositions, open conjectures, and
  `>n/2 prelim`), Section 2 (`>n/2`, $m > n$), and Appendix A (`S2n2`, `S2n3`, including exact
  $2$-flip count repair and odd-$n$ counterexample `eq_m3k2mstd_odd_counterexample`).
- `Papers/arxiv_2210_00669/PairCollisions.lean`: Section 3.2 and Appendix B (`pairdiff`,
  `pairsumtwo`, `pairsumsquare`, 8-case dihedral reduction `dihedralTwo_cases_iff` /
  `dihedralSquare_cases_iff`, and `eqnumcollisions` comparing $\mathrm{Dih}(\mathbb{Z}_n^2)$ and
  $\mathrm{Dih}(\mathbb{Z}_{n^2})$).
- `Papers/arxiv_2210_00669/CollisionExpectation.lean`: Deterministic collision-MSTD sufficiency
  bounds (`withcol`), non-redundant triple partition `triplePart1`..`triplePart7`, and Lemma `1overn`.
- `Papers/arxiv_2210_00669/CollisionAnalysis.lean`: Section 3 main theorems (`smallm`, `largen`,
  `evensmallerm`), symmetric hypergeometric law via `TauCeti`, Chebyshev window bounds, kernel-verified
  binomial window for $6 \le m \le 46$, and `largen_L422_threshold_counterexample`.
- `Papers/arxiv_2210_00669/FinitelyGenerated.lean`: Section 3.2 box-quotient reduction from
  finitely generated abelian groups $\mathrm{Dih}(G_\alpha)$ to $\mathrm{Dih}(G')$ and Corollaries
  `cor_small_m`, `cor_large_n`, `cor_smaller_m`, and `fg_exists_decomp_corollaries`.
- `Papers/arxiv_2210_00669/ExpectationReduction.lean`: Section 4 Lemma
  `lem:missing_dihedral_to_cyclic` reducing missing rotations and flips in $A + A$ and $A - A$
  to cyclic probabilities in $\mathbb{Z}_n$.
- `Papers/arxiv_2210_00669/CyclicMissingSum.lean`: Cyclic missing-sum lemma (`MSTDpaper.tex:723-730`,
  repaired in `prob_not_mem_add_self_cyclic` with counterexample `missingSum_cyclic_L726_counterexample`),
  Lemma `lem:cyclic_two_set_missing_sum` (`prob_two_set_not_mem_add_cyclic`), and binomial identity
  `sum_choose_mul_choose_sub` (Eq. 995).
- `Papers/arxiv_2210_00669/CyclicMissingDif.lean`: Cyclic non-adjacency counter `cyclicNonAdjCount`
  $g(q, t)$, Lemma `lem:cyclic_missing_dif` (`prob_not_mem_sub_self_cyclic`), and prime
  specialization `prob_not_mem_sub_self_cyclic_prime`.
- `Papers/arxiv_2210_00669/Expectation.lean`: Section 4 and Appendix C Theorem
  `thm:expectation_dif_prime` (`expectation_card_div_self_prime`).
- `PaperLib/Combinatorics/Additive/DihedralSumset.lean`: Reusable paper-independent theory of
  dihedral/generalized-dihedral sumsets, open conjecture predicates, rotation/reflection
  decompositions, and the Miller--Vissuet (2014) random-subset theorem.

## Formalization Notes

The following discrepancies were noted when translating compiled statements and intermediate proof
calculations from `MSTDpaper.tex` (`arXiv:2210.00669v1`) into Lean 4.
Every main theorem and corollary of the paper remains valid as stated and is proved in full under
standard Lean axioms.

1. **Missing-sum binomial index in `ZMod n` (`MSTDpaper.tex:723-730`, unlabelled lemma)**:
   In the first case ($n$ and $i$ both even), line 726 writes
   $\frac{2^{m-k}\binom{n/2 - 1}{k}}{\binom{n}{m-k}}$ instead of
   $\frac{2^{m-k}\binom{n/2 - 1}{m-k}}{\binom{n}{m-k}}$ (the proof picks $m - k$ elements from
   $n/2 - 1$ complementary pairs, matching the second and third cases).
   - **Formal refutation**: `Papers.arxiv_2210_00669.missingSum_cyclic_L726_counterexample`
     (`CyclicMissingSum.lean`) exhibits $n = 4$, $i = 0$, $m = 3$, $k = 1$ ($m - k = 2$), where the
     actual probability is $0$ while the literal formula evaluates to $2/3$.
   - **Formalization**: Repaired with subset size $r = m - k$ in
     `Papers.arxiv_2210_00669.prob_not_mem_add_self_cyclic` (not needed for
     `thm:expectation_dif_prime`).

2. **Ambient group typo in `lem:cyclic_two_set_missing_sum` (`MSTDpaper.tex:761-766`)**:
   Line 762 writes "Let $S_1$ and $S_2$ be subsets of $\mathbb{Z}_m$ of sizes $m-k$ and $k$",
   whereas the remainder of the statement ($i \in \mathbb{Z}_n$, $\binom{n-k}{m-k}/\binom{n}{m-k}$)
   and the proof take $S_1, S_2 \subseteq \mathbb{Z}_n$.
   - **Formalization**: Formalized with $S_1, S_2 \subseteq \mathrm{ZMod}\ n$ in
     `Papers.arxiv_2210_00669.prob_two_set_not_mem_add_cyclic` (`CyclicMissingSum.lean`).

3. **Dropped $3m$ factor in intermediate bound of `Theorem largen` (`MSTDpaper.tex:422-443`)**:
   In the proof of `Theorem largen`, substituting $k \ge (1/2 - \varepsilon_1) m$ into
   Eq. `(withcol2)` ($\frac{2m - \sqrt{m^2 - 6X_A}}{3} \le k$) gives
   $\sqrt{m^2 - 6X_A} \ge m/2 + 3m\varepsilon_1$, i.e.,
   $6X_A \le (3/4 - 3\varepsilon_1 - 9\varepsilon_1^2)m^2$
   ($X_A \le (1/8 - \varepsilon_1/2 - 3\varepsilon_1^2/2)m^2$). Line 422 omits the $3m$ factor,
   writing $\sqrt{m^2 - 6X_A} \ge m/2 + \varepsilon_1$ and
   $6X_A \le 3m^2/4 - m\varepsilon_1 - \varepsilon_1^2$ (propagated to Eqs. `(xa stuff)`,
   `(xa stuff 2)`, and `(exa)`).
   - **Formal refutation**: `Papers.arxiv_2210_00669.largen_L422_threshold_counterexample`
     (`CollisionAnalysis.lean`) exhibits $m = 12$, $k = 5 = (1/2 - \varepsilon_1)m$ with
     $\varepsilon_1 = 1/12$, and $X = 11$, satisfying $6X \le 3m^2/4 - m\varepsilon_1 - \varepsilon_1^2$
     while violating `withcol` ($3k^2 - 4mk + m^2 + 2X = 1 > 0$).
   - **Formalization**: The theorem `largen` holds as stated and is proved using the sharp
     threshold $(1/8 - \varepsilon_1/2 - 3\varepsilon_1^2/2)m^2$ in
     `Papers.arxiv_2210_00669.isMulDominant_of_eps_window` and `Papers.arxiv_2210_00669.largen`.

4. **Missing $i = 0$ subtraction for odd $n$ in Eq. `(eq:m3k2mstd)` (`MSTDpaper.tex:834-839`)**:
   In the Appendix A proof of `Lemma S2n3`, for subsets with $1$ rotation $r^i$ and $2$ flips,
   both $i = 0$ and (for even $n$) $i = n/2$ give $\binom{n}{2} = n(n-1)/2$ balanced subsets.
   When $n$ is odd, the $i = 0$ case still yields $n(n-1)/2$ balanced subsets, so the exact MSTD
   count is $\frac{1}{2}(n^3 - n^2) - \frac{1}{2}n(n-1) = \frac{1}{2}(n^3 - 2n^2 + n)$ rather than
   $\frac{1}{2}(n^3 - n^2)$.
   - **Formal refutation**: `Papers.arxiv_2210_00669.eq_m3k2mstd_odd_counterexample`
     (`DirectAnalysis.lean`) shows at $n = 3$ that the exact count is $6 \ne 9 = (3^3 - 3^2)/2$.
   - **Formalization**: `Papers.arxiv_2210_00669.dihedralCardSubsets_three_count_mstd_two_flips`
     proves the exact formula in all three parity cases, and `Lemma S2n3` remains true (and is
     proved in `Papers.arxiv_2210_00669.divDominantCardCount_lt_mulDominantCardCount_three`).

5. **Intermediate sum totals in Appendix B proof of `Lemma eqnumcollisions` (`MSTDpaper.tex:963-973`)**:
   When summing over all $n^2$ targets $(x, y) \in \mathbb{Z}_n^2$ (of which $n^2/2$ have $y$ odd,
   and among the $n^2/2$ with $y$ even, $n^2/4$ have $x$ odd and $n^2/4$ have $x$ even), lines
   963–973 drop one factor of $n$ in the outer sum (writing e.g. $n/2 \cdot (\cdots)$ instead of
   $n^2/4 \cdot (\cdots)$ for $y$ even, and $n^5$ instead of $n^6$ for $a - b = c - d$),
   reporting a collision gap of $n$ instead of the exact gap $n^2/2$ (for even $n$, total
   collision counts are $112k^6 + 16k^4 + 4k^2$ in $\mathbb{Z}_n^2$ vs $112k^6 + 16k^4 + 2k^2$
   in $\mathbb{Z}_{n^2}$ where $n = 2k$).
   - **Formalization**: Exact totals and the exact gap $n^2/2$ are proved in
     `Papers.arxiv_2210_00669.totalCollisionCountTwo_even`,
     `totalCollisionCountSquare_even`, and
     `totalCollisionCountTwo_sub_totalCollisionCountSquare_of_even` (`PairCollisions.lean`);
     `Lemma eqnumcollisions` holds as stated (`totalCollisionCountTwo_eq_totalCollisionCountSquare_iff`).

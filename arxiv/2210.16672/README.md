# Tight Heffter Arrays from Finite Fields (`arXiv:2210.16672`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marco Buratti, *"Tight Heffter arrays from finite fields"*
(`arXiv:2210.16672`).

## Scope

Every compiled definition, lemma, proposition, corollary, theorem, remark, and worked example in
`main.tex` (Sections 1–6) is formalized and proved with zero
`sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero
external megatheorems. Section 7 (`Conclusion`, `main.tex:606-616`) discusses the open existence
problem for disagreeable pairs and contains no new theorems to prove.

A factual discrepancy in the remark on agreeable non-optimal pairs (`main.tex:600-603`, also
summarized at `main.tex:214-215`) is formally refuted by the counterexample $(3, 45)$
(`Papers.arxiv_2210_16672.counterexample_remark_600`) and repaired with a sharp characterization
and minimality proof (`Papers.arxiv_2210_16672.isAgreeable_not_isOptimal_iff`,
`Papers.arxiv_2210_16672.three_45_minimizes_field_order_among_agreeable_nonoptimal`); see
[Formalization Notes](#formalization-notes). All numbered definitions, lemmas, propositions, corollaries, theorems,
and worked examples of the paper hold as stated.

## Module Overview

- `Papers/arxiv_2210_16672.lean` — Top-level umbrella re-exporting all six submodules.
- `Papers/arxiv_2210_16672/Defs.lean` — Section 1: tight Heffter arrays $H(m,n)$ over arbitrary
  additive groups of order $2mn+1$ (bridged to canonical `BlockDesign.IsGroupHalfSet` and
  `Finset.sum` when abelian), rank-one matrices and equivalence with `Matrix.rank A = 1`, Heffter
  isomorphisms and automorphisms over arbitrary additive groups, multiplier subgroups (and
  $-1 \notin M$), and admissible pairs $(m,n)$.
- `Papers/arxiv_2210_16672/Preliminaries.lean` — Section 2: cyclotomic subgroups $C^e$ and
  cyclotomic classes $C^e_i$, Lemma 2.1(i)–(iii), and Proposition 2.2 (stabilizer divisibility).
- `Papers/arxiv_2210_16672/Characterization.lean` — Section 3: multiplicative and additive subset
  factorizations, Proposition 3.1 (characterization of rank-one $H(m,n)$), and Corollary 3.2
  (explicit construction $[r^{2ni + 2mj}]$ for odd coprime admissible pairs).
- `Papers/arxiv_2210_16672/Multipliers.lean` — Section 4: odd part $k_o$, via `ordCompl[2]`,
  Proposition 4.1 ($M = S \cdot T$ and $|M| \le \mathrm{lcm}(m_o, n_o)$), Definition 4.2 (optimal
  and perfect rank-one $H(m,n)$), and Proposition 4.3 (characterization of perfect rank-one
  $H(m,n)$).
- `Papers/arxiv_2210_16672/MainResults.lean` — Sections 5–6: globally simple Heffter arrays over
  arbitrary additive groups, Proposition 5.1, Theorem 5.2, agreeable pairs, Theorem 6.1,
  Definition 6.3 (optimal pairs), Theorem 6.4, and the counterexample/sharp repair for the remark
  at `main.tex:600-604`.
- `Papers/arxiv_2210_16672/Examples.lean` — Worked Examples 1.2 ($H(3,3)$ over $\mathbb{Z}_{19}$),
  1.3 ($H(3,4)$ over $\mathbb{F}_{25} = \mathbb{F}_5[x]/(x^2 + x + 2)$), 3.3 ($H(3,5)$ over
  $\mathbb{F}_{31}$), 6.2 ($H(6,15)$ over $\mathbb{F}_{181}$), and the $\mathbb{F}_{7^3}$ remark
  ($H(9,19)$).

## Statement Mapping

All declarations live in `namespace Papers.arxiv_2210_16672`.

| Paper Item | Source (`main.tex`) | Lean Declaration |
|---|---|---|
| Definition 1.1 (Tight Heffter array $H(m,n)$) | `main.tex:104-107` | `IsTightHeffterArray` |
| Rank-one matrix & equivalence with `Matrix.rank = 1` | `main.tex:125-128` | `IsRankOneMatrix`, `isRankOneMatrix_iff_matrix_rank_eq_one`, `IsRankOneHeffterArray` |
| Example 1.2 (, $H(3,3)$ over $\mathbb{Z}_{19}$ & multipliers) | `main.tex:130-137, 181` | `example19Matrix`, `example_1_2_isRankOneHeffterArray` |
| Example 1.3 (, $H(3,4)$ over $\mathbb{F}_{25}$ & multipliers) | `main.tex:139-147, 182` | `example25Matrix`, `example_1_3_over_field`, `example_1_3_adjoinRoot` |
| Definition 1.4 (Isomorphism / automorphism of Heffter arrays) | `main.tex:152-161` | `IsHeffterIsomorphism`, `IsHeffterAutomorphism`, `AreIsomorphicHeffterArrays` |
| Definition 1.5 (Multiplier, subgroup $M$, $-1 \notin M$) | `main.tex:168-180` | `IsMultiplier`, `multiplierSubgroup`, `neg_one_notMem_multiplierSubgroup` |
| Admissible pair $(m,n)$ | `main.tex:191-193` | `IsAdmissiblePair`, `IsTightHeffterArray.isAdmissiblePair` |
| Lemma 2.1(i)–(iii) | `main.tex:230-240` | `lemma_2_1_i`, `lemma_2_1_ii_neg_one`, `lemma_2_1_ii_halfSet`, `lemma_2_1_ii_prime_halfSet`, `lemma_2_1_iii` |
| Proposition 2.2 | `main.tex:244-256` | `proposition_2_2_stabilizer`, `natCard_stabilizer_dvd_card` |
| Proposition 3.1 | `main.tex:270-291` | `proposition_3_1_characterization` |
| Corollary 3.2 | `main.tex:302-312` | `perfectHeffterMatrix`, `corollary_3_2_factors` |
| Remark ($H(9,19)$ over $\mathbb{F}_{7^3}$) | `main.tex:316-317` | `remark_3_2_H9_19_over_F343` |
| Example 3.3 ($H(3,5)$ over $\mathbb{F}_{31}$) | `main.tex:322-333` | `example31Matrix`, `example_3_3_H3_5_over_F31` |
| Proposition 4.1 | `main.tex:342-409` | `proposition_4_1_multipliers` |
| Definition 4.2 (Optimal & perfect rank-one $H(m,n)$) | `main.tex:413-416` | `IsOptimalRankOneHeffterArray`, `IsPerfectRankOneHeffterArray`, `isPerfectRankOneHeffterArray_iff_eq_squares` |
| Proposition 4.3 | `main.tex:420-436` | `proposition_4_3_perfect_of_field`, `proposition_4_3_perfect` |
| Proposition 5.1 | `main.tex:448-459` | `IsGloballySimple`, `proposition_5_1_globallySimple` |
| Theorem 5.2 (Globally simple $H(m,n)$) | `main.tex:463-482` | `theorem_5_2_globallySimple_of_field`, `theorem_5_2_globallySimple` |
| Theorem 6.1 | `main.tex:492-523` | `IsAgreeablePair`, `agreeable_construction`, `theorem_6_1_agreeable_of_field`, `theorem_6_1_agreeable` |
| Example 6.2 ($H(6,15)$ over $\mathbb{F}_{181}$) | `main.tex:525-544` | `example181Matrix`, `example_6_2_isRankOneHeffterArray` |
| Definition 6.3 (Optimal pair) | `main.tex:549-551` | `IsOptimalPair` |
| Theorem 6.4 | `main.tex:556-598` | `theorem_6_4_optimality_of_field`, `theorem_6_4_optimality` |
| Remark on agreeable non-optimal pairs (disproof & sharp repair) | `main.tex:600-604` | `counterexample_remark_600`, `isAgreeable_not_isOptimal_iff`, `three_45_minimizes_field_order_among_agreeable_nonoptimal`, `not_isAdmissiblePair_225_15` |

## Source & Attribution

- **Title**: *Tight Heffter arrays from finite fields*
- **Author(s)**: Marco Buratti
- **Copyright**: Copyright © 2022 Marco Buratti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.16672 (`arXiv:2210.16672v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Marco Buratti, *"Tight Heffter arrays from finite fields"*, `arXiv:2210.16672` (`main.tex`).

### 1. Characterization and Minimality of Agreeable Non-Optimal Pairs (`main.tex:600-603`, `main.tex:214-215`)

- **Compiled statement**:
  - In the remark following Theorem 6.4 (`main.tex:600-603`):
    > "Note that the agreeable pairs which are not optimal are, up to the order, of the form
    > $(2^\alpha \nu \rho, 2^\beta \nu)$ where $\nu, \rho$ are odd integers such that $\nu$ has at
    > least two distinct prime divisors and $\mathrm{rad}(\rho) = \mathrm{rad}(\nu)$. The least
    > admissible pair which is agreeable but not optimal is $(21^2, 21)$."
  - In the Introduction summary (`main.tex:214-215`):
    > "We also prove that this construction reaches optimality unless $m$ and $n$ have the same
    > radical $r$ and either $mr/n$ or $nr/m$ is an integer."
- **Discrepancy**: Definition 6.3 (`main.tex:549-551`) defines an admissible pair $(m, n)$ to be
  *optimal* when it is agreeable and neither $m_o \cdot \mathrm{rad}(m_o) \mid n_o$ nor
  $n_o \cdot \mathrm{rad}(n_o) \mid m_o$. When $m_o \cdot \mathrm{rad}(m_o) \mid n_o$, writing
  $\nu = m_o$ and $n_o = \nu \rho$ only forces $\mathrm{rad}(\nu) \mid \rho$ and does **not**
  require $\mathrm{rad}(\rho) = \mathrm{rad}(\nu)$ or that $\nu$ have at least two distinct prime
  divisors — the second distinct odd prime needed for agreeability may divide $\rho$ rather than
  $\nu$.
- **Counterexample (`Papers.arxiv_2210_16672.counterexample_remark_600`)**:
  The pair $(m, n) = (3, 45)$ has $2 \cdot 3 \cdot 45 + 1 = 271$, which is prime, so $(3, 45)$ is
  admissible. It is agreeable (witnessed by the distinct odd primes $3 \mid 3$ and $5 \mid 45$) and
  non-optimal (since $m_o \cdot \mathrm{rad}(m_o) = 3 \cdot 3 = 9$ divides $n_o = 45$). However:
  1. $\mathrm{rad}(3) = 3 \neq 15 = \mathrm{rad}(45)$ (refuting `main.tex:214-215`);
  2. $(3, 45)$ is not of the form $(2^\alpha \nu \rho, 2^\beta \nu)$ with $\nu$ having at least two
     distinct prime divisors and $\mathrm{rad}(\rho) = \mathrm{rad}(\nu)$ (refuting
     `main.tex:600-601`);
  3. $2 \cdot 3 \cdot 45 + 1 = 271 < 2 \cdot 21^2 \cdot 21 + 1 = 18523$, refuting the claim that
     $(21^2, 21)$ is the least admissible agreeable non-optimal pair (`main.tex:602`).
- **Sharp repair (`Papers.arxiv_2210_16672.isAgreeable_not_isOptimal_iff`,
  `Papers.arxiv_2210_16672.three_45_minimizes_field_order_among_agreeable_nonoptimal`)**:
  An admissible pair $(m, n)$ is agreeable and non-optimal if and only if, up to swapping $m$ and
  $n$, $m = 2^\beta \nu$ and $n = 2^\alpha \nu \rho$ where $\nu, \rho$ are odd integers with
  $\nu > 1$, $\mathrm{rad}(\nu) \mid \rho$, and $\nu \rho$ having at least two distinct prime
  divisors. Moreover, $(3, 45)$ attains the exact minimum field order $2mn + 1 = 271$ among all
  agreeable non-optimal pairs. Definition 6.3 and Theorem 6.4 themselves are completely valid as
  stated (and the observation at `main.tex:602-603` that $(15^2, 15)$ is not admissible since
  $2 \cdot 15^3 + 1 = 43 \cdot 157$ is verified in
  `Papers.arxiv_2210_16672.not_isAdmissiblePair_225_15`).

### 2. Coset Index Typo in the Proof of Theorem 6.1 (`main.tex:500`)

- **Compiled text (`main.tex:500`)**: In the proof of Theorem 6.1, the second factor is displayed
  as $Y = \bigcup_{j=0}^{n_2 - 1} C^{2 m n_2}_{j n_2}$, whereas line `main.tex:515` in the same
  proof (and Example 6.2 at `main.tex:532`, where $m_2 = 2, n_2 = 3$ and
  $Y = C^{36}_0 \cup C^{36}_2 \cup C^{36}_4$) uses $J = \{0, m_2, 2m_2, \dots, (n_2 - 1) m_2\}$,
  i.e., $Y = \bigcup_{j=0}^{n_2 - 1} C^{2 m n_2}_{j m_2}$.
- **Impact**: Purely a subscript typo ($j n_2$ vs. $j m_2$) at `main.tex:500`; with the intended
  index $j m_2$ (`Papers.arxiv_2210_16672.agreeableY`), $I + J = [0, m_2 n_2 - 1]$ as stated at
  `main.tex:515-516` and Theorem 6.1 holds verbatim (`Papers.arxiv_2210_16672.theorem_6_1_agreeable`).

### 3. Arbitrary Additive Groups in Definitions 1, 2, and Global Simplicity (`main.tex:97-107`, `main.tex:152-161`, `main.tex:440-445`)

- **Formalization**: `IsTightHeffterArray`, `IsHeffterIsomorphism`, `IsHeffterAutomorphism`,
  `AreIsomorphicHeffterArrays`, `rowPartialSum`, `colPartialSum`, and `IsGloballySimple` are
  formulated over arbitrary additive groups (`[AddGroup G]`), without assuming commutativity.
- **Ordered sums and abelian equivalence**: For general additive groups, row and column zero-sum
  conditions in `IsTightHeffterArray` (`main.tex:102-107`) and partial sums `rowPartialSum` /
  `colPartialSum` (`main.tex:443-444`) use the matrix row/column order via `List.ofFn`. Whenever
  `G` is abelian (`[AddCommGroup G]`), `isTightHeffterArray_iff`, `rowPartialSum_eq_sum`, and
  `colPartialSum_eq_sum` establish exact equivalence with `BlockDesign.IsGroupHalfSet` and
  `Finset.sum`.

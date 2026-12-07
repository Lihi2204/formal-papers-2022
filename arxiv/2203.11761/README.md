# Tilings of a Honeycomb Strip and Higher Order Fibonacci Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tomislav Došlić and Luka Podrug, *Tilings of a Honeycomb Strip and Higher
Order Fibonacci Numbers* (`arXiv:2203.11761v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record four minor typographical discrepancies encountered in the compiled LaTeX
source of Tomislav Došlić and Luka Podrug, *Tilings of a Honeycomb Strip and Higher Order Fibonacci
Numbers*, `arXiv:2203.11761v1` (`main.tex`). Each discrepancy is
paired with a compiling Lean counterexample and the repaired formal statement.

### 1. Index shift in the motivating subdiagonal formula (Section 2, line 570)

- **Source location**: `main.tex`, Section 2, line 570.
- **Note**: In the motivating discussion preceding Theorem 2, the first descending
  subdiagonal of $c_{n,k}$ is printed as
  $$c_{2n+1,n} = \sum_{m=0}^{n-1} \binom{n-m}{m} \binom{n-m}{1}$$
  with upper binomial argument $n - m$ instead of $n + 1 - m$. At $n = 1$, this expression
  evaluates to $\binom{1}{0}\binom{1}{1} = 1$, whereas $c_{3,1} = 3$ (Table 1 and Table 2).
  Shifting $n \mapsto n + 1$ yields
  $$c_{2n+1,n} = \sum_{m=0}^{n} \binom{n+1-m}{m} \binom{n+1-m}{1},$$
  which agrees with Theorem 2 (Section 2, line 579, which itself requires no modification).
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2203_11761.not_mdTilingCount_two_mul_add_one_eq_paper_sum` in
    `Papers/arxiv_2203_11761/MonomerDimer.lean`.
  - Amended statement: `Papers.arxiv_2203_11761.mdTilingCount_two_mul_add_one_eq_sum_choose` in
    `Papers/arxiv_2203_11761/MonomerDimer.lean`.

### 2. Subscript in the odd-length colored tiling identity (Section 4, Theorem 7, Eq. (4.3), line 1200)

- **Source location**: `main.tex`, Section 4, Theorem 7, Eq. (4.3),
  line 1200 (and the left-hand side reference $h_n^{a,b}$ for $h_{2n-1}^{a,b}$ in the prose on
  line 1287).
- **Note**: The second identity of Theorem 7 (Eq. (4.3); the first is Eq. (4.2), while Theorem 6
  is Eq. (4.1)) is printed as
  $$h_{2n-1}^{a,b} = a \sum_{k=0}^{n} b^k h_{n-2k-1}^{a,b} F_{k+2}$$
  with subscript $n - 2k - 1$ inside the sum instead of $2n - 2k - 2$. At $a = b = 1$ and $n = 2$,
  the left-hand side is $h_3^{1,1} = 4$, whereas the printed right-hand side evaluates to
  $h_1^{1,1} F_2 = 1$ (with $h_m^{a,b} = 0$ for $m < 0$). As shown in the proof on lines
  1286–1289, removing the first monomer (at position $2k + 1$) or first dimer-monomer pair (at
  positions $2k - 1, 2k, 2k + 1$) from a strip of length $2n - 1$ leaves a remaining strip of
  length $(2n - 1) - (2k + 1) = 2n - 2k - 2$, giving
  $$h_{2n-1}^{a,b} = a \sum_{k=0}^{n-1} b^k h_{2n-2k-2}^{a,b} F_{k+2} = a \sum_{k=0}^{n} b^k h_{2n-2k-2}^{a,b} F_{k+2}$$
  (using $h_{-2}^{a,b} = 0$).
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2203_11761.not_coloredMDTilingCount_two_mul_sub_one_eq_paper_sum`
    in `Papers/arxiv_2203_11761/ColoredTilings.lean`.
  - Amended statements: `Papers.arxiv_2203_11761.coloredMDTilingCount_two_mul_sub_one` and
    `Papers.arxiv_2203_11761.coloredMDTilingCount_two_mul_sub_one_eq_sum_int` in
    `Papers/arxiv_2203_11761/ColoredTilings.lean`.

### 3. Entry $T_8$ in the table of tribonacci numbers (Section 5, Table 4, line 1308)

- **Source location**: `main.tex`, Section 5, Table 4, line 1308.
- **Note**: Table 4 lists $T_8 = 27$ instead of $T_8 = 24$. From the defining recurrence
  $T_n = T_{n-1} + T_{n-2} + T_{n-3}$ and the preceding table entries $T_5 = 4$, $T_6 = 7$,
  $T_7 = 13$, one has $T_8 = 4 + 7 + 13 = 24$, and the subsequent entry $T_9 = 44 = 7 + 13 + 24$
  in Table 4 uses the correct value $24$.
- **Lean verification**:
  - Counterexample: `Papers.arxiv_2203_11761.tribonacci_eight_ne_twenty_seven` in
    `Papers/arxiv_2203_11761/Sequences.lean`.
  - Repaired evaluation: `Papers.arxiv_2203_11761.tribonacci_eight` in
    `Papers/arxiv_2203_11761/Sequences.lean`.

### 4. Monomer count in the prose statement of Theorem 12 (Section 5, line 1538)

- **Source location**: `main.tex`, Section 5, Theorem 12, line 1538.
- **Note**: The statement of Theorem 12 prints "$n - 2k - l$ monomers" (which is the total
  number of tiles $k + l + (n - 3k - 2l)$) instead of "$n - 3k - 2l$ monomers" (as defined on
  line 1374 and used throughout the proof on lines 1544 and 1547). The binomial formula
  $g_n^{k,l} = \binom{n - 3k - l}{l} \binom{n - 2k - l}{k}$ itself is unaffected.
- **Lean verification**:
  - Formalized statement: `Papers.arxiv_2203_11761.triTilingExactCount_eq_choose` in
    `Papers/arxiv_2203_11761/TribonacciEnumeration.lean`.

## Source & Attribution

- **Title**: *Tilings of a Honeycomb Strip and Higher Order Fibonacci Numbers*
- **Author(s)**: Tomislav Došlić, Luka Podrug
- **Copyright**: Copyright © 2022 Tomislav Došlić, Luka Podrug (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.11761 (`arXiv:2203.11761v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, bijections, recurrences, closed-form binomial formulas,
and combinatorial identities in Sections 1–6 of `arXiv:2203.11761v1` under standard Lean axioms:

- **Combinatorial carrier & inner dual graph**: A honeycomb strip $H_n$ of length $n$ is modeled on
  the finite set of hexagon indices `{1, ..., n}` (`Finset.Icc 1 n`), with tilings represented by
  set partitions (`Finpartition (Finset.Icc 1 n)`) whose blocks are allowed tiles. An explicit
  equivalence (`mdTilingEquivMatching`) identifies monomer-dimer tilings of $H_n$ with matchings
  in the inner dual graph $P_n^2$ (`stripGraph n`), matching dimer counts with matching edge
  cardinalities and monomer-free tilings with perfect matchings.
- **Monomer-dimer tilings & tetranacci numbers**: Classification of unbreakable monomer-dimer
  tilings into the four canonical blocks $M, D, T, V$, canonical word decomposition
  `mdTilingsEquivBlockList`, four-term recurrence and closed double binomial formula for
  $c_{n,k}$ (OEIS A101350), row sums $h_n = Q_{n+3}$ (OEIS A000078), and exact evaluations of the
  rightmost diagonal $c_{2n,n} = F_{n+1}$ and first descending subdiagonal $c_{2n+1,n}$
  (OEIS A023610).
- **Colored monomer-dimer tilings**: Enumeration $h_n^{a,b}$ when monomers have $a$ colors and
  dimers have $b$ colors, four-term recurrence, bivariate polynomial and double binomial
  expansions, and combinatorial proofs of the generalized identities for $h_{m+n}^{a,b}$,
  $h_n^{a,b} - a^n$, $h_{2n}^{a,b} - b^n F_{n+1}$, and $h_{2n-1}^{a,b}$.
- **Tribonacci tilings & identities**: Tilings of $H_n$ by monomers, slanted dimers, and trimers
  (excluding horizontal dimers), canonical word bijection `triTilingsEquivWord`, total count
  $g_n = T_{n+2}$ (OEIS A000073), refined arrays $t_{n,k}$, $u_{n,k}$, $v_{n,k}$ (OEIS A104578),
  and $g_n^{k,l}$, convolution expansions in Fibonacci, Narayana's cows (OEIS A000930), and
  Padovan (OEIS A000931) numbers, closed binomial formulas, and combinatorial proofs of the five
  tribonacci identities in Section 6.

## Module Map

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2203_11761/Sequences.lean` | §§2, 5, 6 | `tetranacci` ($Q_n$), `tribonacci` ($T_n$), bilateral `intTribonacci`, `narayanaCow` ($N_n$), `padovan` ($P_n$), and Table 4 verification |
| `Papers/arxiv_2203_11761/HoneycombStrip.lean` | §§1–2 | Monomer/dimer predicates on `Finpartition (Finset.Icc 1 n)`, `stripGraph` ($P_n^2$), `mdTilingEquivMatching` |
| `Papers/arxiv_2203_11761/Breakability.lean` | §2 | `IsBreakableAt`, `IsUnbreakable`, `appendTiling`, `UnbreakableBlock` ($M, D, T, V$), `mdTilingsEquivBlockList` |
| `Papers/arxiv_2203_11761/MonomerDimer.lean` | §2 | Four-term recurrence for $c_{n,k}$, row sums $h_n = Q_{n+3}$, $c_{2n,n} = F_{n+1}$, $c_{2n+1,n}$, closed formula for $c_{n,k}$ |
| `Papers/arxiv_2203_11761/ColoredTilings.lean` | §§3–4 | `coloredMDTilingCount` ($h_n^{a,b}$), four-term recurrence, bivariate expansion, identities for $h_{m+n}^{a,b}$, $h_n^{a,b} - a^n$, $h_{2n}^{a,b}$, $h_{2n-1}^{a,b}$ |
| `Papers/arxiv_2203_11761/TribonacciTilings.lean` | §5 | Tribonacci tilings, `triTilingsEquivWord`, word length/tile counts, and total count $g_n = T_{n+2}$ |
| `Papers/arxiv_2203_11761/TribonacciEnumeration.lean` | §5 | Recurrences and convolutions for $t_{n,k}, u_{n,k}, v_{n,k}$, Table 5, and closed binomial formula for $g_n^{k,l}$ |
| `Papers/arxiv_2203_11761/TribonacciIdentities.lean` | §6 | Bijection $\mathcal{G}_{n-2} \dot\cup \mathcal{G}_{n-6} \simeq \mathcal{G}_{n-3} \times \{0, 1\}$, $T_n + T_{n-4} = 2 T_{n-1}$, $T_{m+n}$, and Fibonacci/Narayana/Padovan convolutions |
| `Papers/arxiv_2203_11761.lean` | §§1–6 | Root export module re-exporting all formalization modules |

# Formalization of *Some Tribonacci Conjectures*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jeffrey Shallit, *Some Tribonacci Conjectures*, verified completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

## Formalization Notes

Notes on `trib1-arxiv.tex` (`arXiv:2210.03996v1`, submitted 2022-10-08).

### Note

#### 1. Section 1 (lines 99–101): off-by-one Tribonacci index in `[x]_T`

- **Source text**: For a binary word $x = x_1 \cdots x_t \in \{0, 1\}^*$, lines 99–101 of `arXiv:2210.03996v1` define $[x]_T = N$ by
  $$N = \sum_{1 \le i \le t} x_i T_{t + 3 - i}.$$
- **Note**: With $T_0 = 0, T_1 = 1, T_2 = 1, T_3 = 2, T_4 = 4, T_5 = 7, T_6 = 13, T_7 = 24$ (lines 71–89, Table 1) and $(N)_T = e_t e_{t-1} \cdots e_2$ representing $N = \sum_{2 \le i \le t} e_i T_i$ (lines 91–98), the least-significant bit of a length-$t$ word has weight $T_2 = 1$, so the $i$-th bit ($1 \le i \le t$) has weight $T_{t + 2 - i}$ rather than $T_{t + 3 - i}$. Shifting every weight up by one Tribonacci index disagrees with $(N)_T$:
  - On the benchmark $(43)_T = 110110$ given on line 98, the formula with $T_{t + 2 - i}$ gives $T_7 + T_6 + T_4 + T_3 = 24 + 13 + 4 + 2 = 43$, whereas the literal formula $T_{t + 3 - i}$ gives
    $$T_8 + T_7 + T_5 + T_4 = 44 + 24 + 7 + 4 = 79 \neq 43.$$
  - On the 1-bit word $x = 1$, the literal formula gives $T_3 = 2 \neq 1$.
- **Counterexamples in Lean**: In [Defs.lean](Papers/arxiv_2210_03996/Defs.lean), `paperBracketErroneous` formalizes the literal formula, `paperBracketErroneous_witness_43` proves `paperBracketErroneous [true, true, false, true, true, false] = 79 ∧ 79 ≠ 43`, and `paperBracketErroneous_witness_one` proves `paperBracketErroneous [true] = 2 ∧ 2 ≠ 1`.
- **Amended formalization**: `paperBracketRepaired` (`List.tribVal`, weight $T_{t + 2 - i}$) evaluates `[1, 1, 0, 1, 1, 0]` to `43` (`paperBracketRepaired_witness_43`) and satisfies `paperBracketRepaired n.tribRep = n` for all `n : ℕ` (`paperBracketRepaired_tribRep`).

## Source & Attribution

- **Title**: *Some Tribonacci Conjectures*
- **Author(s)**: Jeffrey Shallit
- **Copyright**: Copyright © 2022 Jeffrey Shallit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.03996 (`arXiv:2210.03996v1`, submitted 2022-10-08); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, conjectures, and disproofs in `trib1-arxiv.tex` (`arXiv:2210.03996v1`) are formalized and machine-checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Rather than relying on external `Walnut` runs or external automaton files, this formalization constructs explicit finite-state automata in Lean (`List.tribWordDFAO`, `syncDFAD`, `syncDFAE`, `syncDFAF`, `xautDFA`, `yautDFA`, `betaDFAO`, `gammaDFAO`) and proves their exact language acceptance via a sqrt-free Pisot–Lyapunov contraction argument. External figure graphics (`tribaut.pdf` and `BETA.pdf`) are absent from the arXiv LaTeX tarball; the corresponding automata are constructed directly from the mathematical specifications in Sections 2 and 5. In Theorem 9 (`X(n) = D_{n-1} + n`), since `(D_m)_{m ≥ 0}` is indexed by `m ≥ 0` (matching `eval thm9` on `n ≥ 1`), `theorem9_formula` states `1 ≤ n` while `gameX_zero` records `X(0) = 0`.

For the Section 1 index formula `[x]_T` discrepancy, see `## Formalization Notes`.

## Module Architecture

Shared mathematical prerequisites live in upstream libraries:
- `PaperLib.Data.Nat.Tribonacci`: Tribonacci numbers `Nat.trib`, canonical `No111` representations `Nat.tribRep`/`List.tribVal`, companion-matrix state `List.tribState`, and the shift map `Nat.tribShift`.
- `PaperLib.Combinatorics.Words.TribonacciWord`: the Tribonacci morphism and infinite Tribonacci word `List.tribWord`, prefix letter counts `D`, `E`, `F`, 1-indexed occurrence positions `a`, `b`, `c`, the 4-state `List.tribWordDFAO`, and the general Lambek–Moser complementary partition theorem.

Paper-specific formalization modules live under `Papers/arxiv_2210_03996/`:
- [Defs.lean](Papers/arxiv_2210_03996/Defs.lean): Table 1 (`tribTable1`), Section 1 `[x]_T` counterexample (`paperBracketErroneous`) and repair (`paperBracketRepaired`), `IsTribAutomatic`, `tribPadPair`, `IsTribSynchronized`, `isTribAutomatic_tribWord`, greedy game sequences `gameX` and `gameY`, `IsGood`, `game_check1`–`game_check3`, uniqueness (`eq_gamePair_of_spec`), Table 2 (`table2_values`), Theorems 6–10 (`theorem6_partition`–`theorem10_partb`), `betaSeq`, `gammaSeq`, and `rustProp`.
- [Lyapunov.lean](Papers/arxiv_2210_03996/Lyapunov.lean): cubic Pisot root `tribRoot` (`r = Real.geomSumRoot 3`), Pisot constant `tribPisot` (`ψ = r⁻¹`), rational quadratic Lyapunov form `lyapunovQ`, exponential decay `|tribErr n| ≤ (5 / 4) * (3 / 4) ^ n`, and uniform `K = 10` error bounds.
- [EscapeBounds.lean](Papers/arxiv_2210_03996/EscapeBounds.lean): linear companion operators `opD`, `opE`, `opF`, `opX`, `opY` and uniform Pisot escape bounds (`≤ 27/10` for `D, E, F`; `≤ 35/10` for `X`; `≤ 63/10` for `Y`).
- [SynchronizedAutomata.lean](Papers/arxiv_2210_03996/SynchronizedAutomata.lean): explicit finite-box DFAs `syncDFAD`, `syncDFAE`, `syncDFAF`, `xautDFA`, `yautDFA`, synchronization proofs (`isTribSynchronized_*`), Section 3.2 `Walnut` checks (`xautDFA_yautDFA_check1`–`3`), and the companion discrepancy classification `tribState_sub_opX_cases`.
- [AutomaticSequences.lean](Papers/arxiv_2210_03996/AutomaticSequences.lean): subset-construction `betaDFAO` and non-start output-flipped `gammaDFAO` proving Theorem 11 (`isTribAutomatic_betaSeq`, `isTribAutomatic_gammaSeq`).
- [Conjectures.lean](Papers/arxiv_2210_03996/Conjectures.lean): Section 3.1 / Remark 2 languages (`tribSyncLanguage`, `tribSyncLanguageNo111`), bounded right congruence `≡_i` and finiteness of its quotient (`finite_quotient_boundedRightCongruence`), Conjecture 3 (`conjecture3_fokkink`), Conjecture 4 (`conjecture4_cassaigne_part1`, `conjecture4_cassaigne_part2`), and the Conjecture 5 refutation (`rustProp_20_false`, `not_forall_rustProp`, `rustProp_infinitely_many_counterexamples`).

## Key Formalized Results

| Source reference | Lean declaration(s) |
|:--- |:--- |
| Section 1, Table 1 | `tribTable1` |
| Section 1, `[x]_T` formula (discrepancy + repair) | `paperBracketErroneous_witness_43`, `paperBracketErroneous_witness_one`, `paperBracketRepaired_tribRep` |
| Section 2, `TR` automaticity (Figure 1) | `isTribAutomatic_tribWord` |
| Section 2, `D`, `E`, `F` synchronization | `isTribSynchronized_tribZeroCount`, `isTribSynchronized_tribOneCount`, `isTribSynchronized_tribTwoCount` |
| Section 3, Definition 1 & Table 2 | `gameX`, `gameY`, `eq_gamePair_of_spec`, `table2_values` |
| Section 3.1 & Remark 2 (`L`, `L'`, `≡_i`) | `tribSyncLanguage`, `tribSyncLanguageNo111`, `finite_quotient_boundedRightCongruence` |
| Section 3.2 (`good`, `check1`–`check3`) | `IsGood`, `isGood_iff_walnut`, `xautDFA_yautDFA_check1`, `xautDFA_yautDFA_check2`, `xautDFA_yautDFA_check3`, `isTribSynchronized_gameX`, `isTribSynchronized_gameY` |
| Section 4, Conjecture 3 (Fokkink) | `conjecture3_fokkink` |
| Section 4, Conjecture 4 (Cassaigne) | `conjecture4_cassaigne_part1`, `conjecture4_cassaigne_part2` |
| Section 4, Conjecture 5 (Rust disproof) | `rustProp_20_false`, `not_forall_rustProp`, `rustProp_infinitely_many_counterexamples` |
| Section 5, Theorems 6 & 7 | `theorem6_partition`, `theorem7_partition` |
| Section 5, Theorems 8, 9 & 10 | `theorem8_formula`, `theorem9_formula`, `theorem10_parta`, `theorem10_partb` |
| Section 5, Theorem 11 (`β`, `γ`) | `isTribAutomatic_betaSeq`, `isTribAutomatic_gammaSeq` |

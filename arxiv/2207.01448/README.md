# The Binary Enots Wolley Sequence (`arXiv:2207.01448`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Nathan Nichols, *The Binary Enots Wolley Sequence* (`arXiv:2207.01448v2`), from the compiled LaTeX source `main_enots.tex`.

## Source & Attribution

- **Title**: *The Binary Enots Wolley Sequence*
- **Author**: Nathan Nichols
- **Source**: [arXiv:2207.01448](https://arxiv.org/abs/2207.01448) (`arXiv:2207.01448v2`, 2022-10-03)
- **Copyright**: Copyright © 2022 Nathan Nichols (retained under the Creative Commons Attribution 4.0 International License)
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), full legal code at [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of warranties**: Provided as-is without warranties of any kind (see Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications**: These Lean 4 modules and `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-endorsement**: No endorsement by the original author of the source preprint is implied.

## Scope

This formalization covers all definitions, lemmas, and theorems in Sections 1 and 2 of `main_enots.tex` with zero `sorry`s, using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Binary supports of natural numbers are represented via the canonical bit-index equivalence `Finset.equivBitIndices : ℕ ≃ Finset ℕ`, and binary weights via `Nat.popcount`.
- The Binary Enots Wolley sequence `Papers.arxiv_2207_01448.binaryEnotsWolley : ℕ → ℕ` uses `1`-based indexing (`binaryEnotsWolley 1 = 1`, `binaryEnotsWolley 2 = 3`, `binaryEnotsWolley 3 = 6`, `binaryEnotsWolley 4 = 12`, …) with `binaryEnotsWolley 0 = 0`.
- The `n > 1` index guard needed in Theorem 2 (`theorem7`) and the post-Theorem 1 weight-`2` remark is documented with concrete Lean counterexamples and amended statements in `## Formalization Notes`.

## Module & Source Mapping

| Source item (`main_enots.tex`) | Module | Primary Lean declarations |
|:--- |:--- |:--- |
| Definition 1 (`definition1`) | `Sequence.lean` | `IsValidSeq`, `IsLexEarlier`, `binaryEnotsWolley`, `isValidSeq_binaryEnotsWolley`, `existsUnique_lexEarliest_isValidSeq` |
| Definition 2 (`definition2`) | `Sequence.lean` | `Finset.equivBitIndices`, `support_fifteen`, `support_one` |
| Definition 3 (`definition3`) | `Sequence.lean` | `charFun`, `charFun_eq_one_iff`, `charFun_eq_zero_iff` |
| Definition 4 (`definition4`) | `Sequence.lean` | `truthTable`, `truthTable_apply` |
| Definition 5 (`definition5`) | `Sequence.lean` | `Nat.popcount`, `two_le_popcount_of_isStepCandidate` |
| Theorem 1 (`theorem1`) | `Sequence.lean` | `IsStepCandidate`, `isValidSeq_exampleSeq`, `exists_stepCandidate`, `binaryEnotsWolley_min_of_candidate`, `binaryEnotsWolley_least_candidate` |
| Definition 6 (`definition6`) | `Sequence.lean` | `IsCandidateAt`, `isCandidateAt_of_isStepCandidate` |
| Definition 7 (`definition7`) | `Sequence.lean` | `IsFirstBitAt`, `IsIntroducedBy` |
| Theorem 2 (`theorem7`, repaired `n > 1` / `v ≥ 1`) | `FirstAppearance.lean` | `eq_two_pow_add_two_pow_of_isFirstBitAt`, `popcount_eq_two_of_isFirstBitAt`, `popcount_eq_two_of_isFirstBitAt_of_one_le`, `isIntroducedBy_of_isFirstBitAt` |
| Theorem 3 (`theorem2`) | `FirstAppearance.lean` | `mem_range_of_finset_isCandidateAt`, `mem_range_of_encard_isCandidateAt`, `mem_range_of_infinite_isCandidateAt` |
| Lemma 1 (`lemma2`, lines 190–210) | `Surjectivity.lean` | `exists_isFirstBitAt`, `charFun_two_pow_zero_one_infinite` |
| Lemma 2 (`lemma1`, lines 212–232) | `Surjectivity.lean` | `mem_range_of_popcount_two_zero_one_infinite` |
| Theorem 4 (`theorem3`, lines 235–239) | `Surjectivity.lean` | `mem_range_of_zero_one_infinite` |
| Lemma 3 (`lemma2`, lines 241–269) | `Surjectivity.lean` | `not_eventually_charFun_eq_one` |
| Theorem 5 (`theorem6`, lines 271–278) | `Surjectivity.lean` | `mem_range_of_two_le_popcount`, `mem_range_binaryEnotsWolley_iff` |
| Boundary-case counterexamples | `Errata.lean` | `firstAppearance_weight_one_zero`, `firstAppearance_weight_one_one`, `not_forall_isFirstBitAt_popcount_eq_two`, `not_forall_pos_two_le_popcount`, `charFunLiteral_counterexample` |

## Formalization Notes

### 1. Binary weight at first bit appearance and initial terms (`Theorem 2` / `theorem7`, lines 159–165; post-Theorem 1 remark, line 152; keywords, line 294)

- **Source text (`arXiv:2207.01448v2`, `main_enots.tex`, lines 152, 159–165, 294)**:
  1. Theorem 2 (`\begin{theorem7}`) states unconditionally: *"If $n$ is the least positive integer such that $v \in \mathrm{supp}(a(n))$, the term $a(n)$ has a binary weight of $2$."*
  2. The remark immediately after Theorem 1 (line 152) states that *"only numbers with a binary weight of at least $2$ can appear in the sequence"*, and line 294 describes the sequence as a *"permutation of the nonpowers of 2"*.
- **Note**: Under Definition 1, the lexicographically earliest valid sequence begins $a(1) = 1, a(2) = 3, a(3) = 6, a(4) = 12, \dots$ (as tabulated in Figure 1 of the preprint, `binary_enots.tikz`). Thus $n = 1$ is the least positive integer with $0 \in \mathrm{supp}(a(1))$, yet $s_2(a(1)) = s_2(1) = 1 \neq 2$, so $a(1) = 1$ is a power of $2$ with binary weight $1$. For all $n > 1$ (equivalently $v \ge 1$), the adjacent-term bit-sharing and novelty conditions hold (in particular, $a(2) = 3 = 2^1 + 2^0$ has binary weight $2$, verified by `Papers.arxiv_2207_01448.firstAppearance_weight_one_one`), so both Theorem 2 and the weight-$\ge 2$ property hold for all $n > 1$ ($v \ge 1$).
- **Concrete counterexamples**: Verified on the genuine `binaryEnotsWolley` sequence by `Papers.arxiv_2207_01448.firstAppearance_weight_one_zero` ($v = 0, n = 1, a(1) = 1$), `Papers.arxiv_2207_01448.not_forall_isFirstBitAt_popcount_eq_two`, and `Papers.arxiv_2207_01448.not_forall_pos_two_le_popcount` in `Papers/arxiv_2207_01448/Errata.lean`.
- **Amended statements**:
  - `Papers.arxiv_2207_01448.popcount_eq_two_of_isFirstBitAt` (requiring `1 < n`) and `Papers.arxiv_2207_01448.popcount_eq_two_of_isFirstBitAt_of_one_le` (requiring `1 ≤ v`) in `Papers/arxiv_2207_01448/FirstAppearance.lean`.
  - `Papers.arxiv_2207_01448.two_le_popcount_binaryEnotsWolley_of_one_lt` (for `1 < n`) in `Papers/arxiv_2207_01448/Sequence.lean` and the exact range characterization `Papers.arxiv_2207_01448.mem_range_binaryEnotsWolley_iff` (`n = 1 ∨ 2 ≤ n.popcount`) in `Papers/arxiv_2207_01448/Surjectivity.lean`.

### 2. Minor proof-exposition notes

In addition to the boundary-guard clarification above, the following small adjustments were made in the formal proofs without altering any theorem statement:

1. In Lemma 1 (`lemma2`, lines 194–209), the parameter choice $b - a > N$ ($N = 100$) with $b - a < N$ on line 209 is reconciled by taking $b = a + 4$ (yielding $3$ bits $V \in (a, b)$ and at least $2$ choices distinct from $u$, which already suffices to force a smaller candidate for $a(n)$ or $a(n-2)$).
2. In Theorem 4 (`theorem3`) and Lemma 2 (`lemma1`), lines 225–231 claim $PQ(i) > P(i)$ or $PQ(i) > Q(i)$ from *"at least half of the new $1$s in the truth table of $\mathrm{char}_k$ contribute to $PQ_i$"*. Taking $k$ appearing at index $1$ or before $j_0$ shifts the count by a constant, which is accounted for by explicitly bounding the partial-hit terms on $[1, i]$ via $j_0 + M(i) \ge 2 M(i)$ (`Papers.arxiv_2207_01448.mem_range_of_zero_one_infinite`).
3. In Lemma 3 (`lemma2`, line 250), the parity pattern $(1,0), (1,0), (0,1), (0,1)$ is not needed for the proof: knowing that no index $m > i'$ can have both $p, q \in \mathrm{supp}(a(m))$ already forces every first appearance $a(n_B) = 2^B + 2^w$ ($B > R + 1$) to satisfy $w \in \{p, q\}$ and hence $\mathrm{char}_m(n_B) = 0$ (`Papers.arxiv_2207_01448.not_eventually_charFun_eq_one`).

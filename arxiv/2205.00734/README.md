# Deterministic Pushdown Automata Can Compress Some Normal Sequences (`arXiv:2205.00734`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Deterministic pushdown automata can compress some normal sequences*
- **Author(s)**: Olivier Carton, Sylvain Perifel
- **Copyright**: Copyright © 2022 Olivier Carton, Sylvain Perifel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.00734 (`arXiv:2205.00734`); DOI: https://doi.org/10.46298/lmcs-20(3:15)2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, propositions, and theorems of Olivier Carton and Sylvain Perifel, *Deterministic pushdown automata can compress some normal sequences* (`arXiv:2205.00734`, `main.tex`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In particular, we prove that for every integer $k \ge 7$, the infinite sequence
$$x = w_1 \widetilde{w}_1 w_2 \widetilde{w}_2 w_3 \widetilde{w}_3 \cdots$$
over $A = \{0, \dots, k - 1\}$ (where $w_n$ is the lexicographic concatenation of all words of length $n$ over $A$, and $\widetilde{w}_n$ is its reverse) is normal and is compressed by the deterministic one-to-one pushdown transducer $\mathcal{T}_k$ with output alphabet $B = A \uplus \{\triangle, \square\}$ and stack alphabet $Z = A \uplus \{\bot\}$. Both cited background results used in the paper — Theorem 5 of Alvarez–Becher–Ferrari–Yuhjtman (2016) on cyclic occurrences in $w_n$, and normality of $x$ — are proved unconditionally from first principles.

## Module Structure

- `Papers/arxiv_2205_00734.lean`: Top-level export module re-exporting all submodules.
- `Papers/arxiv_2205_00734/Defs.lean`: Words, overlapping occurrences (`occurrences`), normality (`IsNormal`), pushdown transducers (`PushdownTransducer`), determinism (`IsDeterministic`), runs (`FiniteRun`, `InfiniteRun`), injectivity (`IsOneToOne`), compression ratio (`InfiniteRun.compressionRatio`), compressibility (`Compresses`), the transducer $\mathcal{T}_k$ (`transducer`), lexicographic concatenations $w_n$ (`lexWord`), palindrome blocks $w_n \widetilde{w}_n$ (`blockWord`), target sequence $x$ (`targetSeq`), and maximal/unit blocks (`IsBlock`, `IsUnitBlock`, `unitBlockCount`).
- `Papers/arxiv_2205_00734/Rewriting.lean`: Adjacent-pair cancellation `RewriteStep` ($\to$), Noetherianity (`rewriteStep_terminating`, `rewriteStep_no_infinite_chain`) and confluence (`rewriteStep_confluent`) via `Cslib.Foundations.Relation.Confluence` (Newman's lemma), unique irreducible normal forms `reduceWord` ($\widehat{w}$), congruence (`reduceWord_append_congr`), and even-palindrome cancellation (`reduceWord_append_reverse`).
- `Papers/arxiv_2205_00734/Transducer.lean`: Determinism (`transducer_isDeterministic`), exact simulation (`tkStep`, `tkRun`), stack characterization (`transducer_stack_after_word`), explicit left-inverse decoder (`decodeStep`, `decodeWord`) proving injectivity on infinite sequences (`transducer_isOneToOne`), and block end-state analysis (`tkRun_blockWord_state_eq_one`, `transducerInfiniteRun_state_le_next`).
- `Papers/arxiv_2205_00734/OutputBound.lean`: Push/pop matching edges (`traceEdges`), pop-run output accounting (`outputFromPops`, `popRunCount`, `outputFromPops_bound`), and the $|w_n \widetilde{w}_n| - h / 6$ output bound (`transducer_output_blockWord_le`, `transducerInfiniteRun_output_blockWord_le`).
- `Papers/arxiv_2205_00734/LexWords.lean`: Base-$k$ indexing of `lexWord`, unconditional proof of Alvarez–Becher–Ferrari–Yuhjtman (2016) Theorem 5 (`cyclicOccurrences_lexWord_eq_n`, `cyclicOccurrences_lexWord_of_le`), and exact unit-block count (`unitBlockCount_blockWord_nat`, `unitBlockCount_blockWord`).
- `Papers/arxiv_2205_00734/Normality.lean`: Periodic residue counting, prefix discrepancy bounds for `lexWord` and `blockWord`, and unconditional normality of `targetSeq` for all $k \ge 2$ (`isNormal_targetSeq`).
- `Papers/arxiv_2205_00734/Main.lean`: Compression factor inequality for $k \ge 7$ (`compression_factor_lt_one`), Proposition `pro:formal` (`proposition_formal`), Theorem `thm:informal` (`theorem_informal`), and the concrete `k = 7` witness (`witness_k_seven`).

## Correspondence with `main.tex`

| Source Item | Location | Lean Declaration (`namespace Papers.arxiv_2205_00734`) |
| :--- | :--- | :--- |
| Theorem 1 (`thm:informal`) | `main.tex:136–139` | `theorem_informal` |
| Proposition 2 (`pro:formal`) | `main.tex:277–283` | `proposition_formal` |
| Lemma 3 (unlabeled: $\to$ Noetherian & confluent) | `main.tex:324–326` | `rewriteStep_terminating`, `rewriteStep_no_infinite_chain`, `rewriteStep_confluent`, `rewriteStep_convergent` |
| Lemma 4 (`lem:stack`) | `main.tex:359–363` | `transducer_stack_after_word` |
| Lemma 5 (`lem:output`) | `main.tex:424–428` | `transducer_output_blockWord_le`, `transducerInfiniteRun_output_blockWord_le` |
| Lemma 6 (`lem:oddblocks`) | `main.tex:450–456` | `unitBlockCount_blockWord`, `unitBlockCount_blockWord_nat` |

## Upstream Dependencies Reused

- `Cslib.Foundations.Relation.Defs`, `Cslib.Foundations.Relation.Termination`, `Cslib.Foundations.Relation.Confluence`: `Relation.Terminating`, `Relation.LocallyConfluent`, `Relation.Confluent`, `Relation.Convergent`, `Relation.Normal`, Newman's lemma (`Relation.LocallyConfluent.terminating_toConfluent`), unique normal forms (`Relation.Convergent.unique_normal`), and Church–Rosser equivalence (`Relation.confluent_iff_churchRosser`).
- `Cslib.Computability.Automata.Transducers.Transducer`: `Cslib.Automata.Transducer` instance for `PushdownTransducer`.
- `Mathlib`: `Filter.liminf`, `Filter.Tendsto`, `Real.log`, `List.Lex`, `List.IsChain`, `Finset`, `Fintype`, `Nat.card`.

## Implementation Notes

- **Injectivity on infinite sequences**: The transducer $\mathcal{T}_k$ buffers a single pending pop in state `1` until the next input symbol resolves whether the pop run ends (`△a`) or continues (`□`). Consequently, finite prefixes such as `0` and `00` share the same finite output `0`, while the induced map on infinite sequences $A^{\mathbb{N}} \to B^{\mathbb{N}}$ is strictly one-to-one (`transducer_isOneToOne`), inverted by the explicit pushdown decoder `decodeWord` corresponding to $E'$ (`main.tex:240–258`).
- **Control state across block boundaries in `lem:output`**: After reading $w_n \widetilde{w}_n$ ($n \ge 2$), the stack returns to $[\bot]$ (`transducer_stack_after_cumBlockLen`) and the control state is `1` (`tkRun_blockWord_state_eq_one`). Using the potential $\Phi(q) = q.\mathrm{val} \in \{0, 1\}$, we prove `6 * (outLen + q_out) + unitBlockCount v ≤ 6 * (|v| + q_in)` (`tkRun_output_bound_of_reduceWord_nil`). Because $q_{\mathrm{in}} \le q_{\mathrm{out}}$ holds both for standalone runs starting from state `0` and for every block $w_{m+1}\widetilde{w}_{m+1}$ inside the infinite run on $x$ (`transducerInfiniteRun_state_le_next`), Lemma `lem:output` holds verbatim in both settings.
- **Alphabet nontriviality in `Compresses`**: To avoid division by $\log 1 = 0$ in the compression ratio $\rho$, `Compresses` explicitly requires $2 \le \#A$ and $2 \le \#B$.

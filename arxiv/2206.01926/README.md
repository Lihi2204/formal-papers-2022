# Optimal Codeword Construction for DNA-based Finite Automata

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Anupam Chattopadhyay and Arnab Chakrabarti, *"Optimal Codeword Construction for DNA-based Finite Automata"* (`arXiv:2206.01926`), built on `Mathlib` and `Cslib`.

All formalized mathematical definitions, counting bounds, graph reductions, algorithm soundness proofs, optimal codeword verifications, and finite automaton case studies are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *Optimal Codeword Construction for DNA-based Finite Automata*
- **Author(s)**: Anupam Chattopadhyay, Arnab Chakrabarti
- **Copyright**: Copyright © 2022 Anupam Chattopadhyay, Arnab Chakrabarti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.01926 (`arXiv:2206.01926v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

The formalization covers all mathematical definitions, theoretical bounds, graph-theoretic reductions, algorithm termination and correctness proofs, the 40-word optimal `(6, 4)` codeword set from the Appendix, and the concrete finite automaton examples from `main.tex` (`arXiv:2206.01926`). Empirical C++/CPLEX runtime measurements and laboratory/software workflow diagrams (§4.7, §5.2 heuristic/CPLEX timings, and illustrative figures) are outside the scope of mathematical theorem proving, while every theoretical quantity reported in Table 1 and Appendix Table `table:sym40` is verified.

Upstream canonical carriers reused:
- `Cslib.Automata.DA.FinAcc` (`Cslib.Computability.Automata.DA.Basic`) and `DFA` (`Mathlib.Computability.DFA`) for deterministic finite state machines.
- `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`) for the overlap (de Bruijn) digraph and non-palindrome auxiliary digraph $G_A$.
- `SimpleGraph`, `SimpleGraph.IsIndepSet`, `SimpleGraph.IsMaximumIndepSet`, and `SimpleGraph.indepNum` (`Mathlib.Combinatorics.SimpleGraph.Basic`, `Mathlib.Combinatorics.SimpleGraph.Clique`) for the conflict graph $G_{p,l}$ and maximum independent set equivalence.

### Modules

- [`Papers/arxiv_2206_01926.lean`](Papers/arxiv_2206_01926/) — top-level re-export module.
- [`Papers/arxiv_2206_01926/Defs.lean`](Papers/arxiv_2206_01926/Defs.lean) — paired alphabets, DNA nucleotide alphabet `DNABase`, subwords $\mathrm{sub}_l(w)$, pointwise complements $\bar{w}$ and $\mathrm{comp}_l(w)$, Watson-Crick palindromes, `(p, l)`-valid words, `(p, l)`-distinguished languages, Rules 1–4 equivalence, and prefix truncation (§2, §4).
- [`Papers/arxiv_2206_01926/UpperBound.lean`](Papers/arxiv_2206_01926/UpperBound.lean) — exact palindrome and non-palindrome counts, sharp $\lceil l/2 \rceil$ and literal $\lfloor l/2 \rfloor$ upper bounds, `l = 1` emptiness, antitonicity in `p`, Table 1 theoretical upper bounds, `DNAFSMEncoding` bounds, sticky-end injectivity/non-palindromicity/complement-disjointness, and step-by-step restriction-ligation DNA tape simulation (§4.1, §4.6, §5.2).
- [`Papers/arxiv_2206_01926/GraphsAndAlgorithms.lean`](Papers/arxiv_2206_01926/GraphsAndAlgorithms.lean) — overlap and auxiliary digraphs $G_A$, degree bounds, cycle existence, path-word bijection, Stage 1 / Stage 2 complexity bounds, computable terminating Algorithm 1 (`heuristicDistinguishedLanguage`), conflict graph $G_{p,l}$, maximum independent set equivalence, antitonicity of `indepNum` in `p`, and 0-1 MIS ILP equivalence (§4.2–§4.5).
- [`Papers/arxiv_2206_01926/OptimalCodewordsAndExamples.lean`](Papers/arxiv_2206_01926/OptimalCodewordsAndExamples.lean) — kernel verification of the Appendix 40-word `(6, 4)`-distinguished language `sym40`, exact optimality `(conflictGraph dnaPairedAlphabet _).indepNum = 40`, 3-state 39-symbol FSM encoding corollary, Section 3 ends-with-`0` FSM encoding and simulation on `110`, Section 5.1 divisibility-by-5 FSM encoding and verification on `1110`/`1111`, `(2, 2)` tightness, and joint non-vacuity witnesses (§3, §5.1, Appendix).

## Main Formalized Results

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_2206_01926.*`) | Statement summary |
| :--- | :--- | :--- |
| §2 (`main.tex:437`) | `PairedAlphabet`, `PairedAlphabet.even_card`, `DNABase`, `dnaPairedAlphabet` | Paired alphabets, pairing relation properties, even cardinality, Watson-Crick DNA pairing |
| §2 (`main.tex:437-450`) | `subwords`, `compSubwords`, `IsPalindrome`, `IsValidWord`, `isValidWord_iff`, `IsDistinguished` | Subwords, complements, palindromes, `(p, l)`-valid words, and `(p, l)`-distinguished languages |
| §4 (`main.tex:473-483`) | `isDistinguished_iff_rules`, `rule2_implies_rule4` | Equivalence with Rules 1–4 and implication from Rule 2 to Rule 4 |
| §4.1 (`main.tex:488`, §4.4 `main.tex:586`) | `palindromeEquiv`, `card_palindromes`, `card_nonPalindromes` | Exact palindrome count $|\Sigma|^{\lceil l/2 \rceil}$ and non-palindrome count $|\Sigma|^l - |\Sigma|^{\lceil l/2 \rceil}$ |
| §4.1 (`main.tex:488-496`) | `distinguished_card_le_sharp`, `distinguished_card_le_paper_floor`, `isDistinguished_one_eq_empty`, `TightnessConjecture` | Sharp $\lceil l/2 \rceil$ and literal $\lfloor l/2 \rfloor$ upper bounds, $l = 1$ emptiness, and stated tightness conjecture |
| §4.1, §4.6 (`main.tex:498-504, 600-602`) | `DNAFSMEncoding`, `card_symbols_le`, `card_states_le`, `card_transitions_le`, `stickyEnd_injective`, `simulate_encodeTape`, `accepts_iff_terminal_stickyEnd` | FSM symbol/state/transition bounds, sticky-end uniqueness/non-palindromicity/complement-disjointness, and DNA tape simulation soundness |
| §4.2–§4.3 (`main.tex:519-547`) | `overlapDigraph`, `auxDigraph`, `auxDigraph_inDegree_le`, `auxDigraph_outDegree_le`, `auxDigraph_exists_self_loop`, `auxDigraph_dna_four_exists_four_cycle`, `auxSimplePathEquiv`, `auxSimplePath_not_necessarily_valid_witness` | Auxiliary digraph $G_A$ degree bounds ($\le 4$ for DNA), cycles, bijection between simple `(p - l + 1)`-paths and distinct non-palindromic subword words, and Rule-3 counterexample `AACTT` |
| §4.3 (`main.tex:551-583`) | `stage1Loop`, `stage1Loop_invariant`, `removeConflicts`, `removeConflicts_isDistinguished`, `heuristicDistinguishedLanguage`, `heuristicDistinguishedLanguage_isDistinguished` | Provably terminating formalization of Algorithm 1 always returning a `(p, l)`-distinguished language |
| §4.4 (`main.tex:585-587`) | `card_auxVertex_dna`, `card_auxWalks_le`, `stage1_card_and_pairs_le` | Vertex count $4^l - 4^{\lceil l/2 \rceil}$, Stage 1 walk bound $n \cdot |\Sigma|^{p-l} \le |\Sigma|^l \cdot |\Sigma|^{p-l}$, and Stage 2 pair bound $|\Sigma|^l \cdot |\Sigma|^l$ |
| §4.5 (`main.tex:588-599`) | `conflictGraph`, `isIndepSet_conflictGraph_iff`, `indepSetEquivDistinguished`, `isMaximumIndepSet_conflictGraph_iff`, `indepNum_conflictGraph_antitone`, `misILP_optimum_eq_indepNum` | Conflict graph $G_{p,l}$ equivalence with independent sets, antitonicity in $p$ (`main.tex:652`), and 0-1 MIS ILP optimality |
| §5.2 (`main.tex:654-671`) | `table1_upper_bounds_dna`, `sharpUpperBound_antitone_p` | All seven Table 1 theoretical upper bounds and antitonicity in $p$ |
| Appendix, §1, §5.1 (`main.tex:397, 598, 638, 692-712`) | `sym40`, `sym40_isDistinguished_and_card`, `indepNum_conflictGraph_6_4`, `exists_dnaEncoding_3_state_39_symbol` | Verification of the 40 Appendix codewords, exact optimum $\alpha(G_{6,4}) = 40$, and 3-state 39-symbol FSM encoding |
| §3, §5.1 (`main.tex:463-469, 637-649`) | `endsWithZeroFSM`, `sec3Encoding`, `sec3_simulate_110`, `divBy5FSM`, `divBy5FSM_accepts_iff`, `divBy5Encoding`, `divBy5_examples` | Section 3 ends-with-`0` FSM encoding and simulation on `110`, and Section 5.1 divisibility-by-5 FSM encoding and verification on `1110`/`1111` |

## Formalization Notes

1. **Non-palindrome count at odd `l` (§4.1, `main.tex:486-492` vs. §4.4 `main.tex:586` and Table 1 row `(7, 5)` `main.tex:663`, `arXiv:2206.01926`)**:
   Under the paper's definition of a palindrome (`main.tex:437`: $a_i = \bar{a}_{l - i + 1}$ for all $1 \le i \le \lfloor l/2 \rfloor$), when $l$ is odd the middle letter $a_{(l+1)/2}$ is unconstrained. Hence there are $|\Sigma|^{\lceil l/2 \rceil}$ palindromes and $|\Sigma|^l - |\Sigma|^{\lceil l/2 \rceil}$ non-palindromes (`card_nonPalindromes`), matching `main.tex:586` ($n = 4^l - 4^{\lceil l/2 \rceil}$) and Table 1 row `(p = 7, l = 5)` ($(4^5 - 4^3)/(2 \cdot 3) = 160$). In §4.1 (`main.tex:488`), the equality is written with $\lfloor l/2 \rfloor$, which strictly overcounts non-palindromes for odd $l$ (`nonPalindromes_card_lt_floor_formula_of_odd`, and concretely `nonPalindromes_dna_five_counterexample`: at $l = 5$ on $\{A, C, G, T\}$, there are $960$ non-palindromes rather than $4^5 - 4^2 = 1008$). Because $\lfloor l/2 \rfloor \le \lceil l/2 \rceil$, both the sharp upper bound with $\lceil l/2 \rceil$ (`distinguished_card_le_sharp`) and the paper's literal upper-bound inequality with $\lfloor l/2 \rfloor$ (`distinguished_card_le_paper_floor`) hold; moreover, at $l = 1$ the sharp bound equals $0$ and is tight (`isDistinguished_one_eq_empty`).

2. **Sign typo in the transition count bound (§4.1, `main.tex:503`, `arXiv:2206.01926`)**:
   Following equations (1)–(2) ($|\Gamma| \le |L_{p,l}| - 1$ and $|S| \le p - l + 1$), `main.tex:503` writes the transition bound as $(|L_{p,l}| - 1)(l - p + 1)$ instead of $(|L_{p,l}| - 1)(p - l + 1)$. For $p = 6, l = 4, |L_{6,4}| = 40$, the literal expression evaluates to $-39 < 0 < 117$ (`transition_bound_literal_typo_counterexample`). The repaired bound `|S × Γ| ≤ (|L| - 1) * (p - l + 1)` is proved in `DNAFSMEncoding.card_transitions_le`.

3. **Swapped state counts in Table 1 rows `(8, 4)` and `(8, 6)` (§5.2, `main.tex:664-665`, `arXiv:2206.01926`)**:
   Table 1 prints `State Count = 3` for $(p, l) = (8, 4)$ and `State Count = 5` for $(p, l) = (8, 6)$, whereas $S_{\max} = p - l + 1$ equals $5$ for $(8, 4)$ (consistent with §5.1 `main.tex:638` and Table 1's upper bound $240 / (2 \cdot 5) = 24$) and $3$ for $(8, 6)$ (consistent with Table 1's upper bound $4032 / (2 \cdot 3) = 672$). Both corrected state counts and upper bounds are verified in `table1_state_count_swap_note`.

4. **Algorithm 1 simple-path and self-conflict handling (§4.3, `main.tex:547, 551-583`, `arXiv:2206.01926`)**:
   In Algorithm 1, line `main.tex:566` tests `length(P) = p` (meaning the reconstructed word `word(G_A, P)` has length $p$, i.e., $P$ visits $p - l + 1$ distinct vertices of $G_A$), and `main.tex:547, 583` note that a Stage 1 word may still contain an internal complementary subword pair (exemplified by `auxSimplePath_not_necessarily_valid_witness`). Accordingly, `greedyExtendPath` enforces vertex-distinct simple paths of `p - l + 1` vertices and `removeConflicts` removes self-conflicting words (self-loops in $G_c$) before iterative max-degree vertex deletion, ensuring unconditional soundness (`heuristicDistinguishedLanguage_isDistinguished`).

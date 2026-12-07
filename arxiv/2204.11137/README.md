# Evaluating Regular Path Queries under the All-Shortest Paths Semantics (`arXiv:2204.11137`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Evaluating regular path queries under the all-shortest paths semantics*
- **Author(s)**: Domagoj Vrgoč
- **Copyright**: Copyright © 2022 Domagoj Vrgoč
- **Source**: https://arxiv.org/abs/2204.11137 (`arXiv:2204.11137v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, algorithms (Algorithms 1–5), theorems (Theorems 2, 4, and 5), Corollary 3, Example 1 / Figure 1, the multi-accepting-state `bestDist` lifting, and the two-way RPQ (2RPQ) extension from Domagoj Vrgoč, *"Evaluating regular path queries under the all-shortest paths semantics"* (`arXiv:2204.11137`). Every result is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2204_11137`.

Upstream `Mathlib` and `Cslib` carriers are reused directly throughout:
- Unlabelled directed graphs bridge to `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`).
- Edge-labelled graphs (graph databases) bridge to `Cslib.LTS` (`Cslib.Foundations.Semantics.LTS.Basic`, including `LTS.MTr`).
- Regular expressions reuse `RegularExpression` (`Mathlib.Computability.RegularExpressions`), and finite automata bridge to both `NFA`/`NFA.Path` (`Mathlib.Computability.NFA`), `DFA` (`Mathlib.Computability.DFA`), and `Cslib.Automata.NA.FinAcc` (`Cslib.Computability.Automata.NA.Basic`), using `Cslib.Language.IsRegular.regex` (`Cslib.Computability.Languages.RegularLanguage`) to convert arbitrary regular expressions into finite deterministic (hence unambiguous) automata.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2204_11137.lean](Papers/arxiv_2204_11137/) | Umbrella module re-exporting all submodules. |
| [Defs.lean](Papers/arxiv_2204_11137/Defs.lean) | `AdjGraph`/`Digraph`, `GPath`, `GraphDB`/`Cslib.LTS`, `LPath`/`LPathSeq`, `RPQ`/`rpqEval`, `FinNFA` (with `toMathlibNFA`, `toCslibNA`, `exists_finDFA_of_regex`), and `productGraph` with `productPathEquiv` and unambiguity uniqueness. |
| [UnlabelledBFS.lean](Papers/arxiv_2204_11137/UnlabelledBFS.lean) | Concrete FIFO-queue BFS DAG builder (`bfsRun`), `≤ 3\|V\| + \|E\| + 1` step bound, early-output finalization (`bfs_early_output_final`), and Algorithm 1 (`alg1_correct`). |
| [UnlabelledEnum.lean](Papers/arxiv_2204_11137/UnlabelledEnum.lean) | Atomic `O(1)`-per-step smart-backtracking DFS enumerator (`enumStep`, `enumTrace`), Theorem 2 (`theorem_enum_all_shortest_paths`), and Corollary 3 (`corollary_output_linear_delay`). |
| [LabelledBFS.lean](Papers/arxiv_2204_11137/LabelledBFS.lean) | Edge-labelled FIFO-queue BFS DAG builder (`lBfsRun`), FIFO depth monotonicity (`lBfsRun_reachedList_mono`), single-path labelled BFS (`lSingleBfs_correct`), and low-memory counting BFS (`lCountBfsRun_eq_proj`). |
| [LabelledEnum.lean](Papers/arxiv_2204_11137/LabelledEnum.lean) | Edge-labelled smart-backtracking DFS enumerator (`lEnumStep`, `lSmartEnum_full_run`) and exact shortest-path counting (`lBfsRun_numPaths_eq_length`, `lCountBfsRun_correct`). |
| [RPQEval.lean](Papers/arxiv_2204_11137/RPQEval.lean) | Algorithm 3 (`alg3_correct`), `bestDist` dictionary pass (`filterMinAccept_spec`), Algorithm 4 & Theorem 4 (`theorem_rpq_all_shortest_correct`, `theorem_rpq_all_shortest_multi_accept`), Theorem 5 (`theorem_rpq_complexity_unambiguous`, `theorem_rpq_complexity_deterministic`, `theorem_rpq_complexity_any_regex`), and Algorithm 5 (`alg5_correct`, `alg5_multi_accept_correct`). |
| [TwoWayRPQ.lean](Papers/arxiv_2204_11137/TwoWayRPQ.lean) | Two-way graph completion `twoWayGraph` (`\|E^±\| = 2\|E\|`) and 2RPQ evaluation (`theorem_2rpq_all_shortest`). |
| [ExamplesAndSharpness.lean](Papers/arxiv_2204_11137/ExamplesAndSharpness.lean) | Example 1 / Figure 1 (`example1_fig1_distances_and_dag`), non-degenerate joint witness (`rpq_headline_witness`), sharpness of Theorem 4's hypotheses, single-accepting ε-free NFA expressiveness gap, and exponential regex-to-UFA state lower bound (`regex_to_unambiguous_nfa_exp_blowup`). |

## Mapping from Source Paper to Lean Declarations

| Source Item (`main.tex` in `arXiv:2204.11137`) | Lean Declaration(s) in `Papers.arxiv_2204_11137` |
| :--- | :--- |
| §2 Directed graphs & shortest paths (`main.tex:135`) | `AdjGraph`, `GPath`, `GReachable`, `HasShortestGDist`, `IsShortestGPath`, `IsShortestGPathNodes` |
| §2 Graph databases, path labels & RPQ semantics `⟦q⟧_G` (`main.tex:139-152`) | `GraphDB`, `GraphDB.toLTS`, `LPath`, `LPathSeq`, `RPQ`, `rpqEval`, `mem_rpqEval_iff_exists_mtr` |
| §2 Algorithm 1 (`alg:bfs`, `main.tex:157-181`) | `SingleBfsState`, `singleBfsRun`, `reconstructSinglePath`, `alg1_correct` |
| §3 Algorithm 2 (`alg:plain`, `main.tex:209-242`) & early output (`main.tex:220-222, 247, 318`) | `bfsRun`, `bfs_early_output_final`, `enumStep`, `alg2AllShortestPaths` |
| §3 Example 1 & Figure 1 (`main.tex:250-305`) | `fig1Graph`, `example1_fig1_distances_and_dag` |
| §3 Theorem 2 (`theo:enum`, Folklore, `main.tex:309-314`) | `theorem_enum_all_shortest_paths` |
| §3 Corollary 3 (`main.tex:324-329`) | `corollary_output_linear_delay` |
| §4.1 Product graph `G_×` (`main.tex:350`) | `FinNFA`, `productGraph`, `productGraph_tr_iff`, `productGraph_edgeCount_le`, `productPathEquiv` |
| §4.1 Algorithm 3 (`alg:search`, `main.tex:353-383`, `451`) | `alg3State`, `alg3Witness`, `alg3_correct`, `alg3State_steps_le`, `alg3State_steps_le_of_deterministic` |
| §4.2 Algorithm 4 (`alg:paths`, `main.tex:385-423`) & Theorem 4 (`theo:corr`, `main.tex:443-448`) | `alg4SinglePaths`, `theorem_rpq_all_shortest_correct`, `ambiguous_nfa_repeats_path`, `multi_accept_unmodified_emits_nonshortest` |
| §4.2 Multi-accepting-state `bestDist` lifting (`main.tex:454`) | `filterMinAccept`, `filterMinAccept_spec`, `alg4MultiPaths`, `theorem_rpq_all_shortest_multi_accept` |
| §4.2 Theorem 5 (`main.tex:458-461`) | `theorem_rpq_complexity_unambiguous`, `theorem_rpq_complexity_deterministic`, `theorem_rpq_complexity_any_regex` |
| §4.3 Algorithm 5 (`alg:count`, `main.tex:478-516`) | `alg5State`, `alg5SingleCount`, `alg5_correct`, `alg5MultiCount`, `alg5_multi_accept_correct` |
| §4.3 Two-way RPQs (2RPQ, `main.tex:516`) | `twoWayGraph`, `twoWayGraph_tr_inl`, `twoWayGraph_tr_inr`, `twoWayGraph_edgeCount`, `theorem_2rpq_all_shortest` |

## Formalization Notes

During formalization of `arXiv:2204.11137`, the following mathematical subtleties and minor presentation clarifications were recorded and backed by machine-checked Lean 4 theorems under standard Lean axioms:

1. **Single-accepting ε-free NFA expressiveness (`main.tex:350, 443-454`).** Section 4.1 (`main.tex:350`) assumes that the automaton for `regex` is ε-free with a single initial state `q₀` and a single accepting state `q_F`. No ε-free automaton with a single initial state and a single accepting state recognizes `L(ε + a) = {ε, a}` (accepting `ε` forces `q₀ = q_F`, so accepting `a` creates a self-loop on `q_F` and forces `aa` into the language). This is proved in `Papers.arxiv_2204_11137.no_single_accept_nfa_for_epsilon_or_char`. Accordingly, we formalize both the literal single-accepting-state Theorem 4 (`theorem_rpq_all_shortest_correct`) and the multi-accepting-state `bestDist` lifting described in `main.tex:454` (`theorem_rpq_all_shortest_multi_accept`), which handles every `RegularExpression` via determinization (`FinNFA.exists_finDFA_of_regex`).
2. **Interpretation of `|q|` in Theorem 5 (`main.tex:458-461`).** Section 4.2 (`main.tex:456-461`) derives Theorem 5 directly from running Algorithm 4 on `G_×` and applying Theorem 4, stating running time `O(|q| × (|V| + |E|) + |O|)` and `O(|q| × |G|)` preprocessing. As noted on `main.tex:451`, converting an arbitrary regular expression into an unambiguous automaton can incur an exponential blow-up in the number of states. We formalize this separation via the explicit regular expression family `disjComplRegex n` over `Bool` of AST size `≤ 10 n² + 1` (`regexSize_disjComplRegex_le`) for which every finite unambiguous ε-free NFA requires at least `2ⁿ - 1` states (`Papers.arxiv_2204_11137.regex_to_unambiguous_nfa_exp_blowup`, proved via matrix rank over `ℚ` and Boolean-lattice Möbius inversion). Theorem 5 is therefore formalized in three complementary forms: combined complexity parameterized by an unambiguous automaton `A` of size `|A| = |Q| + |δ|` (`theorem_rpq_complexity_unambiguous`), a sharper alphabet-independent bound `O(|Q|(|V|+|E|)+|O|)` for deterministic automata (`theorem_rpq_complexity_deterministic`), and data complexity `O_q(|V|+|E|)` preprocessing with output-linear delay for arbitrary `RegularExpression`s (`theorem_rpq_complexity_any_regex`).
3. **Parallel edges with distinct labels in `G_×` (`main.tex:139-147, 350, 385-423`).** Because a graph database allows parallel edges `(u, a, w)` and `(u, b, w)` with `a ≠ b`, the edge-labelled BFS predecessor lists in `LabelledBFS.lean` record `(label, predecessor)` pairs so that distinct parallel shortest paths are faithfully distinguished and enumerated without collapsing them to their vertex sequence (witnessed concretely in `rpq_headline_witness`).
4. **Pseudocode transcription details (`main.tex:225-237, 361, 373, 406-418, 498-509`).** In Algorithms 2, 4, and 5, the two consecutive `\If` blocks for unvisited vs. visited neighbours represent mutually exclusive branches (`\If ... \ElseIf`), matching the prose on `main.tex:247`; in Algorithm 3, line 5 (`start ← (n, q₀, ⊥)`) and line 16 (`next = (n', q', n)`) correspond to starting at `(v, q₀, ⊥)` and storing the predecessor pointer as explained on `main.tex:383`. All five algorithms are formalized in accordance with the intended semantics described in the text.
5. **Sharpness of Theorem 4's hypotheses (`main.tex:441-448, 454`).** Both hypotheses of Theorem 4 are verified to be tight: dropping unambiguity causes Algorithm 4 to repeat a projected shortest path (`ambiguous_nfa_repeats_path`), and dropping the single-accepting-state restriction without the `bestDist` filter causes Algorithm 4 to emit a non-shortest path (`multi_accept_unmodified_emits_nonshortest`).

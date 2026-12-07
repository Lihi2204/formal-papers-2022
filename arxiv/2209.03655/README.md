# Formalization of *Practical Aspects of Membership Problem of Watson-Crick Context-free Grammars*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Practical Aspects of Membership Problem of Watson-Crick Context-free Grammars*
- **Author(s)**: Jan Hammer, Zbyněk Křivka
- **Copyright**: Copyright © 2022 Jan Hammer, Zbyněk Křivka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.03655 (`arXiv:2209.03655v1`); DOI: https://doi.org/10.4204/EPTCS.367.7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical definitions, algorithms, soundness/completeness/termination theorems, complexity bounds, pruning and node-precedence heuristics, and Appendix B grammar characterizations of Hammer and Křivka (`arXiv:2209.03655`, NCMA 2022) in Lean 4 (`v4.36.0`) under standard Lean axioms.

- **Formalized mathematical content**:
  - Section 2 (`main.tex:66-79`): double-stranded strings, Watson-Crick domains `[(T/T)_ρ]*`, Watson-Crick context-free grammars (`WKCFG`), ordinary CFG embedding, and `λ`-freeness.
  - Section 3 & Appendix A (`main.tex:80-115, 456-489`): Watson-Crick Chomsky normal form (`WKCNFGrammar`), `WK-CYK` and `ComputeSet` (all three branches / seven split families), Remark 1 tight `β`-range equivalence and strict iteration reduction, soundness, completeness, decidability, and Remark 2 `O(n^6)` / `O(n^6 · R)` complexity bounds.
  - Section 4 & Section 5 (`main.tex:117-257`): normalized/merged WK-words, leftmost merged derivation equivalence, all five dead-end pruning heuristics (SL, TL, WS, RL, RE) with soundness proofs, Section 5 pre-calculated rule-length increment identity, Section 6.2 subsumption/backup relations, termination finiteness for `λ`-free grammars (and a `λ`-rule non-finiteness counterexample), all 12 node precedence heuristics (`NONE`, `NTA`, `WNTA`, `TM1`–`TM3`, and combinations), `WNTA` admissibility, visited-set priority-queue state-space search soundness/completeness/termination, BFS shortest-derivation optimality, and Section 4.4 `O(b^d)` tree-size bound.
  - Section 6.3 & Appendix B (`main.tex:336-338, 490-694`): exact language characterizations for all 20 benchmark grammars `G₁`–`G₂₀`, immediate RE pruning proofs for Grammars 3 and 4, verification of the paper's Grammar 18 examples, and verified counterexamples plus sharp characterizations for four minor Appendix B language-formula discrepancies (Grammars 5, 16, 17, and 19).
- **Non-formalized experimental content**: Section 6 (`main.tex:259-435`) primarily reports empirical wall-clock runtime measurements and benchmark plots from the authors' Python prototype; those empirical timing charts are outside formal proof scope, while every mathematical claim in Section 6 (subsumption/backup in §6.2 and immediate RE pruning for Grammars 3 and 4 in §6.3) is formally proved.

## Upstream Libraries Reused

- `Mathlib.Computability.ContextFreeGrammar`: `ContextFreeGrammar`, `ContextFreeRule`, `Symbol`, `Language`.
- `Mathlib.Computability.RegularExpressions`: `RegularExpression`, `RegularExpression.matches'`, `RegularExpression.rmatch` (used for the RE pruning heuristic in `Pruning.lean` and the Grammar 10 encoding in `Grammars6to10.lean`).
- `CslibFrontier.Foundations.Computability.ContextFreeGrammar`: `ContextFreeGrammar.Derives.append`, `ContextFreeGrammar.Derives.append_split`, `ContextFreeGrammar.derives_map_terminal_iff`, `ContextFreeGrammar.produces_nonterminal_iff`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2209_03655.lean`](Papers/arxiv_2209_03655/) | Top-level re-export umbrella for `Papers.arxiv_2209_03655`. |
| [`Defs.lean`](Papers/arxiv_2209_03655/Defs.lean) | Double-stranded strings, Watson-Crick domains, `WKCFG`, CFG embedding, normalization/merging, and leftmost merged reachability (`main.tex:66-79, 126, 145-158`). |
| [`WKCYK.lean`](Papers/arxiv_2209_03655/WKCYK.lean) | `WKCNFGrammar`, `computeSet`, `wkCYK`, `wkCYKOriginal`, Remark 1 tight `β`-range equivalence, soundness, completeness, and decidability (`main.tex:78-115, 456-489`). |
| [`WKCYKBounds.lean`](Papers/arxiv_2209_03655/WKCYKBounds.lean) | Remark 1 strict iteration reduction, Remark 2 `O(n^6)` / `O(n^6 · R)` operation bounds, and non-vacuity witness (`main.tex:93-115`). |
| [`Pruning.lean`](Papers/arxiv_2209_03655/Pruning.lean) | Pruning heuristics SL, TL, WS, RL, RE, soundness, Section 5 rule-length increment identity, Section 6.2 subsumption/backup, `λ`-free finiteness, and `λ`-rule non-finiteness (`main.tex:160-208, 252-254, 318`). |
| [`StateSpaceSearch.lean`](Papers/arxiv_2209_03655/StateSpaceSearch.lean) | All 12 node precedence heuristics, `WNTA` admissibility, priority-queue state-space search soundness/completeness/termination, BFS shortest-derivation optimality, `O(b^d)` bound, and witness (`main.tex:117-159, 209-256`). |
| [`Grammars1to5.lean`](Papers/arxiv_2209_03655/Grammars1to5.lean) | Reusable `derivesDS_induction` toolkit, Grammars 1–5, Section 6.3 RE pruning for Grammars 3–4, and Grammar 5 formalization-note witness (`main.tex:336-338, 495-545`). |
| [`Grammars6to10.lean`](Papers/arxiv_2209_03655/Grammars6to10.lean) | Grammars 6–10, including balanced-parentheses soundness and `RegularExpression Bool` embedding for Grammar 10 (`main.tex:547-596`). |
| [`Grammars11to15.lean`](Papers/arxiv_2209_03655/Grammars11to15.lean) | Grammars 11–15, including shared DS-string characterizations for `grammar13CFG` and `grammar14CFG` (`main.tex:598-649`). |
| [`Grammars16to17.lean`](Papers/arxiv_2209_03655/Grammars16to17.lean) | Grammars 16–17 and formalization-note witnesses for Grammars 16 and 17 (`main.tex:651-669`). |
| [`Grammars18to20.lean`](Papers/arxiv_2209_03655/Grammars18to20.lean) | Grammars 18–20, Grammar 18 paper examples, and formalization-note witnesses for Grammar 19 (`main.tex:671-694`). |

## Main Results Index

| Source (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2209_03655.*`) |
| :--- | :--- |
| §2 (`66-79`) | `DSString`, `inWKDomain`, `inWKDomain_iff_exists_pairs`, `WKCFG`, `WKCFG.language`, `WKCFG.ofCFG_language`, `WKCFG.IsLambdaFree` |
| §3 & App. A (`80-115, 456-489`) | `WKCNFGrammar`, `computeSet`, `wkCYK`, `wkCYKOriginal`, `beta_valid_range_iff`, `wkCYKOriginal_eq_wkCYK`, `mem_wkCYKTable_iff`, `wkCYK_eq_true_iff`, `instDecidableMemWKCNFLanguage` |
| §3 Remarks 1–2 (`93-115`) | `tightOuterIters_lt_original`, `computeSetSplitCount_le`, `setsConstructionCallCount_le`, `wkCYKMainRuleChecks_le`, `wkCYK_nonvacuity_witness` |
| §4.1 (`117-159`) | `WKCFG.normalizeWK`, `WKCFG.paper_merge_example`, `WKCFG.derivesLeftmost_iff_derives_of_terminal`, `WKCFG.mem_language_iff_exists_leftmostMerged_accepting`, `bfsFindDepth_eq_some_iff` |
| §4.2 & §5 (`160-208, 252-254`) | `passesSL_of_derives_accepting`, `passesTL_of_derives_accepting`, `passesWS_of_derives_accepting`, `passesRL_of_derives_accepting`, `passesRE_of_derives_accepting`, `passesAllPruning_of_derives_accepting`, `paper_re_example`, `tlBound_produces_eq_add_ruleDelta` |
| §4.2 Termination (`184-186`) | `one_le_minTermLen_of_isLambdaFree`, `finite_normalized_passesTL_of_isLambdaFree`, `infinite_reachable_passesTL_with_lambda_rule` |
| §4.3 & §5 (`209-231, 255-256`) | `NodeHeuristic`, `card_nodeHeuristic`, `minRuleDist`, `wntaScore_le_derivesIn`, `nta_le_wnta`, `evalNodeHeuristic`, `stateSpaceSearch_sound`, `stateSpaceSearch_complete_of_finite_pruned`, `stateSpaceSearch_iff_mem_language_of_isLambdaFree`, `stateSpaceSearch_nonvacuity_witness` |
| §4.4 (`234-237`) | `branchingFactor`, `leftmostSuccessors_length_le_branchingFactor`, `bfsTreeLayer_length_le_pow` |
| §6.2 (`318`) | `passesWS_of_passesRE`, `not_passesTL_of_not_passesSL_and_ge`, `exists_passesTL_and_not_passesSL` |
| §6.3 (`336-338`) | `grammar3_re_prunes_non_abc_suffix`, `grammar4_re_prunes_non_a_suffix` |
| App. B G1–G5 (`495-545`) | `grammar1_language`, `grammar2_language`, `grammar3_language`, `grammar4_language`, `grammar5_language`, `grammar5_not_mem_nil` |
| App. B G6–G10 (`547-596`) | `grammar6_language`, `grammar7_language`, `grammar8_language`, `grammar9_language`, `grammar10_balanced_parens`, `encodeRegex10_mem_grammar10` |
| App. B G11–G15 (`598-649`) | `grammar11_language`, `grammar12_language`, `grammar13_language`, `grammar14_language`, `grammar15_language` |
| App. B G16–G20 (`651-694`) | `grammar16_language`, `grammar16_not_mem_nil`, `grammar17_language`, `grammar17_not_mem_nil`, `grammar18_language`, `grammar18_paper_examples`, `grammar19_language`, `grammar19_counterexamples`, `grammar20_language` |

## Formalization Notes

During formal verification of the 20 benchmark grammars in Appendix B of `arXiv:2209.03655`, four minor discrepancies were found between the grammar rules printed in Appendix B and the accompanying closed-form language descriptions. In each case, the grammar rules are formalized verbatim as written in `main.tex`, the discrepancy is witnessed by a compiling theorem under standard Lean axioms, and the exact language generated by the printed rules is proved in full:

1. **Appendix B, Grammar 5 (`main.tex:542`, `arXiv:2209.03655`)**: The printed language description reads `({a,t,c,g}*{ctg}{a,t,c,g}*)*`, whose outer Kleene star includes the empty string `λ`. However, every rule starting from `S` emits a non-empty nucleobase pair, so `λ ∉ L(G₅)` (`Papers.arxiv_2209_03655.grammar5_not_mem_nil`). The exact language generated by the printed rules is `{a,t,c,g}*{ctg}{a,t,c,g}*` (strings over `{a,t,c,g}` containing the substring `ctg`), proved in `Papers.arxiv_2209_03655.grammar5_language`.
2. **Appendix B, Grammar 16 (`main.tex:656`, `arXiv:2209.03655`)**: The printed language description reads `aⁿ bᵐ aⁿ where 2n ≤ m ≤ 3n`, omitting the lower bound `n ≥ 1` (so `n = m = 0` would permit `λ`). Because every rule from `S` produces at least two `a`'s on the upper strand, `λ ∉ L(G₁₆)` (`Papers.arxiv_2209_03655.grammar16_not_mem_nil`). The exact language generated by the printed rules is `{ aⁿ bᵐ aⁿ | n ≥ 1 ∧ 2n ≤ m ≤ 3n }`, proved in `Papers.arxiv_2209_03655.grammar16_language`.
3. **Appendix B, Grammar 17 (`main.tex:666`, `arXiv:2209.03655`)**: The printed language description states the full Dyck language `{ w | |w|_a = |w|_b ∧ ∀ v <+: w, |v|_a ≥ |v|_b }`, which includes `λ`. Because Grammar 17 contains no `λ`-rules and every `S`-derivation emits at least one upper-strand `'a'`, `λ ∉ L(G₁₇)` (`Papers.arxiv_2209_03655.grammar17_not_mem_nil`). The exact language generated by the printed rules is the non-empty Dyck language over `{a, b}`, proved in `Papers.arxiv_2209_03655.grammar17_language`.
4. **Appendix B, Grammar 19 (`main.tex:684`, `arXiv:2209.03655`)**: Grammar 19 reuses the rules of Grammar 13 (`aⁿ cⁿ bⁿ`) with the expanded complementarity relation `ρ₁₉ = id ∪ {(a,b), (b,a), (a,c), (c,a)}`, and the text states the accepted language as `aⁿ bᵐ cⁿ where n, m ≥ 1`. Under the printed Grammar 13 rules, upper-strand words always have the order `aⁱ cʲ bⁱ` with `i ≥ 1` and `j ≥ 0` (since `A → (λ, c) B (λ, b)` allows zero upper-strand `c`'s). Consequently, `"abc" ∉ L(G₁₉)`, while `"acb" ∈ L(G₁₉)` and `"ab" ∈ L(G₁₉)` (`Papers.arxiv_2209_03655.grammar19_counterexamples`). The exact language generated by the printed rules with `ρ₁₉` is `{ aⁿ cᵐ bⁿ | n ≥ 1, m ≥ 0 }`, proved in `Papers.arxiv_2209_03655.grammar19_language`.

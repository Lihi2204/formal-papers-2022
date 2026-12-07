# State Complexity of Chromatic Memory in Infinite-Duration Games

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Kozachinskiy, *"State Complexity of Chromatic Memory in Infinite-Duration Games"* (`arXiv:2201.09297`), proved completely and unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *State Complexity of Chromatic Memory in Infinite-Duration Games*
- **Author(s)**: Alexander Kozachinskiy
- **Copyright**: Copyright © 2022 Alexander Kozachinskiy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.09297 (`arXiv:2201.09297v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary of Formalized Results

All definitions, lemmas, theorems, and corollaries in `main.tex` are formalized inside `namespace Papers.arxiv_2201_09297`, reusing `Cslib.Automata.DA`, `Cslib.FLTS`, `Cslib.ωSequence`, and `Mathlib`:

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2201_09297.*`) | Module |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:189-191`) | `ColoredEdge`, `Arena`, `FinitePath`, `InfPath`, `Strategy`, `MemoryStructure` | `Defs.lean` |
| Section 2.3 total preorder (`main.tex:228`) | `isPreorder_atLeastAsGoodFrom`, `total_atLeastAsGoodFrom` | `Defs.lean` |
| Section 1.2 observation (`main.tex:129`) | `two_state_automaton_not_distinguish_example` | `LowerBound.lean` |
| Theorem 1 (`thm:first_upper`, `main.tex:258-261`) | `exists_chromatic_strategy_subset_colors` | `UpperBound.lean` |
| Corollary 2 (`col:condition`, `main.tex:265-268`) | `exists_chromatic_strategy_winning` | `UpperBound.lean` |
| Theorem 3 (`thm:second_upper`, `main.tex:304-308`) | `exists_chromatic_strategy_preorder_subset` | `UpperBound.lean` |
| Corollary 4 (`col:pref`, `main.tex:310-313`) | `exists_chromatic_strategy_atLeastAsGood` | `UpperBound.lean` |
| Theorem 5 (`thm:lower_bound`, `main.tex:350-353`) | `lowerArena_chromatic_state_lower_bound`, `exists_arena_chromatic_state_lower_bound` | `LowerBound.lean` |
| Definition 2 (`main.tex:499-500`) | `XY`, `suffixAfterNthX`, `suffixYCountMod` | `LowerBound.lean` |
| Lemma 6 (`lemma:paths`, `main.tex:503-510`) | `lowerArena_exists_path_zwz`, `lowerArena_path_zwz_spec` | `LowerBound.lean` |
| Corollary 7 (`cor:prefix`, `main.tex:528-531`) | `lowerStrategy_prefix_c_imp_zero`, `lowerStrategy_prefix_d_imp_ne_zero` | `LowerBound.lean` |
| Definition 3 (`main.tex:542-545`) | `lowerWord` | `LowerBound.lean` |
| Lemma 8 (`lemma:different`, `main.tex:547-550`) | `lowerWord_chromatic_states_ne` | `LowerBound.lean` |
| Lemma 9 (`lemma:word`, `main.tex:554-557`) | `lowerWord_exists_separating_suffix` | `LowerBound.lean` |

## Module Structure

- `Papers/arxiv_2201_09297/Defs.lean`: Finite edge-colored arenas, finite and infinite paths, Player 0 strategies, winning conditions, preference relations, memory structures (`Cslib.Automata.DA`), chromatic memory, universe-polymorphic state-count characterizations, finite-set maxima under total preorders, and Kőnig's lemma for finite arenas.
- `Papers/arxiv_2201_09297/UpperBound.lean`: Proofs of the `(q + 1)^n` chromatic memory upper bound for winning conditions (Section 4) and the `(qn + 1)^n` chromatic memory upper bound for preference relations (Section 5).
- `Papers/arxiv_2201_09297/LowerBound.lean`: The `(n + 3)`-node five-color arena, `q`-state counter strategy, suffix counting lemmas, separating word construction, and the `q^n` chromatic state complexity lower bound (Section 6), plus the Section 1.2 two-state automaton observation.
- `Papers/arxiv_2201_09297/Witnesses.lean`: Concrete non-degenerate joint-hypothesis witnesses for Theorems 1, 3, and 5 and Corollaries 2 and 4 on the five-node two-player arena `lowerArena 2`.
- `Papers/arxiv_2201_09297.lean`: Package entrypoint re-exporting all modules.

## Conventions & Generality

- In Theorems 1, 3, and 5 and Corollaries 2 and 4, the source states `n, q ∈ ℤ⁺`. Our formalized upper bounds hold for all `n, q : ℕ` (with `q ≥ 1` automatically implied by the existence of a `q`-state strategy), and Theorem 5 holds for all `n : ℕ` and `0 < q` (with `eq_resetEdge_iff_source_target` verifying that for `0 < n` the reset transition `(v₀, x, vₙ)` is the unique edge from `v₀` to `vₙ`).
- Memory structures are represented directly as `Cslib.Automata.DA M A.edges` over the arena's edge set, and infinite color sequences as `Cslib.ωSequence C`. The predicates `Strategy.IsStateStrategy` and `Strategy.IsChromaticStateStrategy` use `Fin q` as canonical state carrier, with universe-polymorphic equivalences `Strategy.isStateStrategy_iff` and `Strategy.isChromaticStateStrategy_iff` showing exact equivalence to finite state types in any universe.

# Optima and Simplicity in Nature (`arXiv:2210.02564v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kamaludin Dingle, *"Optima and Simplicity in Nature"* (`arXiv:2210.02564v1`,
`arXiv:2210.02564`, `math.OC`, 2022), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Optima and Simplicity in Nature*
- **Author(s)**: Kamaludin Dingle
- **Copyright**: Copyright © 2022 Kamaludin Dingle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.02564 (`arXiv:2210.02564`, `arXiv:2210.02564v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable mathematical definition, construction, complexity bound, example, and null-model
probability derivation in the compiled preprint (`PhysicsOptimaSimplicity.tex`) is proved inside
`namespace Papers.arxiv_2210_02564` under standard Lean axioms, using prefix-free Kolmogorov
complexity carriers (`Computability.univPrefixMachine`, `Computability.prefixComplexityCond`,
`Computability.prefixComplexity`, `Computability.prefixComplexityGivenNat`) and discrete uniform
probability measures (`ProbabilityTheory.uniformOn`). All declarations require zero external
megatheorems and zero unproven hypotheses.

## Section-to-Module Mapping

| Paper Section & Content | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| **Section 2**: Universal prefix Kolmogorov complexity $K_U(x)$ (Eq. (1)) and machine invariance | `Papers/arxiv_2210_02564/RankComplexityBounds.lean` | `IsUniversalPrefixMachine`, `machineComplexityCond`, `machineComplexity`, `abs_sub_machineComplexityCond_le` |
| **Section 2 & 3**: Finite configuration sets $\mathcal{X}$, canonical shortlex enumeration, and list/set complexities $K(\mathcal{X} \mid n)$, $K(\mathcal{X})$ | `Papers/arxiv_2210_02564/ListEncodings.lean` | `encodeWordList`, `decodeWordList`, `encodeList`, `decodeList`, `canonicalWordEnum`, `wordListComplexityGivenNat`, `finsetWordComplexityGivenNat`, `prefixComplexityNatGivenNat` |
| **Section 2 & 3**: Discrete maximization $x^* = \arg\max_{x \in \mathcal{X}} f(x)$ (Eq. (2), ) and tie-broken descending rank ordering $x^*_1, \dots, x^*_{\lvert\mathcal{X}\rvert}$ | `Papers/arxiv_2210_02564/RankOrdering.lean` | `optLe`, `rankedList`, `rankedList_antitone`, `rankedList_tie_break`, `rankElem`, `optimalElem`, `le_optimalElem`, `worstElem`, `worstElem_le`, `topRankFinset` |
| **Section 3**: Computable objective complexity $K(f)$ and 3-way step-bounded prefix-free machine combiner | `Papers/arxiv_2210_02564/TriplePrefixMachine.lean` | `ComputesFun`, `funComplexity`, `exists_code_funComplexity`, `funComplexity_comp_le`, `tripleStepPrefixMachine`, `isPrefixFreeMachine_tripleStepPrefixMachine` |
| **Section 3**: Main rank complexity bound $K(x^*_r \mid n) \le K(\mathcal{X} \mid n) + K(f) + K(r \mid n) + O(1)$ (Eq. (3), ), simple optima (Eq. (4), ), and least-optimal geometry $r = \lvert\mathcal{X}\rvert$ | `Papers/arxiv_2210_02564/RankComplexityBounds.lean` | `prefixComplexityGivenNat_rankElem_le`, `prefixComplexityGivenNat_rankElem_word_le`, `prefixComplexityGivenNat_rankElem_finset_le`, `prefixComplexityGivenNat_rankElem_bounded_of_simple`, `prefixComplexityGivenNat_optimalElem_bounded_of_simple`, `prefixComplexityGivenNat_worstElem_le`, `prefixComplexityNatGivenNat_two_pow_le` |
| **Section 3**: Set-complexity examples ($\{0,1\}^n$, typical incompressible strings, $\{0,1,00,01,\dots\}$, simple graphs on $n$ nodes, and random $M$-element subsets of $\{0,1\}^n$) | `Papers/arxiv_2210_02564/SetComplexity.lean` | `wordListComplexityGivenNat_wordsOfLength_le`, `wordListComplexity_wordsOfLength_le_two_log`, `uniformOn_stringsOfLength_incompressible`, `nonemptyWordEnum`, `simpleGraphEquivBits`, `allSimpleGraphWords_complexity_le_two_log`, `uniformOn_powersetCard_incompressible`, `finsetWordComplexityGivenNat_le_of_mem_powersetCard`, `uniformOn_powersetCard_forall_incompressible` |
| **Section 3**: Objective-complexity examples (random binary shift $f_s(x) = x + s$, assignment problem $f_C(\sigma) = \sum_i C_{i,\sigma(i)}$, and Hamming weight $f(x) = \sum_i x_i$ with optimum $1^n$) | `Papers/arxiv_2210_02564/FunctionExamples.lean` | `binaryShiftFun`, `uniformOn_stringsOfLength_binaryShiftFun_ge`, `funComplexity_binaryShiftFun_le`, `assignmentObj`, `assignmentObj_padZeroMatrix_sub`, `uniformOn_assignmentPermFun_ge`, `funComplexity_assignmentPermFun_boolMatrix_le`, `hammingWeight`, `optimalElem_hammingWeight_wordsOfLength`, `prefixComplexityGivenNat_optimalElem_hammingWeight_le_of_eq4` |
| **Section 3**: Multi-objective null model (Eqs. (5) and (7)), simple-geometry sublevel localization $\mathcal{X}_{O(1)}$ and amplification (Eqs. (6) and (8)), negated objective $f_2 = -f_1$, and non-optimal simple configurations | `Papers/arxiv_2210_02564/MultiObjectiveNullModel.lean` | `Ranking`, `uniformOn_rankingOpt_eq`, `prod_uniformOn_rankingOpt_eq`, `uniformOn_rankingTop_eq`, `distinctFnOpt`, `uniformOn_distinctFnOpt_eq`, `uniformOn_distinctFnTop_eq`, `simpleSublevel`, `card_simpleSublevel_le`, `optimalElem_mem_simpleSublevel`, `topRankFinset_subset_simpleSublevel`, `simpleSublevel_one_div_bounds`, `simpleSublevel_div_bounds`, `optimalElem_eq_worstElem_neg_iff_strict_max`, `funComplexity_neg_le`, `exists_simple_nonoptimal_replicate_false`, `exists_simple_nonoptimal_one_false` |

# Adversarial Formal Semantics of Attack Trees and Related Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Thomas Brihaye, Sophie Pinchinat, and Alexandre
Terefenko, *Adversarial Formal Semantics of Attack Trees and Related Problems* (EPTCS 370 /
GandALF 2022, `arXiv:2209.10322`, DOI `10.4204/EPTCS.370.11`).

All definitions, examples, structural lemmas, short-witness bounds, polynomial-time / alternating
polynomial-time / `NP` / `coNP` algorithms, and completeness reductions in
`main.tex` are proved inside `namespace Papers.arxiv_2209_10322`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s,
zero custom axioms, and zero megatheorems.

## Source & Attribution

- **Title**: *Adversarial Formal Semantics of Attack Trees and Related Problems*
- **Author(s)**: Thomas Brihaye, Sophie Pinchinat, Alexandre Terefenko
- **Copyright**: Copyright © 2022 Thomas Brihaye, Sophie Pinchinat, Alexandre Terefenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.10322 (`arXiv:2209.10322v1`); DOI: https://doi.org/10.4204/EPTCS.370.11
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary of Main Results

All four decision problems summarized in Table 1 of the paper (`main.tex:290-303`, Section 5) are
formalized against multi-tape Turing machine complexity classes (`P`, `NP`, `coNP`, `AP`,
`PSPACE`) from `CslibFrontier`:

| Problem | Complexity | Lean Headline Declaration |
| :--- | :--- | :--- |
| Path Membership (`PM`, TS & Arena) | `P` | `Papers.arxiv_2209_10322.PM_mem_P`, `Papers.arxiv_2209_10322.ArenaPM_mem_P` |
| Path Non-Emptiness (`PNE`) | `NP`-complete | `Papers.arxiv_2209_10322.PNE_npComplete` |
| Strategy Membership (`SM`) | `coNP`-complete | `Papers.arxiv_2209_10322.SM_coNPComplete` |
| Strategy Non-Emptiness (`SNE`) | `PSPACE`-complete | `Papers.arxiv_2209_10322.SNE_pspaceComplete` |

In `SM`, Attacker strategies are represented concretely as finite-memory (Moore) strategies
`ConcreteFMStrategy` (with unary memory-state bound `numMem`, where `numMem = 0` represents
positional / memoryless strategies). The `coNP` upper bound holds for arbitrary finite-memory
strategies via the bounded co-certificate characterization
`exists_witness_finiteMemory_iff_forall_bounded`, while the `UNSAT ≤_p SM` lower bound uses a
positional (`numMem = 0`) strategy on a Defender-only arena, so `coNP`-completeness holds both for
finite-memory strategies and for positional strategies.

## Paper-to-Lean Mapping

Every compiled definition, lemma, theorem, algorithm, and example in
`main.tex` (up to `\end{document}` at line 1126):

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2209_10322.*`) | Module |
| :--- | :--- | :--- |
| Def. Two-player game arena (`L543-551`) | `GameArena`, `GameArena.IsPlay`, `GameArena.IsHistory`, `GameArena.Strategy₁`, `GameArena.outcomes₁`, `GameArena.IsWinningStrategy` | `Syntax.lean` |
| Def. Attack tree (`L605-611`) | `BoolFormula`, `AttackOp`, `AttackTree`, `AttackTree.size`, `AttackTree.numLeaves` | `Syntax.lean` |
| Ex. `ex:sgattacktree` (`L615-646`) | `thiefArena`, `fCrossD1`, `fCrossD2`, `thiefSand1`, `thiefSand2` | `Examples.lean` |
| Def. `def:trans` Transition system (`L663-671`) | `TransitionSystem`, `TransitionSystem.IsPath`, `TransitionSystem.paths`, `GameArena.toTransitionSystem` | `Syntax.lean`, `PathSemantics.lean` |
| Def. Synchronised concatenation (`L681-683`) | `syncConcat`, `syncConcatSet`, `syncConcatSet_assoc` | `PathSemantics.lean` |
| Def. Merge (`L689-691`) | `mergeSet`, `mergeSet_comm`, `mergeSet_assoc` | `PathSemantics.lean` |
| Def. `Def:semwords` Path semantics (`L697-706`) | `pathSemantics`, `arenaPathSemantics`, `mem_pathSemantics_{leaf,or,and}`, `pathSemantics_sand_eq_foldl` | `PathSemantics.lean` |
| Ex. Path semantics (`L714-716`) | `thief_path_example` | `Examples.lean` |
| Def. Strategic tree (`L725-727`) | `STree`, `STree.words`, `STree.children`, `STree.leaves`, `STree.IsFinite`, `STree.depth` | `StrategySemantics.lean` |
| Lem. `lem:pref` (`L744-747`) | `stratSTree`, `stratSTree_words_eq`, `stratSTree₁`, `stratSTree₂` | `StrategySemantics.lean` |
| Def. `def:prefix` Prefix of s-trees (`L775-779`) | `STree.IsPrefix` | `StrategySemantics.lean` |
| Ex. `Ex:stree`, `Ex:stratstree`, `Ex:prefix`, `Ex:cst` (`L731-817`) | `thiefExampleStrat`, `thiefTreeA`, `thiefTreeB`, `thief_prefix_and_witness_example` | `Examples.lean` |
| Def. `def:witness` Reachability witness (`L807-810`) | `IsWitness`, `IsFormulaWitness` | `StrategySemantics.lean` |
| Lem. `lem:koning` König's Lemma characterization (`L821-824`) | `STree.konig_exists_branch`, `isWinningStrategy_reachability_iff_exists_witness` | `StrategySemantics.lean` |
| Def. `τ`-s-tree & Strategy semantics (`L836-845`) | `WellFormedSTree`, `IsAttackSTree`, `strategySemantics`, `mem_strategySemantics_leaf_iff` | `StrategySemantics.lean` |
| Ex. `Ex:OR` Non-compositionality of `OR` (`L855-858`) | `thief_strategySemantics_noncompositional` | `Examples.lean` |
| Def. Non-Emptiness (`PNE`, `SNE`) (`L872-883`) | `PNEInstance`, `PNE`, `SNEInstance`, `SNE` | `PathNonEmptiness.lean`, `SNEMembership.lean` |
| Def. Membership (`PM`, `SM`) (`L887-893`) | `PMInstance`, `PM`, `ArenaPMInstance`, `ArenaPM`, `SMInstance`, `SM` | `PathMembership.lean`, `SMMembership.lean` |
| Thm. `Thm:polytimemem` (`PM ∈ P`) (`L899-902`) | `evalPathDP`, `evalPathDP_eq_true_iff`, `pmDecide`, `PM_mem_P`, `arenaPMDecide`, `ArenaPM_mem_P` | `PathMembership.lean` |
| Lem. `Lem:stratlength` Short witness bound (`L933-936`) | `runMem_iff_pathSemantics`, `exists_mem_pathSemantics_length_le`, `exists_mem_strategySemantics_depth_le` | `LeafAutomaton.lean`, `PathBounds.lean`, `StrategySemantics.lean` |
| Alg. `Algo:emptymulti` & Lem. (`SNE ∈ AP ⊆ PSPACE`) (`L942-966`) | `WinningGame`, `strategySemantics_nonempty_iff_winningGame`, `sneVerifier`, `isGameVerifier_sneVerifier`, `SNE_mem_AP`, `SNE_mem_PSPACE` | `BoundedGames.lean`, `SNEMembership.lean` |
| Def. `QBF` & Lem. `Lem:qbf` (`QBF ≤_p SNE`) (`L980-989`) | `QBFInstance`, `QBFProblem`, `qbfToSNE`, `qbfToSNE_mem_SNE_iff`, `polyTimeReducible_QBF_SNE`, `polyTimeReducible_TQBFCNF_QBF` | `StrategyNonEmptiness.lean` |
| Thm. `thm:sne` (`SNE` is `PSPACE`-complete) (`L918-921`, `L1085`) | `SNE_pspaceHard`, `SNE_pspaceComplete` | `StrategyNonEmptiness.lean` |
| Thm. `PNE` is `NP`-complete (`L1091-1093`) | `PNE_mem_NP`, `satToPNE`, `polyTimeReducible_SAT_PNE`, `PNE_npHard`, `PNE_npComplete` | `PathNonEmptiness.lean` |
| Thm. `thm:SM` (`SM` is `coNP`-complete) (`L1102-1105`) | `FiniteMemoryStrategy`, `exists_witness_finiteMemory_iff_forall_bounded`, `SM_mem_coNP`, `unsatToSM`, `polyTimeReducible_UNSAT_SM`, `SM_coNPHard`, `SM_coNPComplete` | `BoundedGames.lean`, `SMMembership.lean`, `StrategyMembership.lean` |

## Module Structure

- `Papers/arxiv_2209_10322.lean` — root export module re-exporting all 14 submodules.
- `Papers/arxiv_2209_10322/Syntax.lean` — Boolean formulas, attack trees, transition systems, and
  concurrent two-player game arenas.
- `Papers/arxiv_2209_10322/PathSemantics.lean` — synchronised concatenation, merge, and inductive
  path semantics `Paths_S(τ)`.
- `Papers/arxiv_2209_10322/LeafAutomaton.lean` — deterministic monotone leaf-tracking automaton
  computing path-semantics satisfaction along prefixes with memory size `numLeaves(τ)`.
- `Papers/arxiv_2209_10322/PathBounds.lean` — short-path witness bound
  (`length ≤ |S| × numLeaves(τ)`).
- `Papers/arxiv_2209_10322/StrategySemantics.lean` — strategic trees, prefixes, König's Lemma
  characterization (`lem:koning`), strategy semantics `Strat_G(τ)`, concurrent attractor, and
  short-witness depth bound (`Lem:stratlength`).
- `Papers/arxiv_2209_10322/BoundedGames.lean` — bounded-horizon winning game equivalence for
  `SNE` (`strategySemantics_nonempty_iff_winningGame`) and finite-memory bounded co-certificate
  characterization for `SM` (`exists_witness_finiteMemory_iff_forall_bounded`).
- `Papers/arxiv_2209_10322/Examples.lean` — running Thief-and-Guard game arena (`Fig:ga`) and all
  paper examples, including non-compositionality of `OR` (`Ex:OR`).
- `Papers/arxiv_2209_10322/Encodings.lean` — binary encodings (`encAttackTree`, `encConcreteTS`,
  `encConcreteGameArena`), polynomial-time primitive accessors, and the shared
  `SAND(start, AND(p₁, …, pₖ))` gadget.
- `Papers/arxiv_2209_10322/PathMembership.lean` — backward dynamic programming algorithm
  `evalPathDP` and `PM ∈ P` (`Thm:polytimemem`, both `PM_mem_P` and `ArenaPM_mem_P`).
- `Papers/arxiv_2209_10322/SNEMembership.lean` — alternating polynomial-time verifier
  `sneVerifier` (`Algo:emptymulti`), `SNE_mem_AP`, and `SNE_mem_PSPACE`.
- `Papers/arxiv_2209_10322/StrategyNonEmptiness.lean` — `QBF ≤_p SNE` (`Lem:qbf`),
  `TQBFCNF ≤_p QBF`, `SNE_pspaceHard`, and `SNE_pspaceComplete` (`thm:sne`).
- `Papers/arxiv_2209_10322/PathNonEmptiness.lean` — `PNE_mem_NP`, `SAT ≤_p PNE`, `PNE_npHard`, and
  `PNE_npComplete`.
- `Papers/arxiv_2209_10322/SMMembership.lean` — concrete finite-memory strategies
  `ConcreteFMStrategy`, `SMInstance`, `SM`, and `SM_mem_coNP`.
- `Papers/arxiv_2209_10322/StrategyMembership.lean` — Defender-only `UNSAT ≤_p SM` reduction,
  `SM_coNPHard`, and `SM_coNPComplete` (`thm:SM`).

## Upstream Libraries Reused

- **`Mathlib`**: finite types and pigeonhole (`Fintype.exists_ne_map_eq_of_card_lt`), lists,
  sets, and arithmetic automation.
- **`CslibFrontier`**:
  - Complexity classes and reductions: `Cslib.Complexity.P`, `NP`, `coNP`, `AP`, `PSPACE`,
    `PolyTimeReducible`, `NPComplete`, `coNPComplete`, `PSPACEComplete`, `mem_P_of_computable`,
    `mem_NP_of_check`, `coNP_eq_preimage_compl_NP`, `AP_subset_PSPACE`, `IsGameVerifier`.
  - Complete problems: `Cslib.Complexity.SAT`, `UNSAT`, `CookLevin.SAT_npComplete`,
    `CookLevin.UNSAT_coNPComplete`, `TQBF`, `TQBFCNF`, `TQBFCNF_pspaceComplete`.
  - Multi-tape Turing machine polynomial-time combinators and encodings:
    `Turing.MultiTapeTM.ComputableInPolyTime`, `encPair`, `encList`, `encNat`, `encUnary`,
    `encBool`, `encOption`, `encCNF`, `encQBF`, `foldlWith_of_bounded_growth`,
    `listGetD_binary`, `Decoder`.

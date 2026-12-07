# Higher-order Games with Dependent Types (`arXiv:2212.07735v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 (`v4.36.0`) formalization of Martín Escardó and Paulo
Oliva, *"Higher-order Games with Dependent Types"* (`arXiv:2212.07735v2`).

## Source & Attribution

- **Title**: Higher-order Games with Dependent Types
- **Authors**: Martín Escardó, Paulo Oliva
- **Copyright**: Copyright © 2022–2023 Martín Escardó and Paulo Oliva (retained by the authors
  under the source license).
- **Source**: [https://arxiv.org/abs/2212.07735](https://arxiv.org/abs/2212.07735)
  (`arXiv:2212.07735v2`; submitted 2022-12-15, updated 2023-07-07; primary categories `cs.GT`,
  `math.LO`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legalcode:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)),
  the original work and this adapted formalization are provided "as-is" and without warranties of
  any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2212.07735.lean` and
  `Papers/arxiv-2212.07735/`, together with this `README.md`, are an AI-generated
  formalization adapted from the source preprint `arXiv:2212.07735v2`, translating the mathematical
  definitions, constructions, theorems, proofs, and concrete game examples into Lean 4. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

All formalizable definitions, constructions, theorems, lemmas, and concrete examples in Sections
2–5 of `DTT.tex` (`arXiv:2212.07735v2`) are formalized without
`sorry` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Specifically:

- `TypeTrees.lean`, `Games.lean`, and `SelectionFunctions.lean` rely only on `propext` and
  `Quot.sound`.
- `TicTacToe.lean`, `TicTacToeOutcome.lean`, and `Examples.lean` use `Classical.choice` for
  `argminSelection`/`argmaxSelection`/`existsSelection` and finite linear order infrastructure,
  while proving `ticTacToeGame_optimalOutcome = .draw`,
  `antiTicTacToeGame_optimalOutcome = .draw`, and `eightQueensGame_optimalOutcome = true` via
  soundness-verified bitmask game-tree checks and explicit strategy/path witnesses.
- `AczelTrees.lean` uses `Classical.choice` for the classical strategy-nonemptiness
  characterization and the classical strict subtype bijection on canonical-leaf Aczel trees. In
  Section 5, where the paper states a bijection between inhabited-internal-node `TypeTree`s and
  decidable-node Aczel `W`-trees (and idempotence of `prune`) using type equality under Univalence,
  `AczelTrees.lean` provides both constructive quotient bijections up to tree isomorphism
  (`TypeTree.Iso` / `WType.Iso`) and a classical strict equality bijection when Aczel empty leaves
  are canonicalized to `PEmpty`.
- Sections 6 and 7 of `DTT.tex` (overview of the authors' Agda development and remarks on future
  probabilistic extensions) are expository prose without formal theorems.

## Module Structure and Source Mapping

All declarations live in `namespace Papers.arxiv_2212_07735`.

| Source section (`DTT.tex`) | Topic | Lean module | Main declarations |
| :--- | :--- | :--- | :--- |
| Section 2 (`sec:dtt`) | Dependent type trees, paths, structured trees | `TypeTrees.lean` | `TypeTree`, `TypeTree.branchSigma`, `Path`, `Structure`, `Structure.map` |
| Section 3 (`sec:games-standard`) | Quantifiers, dependent products, `K`-sequence, games | `Games.lean` | `Quantifier`, `QuantifierTree`, `quantProd`, `kSequence`, `Game`, `Game.optimalOutcome` |
| Section 4 (intro) | Strategies, strategic path, generalized subgame perfect equilibrium, Optimality Theorem | `Games.lean` | `Strategy`, `Strategy.spath`, `IsOptimalStrategy`, `Game.IsOptimal`, `outcome_spath_eq_kSequence` |
| Sections 4.1–4.2 (`subsec:selection-functions`) | Selection functions, attainability, `J`-sequence, strong-monad remark, Main Lemma, Selection Strategy Theorem | `SelectionFunctions.lean` | `Selection`, `Selection.Attains`, `SelectionTree`, `selProd`, `jSequence`, `kleisliExt`, `monadProd`, `monadProdKleisli`, `monadProdULift`, `monadSequence`, `SelectionTree.strategy`, `spath_strategy_eq_jSequence`, `isOptimalStrategy_strategy_toQuantifierTree`, `SelectionTree.Attains.isOptimalStrategy_strategy` |
| Running examples (Sections 2–4) | `min`/`max`, `argmin`/`argmax`, Tic-Tac-Toe, Anti-Tic-Tac-Toe, path termination, optimal strategies | `TicTacToe.lean` | `minQuantifier`, `maxQuantifier`, `argminSelection`, `argmaxSelection`, `ThreeVal`, `ticTacToeTree`, `ticTacToe_path_terminates`, `ticTacToeGame`, `antiTicTacToeGame`, `ticTacToe_strategy_isOptimal`, `antiTicTacToe_strategy_isOptimal` |
| Running examples (Section 3.2) | Verified draw outcomes for Tic-Tac-Toe and Anti-Tic-Tac-Toe | `TicTacToeOutcome.lean` | `ticTacToeGame_optimalOutcome`, `antiTicTacToeGame_optimalOutcome`, `ticTacToe_strategy_outcome`, `antiTicTacToe_strategy_outcome` |
| Running examples (Sections 3–4) | Existential quantifier, Eight Queens game, optimal strategy, and solution verification | `Examples.lean` | `existsQuantifier`, `existsSelection`, `eightQueensGame`, `eightQueensPositions`, `eightQueensOutcome_eq_true_iff`, `eightQueens_strategy_isOptimal`, `eightQueensGame_optimalOutcome` |
| Section 5 (`sec:discussion`) | Aczel `W`-type trees, modified paths, inhabited-node vs decidable-node bijections, constructive `prune` | `AczelTrees.lean` | `AczelTree`, `TypeTree.AllInternalInhabited`, `nonempty_strategy_iff_allInternalInhabited`, `TypeTree.Iso`, `AczelTree.AllNodesDecidable`, `TypeTree.toAczel`, `AczelTree.ofAczel`, `inhabitedIsoQuotientEquivDecidableAczel`, `inhabitedTypeTreeEquivCanonicalAczel`, `AczelPath`, `AczelPath.mapPath`, `aczelPathEquivPathOfAczel_pathEquivAczelPathToAczel`, `TypeTree.prune`, `TypeTree.pathPruneEquiv`, `TypeTree.prunePruneIso`, `TypeTree.allInternalInhabited_prune_iff_nonempty_path` |
| Umbrella export | Full paper re-export | `../arxiv-2212.07735.lean` | Re-exports all seven submodules |

## Verification

Run scoped build, linter, and module-system checks from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2212_07735'
```

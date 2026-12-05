# Computable vs Descriptive Combinatorics of Local Problems on Trees

Lean 4 formalization of Felix Weilacher, *Computable vs Descriptive Combinatorics of Local Problems on Trees* (`arXiv:2208.06689`).

## Source & Attribution

- **Title**: *Computable vs Descriptive Combinatorics of Local Problems on Trees*
- **Author(s)**: Felix Weilacher
- **Copyright**: Copyright © 2022 Felix Weilacher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06689 (`arXiv:2208.06689`); DOI: https://doi.org/10.1017/jsl.2023.47; J. symb. log. 89 (2024) 1835-1849
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves every definition, lemma, proposition, and theorem in `main.tex` — including Bernshteyn's characterization $\mathrm{BAIRE} = \text{full}$ (`inBAIRE_iff_isFull`) and the existence of meagre-invariant Borel toasts and continuous proper $\omega$-colorings in reusable `PaperLib` modules — entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Two intermediate propositions (`prop:hcconstruction` at `main.tex:173-175` and the unnamed proposition at `main.tex:309-311`) state "tree" where the paper's constructions produce forests (acyclic graphs); the literal connected-tree wording is refuted using proper $2$-coloring (`homLCL Δ K_2`), and the sharp forest statements and all downstream main theorems (`thm:hcifffull`, `th:main`, `thm:ciffgreedy`, `th:maincomp`) are proved in full (see [Formalization Notes](#formalization-notes)). In addition, `prop:greedytocts` (`main.tex:300`) contains a minor typographical slip ("computable" for "continuous", proved as continuous at `main.tex:304`), formalized faithfully as `inCONTINUOUS_of_isGreedy` and `exists_continuous_coloring_of_isGreedy`.

## Module Map

- **`Papers/arxiv_2208_06689.lean`**: Top-level export module assembling `inHCOMP_iff_isFull` (`thm:hcifffull`), `inBAIRE_iff_isFull`, `inBAIRE_iff_inHCOMP`, `main_theorem_baire_eq_hcomp` (`th:main`), and the connected-tree counterexamples `not_prop_hcconstruction_connected_tree` and `not_prop_greedy_construction_connected_tree`.
- **`Papers/arxiv_2208_06689/Defs.lean`**: Core definitions — `RegGraph`, `RegGraph.HalfEdge`, `RegGraph.DirectedEdge`, `RegGraph.IsTrulyRegular`, `RegGraph.IsAcyclic`, `LCL`, `LCL.IsColoring`, `InBAIRE`, `InCONTINUOUS`, `ComputableRegGraph`, `ComputableRegGraph.IsHighlyComputable`, `InCOMPUTABLE`, `InHCOMP`, `regPath`, `IsLFullSet`, `IsFull`, `IsComputableToast`, `regStar`, `IsGreedySet`, `IsGreedy`, and `homLCL`.
- **`Papers/arxiv_2208_06689/BaireFull.lean`**: Proof of `isFull_of_inBAIRE` ($\mathrm{BAIRE} \subseteq \text{full}$) via a clopen lexicographic transversal of the free part of the Bernoulli shift on $\Gamma \rtimes S_\Delta$.
- **`Papers/arxiv_2208_06689/ToastColoring.lean`**: Deterministic finite-tree toast-coloring engine (`PieceDesc`, `solvePiece`, `solvePiece_spec`) used for both Baire-measurable and highly computable coloring of full LCLs.
- **`Papers/arxiv_2208_06689/BaireToastColoring.lean`**: Proof of `inBAIRE_of_isFull` ($\text{full} \subseteq \mathrm{BAIRE}$) using `PaperLib.SetTheory.Descriptive.BaireToast`.
- **`Papers/arxiv_2208_06689/CompToast.lean`**: Equivalence of high computability with computable true-edge predicate (`ComputableRegGraph.isHighlyComputable_iff_computablePred_isTrueEdge`) and computable $l$-toast construction (`ComputableRegGraph.exists_isComputableToast`, `thm:comptoast`).
- **`Papers/arxiv_2208_06689/CompToastColoring.lean`**: Proof of `inHCOMP_of_isFull` ($\text{full} \subseteq \mathrm{HCOMP}$) combining `CompToast` and `ToastColoring`.
- **`Papers/arxiv_2208_06689/HCCounterexample.lean`**: Proper $2$-coloring counterexample (`not_isFull_homLCL_K2`, `not_isGreedy_homLCL_K2`, `exists_computable_coloring_homLCL_K2_of_connected`) and connected-tree non-vacuity (`exists_computable_trulyRegular_connected_tree`).
- **`Papers/arxiv_2208_06689/HCConstructionState.lean`**, **`HCConstructionStep.lean`**, **`HCConstructionInv.lean`**, **`HCConstruction.lean`**: Diagonalization forest construction for non-full LCLs (`exists_computable_trulyRegular_acyclic_no_coloring_of_not_isFull`, `prop:hcconstruction` repaired to forests) and `isFull_of_inHCOMP` ($\mathrm{HCOMP} \subseteq \text{full}$).
- **`Papers/arxiv_2208_06689/GreedyAlg.lean`**: Computable and continuous greedy coloring algorithms on general (possibly cyclic) $\Delta$-regular graphs (`exists_computable_coloring_of_isGreedy`, `inCOMPUTABLE_of_isGreedy` [`prop:greedytocomp`], `exists_continuous_coloring_of_isGreedy`, `inCONTINUOUS_of_isGreedy` [`prop:greedytocts`], using `PaperLib.SetTheory.Descriptive.ContinuousGraph`).
- **`Papers/arxiv_2208_06689/Separation.lean`**: Clique characterization of greedy homomorphism LCLs (`isGreedy_homLCL_iff_exists_clique`), separating graph `sepGraph` ($H_\Delta$), `not_isGreedy_homLCL_sepGraph`, and `inCONTINUOUS_homLCL_sepGraph`.
- **`Papers/arxiv_2208_06689/GreedyConstructionState.lean`**, **`GreedyConstructionInv.lean`**, **`GreedyConstruction.lean`**: Diagonalization forest construction for non-greedy LCLs (`exists_computable_acyclic_no_coloring_of_not_isGreedy`, `main.tex:309-311` repaired to forests), `inCOMPUTABLE_iff_isGreedy` (`thm:ciffgreedy`), and `main_theorem_computable` (`th:maincomp`).

## Supporting `PaperLib` Modules

- **`PaperLib/SetTheory/Descriptive/BaireToast.lean`**: `SimpleGraph.IsToast`, `SimpleGraph.IsBorelToast`, minimal-piece measurable selection, and `SimpleGraph.IsBorelGraph.exists_meagre_invariant_isBorelToast`.
- **`PaperLib/SetTheory/Descriptive/ContinuousGraph.lean`**: `SimpleGraph.IsContinuousGraph` and existence of continuous proper $\omega$-colorings on zero-dimensional Polish spaces.

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2208_06689`) |
| --- | --- |
| Def. `def:graph` (lines 63–75) | `RegGraph`, `RegGraph.IsTrulyRegular`, `RegGraph.IsAcyclic` |
| Def. `def:lcl` (lines 77–84) | `LCL`, `LCL.IsColoring`, `LCL.IsSimpleGraphColoring` |
| Def. (lines 94–107) | `InBAIRE`, `InCONTINUOUS`, `ComputableRegGraph`, `ComputableRegGraph.IsHighlyComputable`, `InCOMPUTABLE`, `InHCOMP` |
| Thm. `th:main` (lines 111–113) | `inBAIRE_iff_inHCOMP`, `main_theorem_baire_eq_hcomp` |
| Thm. `th:maincomp` (lines 117–119) | `inCOMPUTABLE_imp_inCONTINUOUS`, `exists_inCONTINUOUS_not_inCOMPUTABLE`, `main_theorem_computable` |
| Def. `def:full` (lines 130–135) | `regPath`, `IsLFullSet`, `IsLFull`, `IsFull` |
| Thm. `thm:hcifffull` (lines 140–142) | `inHCOMP_iff_isFull` (`inHCOMP_of_isFull`, `isFull_of_inHCOMP`) |
| Def. `def:toast` (lines 146–153) | `SimpleGraph.IsToast`, `IsComputableToast` |
| Thm. `thm:comptoast` (lines 156–158) | `ComputableRegGraph.exists_isComputableToast` |
| Prop. `prop:hcconstruction` (lines 173–175, repaired) | `exists_computable_trulyRegular_acyclic_no_coloring_of_not_isFull` (counterexample: `not_prop_hcconstruction_connected_tree`) |
| Def. `def:greedy` (lines 268–279) | `regStar`, `IsGreedySet`, `IsGreedy` |
| Thm. `thm:ciffgreedy` (lines 281–283) | `inCOMPUTABLE_iff_isGreedy` |
| Prop. `prop:greedytocomp` (lines 287–289) | `exists_computable_coloring_of_isGreedy`, `inCOMPUTABLE_of_isGreedy` |
| Prop. `prop:greedytocts` (lines 299–301) | `exists_continuous_coloring_of_isGreedy`, `inCONTINUOUS_of_isGreedy` |
| Prop. (lines 309–311, repaired) | `exists_computable_acyclic_no_coloring_of_not_isGreedy` (counterexample: `not_prop_greedy_construction_connected_tree`) |
| Def. `def:hom` (lines 380–382) | `homLCL` |
| Lemma (lines 386–388) | `isGreedy_homLCL_iff_exists_clique` |
| Separating graph $H_\Delta$ (lines 400–424) | `sepGraph`, `not_isGreedy_homLCL_sepGraph`, `inCONTINUOUS_homLCL_sepGraph` |

## Formalization Notes

Both items below are repairable phrasing discrepancies ("tree" vs. "forest") in `main.tex` (`arXiv:2208.06689`): the proofs in the paper construct acyclic graphs with infinitely many connected components (forests), and all downstream main theorems (`thm:hcifffull`, `th:main`, `thm:ciffgreedy`, `th:maincomp`) hold verbatim using the repaired forest statements.

### 1. Proposition `prop:hcconstruction` (`main.tex:173-175`, `arXiv:2208.06689`): Connected Tree vs. Forest

- **Source statement (`main.tex:173-175`)**: "If an LCL on $\Delta$-regular graphs $\Pi = (\Sigma,\mathcal{V},\mathcal{E})$ is not full, there is a computable truly $\Delta$-regular **tree** (thus highly computable) with no computable $\Pi$-coloring."
- **Mathematical note**: Interpreted literally with "tree" meaning a connected acyclic graph, the statement is false for every $\Delta \ge 2$. Taking proper $2$-coloring $\Pi = \mathrm{homLCL}(\Delta, K_2)$, $\Pi$ is not full (any odd-length path connecting two vertices of the same color cannot be properly $2$-colored), yet every computable connected acyclic $\Delta$-regular graph admits a computable proper $2$-coloring: fix a basepoint $x_0$, search effectively for the unique simple walk from $x_0$ to $x$, and color by the parity of its length. The paper's own proof (`main.tex:185-262`) builds an infinite disjoint union of components (one forest per $t \in \omega$), not a connected tree.
- **Formalized counterexample & non-vacuity** (standard Lean axioms only):
  - `Papers.arxiv_2208_06689.not_isFull_homLCL_K2` (`HCCounterexample.lean`)
  - `Papers.arxiv_2208_06689.exists_computable_coloring_homLCL_K2_of_connected` (`HCCounterexample.lean`)
  - `Papers.arxiv_2208_06689.not_prop_hcconstruction_connected_tree` (`Papers/arxiv_2208_06689.lean`)
  - Non-vacuity witness (existence of computable, truly $\Delta$-regular, highly computable connected trees for every $\Delta \ge 2$): `Papers.arxiv_2208_06689.exists_computable_trulyRegular_connected_tree` (`HCCounterexample.lean`)
- **Sharp repair & downstream proofs**: Replacing "tree" with "acyclic graph (forest)" matches the paper's construction and Definition 3 (`HCOMP` quantifies over all highly computable acyclic $\Delta$-regular graphs). Proved in `Papers.arxiv_2208_06689.exists_computable_trulyRegular_acyclic_no_coloring_of_not_isFull` (`HCConstruction.lean`), yielding `Papers.arxiv_2208_06689.isFull_of_inHCOMP`, `Papers.arxiv_2208_06689.inHCOMP_iff_isFull` (`thm:hcifffull`), and `Papers.arxiv_2208_06689.main_theorem_baire_eq_hcomp` (`th:main`).

### 2. Unnamed Proposition (`main.tex:309-311`, `arXiv:2208.06689`): Connected Tree vs. Forest

- **Source statement (`main.tex:309-311`)**: "If an LCL on $\Delta$-regular graphs $\Pi = (\Sigma,\mathcal{V},\mathcal{E})$ is not greedy, there is a computable $\Delta$-regular **tree** with no computable $\Pi$-coloring."
- **Mathematical note**: For the same reason as Item 1, the literal connected-tree statement is false for every $\Delta \ge 2$: $\Pi = \mathrm{homLCL}(\Delta, K_2)$ is not greedy (since $K_2$ has no $(\Delta+1)$-clique for $\Delta \ge 2$), yet every computable connected acyclic $\Delta$-regular graph admits a computable proper $2$-coloring. Again, the paper's proof (`main.tex:314-372`) constructs a forest with $\omega$ slices rather than a connected tree.
- **Formalized counterexample & non-vacuity** (standard Lean axioms only):
  - `Papers.arxiv_2208_06689.not_isGreedy_homLCL_K2` (`HCCounterexample.lean`)
  - `Papers.arxiv_2208_06689.exists_computable_coloring_homLCL_K2_of_connected` (`HCCounterexample.lean`)
  - `Papers.arxiv_2208_06689.not_prop_greedy_construction_connected_tree` (`Papers/arxiv_2208_06689.lean`)
  - Non-vacuity witness: `Papers.arxiv_2208_06689.exists_computable_trulyRegular_connected_tree` (`HCCounterexample.lean`)
- **Sharp repair & downstream proofs**: Replacing "tree" with "acyclic graph (forest)" matches the paper's construction and Definition 3 (`COMPUTABLE` quantifies over all computable acyclic $\Delta$-regular graphs). Proved in `Papers.arxiv_2208_06689.exists_computable_acyclic_no_coloring_of_not_isGreedy` (`GreedyConstruction.lean`), yielding `Papers.arxiv_2208_06689.inCOMPUTABLE_iff_isGreedy` (`thm:ciffgreedy`) and `Papers.arxiv_2208_06689.main_theorem_computable` (`th:maincomp`).

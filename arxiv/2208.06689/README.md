# Computable vs Descriptive Combinatorics of Local Problems on Trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Felix Weilacher, *Computable vs Descriptive Combinatorics of Local Problems on Trees* (`arXiv:2208.06689`).

## Source & Attribution

- **Title**: *Computable vs Descriptive Combinatorics of Local Problems on Trees*
- **Author(s)**: Felix Weilacher
- **Copyright**: Copyright © 2022 Felix Weilacher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06689 (`arXiv:2208.06689v1`); DOI: https://doi.org/10.1017/jsl.2023.47; J. symb. log. 89 (2024) 1835-1849
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves every definition, lemma, proposition, and theorem in `main.tex` — including Bernshteyn's characterization $\mathrm{BAIRE} = \text{full}$ (`inBAIRE_iff_isFull`) and the existence of meagre-invariant Borel toasts and continuous proper $\omega$-colorings in reusable `PaperLib` modules — entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

In the staged preprint `main.tex`, Proposition 17 (`main.tex:309-311`) and the staged phrasing of Proposition 10 (`main.tex:173-175`) write "tree" where the paper's constructions and Claims 11 and 18 (`main.tex:243-245`, `354-356`, as well as later revisions of Proposition 10) establish forests (acyclic graphs); the literal connected-tree wording is refuted using proper $2$-coloring (`homLCL Δ K_2`), and the forest theorems together with all downstream main theorems (Theorem 7, Theorem 4, Theorem 14, Theorem 5) are proved in full (see [Formalization Notes](#formalization-notes)). In addition, Proposition 16 (`main.tex:299-301`) contains a minor typographical slip ("computable" for "continuous", proved as continuous at `main.tex:303-305`), formalized faithfully as `inCONTINUOUS_of_isGreedy` and `exists_continuous_coloring_of_isGreedy`.

## Module Map

- **`Papers/arxiv_2208_06689/Umbrella.lean`**: Top-level export module assembling `inHCOMP_iff_isFull` (Theorem 7), `inBAIRE_iff_isFull`, `inBAIRE_iff_inHCOMP`, `main_theorem_baire_eq_hcomp` (Theorem 4), and the connected-tree counterexamples `not_prop_hcconstruction_connected_tree` and `not_prop_greedy_construction_connected_tree`.
- **`Papers/arxiv_2208_06689/Defs.lean`**: Core definitions — `RegGraph`, `RegGraph.HalfEdge`, `RegGraph.DirectedEdge`, `RegGraph.IsTrulyRegular`, `RegGraph.IsAcyclic`, `LCL`, `LCL.IsColoring`, `InBAIRE`, `InCONTINUOUS`, `ComputableRegGraph`, `ComputableRegGraph.IsHighlyComputable`, `InCOMPUTABLE`, `InHCOMP`, `regPath`, `IsLFullSet`, `IsFull`, `IsComputableToast`, `regStar`, `IsGreedySet`, `IsGreedy`, and `homLCL`.
- **`Papers/arxiv_2208_06689/BaireFull.lean`**: Proof of `isFull_of_inBAIRE` ($\mathrm{BAIRE} \subseteq \text{full}$) via a clopen lexicographic transversal of the free part of the Bernoulli shift on $\Gamma \rtimes S_\Delta$.
- **`Papers/arxiv_2208_06689/ToastColoring.lean`**: Deterministic finite-tree toast-coloring engine (`PieceDesc`, `solvePiece`, `solvePiece_spec`) used for both Baire-measurable and highly computable coloring of full LCLs.
- **`Papers/arxiv_2208_06689/BaireToastColoring.lean`**: Proof of `inBAIRE_of_isFull` ($\text{full} \subseteq \mathrm{BAIRE}$) using `PaperLib.SetTheory.Descriptive.BaireToast`.
- **`Papers/arxiv_2208_06689/CompToast.lean`**: Equivalence of high computability with computable true-edge predicate (`ComputableRegGraph.isHighlyComputable_iff_computablePred_isTrueEdge`) and computable $l$-toast construction (`ComputableRegGraph.exists_isComputableToast`, Theorem 9).
- **`Papers/arxiv_2208_06689/CompToastColoring.lean`**: Proof of `inHCOMP_of_isFull` ($\text{full} \subseteq \mathrm{HCOMP}$) combining `CompToast` and `ToastColoring`.
- **`Papers/arxiv_2208_06689/HCCounterexample.lean`**: Proper $2$-coloring counterexample (`not_isFull_homLCL_K2`, `not_isGreedy_homLCL_K2`, `exists_computable_coloring_homLCL_K2_of_connected`) and connected-tree non-vacuity (`exists_computable_trulyRegular_connected_tree`).
- **`Papers/arxiv_2208_06689/HCConstructionState.lean`**, **`HCConstructionStep.lean`**, **`HCConstructionInv.lean`**, **`HCConstruction.lean`**: Diagonalization forest construction for non-full LCLs (`exists_computable_trulyRegular_acyclic_no_coloring_of_not_isFull`, Proposition 10 / Claim 11) and `isFull_of_inHCOMP` ($\mathrm{HCOMP} \subseteq \text{full}$).
- **`Papers/arxiv_2208_06689/GreedyAlg.lean`**: Computable and continuous greedy coloring algorithms on general (possibly cyclic) $\Delta$-regular graphs (`exists_computable_coloring_of_isGreedy`, `inCOMPUTABLE_of_isGreedy` [Proposition 15], `exists_continuous_coloring_of_isGreedy`, `inCONTINUOUS_of_isGreedy` [Proposition 16], using `PaperLib.SetTheory.Descriptive.ContinuousGraph`).
- **`Papers/arxiv_2208_06689/Separation.lean`**: Clique characterization of greedy homomorphism LCLs (`isGreedy_homLCL_iff_exists_clique`), separating graph `sepGraph` ($H_\Delta$), `not_isGreedy_homLCL_sepGraph`, and `inCONTINUOUS_homLCL_sepGraph`.
- **`Papers/arxiv_2208_06689/GreedyConstructionState.lean`**, **`GreedyConstructionInv.lean`**, **`GreedyConstruction.lean`**: Diagonalization forest construction for non-greedy LCLs (`exists_computable_acyclic_no_coloring_of_not_isGreedy`, Proposition 17 / Claim 18), `inCOMPUTABLE_iff_isGreedy` (Theorem 14), and `main_theorem_computable` (Theorem 5).

## Supporting `PaperLib` Modules

- **`PaperLib/SetTheory/Descriptive/BaireToast.lean`**: `SimpleGraph.IsToast`, `SimpleGraph.IsBorelToast`, minimal-piece measurable selection, and `SimpleGraph.IsBorelGraph.exists_meagre_invariant_isBorelToast`.
- **`PaperLib/SetTheory/Descriptive/ContinuousGraph.lean`**: `SimpleGraph.IsContinuousGraph` and existence of continuous proper $\omega$-colorings on zero-dimensional Polish spaces.

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2208_06689`) |
| --- | --- |
| Definition 1 (`main.tex:63-69`) | `RegGraph`, `RegGraph.IsTrulyRegular`, `RegGraph.IsAcyclic` |
| Definition 2 (`main.tex:77-86`) | `LCL`, `LCL.IsColoring`, `LCL.IsSimpleGraphColoring` |
| Definition 3 (`main.tex:94-107`) | `InBAIRE`, `InCONTINUOUS`, `ComputableRegGraph`, `ComputableRegGraph.IsHighlyComputable`, `InCOMPUTABLE`, `InHCOMP` |
| Theorem 4 (`main.tex:111-113`) | `inBAIRE_iff_inHCOMP`, `main_theorem_baire_eq_hcomp` |
| Theorem 5 (`main.tex:117-119`) | `inCOMPUTABLE_imp_inCONTINUOUS`, `exists_inCONTINUOUS_not_inCOMPUTABLE`, `main_theorem_computable` |
| Definition 6 (`main.tex:130-135`) | `regPath`, `IsLFullSet`, `IsLFull`, `IsFull` |
| Theorem 7 (`main.tex:140-142`) | `inHCOMP_iff_isFull` (`inHCOMP_of_isFull`, `isFull_of_inHCOMP`) |
| Definition 8 (`main.tex:146-152`) | `SimpleGraph.IsToast`, `IsComputableToast` |
| Theorem 9 (`main.tex:156-158`) | `ComputableRegGraph.exists_isComputableToast` |
| Proposition 10 (`main.tex:173-175`) & Claim 11 (`main.tex:243-245`) | `exists_computable_trulyRegular_acyclic_no_coloring_of_not_isFull` (connected-tree counterexample: `not_prop_hcconstruction_connected_tree`) |
| Definition 13 (`main.tex:268-270`) | `regStar`, `IsGreedySet`, `IsGreedy` |
| Theorem 14 (`main.tex:281-283`) | `inCOMPUTABLE_iff_isGreedy` |
| Proposition 15 (`main.tex:287-289`) | `exists_computable_coloring_of_isGreedy`, `inCOMPUTABLE_of_isGreedy` |
| Proposition 16 (`main.tex:299-301`) | `exists_continuous_coloring_of_isGreedy`, `inCONTINUOUS_of_isGreedy` |
| Proposition 17 (`main.tex:309-311`) & Claim 18 (`main.tex:354-356`) | `exists_computable_acyclic_no_coloring_of_not_isGreedy` (connected-tree counterexample: `not_prop_greedy_construction_connected_tree`) |
| Definition 20 (`main.tex:380-382`) | `homLCL` |
| Lemma 21 (`main.tex:386-388`) | `isGreedy_homLCL_iff_exists_clique` |
| Claims 22–23, separating graph $H_\Delta$ (`main.tex:400-424`) | `sepGraph`, `not_isGreedy_homLCL_sepGraph`, `inCONTINUOUS_homLCL_sepGraph` |

## Formalization Notes

Throughout `main.tex` (`arXiv:2208.06689`), the paper occasionally uses "tree" informally for acyclic graphs (forests): the proofs of Proposition 10 and Proposition 17 construct acyclic graphs with infinitely many connected components (explicitly stated as "forest" in Claim 11 and Claim 18), and all downstream main theorems (Theorem 7, Theorem 4, Theorem 14, Theorem 5) hold verbatim with forests in accordance with Definition 3.

### 1. Proposition 10 (`main.tex:173-175`) & Claim 11 (`main.tex:243-245`): Forest Construction vs. Literal "Tree" Phrasing

- **Staged preprint wording (`main.tex:173-175`)**: In the staged `main.tex`, Proposition 10 writes: "If an LCL on $\Delta$-regular graphs $\Pi = (\Sigma,\mathcal{V},\mathcal{E})$ is not full, there is a computable truly $\Delta$-regular **tree** (thus highly computable) with no computable $\Pi$-coloring." However, the paper's own proof (`main.tex:185-262`) builds an infinite disjoint union of components (one forest per $t \in \omega$), and Claim 11 (`main.tex:243-245`) states explicitly that "$T$ is a computable truly $\Delta$-regular **forest**" (matching subsequent revisions of Proposition 10 itself).
- **Connected-tree counterexample & non-vacuity** (standard Lean axioms only): Interpreted literally with "tree" meaning a connected acyclic graph, the connected-tree statement fails for every $\Delta \ge 2$. Taking proper $2$-coloring $\Pi = \mathrm{homLCL}(\Delta, K_2)$, $\Pi$ is not full (any odd-length path connecting two vertices of the same color cannot be properly $2$-colored), yet every computable connected acyclic $\Delta$-regular graph admits a computable proper $2$-coloring (fix a basepoint $x_0$, search effectively for the unique simple walk from $x_0$ to $x$, and color by walk length modulo $2$):
  - `Papers.arxiv_2208_06689.not_isFull_homLCL_K2` (`HCCounterexample.lean`)
  - `Papers.arxiv_2208_06689.exists_computable_coloring_homLCL_K2_of_connected` (`HCCounterexample.lean`)
  - `Papers.arxiv_2208_06689.not_prop_hcconstruction_connected_tree` (`Papers/arxiv_2208_06689/Umbrella.lean`)
  - Non-vacuity witness (existence of computable, truly $\Delta$-regular, highly computable connected trees for every $\Delta \ge 2$): `Papers.arxiv_2208_06689.exists_computable_trulyRegular_connected_tree` (`HCCounterexample.lean`)
- **Forest theorem & downstream proofs**: The acyclic (forest) theorem matching Claim 11 (`main.tex:243-245`) and Definition 3 (`HCOMP`, `main.tex:105`) is proved directly in `Papers.arxiv_2208_06689.exists_computable_trulyRegular_acyclic_no_coloring_of_not_isFull` (`HCConstruction.lean`), yielding `Papers.arxiv_2208_06689.isFull_of_inHCOMP`, `Papers.arxiv_2208_06689.inHCOMP_iff_isFull` (Theorem 7), and `Papers.arxiv_2208_06689.main_theorem_baire_eq_hcomp` (Theorem 4).

### 2. Proposition 17 (`main.tex:309-311`) & Claim 18 (`main.tex:354-356`): Connected Tree vs. Forest

- **Source statement (`main.tex:309-311`)**: "If an LCL on $\Delta$-regular graphs $\Pi = (\Sigma,\mathcal{V},\mathcal{E})$ is not greedy, there is a computable $\Delta$-regular **tree** with no computable $\Pi$-coloring."
- **Mathematical note**: For the same reason as Item 1, the literal connected-tree statement is false for every $\Delta \ge 2$: $\Pi = \mathrm{homLCL}(\Delta, K_2)$ is not greedy (since $K_2$ has no $(\Delta+1)$-clique for $\Delta \ge 2$), yet every computable connected acyclic $\Delta$-regular graph admits a computable proper $2$-coloring. Again, the paper's proof (`main.tex:314-372`) constructs a forest with $\omega$ slices, and Claim 18 (`main.tex:354-356`) states "$T$ is a computable $\Delta$-regular forest."
- **Formalized counterexample & non-vacuity** (standard Lean axioms only):
  - `Papers.arxiv_2208_06689.not_isGreedy_homLCL_K2` (`HCCounterexample.lean`)
  - `Papers.arxiv_2208_06689.exists_computable_coloring_homLCL_K2_of_connected` (`HCCounterexample.lean`)
  - `Papers.arxiv_2208_06689.not_prop_greedy_construction_connected_tree` (`Papers/arxiv_2208_06689/Umbrella.lean`)
  - Non-vacuity witness: `Papers.arxiv_2208_06689.exists_computable_trulyRegular_connected_tree` (`HCCounterexample.lean`)
- **Sharp forest theorem & downstream proofs**: Using "acyclic graph (forest)" matching Claim 18 (`main.tex:354-356`) and Definition 3 (`COMPUTABLE`, `main.tex:102`) is proved in `Papers.arxiv_2208_06689.exists_computable_acyclic_no_coloring_of_not_isGreedy` (`GreedyConstruction.lean`), yielding `Papers.arxiv_2208_06689.inCOMPUTABLE_iff_isGreedy` (Theorem 14) and `Papers.arxiv_2208_06689.main_theorem_computable` (Theorem 5).

### 3. Proposition 16 (`main.tex:299-301`): Typographical "computable" for "continuous"

- **Source statement (`main.tex:299-301`)**: Proposition 16 states "Then any continuous $\Delta$-regular graph admits a **computable** $\Pi$-coloring", whereas its proof (`main.tex:303-305`) constructs a continuous $\Pi$-coloring (as also stated in Theorem 5, `main.tex:117-119`). Formalized as `Papers.arxiv_2208_06689.exists_continuous_coloring_of_isGreedy` and `Papers.arxiv_2208_06689.inCONTINUOUS_of_isGreedy` (`GreedyAlg.lean`).

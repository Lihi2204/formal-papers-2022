# Split Square and Split Carpet as Examples of Non-Metrizable IFS Attractors (`arXiv:2208.14253`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- In Lemma `lem:continuity`, the paper states "increasing, continuous maps $g_1, g_2 : [0, 1] \to [0, 1]$" and inverts them in the proof ($a' = g_1^{-1}(a)$); here "increasing" denotes strictly increasing (`StrictMono`), as confirmed by the constant monotone continuous counterexample `TrimmedSplitInterval.exists_monotone_continuous_not_continuous_coord`.
- Where the paper's basis expansion $I_0(a, b) = \bigcup_{n \in \mathbb{N}} I(a + (b-a)/n, b)$ indexes over positive integers $\mathbb{N} = \{1, 2, \dots\}$, Lean uses `(n : ℝ) + 1` over `n : ℕ` (while $C_k, SC_k$ start at `k = 0`).

Compiled source checked: `NonmetrizIFS-Quadrat_ver22_arxive.tex` (`ver.22`, 27 July 2022; accompanied by `SplitCarpet_ver02.png`; published as Krzysztof Leśniak and Magdalena Nowak, *Split square and split carpet as examples of non-metrizable IFS attractors*, Banach Center Publ. 125 (2023), 71–80, DOI `10.4064/bc125-6`).

None. No mathematical formalization notes requiring hypothesis strengthening or conclusion weakening were identified in the compiled paper.

## Source & Attribution

- **Title**: *Split square and split carpet as examples of non-metrizable IFS attractors*
- **Author(s)**: Krzysztof Leśniak, Magdalena Nowak
- **Copyright**: Copyright © 2022 Krzysztof Leśniak, Magdalena Nowak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14253 (`arXiv:2208.14253v2`); DOI: https://doi.org/10.4064/bc125-6; Banach Center Publ. 125 (2023) 71-80 (Rank #156)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, constructions, lemmas, propositions, examples, and theorems of `NonmetrizIFS-Quadrat_ver22_arxive.tex` (`ver.22`, 27 July 2022; published as Banach Center Publ. 125 (2023), 71–80; accompanied by `SplitCarpet_ver02.png`) inside `namespace Papers.arxiv_2208_14253`. (The local source bundle contains `NonmetrizIFS-Quadrat_ver22_arxive.tex`, `SplitCarpet_ver02.png`, and `NOTICE` without an explicit `vN` arXiv revision field.)

- **Canonical carriers & library boundary**: The topological theory of strict Vietoris attractors, upper/lower Vietoris convergence, Vietoris squeezing, Hausdorff antitone compact intersections, maximal attraction basins, separability of strict attractors, homeomorphic conjugacy, product IFSs, and the hyperbolic-IFS bridge lives in `PaperLib.Dynamics.IteratedFunctionSystem.StrictAttractor` (reusing `PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson`, `PaperLib.Topology.Cardinal.SplitInterval`, `PaperLib.Topology.Order.SorgenfreyLine`, and `PaperLib.Analysis.Complex.SierpinskiCarpet`).

## Module & Theorem Inventory

Umbrella module: [`Papers/arxiv_2208_14253.lean`](Papers/arxiv_2208_14253/) (`Papers.arxiv_2208_14253`).

### Section 2 — Trimmed Split Interval and Split Square

- [`TrimmedSplitInterval.lean`](Papers/arxiv_2208_14253/TrimmedSplitInterval.lean):
  - `TrimmedSplitInterval` ($\mathbb{I} = (0, 1] \times \{0\} \cup [0, 1) \times \{1\}$), Engelking basic sets `basicI0`, `basicI1`, scaled split intervals `basicI`, basis equivalence (`instTopologicalSpace_eq_generateFrom_basicI`, `basicI_eq_union`, `basicI0_eq_iUnion`, `basicI1_eq_iUnion`), intersection/complement laws, and clopenness (`isClopen_basicI`).
- [`TrimmedSplitIntervalProps.lean`](Papers/arxiv_2208_14253/TrimmedSplitIntervalProps.lean):
  - Homeomorphism `homeomorphSplitIntervalIcc` onto $[0^+, 1^-] \subseteq \mathrm{SplitInterval}$, Hausdorffness, compactness, zero-dimensionality, separability, and non-metrizability (`not_metrizableSpace`).
  - Continuity of $g_1 \times \mathrm{id}$ for strictly increasing continuous $g_1 : [0, 1] \to [0, 1]$ (`preimage_mapCoord_basicI`, `continuous_mapCoord`; `lem:continuity`(a)) and sharpness witness `exists_monotone_continuous_not_continuous_coord`.
- [`SplitSquare.lean`](Papers/arxiv_2208_14253/SplitSquare.lean):
  - `SplitSquare` ($\mathbb{Q}$), basic split rectangles `basicQ` ($Q(a, b; c, d)$), `basicQ_inter`, `compl_basicQ`, `isClopen_basicQ`.
  - Proposition `prop:QisI2`: `homeomorphProd` ($\mathbb{Q} \simeq_t \mathbb{I}^2$), `image_homeomorphProd_basicQ`, `nonempty_homeomorph_prod`.
  - Theorem `th:propertiesofQ`: `properties_of_splitSquare` (non-metrizable, zero-dimensional, compact, separable Hausdorff).
  - Lemma `lem:continuity`(b) & Remark `rem:homeo`: `preimage_mapCoords_basicQ`, `continuous_mapCoords`, `homeomorphProd_comp_mapCoords`.
- [`SplitSquareSorgenfrey.lean`](Papers/arxiv_2208_14253/SplitSquareSorgenfrey.lean):
  - Quadrant-slice homeomorphisms to $[0, 1) \times [0, 1)$ in the Sorgenfrey plane (`sheetHomeomorphSorgenfreyIco`, `sheetFourHomeomorphSorgenfreyIco`) and density / non-openness / non-closedness (`dense_slice`, `not_isOpen_slice`, `not_isClosed_slice`).

### Section 3 — IFSs on the Split Square

- [`SplitSquareIFS.lean`](Papers/arxiv_2208_14253/SplitSquareIFS.lean):
  - Dyadic contractions on $\mathbb{R}$, $[0, 1]$, and $\mathbb{R}^2$ (`isStrictAttractorFullBasin_gReal`, `isStrictAttractorFullBasin_gIcc`, `isStrictAttractorFullBasin_squareRealIFS`).
  - Example `ex:IFSonII`: `intervalIFS` on $\mathbb{I}$ and `isStrictAttractorFullBasin_intervalIFS`.
  - Lemma `lem:prodIFS`: `prodIFS_isStrictAttractor` and `prodIFS_isStrictAttractorOn_basin`.
  - Section 3 Theorem: `splitSquareIFS`, `homeomorphProd_splitSquareIFS`, `isStrictAttractorFullBasin_splitSquare`, and `isStrictAttractor_splitSquare`.

### Section 4 — Split Carpet

- [`SierpinskiCarpetIFS.lean`](Papers/arxiv_2208_14253/SierpinskiCarpetIFS.lean):
  - Planar Sierpiński carpet $\mathbb{C} \subseteq [0, 1]^2$ bridged to `Complex.sierpinskiCarpet` (`mem_planarCarpet_iff_complex`), full-basin strict attraction of the eight-map planar IFS $\mathcal{G}$ (`isStrictAttractorFullBasin_planarCarpetIFS`), and connected open-rectangle hole-containment (`exists_hole_subset_of_Ioo_prod_disjoint_planarCarpet`).
- [`SplitCarpet.lean`](Papers/arxiv_2208_14253/SplitCarpet.lean):
  - Inductive approximation stages `splitCarpetStage` ($SC_k$), compact split carpet `splitCarpetSet` / `splitCarpetCompacts` ($\mathbb{SC} = \bigcap_{k \in \mathbb{N}} SC_k$), embedded copy of $\mathbb{I}$ along $\mathbb{SC} \cap ([0, 1] \times \{0\} \times \{3, 4\})$ (`homeomorphSliceSplitCarpet`), and non-metrizability (`not_metrizableSpace_splitCarpet`).
  - Lemma `lem:SC-holes`: `inter_planarCarpet_nonempty_of_basicQ_inter_splitCarpet`.
  - Section 4 Theorem: `splitCarpetIFS`, `iterate_hutchinsonOp_splitCarpetIFS_top` ($F^n(\mathbb{Q}) = SC_n$), `tendsto_iterate_splitCarpetIFS_top`, `isStrictAttractorFullBasin_splitCarpetIFS`, and `isStrictAttractor_splitCarpetIFS`.

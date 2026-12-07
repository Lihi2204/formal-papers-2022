# Constructing Arcs from Paths Using Zorn's Lemma (`arXiv:2207.07242v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jeremy Brazas, *Constructing arcs from paths using Zorn's Lemma*,
`arXiv:2207.07242v1` (*Rocky Mountain Journal of Mathematics* 54(4): 965–974, August 2024).

## Formalization Notes

- **Paper**: Jeremy Brazas, *Constructing arcs from paths using Zorn's Lemma*, `arXiv:2207.07242v1` (published in *Rocky Mountain Journal of Mathematics* 54(4): 965–974, 2024).

### 1. Example 4 (`arxiv_Constructing_arcs_from_paths.tex`, Section 2, lines 174–176)

- **Source text**: "The one-point compactification $X^{\ast}$ of any non-locally compact Hausdorff space $X$ is weakly Hausdorff but not Hausdorff. This occurs, for example, if $X$ is $\mathbb{Q}$, $\mathbb{R}^{\omega}$ with the product topology, or $[0,1]^{\omega}$ in the uniform topology."
- **Mathematical note**: For an arbitrary Hausdorff space $X$, the one-point compactification $X^{\ast}$ (`OnePoint X`) need not be weakly Hausdorff unless $X$ is compactly generated (`CompactlyGeneratedSpace X`) — or more generally $k$-Hausdorff / a $k$-space, which holds automatically for all first-countable, sequential, and metrizable spaces, including the three concrete spaces $\mathbb{Q}$, $\mathbb{R}^{\omega}$, and $[0,1]^{\omega}$ named in Example 4.
  When $X$ is a Hausdorff space in which every compact subset is finite (so $X$ is not compactly generated and not weakly locally compact), every open neighborhood of $\infty$ in $X^{\ast}$ has finite complement, so any injective sequence in $X$ converges to $\infty$ in $X^{\ast}$. Consequently, if $X$ is a countably infinite non-discrete Hausdorff space whose compact subsets are all finite — such as `Papers.arxiv_2207_07242.UltrafilterSpace`, whose elements are `UltrafilterSpace.infty` and `UltrafilterSpace.nat n` ($n \in \mathbb{N}$) equipped with the ultrafilter topology determined by a free ultrafilter $\mathcal{F} \le \mathrm{cofinite}$ on $\mathbb{N}$ — the map $f : \mathrm{OnePoint}\ \mathbb{N} \to \mathrm{OnePoint}\ X$ from the compact Hausdorff space $\mathrm{OnePoint}\ \mathbb{N}$ (with $\mathbb{N}$ discrete) sending $\infty \mapsto \infty$ and $n \mapsto \mathrm{coe}\ (\mathrm{UltrafilterSpace.nat}\ n)$ is continuous, but its image $(\mathrm{OnePoint}\ X) \setminus \{\mathrm{coe}\ \mathrm{UltrafilterSpace.infty}\}$ is not closed in $\mathrm{OnePoint}\ X$ because $\{\mathrm{UltrafilterSpace.infty}\}$ is not open in $X$.
- **Formalization**:
  - Counterexample without compact generation:
    `Papers.arxiv_2207_07242.UltrafilterSpace`,
    `Papers.arxiv_2207_07242.not_weaklyLocallyCompactSpace_ultrafilterSpace`,
    `Papers.arxiv_2207_07242.not_weakHausdorffSpace_onePoint_ultrafilterSpace`, and
    `Papers.arxiv_2207_07242.not_compactlyGeneratedSpace_ultrafilterSpace` in
    `Papers/arxiv_2207_07242/DeltaHausdorff.lean`.
  - Repaired general theorem and all three concrete instances ($\mathbb{Q}$, $\mathbb{R}^\omega$,
    and $[0, 1]^\omega$):
    `Papers.arxiv_2207_07242.uWeakHausdorffSpace_onePoint`,
    `Papers.arxiv_2207_07242.weakHausdorffSpace_onePoint`,
    `Papers.arxiv_2207_07242.onePoint_weakHausdorff_not_t2_of_not_weaklyLocallyCompact`
    (assuming `[T2Space X] [CompactlyGeneratedSpace X]`),
    `Papers.arxiv_2207_07242.onePoint_rat_weakHausdorff_not_t2`,
    `Papers.arxiv_2207_07242.onePoint_pi_nat_real_weakHausdorff_not_t2`,
    `Papers.arxiv_2207_07242.pathConnectedSpace_onePoint_pi_nat_real`,
    `Papers.arxiv_2207_07242.onePoint_uniformFun_nat_unitInterval_weakHausdorff_not_t2`, and
    `Papers.arxiv_2207_07242.pathConnectedSpace_onePoint_uniformFun_nat_unitInterval` in
    `Papers/arxiv_2207_07242/DeltaHausdorff.lean`.

## Source & Attribution

- **Title**: *Constructing arcs from paths using Zorn's Lemma*
- **Author(s)**: Jeremy Brazas
- **Copyright**: Copyright © 2022 Jeremy Brazas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.07242 (`arXiv:2207.07242v1`); DOI: https://doi.org/10.1216/rmj.2024.54.965; *Rocky Mountain Journal of Mathematics* 54(4): 965–974 (August 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, remarks, examples, propositions, lemmas, and theorems in `arXiv:2207.07242v1` are
formalized inside `namespace Papers.arxiv_2207_07242` and verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). See [Formalization Notes](#formalization-notes) for a
statement discrepancy note concerning the compact generation hypothesis in Section 2, Example 4
(repaired together with an explicit counterexample).

## Module Structure

- `Papers/arxiv_2207_07242/Defs.lean`:
  - Loops (`IsLoop`) and path reparameterizations (`IsReparameterization`).
  - Path-connectedness (`IsPathConnectedSpace`) and arcwise connectedness (`ArcwiseConnectedSpace`,
    Section 1, Definition 1), with `ArcwiseConnectedSpace.isPathConnectedSpace`.
  - Spaces permitting loop deletion (`PermitsLoopDeletion`, Section 1, Definition 2), subinterval
    and sequence-agreement loop deletion (`PermitsLoopDeletion.eq_of_subinterval`,
    `PermitsLoopDeletion.eq_zero_of_eq_on_seq`, Figure 1), and Hausdorff loop
    deletion (`PermitsLoopDeletion.of_t2Space`, Section 1, Remark 1).
  - Loop-cancellations $\mathscr{U} \in \mathscr{L}(\alpha)$ (`IsLoopCancellation`,
    `LoopCancellation`), the partial order $\mathscr{V} \ge \mathscr{U}$ on $\mathscr{L}(\alpha)$,
    and collapsible loop-cancellations (`IsCollapsible`, `LoopCancellation.IsCollapsible`,
    Section 1, Definition 3) with `LoopCancellation.isCollapsible_of_isMaximal` (Section 1,
    Remark 2).
- `Papers/arxiv_2207_07242/LoopReduction.lean`:
  - Collapsing functions $\Gamma_{\mathscr{U}} : [0, 1] \to [0, 1]$ (`IsCollapsingFunction`),
    existence for any collapsible collection (`exists_isCollapsingFunction`,
    `LoopCancellation.IsCollapsible.exists_isReduction`), uniqueness up to increasing homeomorphism
    (`IsCollapsingFunction.exists_homeomorph_comp_eq`), and the ternary Cantor function example
    (`cantorUnitInterval`, `cantorUnitInterval_eq_on_closure_Ioo_of_disjoint_cantorSet`).
  - Collapsed paths $\alpha_{\mathscr{U}}$ and $\mathscr{U}$-reductions
    (`LoopCancellation.collapsedPath`, `LoopCancellation.IsReductionWith`,
    `LoopCancellation.IsReduction`, `LoopCancellation.existsUnique_isReductionWith`,
    `LoopCancellation.isReparameterization_of_isReduction`, Section 1, Definition 4).
  - Injectivity of $\mathscr{U}$-reductions for maximal loop-cancellations
    (`LoopCancellation.injective_of_isReduction_of_isMaximal`, Proposition 2).
  - Existence of a maximal loop-cancellation via Zorn's Lemma
    (`exists_isMaximal_loopCancellation`, Lemma 3).
  - Direct proof that every path-connected Hausdorff space is arcwise connected
    (`arcwiseConnectedSpace_of_isPathConnectedSpace_of_t2Space`, Theorem 1).
- `Papers/arxiv_2207_07242/LoopExamples.lean`:
  - Section 1, L121 (Cantor collapsing function): connected components of
    $[0, 1] \setminus C$ (`cantorComplComponents`, `cantorComplComponents_def`,
    `mem_cantorComplComponents_iff`), collapsible interval collection property
    (`isCollapsibleIntervalCollection_cantorComplComponents`), and proof that the ternary Cantor
    function `cantorUnitInterval` is a collapsing function for `cantorComplComponents`
    (`isCollapsingFunction_cantorUnitInterval`).
  - Section 1, L142 (non-uniqueness of maximal reductions): maximal loop-cancellations
    `leftHalfLoopCancellation` ($\{(0, 1/2)\}$) and `threeQuartersLoopCancellation`
    ($\{(1/4, 1)\}$) on $(\beta \cdot \beta^{-}) \cdot \gamma$
    (`isMaximal_leftHalfLoopCancellation`, `isReduction_leftHalfLoopCancellation`,
    `isMaximal_threeQuartersLoopCancellation`, `isReduction_threeQuartersLoopCancellation`),
    non-reparameterizability for paths with disjoint open-interior images
    (`not_isReparameterization_of_disjoint_Ioo`), and the concrete parabolic witness in
    $\mathbb{R} \times \mathbb{R}$ (`exampleUpperArc`, `exampleLowerArc`,
    `injective_exampleUpperArc`, `injective_exampleLowerArc`,
    `disjoint_exampleUpperArc_exampleLowerArc`, `exists_distinct_maximal_reductions`).
- `Papers/arxiv_2207_07242/DeltaHausdorff.lean`:
  - Weakly Hausdorff and $\Delta$-Hausdorff spaces (reusing canonical `_root_.WeakHausdorffSpace` /
    `UWeakHausdorffSpace` from `PaperLib.Topology.Convenient.WeakHausdorff` and defining
    `DeltaHausdorffSpace`, Section 2, Definition 5) and the implication chain Hausdorff
    $\Rightarrow$ weakly Hausdorff $\Rightarrow$ $\Delta$-Hausdorff $\Rightarrow$ $T_1$
    (`UWeakHausdorffSpace.instUWeakHausdorffSpaceOfT2Space`,
    `DeltaHausdorffSpace.of_weakHausdorffSpace`, `DeltaHausdorffSpace.to_t1Space`).
  - One-point compactifications (`uWeakHausdorffSpace_onePoint`, `weakHausdorffSpace_onePoint`,
    `onePoint_t2Space_iff`, `onePoint_weakHausdorff_not_t2_of_not_weaklyLocallyCompact`), all three
    concrete spaces of Section 2, Example 4 (`onePoint_rat_weakHausdorff_not_t2`,
    `not_weaklyLocallyCompactSpace_pi_nat_real`, `onePoint_pi_nat_real_weakHausdorff_not_t2`,
    `pathConnectedSpace_onePoint_pi_nat_real`,
    `not_weaklyLocallyCompactSpace_uniformFun_nat_unitInterval`,
    `onePoint_uniformFun_nat_unitInterval_weakHausdorff_not_t2`,
    `pathConnectedSpace_onePoint_uniformFun_nat_unitInterval`), and the non-compactly generated
    counterexample `UltrafilterSpace` (`not_weaklyLocallyCompactSpace_ultrafilterSpace`,
    `not_weakHausdorffSpace_onePoint_ultrafilterSpace`,
    `not_compactlyGeneratedSpace_ultrafilterSpace`; see [Formalization Notes](#formalization-notes)).
  - Loop deletion in $\Delta$-Hausdorff spaces (`PermitsLoopDeletion.of_deltaHausdorffSpace`,
    Lemma 5).
  - Closed-embedding property of injective paths in $\Delta$-Hausdorff spaces
    (`DeltaHausdorffSpace.isClosedEmbedding_of_injective_path`, Lemma 6).
  - Arcwise connectedness of path-connected $\Delta$-Hausdorff spaces
    (`arcwiseConnectedSpace_of_isPathConnectedSpace_of_deltaHausdorffSpace`,
    `DeltaHausdorffSpace.arcwiseConnectedSpace`, Theorem 7, and
    `DeltaHausdorffSpace.exists_injective_isReduction`).
- `Papers/arxiv_2207_07242/Example7.lean`:
  - Quotient counterexample $X = [-1, 1]/\mathord{\sim}$ identifying
    $-n/(n + 1) \sim n/(n + 1)$ (`example7PosPt`, `example7NegPt`, `example7Rel`,
    `Example7SpaceX`, `example7PtA`, `example7PtB`, `example7PtA_ne_example7PtB`,
    `PathConnectedSpace Example7SpaceX`, `deltaGeneratedSpace_example7SpaceX`, `example7Path`,
    `not_permitsLoopDeletion_example7SpaceX`, `not_deltaHausdorffSpace_example7SpaceX`,
    `example7AbsMap`, `not_exists_injective_path_example7SpaceX`,
    `not_arcwiseConnectedSpace_example7SpaceX`, Section 2, Example 8).
  - Quotient counterexample $Y$ obtained by attaching $[0, 1]$ to $X$ at $0 \sim [-1]$ and
    $1 \sim [1]$ (`example7RelY`, `Example7SpaceY`, `example7Inl`, `example7AttachedArc`,
    `isClosedEmbedding_example7AttachedArc`, `PathConnectedSpace Example7SpaceY`,
    `deltaGeneratedSpace_example7SpaceY`, `not_permitsLoopDeletion_example7SpaceY`,
    `not_deltaHausdorffSpace_example7SpaceY`, `arcwiseConnectedSpace_example7SpaceY`,
    Section 2, Example 8).
- `Papers/arxiv_2207_07242.lean`: Umbrella module re-exporting all five modules.
- [Formalization Notes](#formalization-notes): Formalization note on the compact generation
  hypothesis in Section 2, Example 4.

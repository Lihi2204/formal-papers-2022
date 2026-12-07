# Cooperative Colorings of Forests (`arXiv:2204.10968v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Peter Bradshaw, *Cooperative colorings of forests*
(`arXiv:2204.10968v2`, *The Electronic Journal of Combinatorics*, 2023), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Peter Bradshaw, *Cooperative colorings of forests* (`arXiv:2204.10968v2`, *The Electronic
Journal of Combinatorics*, 2023, `CC.tex`).

1. **Partition Lemma (`PartitionLemma.lean`, Lemma 3.2)**: In the proof of Lemma 3.2, each bad
   event depends on at most $\ell^2 t d$ rather than $\ell t d$ other bad events since each
   neighbor $u \in U$ may belong to up to $\ell$ sets $B_i$; the formalization uses the sound
   bound $\ell^2 t d$, which preserves the asymptotic conclusion unchanged. The positivity
   hypothesis `1 ≤ t d` is also stated explicitly to guard `Real.log (ℓ_ℬ(d) * t(d))` and
   ensure `ℓ_ℬ(d) * t(d) = o(log d)` controls `ℓ_ℬ(d)`.
2. **Forbidden $q$-ary Tree (`ForbiddenTree.lean`, Theorem 3.3)**: In `CC.tex` (line 269), the
   proof text writes "height $h$" where "height $h - 1$" is intended, as established in
   lines 263–267 and used immediately in the induction hypothesis on line 269.
3. **Quotient-Treedepth Class (`QuotientTreeDepth.lean`, `quotientTreeDepthClass`)**: The
   finite-partition hypothesis in `quotientTreeDepthClass` is gated by `Finite V` so infinite
   vertex types cannot falsify the existence of a finite quotient `κ` when embedding arbitrary
   graphs into `GraphClass`; `HasCoopListColoringBound` and `HasBoundedBipartition` quantify
   over `[Fintype V]`, where `Finite V` holds automatically.
4. **Treedepth Upper Bound (`Treedepth.lean`, Theorem 3.4)**: For small `d` where
   `⌊(Real.log d)^ε⌋₊ = 0`, the explicit family form
   `coopListColoringNum_quotientTreeDepthClass_upper_bound` uses `max 1 ⌊(Real.log d)^ε⌋₊`,
   which agrees with `⌊(Real.log d)^ε⌋₊` for all sufficiently large `d` and implies the exact
   `⌊(Real.log d)^ε⌋₊` statement in
   `coopListColoringNum_upper_bound_of_subset_quotientTreeDepthClass`.

## Source & Attribution

- **Title**: *Cooperative Colorings of Forests*
- **Author(s)**: Peter Bradshaw
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2204.10968v2 (`arXiv:2204.10968v2`); DOI: https://doi.org/10.37236/11461; *The Electronic Journal of Combinatorics*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, corollary, and concluding remark proved in
`CC.tex` is formalized in `namespace Papers.arxiv_2204_10968`
and proved entirely under **standard Lean axioms** (zero custom axioms and zero `sorry`s).
Background results cited in the paper's proofs are reused directly from existing library
modules proved under standard Lean axioms:

- **Haxell's independent transversal theorem** (used for $m(d) \le \ell(d) \le 2d$):
  imported from `PaperLib.Combinatorics.SimpleGraph.BorodinKostochka`.
- **Symmetric Lovász Local Lemma** (Lemma 3.1):
  imported from `PaperLib.Probability.Combinatorics.LovaszLocalLemma`
  (`ProbabilityTheory.exists_forall_notMem_of_symmetric_lovasz_local_lemma`).
- **Rooted-tree combinatorics, degree bounds, and graph classes**:
  imported from `PaperLib.Combinatorics.SimpleGraph.RootedTree`,
  `PaperLib.Combinatorics.SimpleGraph.KonigRay`,
  `PaperLib.Combinatorics.CoarseWiring.Basic`, and
  `PaperLib.Combinatorics.HereditaryGraph.Speed`.

Note: The introduction and conclusion also recall the previously published forest upper bound
$\ell_{\mathcal F}(d) \le (1 + o(1)) \log_{4/3} d$ of Aharoni, Berger, Chudnovsky, Havet, and
Jiang (2020) as external context; the present formalization proves all original results of
Bradshaw (`arXiv:2204.10968v2`), including the matching lower and upper bounds for star forests
and the forest lower bound chain.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2204_10968` | Top-level export module |
| `Papers.arxiv_2204_10968.Defs` | Degree bounds, independent transversals, Haxell bound, cooperative and list colorings, $m_{\mathcal H}(d)$, $\ell_{\mathcal H}(d)$, graph classes, adapted colorings |
| `Papers.arxiv_2204_10968.LowerBound` | Recursive edge-colored star-forest family $(G_t, \varphi_t)$, vertex/degree recurrence, Theorem 2.1 |
| `Papers.arxiv_2204_10968.PartitionLemma` | Bounded bipartitions, uniform subset sampling, finite LLL step, Lemma 3.2, direct star-forest upper bound |
| `Papers.arxiv_2204_10968.ForbiddenTree` | Complete $q$-ary trees of height $h$, abstract characterization, iterated logarithm $\log^{(k)} d$, Theorem 3.3, star-forest corollary ($q = h = 2$) |
| `Papers.arxiv_2204_10968.QuotientTreeDepth` | Quotient graphs, rooted-tree closures, treedepth, treedepth-drop lemma, quotient-treedepth bipartition |
| `Papers.arxiv_2204_10968.Treedepth` | Inductive asymptotic analysis, Theorem 3.4, star-forest corollary ($h = 2$) |
| `Papers.arxiv_2204_10968.Conclusion` | Ratio convergence for $m_{\mathcal S}(d)$ and $\ell_{\mathcal S}(d)$, Section 4 chain, finite-tree embedding and necessary condition for $\Theta(\log d)$ forest families |

## Result Correspondence (`CC.tex`)

| Paper Item | Lean Declaration (`Papers.arxiv_2204_10968.*`) |
| --- | --- |
| Section 1: Independent transversal equivalence | `hasCooperativeColoring_iff_hasIndependentTransversal`, `hasCooperativeListColoring_iff_hasIndependentTransversal` |
| Section 1: List coloring equivalence | `hasListColoring_iff_hasCooperativeListColoring` |
| Section 1: $m_{\mathcal H}(d) \le \ell_{\mathcal H}(d) \le 2d$ | `coopColoringNum_le_coopListColoringNum`, `coopListColoringNum_le_two_mul` |
| Section 2: Adapted coloring equivalence | `exists_isAdaptedSimpleColoring_iff_hasCooperativeColoring`, `exists_isAdaptedColoring_iff_hasCooperativeColoring` |
| Theorem 2.1 (star-forest lower bound) | `coopColoringNum_starForestClass_lower_bound`, `coopColoringNum_forestClass_lower_bound` |
| Lemma 3.1 (symmetric Lovász Local Lemma) | `ProbabilityTheory.exists_forall_notMem_of_symmetric_lovasz_local_lemma` |
| Lemma 3.2 (partition lemma) | `coopListColoringNum_partition_lemma` |
| Section 3: Direct star-forest upper bound | `coopListColoringNum_starForestClass_upper_bound`, `coopColoringNum_starForestClass_upper_bound` |
| Theorem 3.3 (forbidden $q$-ary tree upper bound) | `coopListColoringNum_forbidden_qAryTree_upper_bound`, `coopListColoringNum_subgraphFreeClass_qAryTree_upper_bound_of_two_le` |
| Section 3: Star-forest corollary ($q = h = 2$) | `coopListColoringNum_starForestClass_upper_bound_via_forbidden` |
| Theorem 3.4 (quotient-treedepth upper bound) | `coopListColoringNum_quotientTreeDepthClass_upper_bound`, `coopListColoringNum_upper_bound_of_subset_quotientTreeDepthClass` |
| Section 3: Star-forest corollary ($h = 2$) | `coopListColoringNum_starForestClass_upper_bound_via_td` |
| Abstract / Section 1: $m_{\mathcal S}(d), \ell_{\mathcal S}(d) = (1 + o(1)) \frac{\log d}{\log \log d}$ | `coopColoringNum_starForestClass_tendsto_one`, `coopListColoringNum_starForestClass_tendsto_one` |
| Section 4: Forest chain & necessary condition | `forest_chain_lower_bound`, `conclusion_tree_subgraph_frequently`, `conclusion_tree_subgraph_infinite` |

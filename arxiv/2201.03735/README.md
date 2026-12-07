# Formalization of Sadhukhan (`arXiv:2201.03735`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arpan Sadhukhan's note *"A Combinatorial Proof of the Existence of Dense subsets in $\mathbb{R}$ without the 'Steinhaus' like Property"* (`arXiv:2201.03735`, *The American Mathematical Monthly*, DOI `10.1080/00029890.2022.2144665`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

Source: `main.tex` (Arpan Sadhukhan, *A Combinatorial Proof of the Existence of Dense subsets in $\mathbb{R}$ without the "Steinhaus" like Property*, `arXiv:2201.03735`).

None.

## Source & Attribution

- **Title**: *A Combinatorial Proof of the Existence of Dense subsets in R without the "Steinhaus" like Property*
- **Author(s)**: Arpan Sadhukhan
- **Copyright**: Copyright © 2022 Arpan Sadhukhan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.03735 (`arXiv:2201.03735v1`); DOI: https://doi.org/10.1080/00029890.2022.2144665; Published (math.CA, DOI 10.1080/00029890.2022.2144665)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, intermediate graph-theoretic and real-analytic steps, the main existence theorem, and the Steinhaus-theorem Lebesgue non-measurability argument from `main.tex` are formalized completely inside `namespace Papers.arxiv_2201_03735` under standard Lean axioms.

## Module Structure

- [`Papers/arxiv_2201_03735.lean`](Papers/arxiv_2201_03735/): root module exporting the full formalization (`Papers.arxiv_2201_03735`).
- [`Papers/arxiv_2201_03735/DifferenceGraph.lean`](Papers/arxiv_2201_03735/DifferenceGraph.lean):
  - `triadicOddSet`: the dense triadic rational set $S = \{2N + (2k + 1)/3^n : |2k + 1| < 3^n,\, N, k \in \mathbb{Z},\, n \in \mathbb{N}\}$, with `dense_triadicOddSet` and `exists_mem_triadicOddSet_Ioo`.
  - `triadicDiffGraph`: the simple graph $G$ on $\mathbb{R}$ where $a \sim b \iff |a - b| \in S$.
  - `walk_sub_repr`, `odd_closed_walk_zero_eq_triadic`, `triadic_odd_ne_zero`, `even_length_closed_walk_triadicDiffGraph`, `no_odd_cycle_triadicDiffGraph`, `isBipartite_triadicDiffGraph`: parity invariant along walks showing $G$ has no odd cycles and is bipartite.
- [`Papers/arxiv_2201_03735/NonSteinhausSet.lean`](Papers/arxiv_2201_03735/NonSteinhausSet.lean):
  - `componentRep`, `componentEvenPart`, `nonSteinhausSet`: choice of a base vertex $v_\alpha$ in each connected component $\alpha$ of $G$, the even-distance subset $P_\alpha$, and $P = \bigcup_\alpha P_\alpha$.
  - `isBipartiteWith_nonSteinhausSet`, `dense_nonSteinhausSet`, `dense_compl_nonSteinhausSet`: $P$ and $P^c$ form a dense bipartition of $G$.
  - `disjoint_nonSteinhausSet_sub_triadicOddSet`, `disjoint_compl_nonSteinhausSet_sub_triadicOddSet`: $(P - P) \cap S = \emptyset$ and $(P^c - P^c) \cap S = \emptyset$.
  - `exists_dense_subset_no_interval_diff`, `exists_dense_subset_no_Ioo_diff`, `exists_dense_subset_interior_diff_empty`: main existence theorem in order-connected non-degenerate interval, open-interval, and empty-interior formulations.
  - `not_nullMeasurableSet_of_no_interval_diff`, `not_measurableSet_of_no_interval_diff`, `not_nullMeasurableSet_nonSteinhausSet`, `not_measurableSet_nonSteinhausSet`: Lebesgue (and Borel) non-measurability via the Steinhaus theorem.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2201_03735'
lake exe axioms --module 'Papers.arxiv_2201_03735'
```

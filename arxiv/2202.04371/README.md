# Hypergraph characterization of split matroids (`arXiv:2202.04371`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Kristóf Bérczi, Tamás Király, Tamás Schwarcz, Yutaro Yamaguchi,
and Yu Yokoi, *"Hypergraph characterization of split matroids"* (`arXiv:2202.04371`, *Journal of
Combinatorial Theory, Series A*, 2023, DOI `10.1016/j.jcta.2022.105697`), constructed under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
custom or external axioms.

## Source & Attribution

- **Title**: *Hypergraph characterization of split matroids*
- **Author(s)**: Kristóf Bérczi, Tamás Király, Tamás Schwarcz, Yutaro Yamaguchi, Yu Yokoi
- **Copyright**: Copyright © 2023 Kristóf Bérczi, Tamás Király, Tamás Schwarcz, Yutaro Yamaguchi, Yu Yokoi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.04371 (`arXiv:2202.04371v1`); DOI: https://doi.org/10.1016/j.jcta.2022.105697; Journal of Combinatorial Theory, Series A
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Faithfulness**: All definitions, structural propositions, theorems, remarks, and counterexample witnesses in `split.tex` are formalized on canonical `Mathlib` and `PaperLib` matroid, affine/polyhedral, and vector-matroid carriers inside `namespace Papers.arxiv_2202_04371`.
- **Formalization notes**: None (`## Formalization Notes`).

## Module Map

| Module | Summary |
| --- | --- |
| `Papers/arxiv_2202_04371.lean` | Root import umbrella exporting all 15 modules |
| `CyclicFlats.lean` | Proper cyclic flats, cyclic-flat axiom systems, matroid reconstruction (`ofCyclicFlats`, `eq_of_cyclicFlats_eq`), and cyclic-flat structural lemmas |
| `MinorsAndWheels.lean` | Uniform matroids (`IsUniform`), uniform minor criterion, connected deletion-contraction, minor/nearly-closed classes, direct-sum minor lemmas, and $M(\mathcal{W}_2)$ (`wheelTwo`, `connected_hasIsoMinor_wheelTwo_of_not_isUniform`) |
| `ElementarySplit.lean` | Hypergraph conditions (`HypergraphSplitH1`–`HypergraphSplitH4`), `elementarySplitOfHypergraph`, `IsElementarySplit`, `IsNonRedundantSplitRep`, paving inclusion, cyclic-flat description, closure under truncation/duality/minors, and uniformity on hyperedges |
| `PolytopeSplits.lean` | Polyhedral splits (`IsPolytopeSplit`, `splitHyperplane`, `AreCompatibleSplitHyperplanes`), base-hull cube (`baseHullCube`), flat faces (`flatFace`), flacets (`IsFlacet`, `IsSplitFlacet`), `IsSplitMatroid`, flat-face dimension formulas, and hypersimplex coincidence on connected matroids |
| `FlacetStructure.lean` | Flacet connectedness characterization, cardinality/cyclicity characterization of split flacets, and rank-intersection compatibility criterion |
| `FlacetCharacterization.lean` | Flacet-inequality description of base polytopes (`mem_basePolytope_iff_forall_isFlacet`) and equivalence `IsSplitMatroid ↔ IsElementarySplit` on connected matroids |
| `ExcludedMinorElem.lean` | Excluded minor `excludedMinorElem` ($U_{0,1} \oplus U_{1,2} \oplus U_{1,1}$), clutter and separator decomposition, `isElementarySplit_iff_not_hasIsoMinor_excludedMinorElem`, truncation non-split witness `truncFourUnifOneTwo`, and nearly-elementary-split obstructions |
| `BinarySplit.lean` | Family (a) (`parallelExtUnif`) and Family (b) (rank-`2` / corank-`2` connected binary matroids via `parallelClasses`), plus $F_7$, $F_7^*$, and $M(K_4)$ |
| `BinarySplitClassification.lean` | Binary affine geometry $AG(3,2)$ (`affineGeomZMod2`), Acketa's theorem (`isPaving_binary_connected_rk_three_corank_three_classification`), non-paving hypergraph classification, and `connected_binary_elementarySplit_iff` |
| `SplitExcludedMinors.lean` | Isomorphism invariance and equivalence between hyperplane-split (`IsHyperplaneSplitMatroid`) and flacet-split (`IsSplitMatroid`) definitions on finite matroids |
| `SplitComponentStructure.lean` | Connected-component and direct-sum characterization (`isHyperplaneSplitMatroid_iff_forall_connectedComponents`, `isHyperplaneSplitMatroid_sum_iff`) and `IsElementarySplit.isHyperplaneSplitMatroid` |
| `SplitDualityAndMinors.lean` | Closure of finite split matroids under duality (`isHyperplaneSplitMatroid_dual_iff`, `isSplitMatroid_dual_iff`) and taking minors |
| `ElementarySplitEquiv.lean` | Theorem 11 (`elementarySplit_four_equiv`, `elementarySplit_four_equiv_isSplitMatroid`), paving/sparse paving hypergraph characterizations, $M(\mathcal{W}_2) \oplus M(\mathcal{W}_2)$ disconnected excluded-minor characterization, and Theorem 13 (`connected_binary_isSplitMatroid_iff`) |
| `ConnectedExcludedMinorModels.lean` | Models `splitExclMinorS1`–`splitExclMinorS4`, proper-minor splitness via `isSplitMatroid_of_ncard_le_five`, and frame recognition theorems |
| `ConnectedSplitExcludedMinors.lean` | Theorem 12 (`connected_excludedMinor_isHyperplaneSplitMatroid_iff`, `connected_excludedMinor_isSplitMatroid_iff`) classifying all connected excluded minors for split matroids |

## Formalized Results Correspondence

| Paper Location (`split.tex`) | Mathematical Statement | Lean Declaration(s) |
| --- | --- | --- |
| Section 1–2 | Cyclic-flat axiom system and matroid reconstruction | `IsCyclicFlatSystem`, `ofCyclicFlats`, `exists_matroid_cyclicFlats_iff`, `eq_of_cyclicFlats_eq` |
| Section 2 | Uniform minor characterization | `IsUniform`, `unif_hasIsoMinor_unif_iff`, `unif_hasIsoMinor_unif_two_four_iff` |
| Section 2 (`prop:connected`) | Connected deletion-contraction theorem | `connected_contractElem_or_deleteElem_connected` |
| Section 2 (`prop:nearly`) | Nearly-$\mathcal{M}$ classes are minor-closed | `IsMinorClosedOn.isNearlyOn`, `IsIsoMinorClosed.isNearly` |
| Section 2 (`prop:w2`) | Connected non-uniform matroids have a $M(\mathcal{W}_2)$-minor | `wheelTwo`, `isIso_wheelTwo_of_rank_two_four_elem`, `connected_hasIsoMinor_wheelTwo_of_not_isUniform` |
| Section 2 | Flat-face direct-sum decomposition, dimension, and affine hull | `flatFace_eq_basePolytope_disjointSum`, `affineDim_flatFace_eq`, `coe_affineSpan_basePolytope_eq`, `baseHullCube_eq_hypersimplex_of_connected` |
| Section 2 (`prop:flacet`) | Flacet characterization and split compatibility on connected matroids | `isFlacet_iff_isProperFlat_connected`, `isSplitFlacet_iff_two_le_ncard`, `isSplitFlacet_iff_isCyclic`, `areCompatibleSplitHyperplanes_iff_ncard_inter_le` |
| Section 3 (`thm:hyp`, `eq:h1`–`eq:h4`) | Hypergraph construction and rank formula for elementary split matroids | `HypergraphSplitH1`–`HypergraphSplitH4`, `elementarySplitOfHypergraph`, `elementarySplitOfHypergraph_eRk_eq`, `elementarySplitOfHypergraph_rank_eq_of_h2` |
| Section 3 | Non-redundant split representations, paving inclusion, and cyclic flats | `IsNonRedundantSplitRep`, `IsElementarySplit.exists_nonRedundantSplitRep`, `isPaving_isElementarySplit`, `elementarySplitOfHypergraph_isCyclicFlat_iff` |
| Section 3 | Paving and sparse paving hypergraph characterizations | `isPaving_iff_exists_nonRedundantSplitRep`, `isSparsePaving_iff_exists_nonRedundantSplitRep` |
| Section 3 | Truncation witness $(U_{1,2}^{\oplus 4})_3$ is not split | `truncFourUnifOneTwo`, `not_isElementarySplit_truncFourUnifOneTwo`, `not_isSplitMatroid_truncFourUnifOneTwo` |
| Section 3 (`thm:closed`) | Closure of elementary split matroids under truncation, duality, and minors | `IsElementarySplit.truncation`, `IsElementarySplit.dual`, `IsElementarySplit.delete`, `IsElementarySplit.contract`, `IsElementarySplit.isMinor` |
| Section 3 (`thm:uniform`) | Restrictions to and contractions of hyperedges are uniform | `elementarySplitOfHypergraph_restrict_isIso_unif`, `elementarySplitOfHypergraph_contract_isIso_unif` |
| Section 4 (`thm:equiv`, Theorem 11) | Four-way equivalence of elementary split matroids (`(i)`–`(iv)`) | `elementarySplit_four_equiv`, `elementarySplit_four_equiv_isSplitMatroid`, `isElementarySplit_iff_not_hasIsoMinor_excludedMinorElem`, `isSplitMatroid_iff_isElementarySplit_of_connected` |
| Section 5.1 (`sec:app`) | Connected-component / direct-sum, duality, and minor closure of split matroids | `isSplitMatroid_iff_forall_connectedComponents`, `isSplitMatroid_sum_iff`, `isSplitMatroid_dual_iff`, `isSplitMatroid_isMinor` |
| Section 5.1 (`sec:app`) | Unique disconnected excluded minor $M(\mathcal{W}_2) \oplus M(\mathcal{W}_2)$ | `not_isSplitMatroid_wheelTwo_sum_wheelTwo`, `isSplitMatroid_of_properMinor_wheelTwo_sum_wheelTwo`, `disconnected_excludedMinor_isSplitMatroid_iff` |
| Section 5.1 (`fig:S`, Theorem 12) | Complete connected excluded-minor classification ($S_1, S_2, S_3, S_4$) | `splitExclMinorS1`–`splitExclMinorS4`, `connected_excludedMinor_isHyperplaneSplitMatroid_iff`, `connected_excludedMinor_isSplitMatroid_iff` |
| Section 5.2 (`sec:binary`, Theorem 13) | Complete classification of connected binary split matroids (`(a)`, `(b)`, `(c)`) | `parallelExtUnif`, `affineGeomZMod2`, `isPaving_binary_connected_rk_three_corank_three_classification`, `connected_binary_elementarySplit_iff`, `connected_binary_isSplitMatroid_iff` |

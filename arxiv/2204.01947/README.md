# Tournaments and Even Graphs are Equinumerous

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of:

- **Authors**: Gordon F. Royle, Cheryl E. Praeger, S. P. Glasby, Saul D. Freedman, and Alice Devillers
- **Paper**: *Tournaments and Even Graphs are Equinumerous*, *J. Algebraic Combin.* **57** (2023), 515–524
- **Source**: [`arXiv:2204.01947v2`](https://arxiv.org/abs/2204.01947) (`v2`, updated 2022-11-18; `tournaments-arxiv.tex`)

## Formalization Notes

None.

All compiled definitions, lemmas, corollaries, theorems, counting identities, and concrete
finite examples in Gordon F. Royle, Cheryl E. Praeger, S. P. Glasby, Saul D. Freedman, and Alice
Devillers, *Tournaments and Even Graphs are Equinumerous* (`arXiv:2204.01947` v2,
`tournaments-arxiv.tex`) match their formalized counterparts in
Lean without mathematical discrepancy. Theorem 1.1, stated in the paper
for $n \ge 2$, also holds for $n = 0$ and $n = 1$ (where both isomorphism-class counts equal $1$)
and is proved in full generality for all finite vertex types `V` and all $n \in \mathbb{N}$.

## Source & Attribution

- **Title**: *Tournaments and Even Graphs are Equinumerous*
- **Author(s)**: Gordon F. Royle, Cheryl E. Praeger, S. P. Glasby, Saul D. Freedman, Alice Devillers
- **Copyright**: Copyright © 2022 Gordon F. Royle, Cheryl E. Praeger, S. P. Glasby, Saul D. Freedman, Alice Devillers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.01947 (`arXiv:2204.01947` v2); DOI: https://doi.org/10.1007/s10801-022-01197-0; J. Algebraic Combin. 57 (2023), 515-524
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package provides a complete, `sorry`-free formalization of all compiled definitions,
lemmas, corollaries, theorems, counting formulas, and explicit finite examples in `arXiv:2204.01947`.
Every declaration lives inside `namespace Papers.arxiv_2204_01947` with `scoped` instances and
rewrite rules, and every theorem is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no unproven external hypotheses or conditional assumptions.

As a modest strengthening, the main theorem (Theorem 1.1), stated in the paper for
$n \ge 2$, is proved for every finite vertex type `V`
(`Papers.arxiv_2204_01947.card_evenIsoClass_eq_card_tournamentIsoClass`) and every $n \in \mathbb{N}$
(`Papers.arxiv_2204_01947.card_evenIsoClass_fin_eq_card_tournamentIsoClass`), including the
degenerate cases $n = 0$ and $n = 1$ where both counts equal $1$
(`card_evenIsoClass_fin_zero`, `card_tournamentIsoClass_fin_zero`, `card_evenIsoClass_fin_one`,
`card_tournamentIsoClass_fin_one`). The 4-vertex counts illustrated in Figures 1 and 2
are likewise formally verified
(`card_graphIsoClass_fin_four`, `card_evenIsoClass_fin_four`, `card_oddIsoClass_fin_four`,
`card_tournamentIsoClass_fin_four`).

## Mathematical Overview

All declarations below live in `namespace Papers.arxiv_2204_01947`:

1. **Permutation actions and unlabelled graphs (Sections 1–2)**:
   `Equiv.Perm V` acts on `SimpleGraph V` and `Digraph V`, with orbits corresponding to isomorphism
   classes (`GraphIsoClass`, `DigraphIsoClass`) and stabilizers to automorphism groups.
   Cauchy–Frobenius orbit counting (`card_orbitRel_quotient_eq_average_fixedBy`) and the
   identification of $g$-fixed graphs with Boolean colourings of `edgePerm g`-orbits yield
   $|\mathrm{GraphIsoClass}(V)| = \frac{1}{|V|!} \sum_{g} 2^{c(g_E)}$.
2. **Self-paired arc orbits and unlabelled tournaments (Section 3)**:
   `Equiv.Perm V` acts on ordered distinct vertex pairs `ArcPair V` via `arcPerm`,
   commuting with arc reversal `ArcPair.rev` and projecting $2$-to-$1$ onto `EdgePair V`.
   An arc permutation has a self-paired orbit (`IsSelfPairedArcOrbit`) if and only if
   `orderOf g` is even (`exists_isSelfPairedArcOrbit_iff_even_orderOf`), whence every finite
   tournament has an odd-order automorphism group (`odd_card_iso_of_isTournament`) and unlabelled
   tournaments are counted by $\frac{1}{|V|!} \sum_{|g| \text{ odd}} 2^{c(g_E)}$.
3. **Orientation independence, edge signs, and odd/even graphs (Sections 1 & 4)**:
   Edge sense reversal (`ReversesEdge`) and Andersson's theorem
   (`odd_reversedEdgeCount_iff_of_isOrientationOf`) show that edge-reversal parity is independent
   of orientation. Over a linear order, sense reversal coincides with permutation inversions
   (`IsInversion`). The edge-sign homomorphism `autSignHom` (and its explicit rational ratio
   product `finAutSignRatio` on `Fin n`) yields the dichotomy that a finite graph is odd if and
   only if exactly half of its automorphisms are odd (`card_isOddAut_eq_half_iff_isOddGraph`).
4. **Cycle inversion parity, odd-graph counting, and main theorem (Sections 1 & 4)**:
   An `edgePerm g`-orbit contains an odd number of inversions iff it is the undirected image of a
   self-paired `arcPerm g`-orbit (`odd_orbitInversionCount_iff_exists_isSelfPairedArcOrbit`).
   Double counting pairs $(X, g)$ with $g$ an odd automorphism of an odd graph $X$ via
   `oddAutSigmaEquivFixedByOddInversion` yields
   $|\mathrm{OddIsoClass}(V)| = \frac{1}{|V|!} \sum_{|g| \text{ even}} 2^{c(g_E)}$.
   Adding the tournament and odd-graph counts recovers the graph count, establishing
   `Fintype.card (EvenIsoClass V) = Fintype.card (TournamentIsoClass V)`.

## Section-to-Module Mapping

| Paper Section | Module | Contents |
|:--- |:--- |:--- |
| Umbrella export | [`Papers.arxiv_2204_01947`](Papers/arxiv_2204_01947/) | Re-exports all seven paper submodules |
| Sections 1–2 | [`GraphAction.lean`](Papers/arxiv_2204_01947/GraphAction.lean) | Cauchy–Frobenius theorem (Theorem 2.1), `SimpleGraph`/`Digraph` actions, graph counting (Equation (1)), `Fin 4` example |
| Section 3 (orbits) | [`ArcOrbits.lean`](Papers/arxiv_2204_01947/ArcOrbits.lean) | `ArcPair`, `IsSelfPairedArcOrbit`, Lemma 3.1, Corollary 3.2, `Fin 4` & `Fin 3` witnesses |
| Section 3 (counting) | [`TournamentCount.lean`](Papers/arxiv_2204_01947/TournamentCount.lean) | `TournamentIsoClass`, fixed-tournament bijections, Theorem 3.3, Equation (2) |
| Sections 1 & 4 (parity) | [`OddGraph.lean`](Papers/arxiv_2204_01947/OddGraph.lean) | `ReversesEdge`, Andersson's theorem, `IsOddGraph`/`IsEvenGraph`, `IsInversion` |
| Sections 1 & 4 (sign) | [`EdgeSign.lean`](Papers/arxiv_2204_01947/EdgeSign.lean) | `autSignHom`/`finAutSignRatio` (Lemma 4.1), Corollary 4.2, `OddIsoClass`/`EvenIsoClass`, Figure 1 `Fin 4` witnesses |
| Section 4 (cycles) | [`CycleInversion.lean`](Papers/arxiv_2204_01947/CycleInversion.lean) | `orbitInversionCount`, cycle inversion parity (Lemma 4.3), Section 4 `Fin 4` inversion witnesses |
| Sections 1 & 4 (main) | [`OddGraphCount.lean`](Papers/arxiv_2204_01947/OddGraphCount.lean) | Double counting, Theorem 4.4 / Equation (3), Theorem 1.1, `Fin 0`/`Fin 1`/`Fin 2`/`Fin 4` counts |

## Main Source Correspondence

All declarations below are in `namespace Papers.arxiv_2204_01947`:

| Source Item | Lean Declaration(s) |
|:--- |:--- |
| Theorem 2.1 (Cauchy–Frobenius Theorem) | `card_orbitRel_quotient_eq_average_fixedBy` |
| Equation (1) (unlabelled graphs) | `card_graphIsoClass_mul_factorial`, `card_graphIsoClass_eq_average`, `card_graphIsoClass_eq_average_fin` |
| Section 2 `(1,2,3,4)` example | `orbitCount_edgePerm_finRotate_four`, `card_fixedBy_graph_finRotate_four` |
| Section 3 `(1,2,3,4)` example | `orbitCount_arcPerm_finRotate_four`, `isSelfPairedArcOrbit_finRotate_four` |
| Lemma 3.1 | `exists_isSelfPairedArcOrbit_iff_even_orderOf` |
| Corollary 3.2 | `odd_orderOf_mem_stabilizer_of_isTournament`, `odd_orderOf_iso_of_isTournament`, `odd_card_iso_of_isTournament` |
| Theorem 3.3, Equation (2) | `card_tournamentIsoClass_mul_factorial`, `card_tournamentIsoClass_eq_average`, `card_tournamentIsoClass_eq_average_fin` |
| Andersson's theorem (Section 1) | `prod_revSign_eq_of_isOrientationOf`, `odd_reversedEdgeCount_iff_of_isOrientationOf` |
| Lemma 4.1 ($\mathrm{sgn}_X$ homomorphism) | `autSignHom`, `finAutSignRatio`, `finAutSignRatio_one`, `finAutSignRatio_mul`, `coe_autSignHom_eq_finAutSignRatio` |
| Corollary 4.2 | `two_mul_ncard_isOddAut_iff_isOddGraph`, `two_mul_card_isOddAut_iff_isOddGraph`, `card_isOddAut_eq_half_iff_isOddGraph` |
| Figure 1 (`Fin 4` graphs) | `isOddGraph_top_fin_four`, `isEvenGraph_bot_fin_four`, `isEvenGraph_cycleGraph_four`, `card_graphIsoClass_fin_four`, `card_evenIsoClass_fin_four`, `card_oddIsoClass_fin_four` |
| Figure 2 (`Fin 4` tournaments) | `card_tournamentIsoClass_fin_four` |
| Lemma 4.3 | `odd_orbitInversionCount_iff_exists_isSelfPairedArcOrbit` |
| Section 4 `(1,2,3,4)` inversions | `isInversion_finRotate_four_adj`, `orbitInversionCount_finRotate_four_adj`, `orbitInversionCount_finRotate_four_diag` |
| Theorem 4.4, Equation (3) | `card_fixedBy_odd_inversionEdgeCount_of_even_orderOf`, `card_oddIsoClass_mul_factorial`, `card_oddIsoClass_eq_average`, `card_oddIsoClass_eq_average_fin` |
| `#Graphs = #Tournaments + #OddGraphs` | `card_graphIsoClass_eq_card_tournamentIsoClass_add_card_oddIsoClass` |
| Theorem 1.1 | `card_evenIsoClass_eq_card_tournamentIsoClass`, `card_evenIsoClass_fin_eq_card_tournamentIsoClass` |
| `Fin 0`, `Fin 1`, `Fin 2` counts | `card_evenIsoClass_fin_zero`, `card_tournamentIsoClass_fin_zero`, `card_evenIsoClass_fin_one`, `card_tournamentIsoClass_fin_one`, `card_evenIsoClass_fin_two`, `card_tournamentIsoClass_fin_two` |

## Build and Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2204_01947
```

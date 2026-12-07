# Order-Invariance in the Two-Variable Fragment of First-Order Logic (`arXiv:2207.04986`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Julien Grange, *"Order-Invariance in the Two-Variable Fragment
of First-Order Logic"* (`arXiv:2207.04986`), establishing that over any class of finite structures
of bounded degree over a finite signature of relation and constant symbols, order-invariant
two-variable first-order logic (`<-inv FO²`) and its counting extension (`<-inv C²`) are contained
in first-order logic (`FO`). Every result is proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Order-Invariance in the Two-Variable Fragment of First-Order Logic*
- **Author(s)**: Julien Grange
- **Copyright**: \Copyright{Julien Grange}
- **Source**: https://arxiv.org/abs/2207.04986 (`arXiv:2207.04986v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

The entry point is `Papers/arxiv_2207_04986.lean`, which re-exports all nine submodules under
`namespace Papers.arxiv_2207_04986`:

- `Papers/arxiv_2207_04986/Defs.lean`: finite relation-and-constant structures (`FinStruct`),
  bounded degree via Gaifman graphs (`HasDegreeLe`, `HasBoundedDegree`), ordered expansions
  (`withOrder`, `orderedStructure`), relationalization (`relLang`, `relStruct`), constant-bearing
  `FO²` and `C²` syntax (`ConstGenFormula`, `FO2Formula`, `C2Formula`), order-invariance
  (`IsOrderInvariantOn`, `OIFO2DefinableOn`, `OIC2DefinableOn`), and ordered `k`-environment
  isomorphisms (`IsOrderedEnvIso`, `OrderedEnvEquiv`).
- `Papers/arxiv_2207_04986/PebbleGames.lean`: the two-pebble Ehrenfeucht–Fraïssé game
  (`TwoPebbleGameWins`, Theorem `th:EF`), the bounded-index counting pebble game
  (`CountingPebbleGameWins`), and Hintikka-sentence `FO`-definability
  (`foDefinableOn_of_relFOEquiv_closed`).
- `Papers/arxiv_2207_04986/EnvTypes.lean`: bounded-degree ball cardinality (`ball_ncard_le`),
  canonical finite `k`-environment types (`EnvType`) and `k`-neighborhood types (`NeighType`),
  extension counts (`envsOf_ncard_le`), and neighborhood count agreement (`NbhdCountEqUpTo`).
- `Papers/arxiv_2207_04986/Frequency.lean`: neighborhood-count invariance under `FO`-equivalence
  (Proposition `prop:FO_neigh`), scattered-occurrence extraction (Lemma `lem:scatter`), threshold
  dichotomy between frequent and rare neighborhood types (Lemma `lem:threshold`), constant rarity
  (`not_mem_freqTypes_of_const_in_ball`), and finite-model isomorphism when no neighborhood type
  is frequent (`equiv_of_freq_empty`).
- `Papers/arxiv_2207_04986/Segments.lean`: the `OrderedPairConstruction` interface, border
  environment preservation (Lemma `lem:envpres`), atomic-type preservation (Lemma `lem:tppres`),
  recursive left/right segment builders (`leftSegData`, `rightSegData`), and the formal
  counterexample `delta_four_k_overlap_counterexample`.
- `Papers/arxiv_2207_04986/SingleOrder.lean`: construction of the base segment partition and linear
  order `<_0` on `A₀` (`BaseOrderData`, `exists_baseOrderData`).
- `Papers/arxiv_2207_04986/OrderConstruction.lean`: Ehrenfeucht–Fraïssé border transfer from `A₀` to
  `A₁` and construction of the paired linear orders `<_0, <_1` (`exists_orderedPairConstruction`).
- `Papers/arxiv_2207_04986/Strategy.lean`: game invariants `(S_r)`, `(E_r)`, `(T_r)`
  (`GameInvariant`), Remark `note:y` (`note_y_untouched`, `constPartialIso_of_nonadj`), the unified
  6-case Duplicator winning strategy for both `FO²` and `C²`, Proposition `prop:fotwoeq`
  (`ordered_fo2Equiv`), and the counting equivalence (`ordered_c2Equiv`).
- `Papers/arxiv_2207_04986/MainResults.lean`: Theorem `th:main` (`oifo2_subset_fo`), Theorem
  `th:mainCtwo` (`oic2_subset_fo`), the equivalence transfers (`oifo2Equiv_of_foEquiv`,
  `oic2Equiv_of_foEquiv`), and concrete non-vacuity witnesses (`atLeastThreeFO2`,
  `nonvacuity_oifo2_oic2_bounded_degree_graphs`).

## Formalized Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2207_04986.*`) |
| :--- | :--- |
| Theorem `th:main` (`main.tex:522-526`): `<-inv FO² ⊆ FO` on bounded-degree classes | `oifo2_subset_fo` (via `oifo2Equiv_of_foEquiv`, `orderInv_fo2_iff_of_relFOEquiv`) |
| Proposition `prop:FO_neigh` (`main.tex:584-588`): `FO`-equivalence preserves neighborhood counts up to a threshold | `nbhdCountEqUpTo_of_foEquiv`, `nbhdCountEqUpTo_of_relFOEquiv` |
| Lemma `lem:scatter` (`main.tex:606-609`): scattered selection in bounded-degree structures | `exists_scattered` |
| Lemma `lem:threshold` (`main.tex:634-637`): frequent/rare threshold dichotomy | `exists_freq_threshold` |
| Lemma `lem:envpres` (`main.tex:839-842`): border bijection preserves `r`-environment types | `OrderedPairConstruction.envType_phi₀` |
| Lemma `lem:tppres` (`main.tex:851-854`): border bijection preserves atomic types of pebble pairs | `OrderedPairConstruction.constPartialIso_phi₀` |
| Proposition `prop:fotwoeq` (`main.tex:864-867`): constructed linear orders are `FO²`-equivalent to depth `k` | `ordered_fo2Equiv` |
| Theorem `th:EF` (`main.tex:888-891`): two-pebble Ehrenfeucht–Fraïssé game implies `FO²`-equivalence | `fo2Equiv_of_twoPebbleGameWins` (and `c2Equiv_of_countingPebbleGameWins` for `C²`) |
| Remark `note:y` (`main.tex:989-1017`): preservation of invariants for the untouched pebble `y` | `note_y_untouched`, `constPartialIso_of_nonadj` |
| Theorem `th:mainCtwo` (`main.tex:1168-1173`): `<-inv C² ⊆ FO` on bounded-degree classes | `oic2_subset_fo` (via `ordered_c2Equiv`, `oic2Equiv_of_foEquiv`, `orderInv_c2_iff_of_relFOEquiv`) |

## Upstream Reuse

The formalization builds directly on canonical `Mathlib` and `CslibFrontier` definitions:

- `Mathlib.ModelTheory.Syntax`, `Mathlib.ModelTheory.Semantics`, `Mathlib.ModelTheory.Graph`:
  first-order languages, structures, formulas, realization, and `Language.graph`.
- `CslibFrontier.Logics.FirstOrder.Locality.Gaifman`: `gaifmanGraph`, `ball`, `NbhdIso`,
  `gaifmanGraph_structure`.
- `CslibFrontier.Logics.FirstOrder.EhrenfeuchtFraisse.Basic` & `Hintikka`: `DuplicatorWins`,
  `foEquiv_of_duplicatorWins`, `duplicatorWins_of_foEquiv`, `FOEquiv`, and `hintikkaSentence`.
- `CslibFrontier.Logics.FirstOrder.FiniteVariable.Basic`, `Counting`, & `PebbleGame`:
  `ExistentialQuant`, `CountingQuant`, `GenFormula`, `PartialIso`, and `PebbleWins`.

## Non-Vacuity

`Papers.arxiv_2207_04986.nonvacuity_oifo2_oic2_bounded_degree_graphs` verifies joint
non-vacuity of the hypotheses and conclusions of both `oifo2_subset_fo` (`th:main`) and
`oic2_subset_fo` (`th:mainCtwo`) on the class `C` of nonempty finite graphs of maximum degree at
most `2` over `Language.graph`. Using the order-invariant `FO²`-sentence `atLeastThreeFO2`
(`∃ x ∃ y (x < y ∧ ∃ x (y < x))`, `main.tex:482`), it proves that the property `P = {G ∈ C | 3 ≤ |G|}`
is definable in `<-inv FO²`, `<-inv C²`, and `FO` on `C`, and is non-trivial on `C` (containing
the 6-vertex path `pathSixGraph` and excluding the 2-vertex edgeless graph).

## Formalization Notes

1. **Scattering distance in the segment construction (`main.tex:646,799,820`)**:
   In Section 3 of `arXiv:2207.04986` (`main.tex`, lines 646, 799,
   and 820), the pairwise Gaifman distance separating universal pins and rare elements is set to
   `δ = 4k`. Because the `2k`-th left segment `L₀^{2k}` starts from the `k`-ball `X₀` around rare
   elements `B_rare` and extends by `2k + 1` adjacency steps (reaching Gaifman distance `3k + 1`
   from `B_rare`), while the right universal segment `UR₀^0` consists of `k`-balls around right
   universal pins, a rare element and a right universal pin at distance `4k + 1 > 4k` can cause
   `NL₀^{2k}` and `UR₀^0` to overlap. This overlap is formally verified at `k = 1` (`δ = 4`) on
   the 6-vertex path graph `pathSixGraph` (degree `≤ 2`) by
   `Papers.arxiv_2207_04986.delta_four_k_overlap_counterexample`. Setting the internal scattering
   distance to `scatterDist k = 6 * k + 1` (since left segments reach distance at most `3k + 1`
   from `B_rare` and `3k` from left pins, while right segments reach distance at most `3k` from
   right pins) guarantees pairwise disjointness of all left and right segments throughout the
   construction. Every theorem, proposition, lemma, and remark statement in `arXiv:2207.04986`
   holds verbatim without modification.

2. **Constant symbols in `FO²`, `C²`, and the Ehrenfeucht–Fraïssé strategy (`main.tex:460-476`)**:
   Following Section 2 (`main.tex:460-476`), the formalization supports arbitrary finite signatures
   containing both relation symbols and constant symbols (`IsRelConstLanguage L`). In the border
   construction, every constant interpretation has a `k`-neighborhood type occurring at most
   `(d + 1)^k` times (`not_mem_freqTypes_of_const_in_ball`), so every constant automatically lies
   in `B_rare ⊆ X₀` (`OrderedPairConstruction.const_segIdx₀`), and every element outside `S^0` is
   strictly greater than, and non-adjacent to, every constant (`const_lt_and_far₀/₁`). This keeps
   atomic-type preservation (`ConstPartialIso`) uniform across all six cases of the Duplicator
   strategy.

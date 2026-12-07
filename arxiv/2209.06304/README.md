# Formalization of `arXiv:2209.06304`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Theo Morrison's paper *"A note on conjectures generalizing the road colouring theorem"* (`arXiv:2209.06304`, 2022-09-13), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A note on conjectures generalizing the road colouring theorem*
- **Author(s)**: Theo Morrison
- **Copyright**: Copyright © 2022 Theo Morrison (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.06304 (`arXiv:2209.06304v1`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All mathematical definitions, propositions, theorems, conjecture formulations, and proofs in **Sections 2–5** of `main.tex` (lines 56–332) are formalized inside `namespace Papers.arxiv_2209_06304` and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms. All cited literature theorems used by the paper—including Trahtman's road colouring theorem (2009), the Ashley–Marcus–Tuncel minimal right-resolving factor theorem (1997), the Adler–Goodwyn–Weiss common synchronizing extension theorem (1977), and MacDonald's stability-quotient, `degMult`, and bunchy-factor theorems (2022)—are also proved unconditionally under standard Lean axioms.

The open `O(G)` and bunchy factor conjectures (`PaperOGConjecture`, `PaperBFC0`, `PaperBFC`) are formulated as `Prop` predicates on finite strongly connected quivers; their mutual implications and non-circular reductions to Trahtman's road colouring theorem, together with Morrison's proofs of both conjectures for weakly almost bunchy quivers (`§4`) and of the bunchy factor conjecture for bi-resolving quivers (`§5`, including the edge-swap construction illustrated in the TikZ diagram at `main.tex:252-305`), are completely verified under standard Lean axioms.

**Out-of-scope non-theorem content**: Section 1 is an introductory prose overview, Section 6 (`main.tex:335-410`) consists solely of Monte Carlo probability estimator tables and twelve empirical distribution histograms (`histograms/*.png`) with no formal mathematical statements or proofs, and the Acknowledgments section (`main.tex:413-415`) is non-mathematical prose.

### Minor Formalization Conventions

Compiled statements in `arXiv:2209.06304` contain no formalization notes (`## Formalization Notes`: `None.`). Minor typographical slips and tacit conventions in `main.tex` are resolved directly to match the paper's mathematical intent:
- `WabIsMinimalImage` (`WeaklyAlmostBunchy.lean`) takes the base fiber vertex `I` in the codomain quiver `W` rather than `V` (`main.tex:151`, `166`).
- `IsSynchronizedSet` (`BiResolving.lean`) explicitly includes `S.Nonempty` (assumed tacitly throughout §5, e.g., choosing `I' ∈ S` in `BRMSS` and partitioning into nonempty maximal synchronized sets).
- Typographical label mismatches in informal prose (`main.tex:183`, `247`, `317`, `328`) are rendered using the mathematically intended codomain `B(V)` and outgoing path sets `L_I(B(V))`.

## Module Map

### Paper Modules (`Papers.arxiv_2209_06304`)

| File | Paper Scope | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2209_06304.lean` | Umbrella export | Re-exports `Background`, `WeaklyAlmostBunchy`, `BiResolving` |
| `Papers/arxiv_2209_06304/Background.lean` | Sections 2–3 | `trahtman_road_colouring`, `PaperIsRightResolver`, `PaperIsLeftResolver`, `PaperIsBiResolver`, `leR_partial_order`, `ashley_marcus_tuncel_M_G`, `PaperStabilityRel`, `PaperIsSynchronizing`, `PaperStabilityQuotient`, `macdonald_stability_quotient`, `macdonald_degMult`, `leS_partial_order`, `PaperOGConjecture`, `agw_common_synchronizing_extension`, `road_colouring_of_ogConjecture`, `PaperIsBunchy`, `PaperIsAlmostBunchy`, `PaperIsWeaklyAlmostBunchy`, `macdonald_bunchy_theorem`, `PaperBFC0`, `PaperBFC`, `bfc0_iff_bfc`, `bfc_imp_ogConjecture`, `bfc_imp_road_colouring`, witness quivers `TwoResetVertex`, `TwoCycleVertex`, `TwoAsymVertex` |
| `Papers/arxiv_2209_06304/WeaklyAlmostBunchy.lean` | Section 4 | `WabIsMinimalImage`, `wab_minImg`, `wab_minImgStab`, `wabStab`, `wabRRClose`, `wabBF`, `wab_unique_minimal_sync_factor`, 5-vertex separating witness `WabWitnessVertex` |
| `Papers/arxiv_2209_06304/BiResolving.lean` | Section 5 | `IsBiResolving`, `injIfSurj`, `isBiResolving_of_biResolver_minimalResolvingFactor`, `IsSynchronizedSet`, `IsMaximalSynchronizedSet`, `exists_maximalSynchronizedSet`, `brMSS`, `exists_partition_mss`, `brStab`, `biResolving_bf`, 3-vertex Eulerian witness `BiResolvingWitnessVertex` |

### Supporting Reusable Library Modules (`PaperLib/Combinatorics/Quiver/`)

| File | Mathematical Subject |
|:--- |:--- |
| `PaperLib/Combinatorics/Quiver/ResolvingMorphism.lean` | Right/left/bi-resolving morphisms, period and constant out-degree invariants, path lifting, stability relation, and MacDonald's quotient/`degMult` theorems |
| `PaperLib/Combinatorics/Quiver/MinimalImage.lean` | Fiberwise path-lift dynamics and minimal images (`Prefunctor.IsMinimalImage`) |
| `PaperLib/Combinatorics/Quiver/MinimalResolvingFactor.lean` | Right-resolving congruences and Ashley–Marcus–Tuncel minimal resolving factor `M(V)` |
| `PaperLib/Combinatorics/Quiver/SynchronizingExtension.lean` | Uniform path-length mixing and the Adler–Goodwyn–Weiss common synchronizing extension theorem |
| `PaperLib/Combinatorics/Quiver/BunchyFactor.lean` | Bunchy, almost bunchy, and weakly almost bunchy quivers; MacDonald's maximal bunchy factor `B(V)`; `OGConjecture`, `BunchyFactorConjecture₀`, `BunchyFactorConjecture` |
| `PaperLib/Combinatorics/Quiver/RoadColouring.lean` | Degree bounds, Trahtman's Core Lemma, and Trahtman's Road Colouring Theorem |

## Verification

Build the formalization and verify standard Lean axiom usage with:

```bash
lake build
lake exe axioms --module Papers.arxiv_2209_06304
```

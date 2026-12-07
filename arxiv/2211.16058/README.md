# Formalization of arXiv:2211.16058

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Mark Mordechai Etkind and Nir Lev, *Functions tiling simultaneously with two arithmetic progressions* (`arXiv:2211.16058`, *Proceedings of the London Mathematical Society*, 2023), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over `Mathlib`, `TauCeti`, and `PaperLib`.

- **Informal source**: `main.tex`
- **Public Lean umbrella**: [`Papers/arxiv_2211_16058.lean`](Papers/arxiv_2211_16058/) (`'Papers.arxiv_2211_16058'`)
- **Formalization notes**: `## Formalization Notes` (`None.`)

## Source & Attribution

- **Title**: *Functions tiling simultaneously with two arithmetic progressions*
- **Author(s)**: Mark Mordechai Etkind, Nir Lev
- **Copyright**: Copyright © 2023 Mark Mordechai Etkind, Nir Lev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16058 (`arXiv:2211.16058v4`); DOI: https://doi.org/10.1112/plms.12570; Proceedings of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared `PaperLib` Prerequisites

Three general domain-independent modules in `PaperLib/` provide reusable mathematical background:

| Lean Module | Reusable Scope |
|:--- |:--- |
| [`PaperLib.Dynamics.Ergodic.Coboundary`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/Ergodic/Coboundary.lean) | Measurable additive coboundaries `MeasureTheory.IsAdditiveCoboundary`, closure/semiconjugacy API, Anosov's $L^1$ integral-vanishing theorem on finite measure spaces and additive circles `AddCircle p`, and infinite-measure sharpness witnesses. |
| [`PaperLib.MeasureTheory.Integral.Periodization`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Integral/Periodization.lean) | Algebraic and translation calculus for `QuotientAddGroup.automorphize`, extended-valued Tonelli unfolding, finite-measure-support orbit finiteness and automatic `AEStronglyMeasurable` descent, and Weil's $L^1$ Bochner unfolding theorem. |
| [`PaperLib.LinearAlgebra.Matrix.DoublyStochasticExistence`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/DoublyStochasticExistence.lean) | Constructive northwest-corner transport `Matrix.nwTransport`, acyclic support graphs, minimal-support doubly stochastic arrays `Matrix.minSupportCoprimeDSA` and `Matrix.minSupportDSA` attaining support size `n + m - Nat.gcd n m`, extremality, and concrete witnesses (complementing `PaperLib.LinearAlgebra.Matrix.DoublyStochasticArray`). |

## Paper Module Architecture (`Papers/arxiv_2211_16058/`)

All declarations in `Papers/arxiv_2211_16058/` reside inside `namespace Papers.arxiv_2211_16058`, re-exported in topological import order by [`Papers/arxiv_2211_16058.lean`](Papers/arxiv_2211_16058/):

1. **`Tiling.lean`** — Translational tiling predicates (`TilesReal`, `TilesProgReal`, `SimultaneousTile`, `TilesInt`, `SimultaneousIntTile`), `QuotientAddGroup.automorphize` bridges, proportionality predicates (`IsProportionalVec`, `IsNatProportional`), `IsNonnegComplex` / $L^1$ proportionality (`propA2_1`), and `boxConv` witnesses.
2. **`BoundedSupport.lean`** (*depends on `Tiling`, `PaperLib.Dynamics.Ergodic.Coboundary`*) — Anosov's circle coboundary lemma (`lemT5_2`) and bounded-support level proportionality (`thmS5_1`).
3. **`ElementaryLifting.lean`** (*depends on `Tiling`*) — Kronecker positive-semigroup density, elementary subsets (`IsElementaryReal`, `IsElementaryCircle`), and alternating circle lifting (`lemFL1_1`, `lemFL4_1`, `lemFL1_2`).
4. **`Construction.lean`** (*depends on `ElementaryLifting`, `PaperLib.LinearAlgebra.Matrix.DoublyStochasticExistence`*) — Incommensurable arbitrary-level tilers (`thmA3_1`), minimal-support `(1, 0)` tilings (`thmA2_6`), doubly stochastic minimal support (`thmC1_6`), and coprime integer small-support tilings (`lemFN1_1`, `lemFN1_2`, `thmA2_5`).
5. **`ContinuousTiling.lean`** (*depends on `ElementaryLifting`*) — Continuous lifting (`lemFC1_1`), continuous simultaneous tilings vanishing at infinity for arbitrary levels (`thmR25_1`), and non-integrability / slow-decay corollaries.
6. **`IntegerTiling.lean`** (*depends on `Tiling`, `PaperLib.LinearAlgebra.Matrix.DoublyStochasticArray`*) — Integer summability & proportionality (`propH2_1`), matrix support bound (`thmD1_1`), sharp integer lower/upper bounds (`thmH3_1`, `thmH3_2`), coset slicing (`lemH1_1`, `lemH4_1`), and commensurate real theorems (`thmA4_1`, `thmA4_3`, `thmA4_2`).
7. **`InducedGraph.lean`** (*depends on `Tiling`, `PaperLib.LinearAlgebra.Matrix.DoublyStochasticArray`*) — Induced bipartite graph `inducedGraph`, iterative leaves removal, measurability, edge-counting identities (`mesLem`, `mesLemRN`), and finite-degree reduction (`lemFinDegTile`).
8. **`EulerCharacteristic.lean`** (*depends on `InducedGraph`*) — Euler characteristic, removed-leaves bounds (`leavesBound_zero`, `leavesBound_succ`, `lemJ1_1`, `lemLeavsExist`), monotonicity (`lemMonoton`), finite subtree jumps (`lemJump`), `DoubleCount`, and `thmA2_3`.
9. **`GraphLimit.lean`** (*depends on `EulerCharacteristic`*) — Graph limit (`graphLimit`, `lemLim`), total jump set (`totalJumpLeft`, `totalJumpRight`, `totalJumpSet`), lower jump-measure bound (`lemJMlower`), and unique jump representatives (`JRep`).
10. **`TreeRepresentation.lean`** (*depends on `GraphLimit`*) — Measurability of finite-tree vertex sets (`mesAtag`), mass-transfer tree representation (`TreeRep`), and null preservation (`Jnull`).
11. **`LowerBound.lean`** (*depends on `TreeRepresentation`, `BoundedSupport`, `Construction`, `IntegerTiling`*) — Sharp support-measure lower bound for positive coprime integer levels (`thmA2_4`), combined dichotomy (`corA2_2`), and positive/sharpness witnesses.

## Source-to-Lean Correspondence

All paper declarations below live in `namespace Papers.arxiv_2211_16058`:

| Source Label | Section | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| ,  | §1–§2 | `TilesReal`, `TilesProgReal`, `SimultaneousTile` | `Tiling` |
| ,  | §3 | `tilesProgReal_iff_automorphize*`, `TilesProgReal.volume_coe_image_support_eq` | `Tiling` |
|  | §2 | `propA2_1`, `propA2_1_real` | `Tiling` |
| ,  | §5 | `lemT5_2`, `thmS5_1` | `BoundedSupport` |
| , ,  | §4 | `lemFL1_1`, `lemFL4_1`, `lemFL1_2` | `ElementaryLifting` |
| ,  | §4 | `Matrix.doublyStochasticArray`, `thmC1_6` | `Construction` |
| ,  | §2, §4 | `thmA3_1`, `thmA2_6_upper`, `thmA2_6_lower`, `thmA2_6` | `Construction` |
| , ,  | §2, §4 | `lemFN1_1`, `lemFN1_2`, `thmA2_5` | `Construction` |
| ,  | §2, §6 | `lemFC1_1`, `thmR25_1` | `ContinuousTiling` |
| ,  | §8 | `propH2_1`, `thmD1_1` | `IntegerTiling` |
| ,  | §8 | `thmH3_1`, `thmH3_1_ncard`, `intBoxConv`, `thmH3_2` | `IntegerTiling` |
| ,  | §8 | `lemH1_1`, `lemH4_1*` | `IntegerTiling` |
| , ,  | §2, §8 | `thmA4_1*`, `thmA4_3*`, `thmA4_2*` | `IntegerTiling` |
| , ,  | §7 | `inducedGraph`, `removeLeftLeaves`, `iterRemoveLeaves` | `InducedGraph` |
| , ,  | §7 | `mesLem`, `mesLemRN`, `lemFinDegTile` | `InducedGraph` |
| , , ,  | §7 | `leavesBound_zero`, `leavesBound_succ`, `lemJ1_1`, `lemLeavsExist`, `lemMonoton` | `EulerCharacteristic` |
| , ,  | §2, §7 | `lemJump`, `DoubleCount`, `thmA2_3` | `EulerCharacteristic` |
| , , ,  | §7 | `lemLim`, `totalJump*`, `lemJMlower`, `JRep` | `GraphLimit` |
| , ,  | §7 | `mesAtag`, `TreeRep`, `Jnull` | `TreeRepresentation` |
| ,  | §2, §7 | `thmA2_4`, `corA2_2` | `LowerBound` |

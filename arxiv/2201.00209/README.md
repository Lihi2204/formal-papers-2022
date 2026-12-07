# Cobordism invariants for knots with two indices (`arXiv:2201.00209`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vassily Olegovich Manturov's paper *"Cobordism invariants for knots with two indices"* (`arXiv:2201.00209`, staged source `twoindicesJan1.tex`, dated `2022-01-01`). All theorems are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Cobordism invariants for knots with two indices*
- **Author(s)**: Vassily Olegovich Manturov
- **Copyright**: Copyright © 2022 Vassily Olegovich Manturov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.00209 (`arXiv:2201.00209v1`, source file `twoindicesJan1.tex`, `2022-01-01`); arXiv math.GT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

### Formalized under standard Lean axioms

- **Two-parity Gauss codes and Reidemeister moves (`IndexedGauss.lean`)**:
  Models crossings indexed by `ZMod 2 × ZMod 2` (`0, idxA, idxB, idxC`), proves the three-term Reidemeister-3 parity trichotomy (`parity_add_add_eq_zero_cases`), constructs parity-indexed based and unbased oriented Gauss codes (`IndexedGaussCode`, `UnbasedIndexedGaussCode`) over `TauCeti.BasedOrientedGaussCode` and `TauCeti.OrientedGaussCode`, defines parity-respecting crossing relabelling and Reidemeister moves (`IsRelabelStep`, `IsR1Step`, `IsR2Step`, `IsR3Step`, `LongIndexedEquiv`, `CompactIndexedEquiv`), and proves Definition 1's invariance of `a`-, `b`-, and `c`-evenness/oddness.
- **The invariant group `D` (`GroupD.lean`)**:
  Formalizes the 8-generator presented group `GroupD` (`Gen8` modulo `groupDRels`), derives the Section 2.2 reductions (`a' = b*a*b`, `b' = a*b*a`, `A' = B*A*B`, `B' = A*B*A`, `(a*b)^4 = 1`, `(A*B)^4 = 1`), constructs explicit group isomorphisms `GroupD ≃* (CoxeterMatrix.I 2).Group × (CoxeterMatrix.I 2).Group` and `GroupD ≃* DihedralGroup 4 × DihedralGroup 4`, proves `Nat.card GroupD = 64` and non-commutativity, and establishes the properties of the commuting involutive automorphisms `phi`, `psi`, `chi`.
- **Long-knot invariants `w(D)` and `w_after(D)` (`WordConstruction.lean`, `LongInvariance.lean`)**:
  Constructs `wordBefore` (`w(D)`) and `wordAfter` (`w_after(D)`), proves crossing-relabelling and Reidemeister invariance for both words on long virtual knots (Theorem 1 and Remark 2), and proves long-knot odd-parity non-triviality (Remark 1).
- **Compact virtual-knot invariance (`Invariants.lean`)**:
  Proves `wordBefore D = wordAfter D` on `c`-even diagrams, `wordAfter D = chi (wordBefore D)` on `c`-odd diagrams, the exact basepoint-rotation action of `phi`, `psi`, and conjugation on `w(D)`, defines `CompactWordEquiv` (and proves it coincides with conjugacy `IsConj` in `GroupD`), proves Theorem 2 (`compactWordEquiv_of_compactIndexedEquiv` and `compactWordClass_eq_of_compactIndexedEquiv` on `c`-even unbased diagrams), and proves compact odd-parity non-triviality (Remark 1).
- **Non-vacuity witnesses, $\Delta$-move sensitivity, and sharpness (`Examples.lean`)**:
  Formalizes concrete `c`-even witnesses (`remark3Witness`, `remark3DualWitness`) exhibiting both `(b, B')` and `(b', B)` prime couplings (Remark 3), formalizes cyclic over/under $\Delta$-move steps (`IsDeltaMoveStep`, Footnote 2) and proves non-equivalence of concrete `Delta`-related `c`-even diagrams via `w(D)` (Section 1.1), establishes `c`-odd sharpness counterexamples (`coddRotationWitness`, `coddTwinDiffWitness`) for Theorem 2 and `w = w_after`, and verifies joint R1/R2/R3 non-vacuity on diagrams with non-trivial `w(D)`.

### Outside deductive scope

- **Sliceness and 2-knot cobordisms**: The informal remark on sliceness in Remark 1 ("yields non-triviality and non-sliceness in various senses") and the informal 2-knot cobordism conjecture in Section 3 (*Post Scriptum. On cobordisms*) are omitted because the source preprint supplies no formal definitions of slice virtual knots, 2-knots with boundary, or parity-respecting cobordisms.
- **Background Figure 1**: Section 2.3 Figure 1 (`twoarrowsinwards.pdf`, not included in the source archive) illustrates Conway's second coefficient $c_2$ from Goussarov–Polyak–Viro solely for historical motivation and corresponds to no theorem in the paper.

### Source notation & typographical notes

- In Section 2.1, the display `BA = AB' = AB' = B'A'` repeats `AB'` in place of `A'B`; Section 2.2 states the intended relations `BA = AB' = A'B = B'A'`, which `GroupD.lean` formalizes directly (and `BA = A'B` already follows from `BA = AB'` and the remaining presentation relations).
- In Section 2.3, the display defining `\psi` writes `\phi(a)=a, \phi(b)=b, \phi(A)=BAB, \phi(B)=ABA;` using `\phi` in place of `\psi` on the left-hand sides; `GroupD.lean` (`psi`) and `Invariants.lean` implement the intended automorphism `\psi` used in the proof of Theorem 2.

## Module Structure

| Source section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 & Section 2 (Definition 1) | `Papers/arxiv_2201_00209/IndexedGauss.lean` | `IndexedGaussCode`, `UnbasedIndexedGaussCode`, `parity_add_add_eq_zero_cases`, `IsR1Step`, `IsR2Step`, `IsR3Step`, `LongIndexedEquiv`, `CompactIndexedEquiv`, `even_parityCount_of_compactIndexedEquiv` |
| Section 2.1–2.3 (Group `D`, `φ`, `ψ`, `χ`) | `Papers/arxiv_2201_00209/GroupD.lean` | `Gen8`, `GroupD`, `mulEquivCoxeterProd`, `mulEquivDihedralProd`, `natCard_groupD`, `phi`, `psi`, `chi` |
| Section 2 (`w`, `w_after` construction) | `Papers/arxiv_2201_00209/WordConstruction.lean` | `cCount`, `hasPrime`, `letterBefore`, `wordBefore`, `letterAfter`, `wordAfter` |
| Section 2 (Remark 1), 2.1 (Theorem 1, Remark 2) | `Papers/arxiv_2201_00209/LongInvariance.lean` | `wordBefore_eq_of_longIndexedEquiv`, `wordAfter_eq_of_longIndexedEquiv`, `not_longIndexedEquiv_empty_of_isParityOdd` |
| Section 2 (Remark 1), 2.3 (Theorem 2) | `Papers/arxiv_2201_00209/Invariants.lean` | `wordBefore_eq_wordAfter_of_isCEven`, `wordAfter_eq_chi_wordBefore_of_isCOdd`, `CompactWordEquiv`, `compactWordEquiv_iff_isConj`, `compactWordEquiv_of_compactIndexedEquiv`, `compactWordClass`, `compactWordClass_eq_of_compactIndexedEquiv`, `not_compactIndexedEquiv_empty_of_isParityOdd` |
| Sections 1.1, 2 (Remarks 1, 3), 2.1, 2.3 | `Papers/arxiv_2201_00209/Examples.lean` | `remark3Witness`, `remark3DualWitness`, `IsDeltaMoveStep`, `deltaBeforeWitness`, `deltaAfterWitness`, `not_compactIndexedEquiv_deltaWitness`, `coddRotationWitness`, `coddTwinDiffWitness`, `r3Witness_nontrivial_wordBefore` |
| Umbrella module | `Papers/arxiv_2201_00209.lean` | Public re-export of all six submodules |

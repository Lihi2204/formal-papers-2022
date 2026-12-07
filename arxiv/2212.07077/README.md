# The hyperspace of non-blockers of singletons, all the possible examples

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alejandro Illanes and Benjamin Vejnar, *"The hyperspace of non-blockers of singletons, all the possible examples"* (`arXiv:2212.07077`, source preprint dated `2022-12-14`, `arXiv math.GN`).

## Source & Attribution

- **Title**: *The hyperspace of non-blockers of singletons, all the possible examples*
- **Author(s)**: Alejandro Illanes, Benjamin Vejnar
- **Copyright**: Copyright © 2022 Alejandro Illanes, Benjamin Vejnar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.07077 (`arXiv:2212.07077v1`); arXiv math.GN (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Result & Scope

This formalization covers all definitions, constructions, structural properties, and theorem statements of `main.tex` (Sections 1–3) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```lean
theorem Papers.arxiv_2212_07077.main_theorem
    (Z : Type*) [TopologicalSpace Z] [IsCompletelyMetrizableSpace Z] [SeparableSpace Z] :
    ∃ (X : Type) (_ : MetricSpace X),
      CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧ Nonempty (nonBlockerSet X ≃ₜ Z)
```

For every separable completely metrizable space $Z$, the constructed space $X$ is a nontrivial compact connected metric space (continuum) obtained by embedding $Z$ into the zero slice $Q_0 = \{x \in Q : x_1 = 0\}$ of the Hilbert cube $Q = [0,1]^{\mathbb{N}}$, decomposing $Q \setminus Z$ into countably many continua $\mathcal{C}$, and attaching countably many one-ended and two-ended chains of pseudo-arcs (each constructed as a crooked inverse limit of closed intervals) converging onto the continua of $\mathcal{C}$ and onto pairs of disjoint closures of rational basic open boxes in $Q$.

All prerequisite results used in the proof—including the inverse-limit construction and hereditary indecomposability of the pseudo-arc, density and meagerness of composants, Urysohn's Hilbert cube embedding, boundary bumping for continua, and the countable-chain construction—are proved unconditionally under standard Lean axioms.

## Module Structure

- [`Papers.arxiv_2212_07077`](Papers/arxiv_2212_07077/): umbrella module re-exporting the full formalization.
- [`Papers.arxiv_2212_07077.HyperspaceNonBlockers`](Papers/arxiv_2212_07077/HyperspaceNonBlockers.lean): definitions of `DoesNotBlock` and `nonBlockerSet` ($NB(F_1(X))$), empty-interior necessity, connecting-subcontinuum sufficiency, zero-slice Hilbert cube embedding, $G_\delta$ continuum cover $\mathcal{C}$, and rational box basis `CubeBox` ($\mathcal{B}$).
- [`Papers.arxiv_2212_07077.DenseChain`](Papers/arxiv_2212_07077/DenseChain.lean): existence of vanishing-step tail-dense sequences inside arbitrary metric continua and in `TopologicalSpace.HilbertCube`.
- [`Papers.arxiv_2212_07077.ChainGeometry`](Papers/arxiv_2212_07077/ChainGeometry.lean): ambient product coordinates `Ambient`, base points in distinct disjoint composants of `TopologicalSpace.PseudoArc`, radial-angular embeddings `chainPieceEmbed` of glued pseudo-arc chains, and open sector isolation neighborhoods.
- [`Papers.arxiv_2212_07077.ChainSpace`](Papers/arxiv_2212_07077/ChainSpace.lean): closed compact subspace `ChainSpace e he he0` of `Ambient`, base cube `qBaseSub`, one-ended chains `oneEndChainSub`, two-ended chains `twoEndChainSub`, half-rays `twoEndPosRaySub` / `twoEndNegRaySub`, and piece decomposition.
- [`Papers.arxiv_2212_07077.ChainCompactum`](Papers/arxiv_2212_07077/ChainCompactum.lean): tail limit closures of one-ended chains, two-ended half-rays, and two-ended chains (`closure_oneEndChainSub`, `closure_twoEndChainSub`), connectedness of `ChainSpace`, open chains and piece interiors, exact chain and piece boundaries (`frontier_oneEndChainSub`, `frontier_twoEndPiece`, `frontier_twoEndChainSub`), and boundary-bumping escape theorems `oneEndChainSub_escape` and `twoEndChainSub_escape`.
- [`Papers.arxiv_2212_07077.MainTheorem`](Papers/arxiv_2212_07077/MainTheorem.lean): four-case analysis of non-blockers in `ChainSpace`, equality `nonBlockerSet_chainSpace_eq`, and proof of `main_theorem` (Theorem 1.1).

## Source Correspondence

| Paper Item | Lean Declaration(s) |
|:--- |:--- |
| Section 1: $B$ does not block $p$, $NB(F_1(X))$ | `DoesNotBlock`, `nonBlockerSet` |
| Section 1, Theorem 1.1 | `main_theorem` |
| Section 2: $Z \hookrightarrow Q_0$, $\mathcal{C}$, $\mathcal{B}$ | `exists_isEmbedding_hilbertCube_zeroSlice`, `exists_continuumPieces_compl_range`, `CubeBox` |
| Section 2: Construction of $X$, chains $A_C$, $B_{U,V}$ | `ChainSpace`, `qBaseSub`, `oneEndChainSub`, `twoEndChainSub` |
| Section 2, Property (1) ($X$ is a continuum) | `instCompactSpaceChainSpace`, `instConnectedSpaceChainSpace`, `instNontrivialChainSpace`, `instT2SpaceChainSpace`, `instSecondCountableTopologyChainSpace` |
| Section 2, Property (2) ($\mathrm{bd}(P^*)$, $\mathrm{bd}(A_C)$, escape) | `frontier_oneEndPiece_subset`, `closure_oneEndChainSub`, `frontier_oneEndChainSub`, `oneEndChainSub_escape` |
| Section 2, Property (3) ($\mathrm{bd}(P^*)$, $\mathrm{bd}(B_{U,V})$, escape) | `frontier_twoEndPiece`, `closure_twoEndChainSub`, `frontier_twoEndChainSub`, `twoEndChainSub_escape` |
| Section 3, Cases 1–4 and $NB(F_1(X)) = F_1(Z)$ | `notMem_nonBlockerSet_of_not_subset_qBaseSub`, `notMem_nonBlockerSet_of_nontrivial`, `notMem_nonBlockerSet_of_singleton_notMem_range`, `singleton_mem_nonBlockerSet`, `nonBlockerSet_chainSpace_eq` |

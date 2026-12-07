# Coxeter Groups Are Biautomatic

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of Damian Osajda and Piotr Przytycki, *"Coxeter groups are biautomatic"* (`arXiv:2206.07804`), proving unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that every finitely generated Coxeter group is biautomatic via the voracious language and that every uniform lattice on a finite-rank building is biautomatic.

## Source & Attribution

- **Title**: *Coxeter groups are biautomatic*
- **Author(s)**: Damian Osajda, Piotr Przytycki
- **Copyright**: Copyright © 2022 Damian Osajda, Piotr Przytycki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.07804 (`arXiv:2206.07804v2`); DOI: https://doi.org/10.1007/s00222-025-01365-6; arXiv math.GR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes every definition, lemma, proposition, theorem, and corollary of `arXiv:2206.07804` (`biautomatic_all.tex`), including the full rank-3 separation proof, the Brink–Howlett Parallel Wall Theorem, the Tits-cone dual-representation uniform projection bound, right and left fellow traveller bounds for the voracious language $\mathcal{V}$, regularity of $\mathcal{V}$ via an explicit finite state automaton, the Main Theorem that every finitely generated Coxeter group is biautomatic, and the Main Corollary (via Świątkowski's transfer theorem) that every uniform lattice on a nonempty finite-rank Weyl-distance building is biautomatic.

## Module Map

### Paper Formalization (`Papers.arxiv_2206_07804`)

- [`Papers/arxiv_2206_07804.lean`](Papers/arxiv_2206_07804/): Root umbrella importing all public modules of the formalization.
- [`Papers/arxiv_2206_07804/Defs.lean`](Papers/arxiv_2206_07804/Defs.lean): Candidate set $P(g)$ (`voraciousCandidates`), sharp-angled reflection pairs (`IsSharpAngled`, Definition 3.1), and geometric fundamental domains (`IsGeometricFundamentalDomain`, Definition 3.1).
- [`Papers/arxiv_2206_07804/SubgroupTransport.lean`](Papers/arxiv_2206_07804/SubgroupTransport.lean): Chebyshev-polynomial parametrization of dihedral positive root rays and acute-chamber normalization in geometric fundamental domains.
- [`Papers/arxiv_2206_07804/ReflectionSeparation.lean`](Papers/arxiv_2206_07804/ReflectionSeparation.lean): Reflection-subgroup wall transport and negative-Gram wall separation criteria.
- [`Papers/arxiv_2206_07804/DihedralConjugacy.lean`](Papers/arxiv_2206_07804/DihedralConjugacy.lean): Dihedral root-ray angle identification and reflection-subgroup conjugacy reductions.
- [`Papers/arxiv_2206_07804/RankThreeCoxeter.lean`](Papers/arxiv_2206_07804/RankThreeCoxeter.lean): Finiteness classification of spherical rank-3 Coxeter groups of types $(2, 3, 3)$, $(2, 3, 4)$, and $(2, 3, 5)$ via the Tits bilinear form.
- [`Papers/arxiv_2206_07804/RankThreeTwoThree.lean`](Papers/arxiv_2206_07804/RankThreeTwoThree.lean): Detailed root-angle and separation analysis for the $(m_{sr} = 2, m_{sq} = 3, m_{qr} \ge 6)$ regime of Lemma 3.2.
- [`Papers/arxiv_2206_07804/RankThreeSeparation.lean`](Papers/arxiv_2206_07804/RankThreeSeparation.lean): Oriented rank-3 case (`key_lemma_rankThree_oriented`) of Lemma 3.2 across all parameter regimes.
- [`Papers/arxiv_2206_07804/RankThreeAcute.lean`](Papers/arxiv_2206_07804/RankThreeAcute.lean): Reduction of general sharp-angled rank-3 triples (`key_lemma_rankThree_of_acute`) to the oriented standard-generator case.
- [`Papers/arxiv_2206_07804/KeyLemma.lean`](Papers/arxiv_2206_07804/KeyLemma.lean): Key Separation Lemma (`key_lemma`, Lemma 3.2) via reduction to a rank-3 reflection subgroup.
- [`Papers/arxiv_2206_07804/VoraciousProjection.lean`](Papers/arxiv_2206_07804/VoraciousProjection.lean): Existence of a unique $\preceq$-greatest element in $P(g)$ (`exists_isGreatest_voraciousCandidates`, Theorem 2.1, proved in Section 3), the voracious projection `voraciousProjection` ($p(g)$), and its equivariance under diagram automorphisms.
- [`Papers/arxiv_2206_07804/VoraciousLanguage.lean`](Papers/arxiv_2206_07804/VoraciousLanguage.lean): Inductive definition of the voracious language $\mathcal{V}$ (`voraciousLanguage`), geodesic property (`isReduced_of_mem_voraciousLanguage`), surjectivity onto $W$ (`exists_mem_voraciousLanguage_wordProd_eq`), finite fibers (`finite_voraciousLanguage_fiber`), and diagram-automorphism invariance (`map_mem_voraciousLanguage_of_isDiagramAutomorphism`).
- [`Papers/arxiv_2206_07804/BoundedProjection.lean`](Papers/arxiv_2206_07804/BoundedProjection.lean): Brink–Howlett Parallel Wall Theorem (`parallel_wall_theorem`, Theorem 4.2), uniform minimal-wall step bound (`exists_rightWeakLE_dist_le_wallSeparatesVertices`, Lemma 4.3), and uniform bound $\ell(p(g)^{-1}g) \le C$ (`exists_bound_length_voraciousProjection_inv_mul`, Proposition 4.1).
- [`Papers/arxiv_2206_07804/FellowTraveller.lean`](Papers/arxiv_2206_07804/FellowTraveller.lean): Interval monotonicity (`voraciousProjection_rightWeakLE_of_between`, Lemma 5.1, generalized to $g' \preceq g$), right fellow traveller bound $2C$ (`voraciousLanguage_right_fellow_traveller`, Corollary 5.2), and left fellow traveller bound $2C(C + 2Q_{\mathbb{R}}) + 2Q_{\mathbb{R}}$ with $Q_{\mathbb{R}} = Q_0 + \tfrac{1}{2}$ (`voraciousLanguage_left_fellow_traveller`, Lemma 5.3).
- [`Papers/arxiv_2206_07804/Regularity.lean`](Papers/arxiv_2206_07804/Regularity.lean): Explicit word-labeled finite state automaton (`voraciousWordFSA`, Definition 6.2), edge-label finiteness (`finite_voraciousWordFSA_edgeLabel`), language equivalence (`accepts_voraciousWordFSA`), and regularity of $\mathcal{V}$ (`isRegular_voraciousLanguage`, Proposition 6.1).
- [`Papers/arxiv_2206_07804/Main.lean`](Papers/arxiv_2206_07804/Main.lean): Main Theorem (`coxeterGroup_isBiautomatic`) and Main Corollary (`uniformBuildingLattice_isBiautomatic`).

### Supporting Library Modules (`PaperLib`)

- [`PaperLib.GroupTheory.GeometricGroupTheory.Biautomatic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/GeometricGroupTheory/Biautomatic.lean): Word-labeled finite state automata (`Language.WordFSA`), regular languages, word metrics, and biautomatic group structures (`Group.IsBiautomaticStructure`, `Group.IsBiautomatic`).
- [`PaperLib.GroupTheory.Coxeter.ParallelWall`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Coxeter/ParallelWall.lean): Cayley graph wall geometry, half-spaces, minimal and extremal walls, and the Brink–Howlett Parallel Wall Theorem (`CoxeterSystem.exists_wallSeparatesFromWall_of_wallDist_gt`).
- [`PaperLib.GroupTheory.Coxeter.IntersectingWalls`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Coxeter/IntersectingWalls.lean): Intersecting walls (`CoxeterSystem.WallsIntersect`) and their equivalence with finite dihedral closure and inner-product bounds.
- [`PaperLib.Geometry.Building.ApartmentExtension`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Building/ApartmentExtension.lean): Abramenko–Brown apartment extension theorem, gallery fellow-traveller transfer, building automorphisms, and local finiteness of uniform building lattices.
- [`PaperLib.Geometry.Building.Swiatkowski`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Building/Swiatkowski.lean): Świątkowski's transfer theorem (`CoxeterSystem.isBiautomatic_of_isUniformBuildingLattice_of_diagramAut_invariant`) transferring diagram-automorphism-invariant geodesic biautomatic languages to uniform lattices on buildings.

## Source Correspondence

| Source Reference (`arXiv:2206.07804`) | Lean Declaration |
|:--- |:--- |
| Section 1, Main Theorem | `Papers.arxiv_2206_07804.coxeterGroup_isBiautomatic` |
| Section 1, Main Corollary | `Papers.arxiv_2206_07804.uniformBuildingLattice_isBiautomatic` |
| Section 2, $P(g)$ and $p(g)$ | `Papers.arxiv_2206_07804.voraciousCandidates`, `Papers.arxiv_2206_07804.voraciousProjection` |
| Section 2, Voracious language $\mathcal{V}$ | `Papers.arxiv_2206_07804.voraciousLanguage` |
| Section 3, Definition 3.1 | `Papers.arxiv_2206_07804.IsSharpAngled`, `Papers.arxiv_2206_07804.IsGeometricFundamentalDomain` |
| Section 3, Lemma 3.2 | `Papers.arxiv_2206_07804.key_lemma` |
| Section 2, Theorem 2.1 (; proved in Section 3) | `Papers.arxiv_2206_07804.exists_isGreatest_voraciousCandidates` |
| Section 4, Theorem 4.2 | `Papers.arxiv_2206_07804.parallel_wall_theorem` |
| Section 4, Lemma 4.3 | `Papers.arxiv_2206_07804.exists_rightWeakLE_dist_le_wallSeparatesVertices` |
| Section 4, Proposition 4.1 | `Papers.arxiv_2206_07804.exists_bound_length_voraciousProjection_inv_mul` |
| Section 5, Lemma 5.1 | `Papers.arxiv_2206_07804.voraciousProjection_rightWeakLE_of_between` (generalized to $g' \preceq g$) |
| Section 5, Corollary 5.2 | `Papers.arxiv_2206_07804.voraciousLanguage_right_fellow_traveller` |
| Section 5, Lemma 5.3 | `Papers.arxiv_2206_07804.voraciousLanguage_left_fellow_traveller` |
| Section 6, Definition 6.2 | `Papers.arxiv_2206_07804.voraciousWordFSA` |
| Section 6, Proposition 6.1 | `Papers.arxiv_2206_07804.accepts_voraciousWordFSA`, `Papers.arxiv_2206_07804.isRegular_voraciousLanguage` |

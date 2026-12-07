# Where Have All the Grasshoppers Gone? (`arXiv:2211.03870`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Where have all the grasshoppers gone?*
- **Author(s)**: János Pach, Gábor Tardos
- **Copyright**: Copyright © 2022 János Pach, Gábor Tardos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.03870 (`arXiv:2211.03870v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:2211.03870` (source file
`pentagons050823arXiv.tex`).

- **Axiomatic foundation**: Every theorem, lemma, negative obstruction, and explicit jump-sequence
  construction proved in Sections 1–5 of the paper is formalized and proved in Lean with standard
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems.
- **Open questions and conjectures**: In Section 5, the authors pose open problems on jump-count
  complexity and three-dimensional Platonic solids. Conjecture 5.2 (polynomial jump-count bound for
  regular $N$-gons with $N > 6$) and the Section 5E conjecture (enlargeability of the regular
  dodecahedron and regular icosahedron) are formalized as `Prop` definitions
  (`RegularPolygonPolyMovesConjecture`, `DodecahedronReachableConjecture`,
  `IcosahedronReachableConjecture`, and `PlatonicDodecahedronIcosahedronConjecture`), while the
  proved Section 5 claims (Remark A's 14-jump regular-pentagon sequence with scaling factor
  $\sqrt{5} + 2$, Problem 5.1's finite jump-sequence existence for regular $N$-gon vertices plus
  center when $N = 5$ or $N > 6$, and Section 5E's impossibility for the regular tetrahedron, cube,
  and regular octahedron) are proved in full.

## Section-to-Module Mapping

| Paper Section | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section 1 (`Introduction`) | Impossibility for arbitrary nondegenerate triangles (via signed-area invariance), squares ($\mathbb{Z}^2$ lattice), and regular hexagons (triangular lattice); main theorem for regular $N$-gons ($N \ge 3$, $N \notin \{3, 4, 6\}$) and unimodular similarity criterion | `Papers/arxiv_2211_03870/RegularPolygons.lean`, `Papers/arxiv_2211_03870/ReachabilityAndSimilarity.lean` |
| Section 2 | Elementary involutions $A_{ij}$, concrete $4 \times 4$ examples $A_{2,4}$ and $A_{2,0}$, admissible column operations, Lemma 2.1 (: characterization via $\lvert\det A\rvert = 1$ and $A \equiv I \pmod{2}$) | `Papers/arxiv_2211_03870/ElementaryInvolutions.lean` |
| Section 3 | Point-reflection game dynamics in $\mathbb{R}^d$, $2n$-jump translation sequences $S_A$, Lemma 3.1 (: stationary and unrestricted reachability via `elementaryInvolutionMonoid` and $2 P \mathbb{Z}^n$) | `Papers/arxiv_2211_03870/ReachabilityAndSimilarity.lean` |
| Section 4 | Proof of Theorem 1.2 via finite order in $\mathrm{GL}(n, \mathbb{Z}/2\mathbb{Z})$ (both labeled and permutation-invariant formulations); companion matrix $M$, Figure 1 rotation identity $P M = S P$, partial sums $B_k$, unimodularity for $\gcd(i, N) = 1$, coprime proper-diagonal existence, and proof of Theorem 1.1 | `Papers/arxiv_2211_03870/CompanionPolygonMatrix.lean`, `Papers/arxiv_2211_03870/ReachabilityAndSimilarity.lean`, `Papers/arxiv_2211_03870/RegularPolygons.lean` |
| Section 5 | Remark A (14-jump sequence scaling any regular pentagon by $\sqrt{5} + 2$); Problem 5.1 (: regular $N$-gon vertices with center); Conjecture 5.2 (`Prop`); Section 5E Platonic solid lattice obstructions (tetrahedron, cube, octahedron) and open conjectures (`Prop`) for dodecahedron and icosahedron | `Papers/arxiv_2211_03870/RegularPolygons.lean`, `Papers/arxiv_2211_03870/RemarksAndPlatonic.lean` |
| Umbrella | Public re-export of all paper modules | `Papers/arxiv_2211_03870.lean` |

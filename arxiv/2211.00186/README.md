# Triangles in the Triangular Grid (`arXiv:2211.00186v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Peter Kagey's Proof Without Words paper, *A Proof Without Words:
Triangles in the Triangular Grid* (`arXiv:2211.00186v1`), proving under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) that the number of equilateral triangles with
vertices in the regular $n$-vertices-per-side triangular grid is $\binom{n + 2}{4}$ via an
explicit bijection from $4$-element subsets of $\{1, 2, \dots, n + 2\}$.

## Formalization Notes

None.

No mathematical discrepancies or errors were found in Peter Kagey, *A Proof Without Words:
Triangles in the Triangular Grid* (`main.tex`, `arXiv:2211.00186v1`)
or its accompanying proof diagrams (`assets/triangles_in_triangles_subset.pdf`,
`assets/triangles_in_triangles.pdf`).

### Formalization Notes

- **Side-length domain ($n > 2$ vs. $n \in \mathbb{N}$)**: The theorem statement in `main.tex:31–35`
  assumes $n > 2$ vertices on each side, whereas the abstract (`main.tex:22–29`) states the count
  $\binom{n+2}{4}$ without that restriction. The formalized theorem
  `Papers.arxiv_2211_00186.card_equilateralTrianglesInGrid` holds unconditionally for every
  $n \in \mathbb{N}$ under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
  yielding $0$ when $n \in \{0, 1\}$ and $\binom{4}{4} = 1$ when $n = 2$.

## Source & Attribution

- **Title**: *A Proof Without Words: Triangles in the Triangular Grid*
- **Author(s)**: Peter Kagey
- **Copyright**: Copyright © 2022 Peter Kagey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.00186 (`arXiv:2211.00186v1`); arXiv math.HO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Complete coverage under standard Lean axioms**: Every formalizable mathematical component of
  `main.tex` (`arXiv:2211.00186v1`) and its two Proof Without Words
  figures (`assets/triangles_in_triangles_subset.pdf`, `assets/triangles_in_triangles.pdf`) is
  formalized inside `namespace Papers.arxiv_2211_00186` using only standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Generalization across all $n \in \mathbb{N}$**: The paper's theorem (`main.tex:31–35`) states
  $n > 2$, whereas the abstract (`main.tex:22–29`) drops that restriction. The formalized theorem
  `card_equilateralTrianglesInGrid (n : ℕ)` proves `(equilateralTrianglesInGrid n).card =
  (n + 2).choose 4` for every $n \in \mathbb{N}$ (matching $0$ for $n = 0, 1$ and $1$ for $n = 2$).
- **Canonical shared carriers**:
  - Ambient Euclidean plane: `EuclideanSpace ℝ (Fin 2)` (`Mathlib.Analysis.InnerProductSpace.PiL2`).
  - Equilateral triangles: `Metric.IsEquilateralSet` (`PaperLib.Analysis.EquilateralSet.Basic`)
    and `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` with `Affine.Simplex.Equilateral`
    (`Mathlib.Analysis.Normed.Affine.Simplex`).
  - Triangular grid and lattice adjacency: `Combinatorics.Grid.TriangularVertex`
    (`PaperLib.Combinatorics.Grid.TriangularGrid`) and `SimpleGraph.triangularLatticeGraph`
    (`PaperLib.Combinatorics.Grid.TriangularLattice`).
  - Subsets and binomial counting: `Finset.powersetCard`, `Finset.orderEmbOfFin`, `Nat.choose`
    (`Mathlib.Data.Finset.Powerset`, `Mathlib.Data.Finset.Sort`).

## Modules & Main Declarations

- [`Papers/arxiv_2211_00186.lean`](Papers/arxiv_2211_00186/): Paper entrypoint re-exporting
  `Grid` and `Bijection`.
- [`Papers/arxiv_2211_00186/Grid.lean`](Papers/arxiv_2211_00186/Grid.lean):
  - `gridEmbed`: injective lattice embedding $\mathbb{Z} \times \mathbb{Z} \hookrightarrow
    \mathbb{R}^2$ mapping $(a, b) \mapsto (a + b/2, b\sqrt{3}/2)$, with Euclidean squared-distance
    formula `dist_sq_gridEmbed` and adjacency equivalence
    `triangularLatticeGraph_adj_iff_dist_gridEmbed_eq_one`.
  - `triangularGridIndices`, `triangularGridPoints`, `triangularGridIndicesEquivTriangularVertex`:
    the $n$-vertices-per-side grid region of cardinality $n(n+1)/2$.
  - `equilateralTrianglesInGrid` and `mem_equilateralTrianglesInGrid_iff_exists_affineTriangle`:
    all $3$-element equilateral subsets in the grid, bridged to `Affine.Triangle.Equilateral`.
  - `latticeRot60`, `eq_latticeRot60_or_eq_symm_of_equilateral`, and
    `exists_unique_canonical_triangle_params`: algebraic classification of all equilateral lattice
    triangles via $60^\circ$ lattice rotation and unique $120^\circ$-sector coordinates
    $(x_{\min}, y_{\min}, s, t)$.
- [`Papers/arxiv_2211_00186/Bijection.lean`](Papers/arxiv_2211_00186/Bijection.lean):
  - `fourSubsets`, `IsFourChain`, `fourSubsetsEquivChain`: canonical identification of $4$-element
    subsets of $\{1, \dots, n + 2\}$ with ordered quadruples $1 \le A < B < C < D \le n + 2$.
  - `upwardSubTriangle`, `inscribedTriangleVertices`, `inscribedTriangle`: the bounding upward
    sub-triangle of side $B - 1 = s + t$ and its inscribed equilateral triangle.
  - `chainEquivGridCoord`, `chainEquivGridCoord_brace_identities`: coordinate correspondence
    $x_{\min} = C - B - 1$, $y_{\min} = D - C - 1$, $s = A - 1$, $t = B - A$ matching all brace
    distances ($A$, $B$, $C - B$, $n + 3 - D$) in `assets/triangles_in_triangles.pdf`.
  - `subsetEquivEquilateralTrianglesInGrid`: the complete bijection between `fourSubsets n` and
    `equilateralTrianglesInGrid n`.
  - `exampleSubset_mem_fourSubsets`, `subsetEquivEquilateralTrianglesInGrid_exampleSubset`:
    verification of the paper's $n = 10$, $\{4, 5, 8, 11\}$ illustration.
  - `card_equilateralTrianglesInGrid`, `card_equilateralTrianglesInGrid_ten`: the main theorem
    `(equilateralTrianglesInGrid n).card = (n + 2).choose 4` and explicit check $\binom{12}{4} =
    495$.

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2211_00186'
```

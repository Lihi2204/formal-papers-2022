# Quadratis Puzzles (`arXiv:2208.01367`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, and theorems from Mario Gutiérrez, Hugo Parlier, and Paul Turner, *Quadratis Puzzles* (`arXiv:2208.01367v1`, also referenced as `arXiv:2208.01367`).

## Source & Attribution

- **Title**: *Quadratis Puzzles*
- **Author(s)**: Mario Gutiérrez, Hugo Parlier, Paul Turner
- **Copyright**: Copyright © 2022 Mario Gutiérrez, Hugo Parlier, Paul Turner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.01367 (`arXiv:2208.01367v1`, also referenced as `arXiv:2208.01367`); arXiv math.GT (source dated 2022-08-02: `QuadratisPuzzlesFinalVersion.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live strictly in `namespace Papers.arxiv_2208_01367` and are verified with zero `sorry`s using the shared `Dynamics.Origami` and `Dynamics.PolysquareRegion` carriers from `PaperLib.Dynamics.Surface.Polysquare` together with Mathlib's `SimpleGraph`, `Equiv.Perm`, `alternatingGroup`, and `Nat.multinomial`.

- **Formalized mathematical content**: Combinatorial square-tiled boards, standard pasting and free-edge rank matching, color schemes and multinomial configuration counts, cyclic row/column push moves and move groups, configuration graphs and connected puzzle spaces, Euler characteristic and topological genus computations for Figures 1, 2(a), 2(b), and 8(b), the Figure 4 diamond move, the Figure 5 graph isomorphism with $K_{2,4}$, vertex and edge counts of the $3 \times 3$ chroma-squares graph, connectedness of $N \times N$ chroma-squares for all $N \ge 1$, connectedness of the $3 \times 3$ `(3, 6)` puzzle and the `(1, 4, 4)` cross-board puzzle, disconnectedness of the $3 \times 3$ distinct-color torus puzzle, and convergence to $1$ of the probability that a random pasting of $n$ squares is connected.
- **Discrepancy noted**: The configuration count reported for the Figure 8(b) `5 × 5` puzzle missing its center square (`"over 3000 billion billion"`) exceeds the exact value `3,246,670,537,110,000`; see `## Formalization Notes` below.
- **Non-theorem content outside scope**: Background literature remarks (Eskin–Okounkov moduli volumes, Schmithüsen Veech groups, Rubik's cube diameter), Gephi force-directed layout visualizations, and descriptions of the interactive *Exploratis* museum installations at the Luxembourg Science Center and Expo Dubai are expository rather than formal mathematical claims in the paper.

## Formalization Notes

- **Figure 8(b) configuration count (`QuadratisPuzzlesFinalVersion.tex:243`, `arXiv:2208.01367v1`)**: For the $5 \times 5$ board missing its middle square (`holeInOneSquares`, 24 squares) colored with 6 colors of 4 squares each (`holeInOneScheme`), Section *Exploring large puzzles* remarks that its configuration space *"has over 3000 billion billion points, roughly the number of square millimeters needed to cover the entirety of the Grand Duchy of Luxembourg"*. In standard short-scale English, "3000 billion billion" is $3000 \times 10^{18} = 3 \times 10^{21}$ (and in long scale, $3000 \times 10^{24} = 3 \times 10^{27}$). The exact multinomial number of configurations is
  $$\frac{24!}{(4!)^6} = 3{,}246{,}670{,}537{,}110{,}000 \approx 3.247 \times 10^{15},$$
  which is strictly smaller than $3000 \times 10^{18}$ (consistent instead with slightly over $3000$ long-scale billions, i.e., $3 \times 10^{15}$, matching the area of Luxembourg in square millimeters, approximately $2.586 \times 10^{15}\,\mathrm{mm}^2$). In Lean, `Papers.arxiv_2208_01367.card_holeInOneConfig` establishes the exact value `3246670537110000`, and `Papers.arxiv_2208_01367.card_holeInOneConfig_lt_paper_claim` proves `Fintype.card (Config holeInOneSquares (Fin 6) holeInOneScheme) < 3000 * 10 ^ 18` under standard Lean axioms. No downstream results in the paper depend on this remark; all mathematical claims of the paper are formalized.

## Module Map

| File | Contents |
| :--- | :--- |
| [Papers/arxiv_2208_01367.lean](Papers/arxiv_2208_01367/) | Root export module for `Papers.arxiv_2208_01367` |
| [Papers/arxiv_2208_01367/Defs.lean](Papers/arxiv_2208_01367/Defs.lean) | Boards (`Dynamics.Origami`), `standardPasting`, `Config`, `card_config`, moves, `configGraph`, `puzzleSpace`, `board_euler_genus`, and 3-cycle generation criteria |
| [Papers/arxiv_2208_01367/ExampleBoards.lean](Papers/arxiv_2208_01367/ExampleBoards.lean) | Figure 1 non-standard pasting (genus 6), $N \times N$ grid torus (genus 1), Figure 2(b) cross board (genus 2), and Figure 3 `(1, 4, 4)` configurations (630 total, 5 distinct) |
| [Papers/arxiv_2208_01367/LargeAndRandom.lean](Papers/arxiv_2208_01367/LargeAndRandom.lean) | Figure 8(b) `HoleInOne` board (genus 4, count `3246670537110000`) and `prob_connected_origami_tendsto_one` |
| [Papers/arxiv_2208_01367/ChromaSquares.lean](Papers/arxiv_2208_01367/ChromaSquares.lean) | General $N \times N$ chroma-squares connectedness (`1 ≤ N`), configuration formula `(N * N)! / (N!)^N`, `6 × 6` bracket, $3 \times 3$ `(3, 6)` connectedness, and $3 \times 3$ distinct-color parity obstruction |
| [Papers/arxiv_2208_01367/SmallGraphs.lean](Papers/arxiv_2208_01367/SmallGraphs.lean) | Figure 5 isomorphism `configGraph ≃g K_{2,4}` (6 vertices, 8 edges) and $3 \times 3$ chroma-squares exact vertex (`1680`) and edge (`9720`) counts |
| [Papers/arxiv_2208_01367/CrossAndDiamond.lean](Papers/arxiv_2208_01367/CrossAndDiamond.lean) | Cross-board `(1, 4, 4)` $A_9$ generation and connectedness (Figure 6(b)), and Figure 4 middle-row diamond move verification |

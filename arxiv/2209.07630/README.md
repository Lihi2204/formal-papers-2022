# Shrinking Without Doing Much At All (`arXiv:2209.07630v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Michael Freedman
and Michael Starbird, *Shrinking Without Doing Much At All*
(`Shrinking_Without_Doing_Much.tex`, `arXiv:2209.07630v2`),
unconditionally verified against `Mathlib` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with all declarations scoped inside
`namespace Papers.arxiv_2209_07630`.

## Source & Attribution

- **Title**: *Shrinking Without Doing Much At All*
- **Author(s)**: Michael Freedman, Michael Starbird
- **Copyright**: Copyright © 2023 Michael Freedman, Michael Starbird (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.07630 (`arXiv:2209.07630v2`); DOI: https://doi.org/10.2140/agt.2025.25.2099; Algebr. Geom. Topol. 25 (2025) 2099-2114
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source Correspondence

All declarations live inside `namespace Papers.arxiv_2209_07630`.

| Source Location | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Intro (line 92): small decaying displacements | `Papers.arxiv_2209_07630.BingTree.exists_shrinking_bingTree_with_decaying_displacements` | `SmallDisplacementShrink.lean` |
| Sec. 2 Ex. (lines 185–187, `Inserts/Fig6.tex`) | `Papers.arxiv_2209_07630.BingTree.exampleFig6`, `exampleFig6_daughters`, `exampleFig6_imageSet` | `Defs.lean` |
| Sec. 2 Def. 1(1)–(2) (lines 189–205, `Inserts/Fig7.tex`) | `Papers.arxiv_2209_07630.BingTree`, `BingTree.ext`, `BingTree.ofEndpoints`, `BingTree.Shrinks` | `Defs.lean` |
| Sec. 2 Observations (lines 209–213) | `Papers.arxiv_2209_07630.BingTree.lipschitzWith_f`, `range_subset_of_isPrefix`, `diam_range_mono` | `Defs.lean` |
| Sec. 2 Lemma 1 (lines 215–225) | `Papers.arxiv_2209_07630.BingTree.retrace_and_wiggle_bounds`, `retrace_and_wiggle_bounds_witness`, `strict_retrace_and_wiggle_bounds`, `imageSet_eq_on_strict_retrace` | `Defs.lean` |
| Theorem 1 (lines 237–244) | `Papers.arxiv_2209_07630.BingTree.exists_shrinking_bingTree_of_not_summable_sq`, `exists_shrinking_bingTree_of_tendsto_sum_sq_atTop`, `smallDisplacementBingTree` | `ShrinkState.lean`, `SmallDisplacementShrink.lean` |
| Theorem 1 proof: daughter symmetry (line 252) | `Papers.arxiv_2209_07630.BingTree.daughter_displacement_symm` | `RetraceWiggle.lean` |
| Theorem 1 proof: `[A, ε-W]` cut (lines 227–234, 262–311, `Fig8.tex`, `Fig9.tex`) | `Papers.arxiv_2209_07630.BingTree.ModeBounds`, `WiggleBound`, `diam_range_le_retrace_add_wiggle`, `bullseye_exit_wiggle_le`, `exists_retrace_shrinking_cut{_left,_right}` | `RetraceWiggle.lean`, `RetraceCut.lean` |
| Lemma 2 (lines 280–309): concentric tangent circles | `Papers.arxiv_2209_07630.unbounded_radii_of_tangent_circles`, `exists_radius_ge_of_tangent_circles`, `exists_bullseye_exit_depth`, `tangent_circles_inv_sqrt_witness` | `TangentCircles.lean` |
| Sec. 3 Question 2 tail-invariance (lines 324–326) & stationary contrast | `Papers.arxiv_2209_07630.BingTree.shrinks_iff_forall_length_eq`, `BingTree.stationary`, `BingTree.not_shrinks_stationary` | `RetraceWiggle.lean` |
| Concrete intended-domain witnesses (`εL = 1/10`, `ε i = 1/√(i+1)`) | `Papers.arxiv_2209_07630.BingTree.small_displacement_shrink_inv_sqrt_witness`, `Papers.arxiv_2209_07630.bullseye_middle_third_exit_witness`, `Papers.arxiv_2209_07630.tangent_circles_inv_sqrt_witness` | `SmallDisplacementShrink.lean`, `TangentCircles.lean` |

## Modules

| Module | Description |
| :--- | :--- |
| `Papers/arxiv_2209_07630/Defs.lean` | `BingTree`, `Shrinks`, `1`-Lipschitz & prefix monotonicity, Lemma 1 retrace-wiggle bounds |
| `Papers/arxiv_2209_07630/TangentCircles.lean` | Lemma 2 (concentric tangent circles) and NW-quadrant bullseye step geometry |
| `Papers/arxiv_2209_07630/RetraceWiggle.lean` | Daughter symmetry, stationary contrast, tail-invariance, and `[A, ε-W]` post-exit bounds |
| `Papers/arxiv_2209_07630/RetraceCut.lean` | Intermediate `[A, ε-W]` finite prefix cut construction via bullseye grafting |
| `Papers/arxiv_2209_07630/ShrinkState.lean` | Global inductive bullseye / `[A, ε-W]` state machine and `smallDisplacementBingTree` |
| `Papers/arxiv_2209_07630/SmallDisplacementShrink.lean` | Uniform phase progression, Theorem 1, decaying-displacement corollary, and witnesses |
| `Papers/arxiv_2209_07630.lean` | Top-level barrel module re-exporting all submodules |

## Verification Commands

- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system Papers.arxiv_2209_07630`

## Formalization Notes

No formalizable mathematical theorem, lemma, proposition, or definition in
`Shrinking_Without_Doing_Much.tex` or `Inserts/Fig{6,7,8,9}.tex`
(`arXiv:2209.07630v2`) is false as intended. Minor typographical slips in the source prose are
recorded below for reference; none require repair hypotheses in Lean:

1. `Shrinking_Without_Doing_Much.tex` (line 187, `arXiv:2209.07630v2`):
   writes $f_1 : [1/3, 1/4] \to [1/3, 5/4]$ for the domain/codomain swap; the domain and range are
   $[1/3, 5/4]$ and $[1/3, 1]$, matching `Inserts/Fig6.tex` and the construction
   (`2 * d [] - b [] = 5 / 4`, verified in
   `Papers.arxiv_2209_07630.BingTree.exampleFig6_daughters` and
   `Papers.arxiv_2209_07630.BingTree.exampleFig6_imageSet`).
2. `Shrinking_Without_Doing_Much.tex` (line 222, Lemma 1 item (3), `arXiv:2209.07630v2`):
   prints $m_{[\tau, \sigma]}$ for $m_{[\tau, \tau']}$.
3. `Shrinking_Without_Doing_Much.tex` (line 311, `arXiv:2209.07630v2`):
   minor typographic slips $d_{\tau_1} < c_{\tau_1} + \frac{2}{3}(t - c_\tau)$,
   $c_\tau > c_\tau + \frac{1}{3}(t - c_\tau)$, and $M_{[\tau, \tau_L]}$ in the informal proof
   sketch of the retrace-shrinking case.

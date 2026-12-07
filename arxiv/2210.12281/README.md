# Instantaneous Convexity Breaking for the Quasi-Static Droplet Model

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Albert Chau, Ben Weinkove
- **Title**: *Instantaneous convexity breaking for the quasi-static droplet model*
- **Identifier**: `arXiv:2210.12281v2` (published version: *Interfaces Free Bound.* 25 (2023), no. 3, 517–523; `main.tex`)

## Source & Attribution

- **Title**: *Instantaneous convexity breaking for the quasi-static droplet model*
- **Author(s)**: Albert Chau, Ben Weinkove
- **Copyright**: Copyright © 2022 Albert Chau, Ben Weinkove (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12281 (`arXiv:2210.12281v2`); Interfaces Free Bound. 25 (2023), no. 3, 517--523
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Coverage

This formalization covers all definitions, theorems, lemmas, and examples in Sections 1–3 of `main.tex`, built over `Mathlib`, `TauCeti`, and `PaperLib.Analysis.FreeBoundary`:

- **Published analytical pillar (`PaperLib.Analysis.FreeBoundary.escher_guidotti_droplet_wellPosedness`)**: Escher and Guidotti's local-in-time classical well-posedness theorem (2015, cited as `[EG]` in Section 2 of `main.tex`) is imported from `PaperLib.Analysis.PDE.FreeBoundary.EscherGuidotti`. It supplies short-time existence of classical normal-graph solutions $\rho \in C([0, T], C^{2,\alpha}(\partial \Omega_0)) \cap C^1([0, T], C^{1,\alpha}(\partial \Omega_0))$ and uniqueness on overlaps $[0, \min(T_1, T_2)]$. It is used by `Papers.arxiv_2210_12281.escher_guidotti_short_time_existence`, `Papers.arxiv_2210_12281.instantaneous_convexity_breaking`, and its explicit instantiations on $F(r) = r^3 - 1$ and $F(r) = r^2 - 1$ (whose convexity-breaking deduction from Lemma 3.1 and short-time well-posedness introduces no additional axioms).
- **Results proved strictly under standard Lean axioms**: Every remaining mathematical construction and proof in the paper is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no megatheorems, including:
  - the explicit equilateral-triangle torsion solution $v(x, y) = c y((y - a\sqrt{3})^2 - 3x^2)$, unit integral $\int_D v = 1$, and bottom-edge normal derivative $v_y(x, 0) = 3c(a^2 - x^2)$, together with counterexample witnesses for the literal slanted-edge inequality at `main.tex:215`;
  - the 1D concavity-growth midpoint convexity lemma under $\lim_{r \to 0^+} F''(r)/F'(r) \ge \gamma > 0$, together with concrete speed-law witnesses $F(r) = r^3 - 1$ and $F(r) = r^2 - 1$;
  - the smooth convex corner-rounded triangle family $D_r$, harmonic comparison estimates, volume convergence, and flat-boundary harmonic half-ball gradient barrier proving Lemma 3.1 (`lemma_initialData`, `lemma_initialData_torsion`).

## Architecture and Section Mapping

| Paper Section / Label | Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1–2 | `PaperLib/Analysis/FreeBoundary/{SmoothDomain,BoundaryHolder,NormalGraph,Torsion,DropletFlow}.lean`, `PaperLib/Analysis/PDE/FreeBoundary/EscherGuidotti.lean` | `IsSmoothConnectedDomain`, `BoundaryCkAlphaSpace`, `normalGraphDomain`, `IsNormalizedTorsionPair`, `normalizedTorsionGrad`, `dropletNormalVelocity`, `IsClassicalDropletSolution`, `IsConcavityGrowthSpeed`, `escher_guidotti_droplet_wellPosedness` |
| Section 3 (Lemma 3.1, lines 213–240) | [`TriangleBase.lean`](Papers/arxiv_2210_12281/TriangleBase.lean) | `equilateralTriangle`, `literalTriangleSet`, `triangleTorsionPoly`, `neg_laplacian_triangleTorsionPoly`, `integral_triangleTorsionPoly`, `norm_gradient_triangleTorsionPoly_bottom`, `exists_triangle_strict_midpoint_convexity`, `smoothHinge` |
| Section 3 (Lemma 3.1, lines 246–276) | [`TriangleGeometry.lean`](Papers/arxiv_2210_12281/TriangleGeometry.lean) | `roundedTriangle`, `isSmoothConnectedDomain_roundedTriangle`, `convex_roundedTriangle`, `bottom_mem_frontier_roundedTriangle`, `halfBall_subset_roundedTriangle`, `tendsto_integral_triangleTorsionPoly_roundedTriangle`, `exists_bound_triangleTorsionPoly_frontier_roundedTriangle` |
| Section 3 (Lemma 3.1, line 274) | [`HalfBallBarrier.lean`](Papers/arxiv_2210_12281/HalfBallBarrier.lean) | `harmonic_halfBall_normal_deriv_eq_and_bound`, `harmonic_halfBall_normal_deriv_bound` |
| Section 3 (Lemma 3.1, lines 201–276) | [`InitialData.lean`](Papers/arxiv_2210_12281/InitialData.lean) | `eqOn_normalizedTorsionGrad_of_pde`, `lemma_initialData`, `lemma_initialData_torsion` |
| Section 1–3 (Theorem 1.1, Theorem 2.1, lines 133–195, 278–290) | [`DropletBreaking.lean`](Papers/arxiv_2210_12281/DropletBreaking.lean) | `escher_guidotti_short_time_existence`, `instantaneous_convexity_breaking`, `instantaneous_convexity_breaking_cube_sub_one`, `instantaneous_convexity_breaking_sq_sub_one` |

## Formalization Notes

- **Equilateral triangle defining inequality (`main.tex:215`, `arXiv:2210.12281v2`)**: In the proof of Lemma 3.1 (Section 3, line 215), the open equilateral triangle $D$ of side length $2a$ with vertices $(-a, 0)$, $(a, 0)$, $(0, a\sqrt{3})$ is printed as $y > 0,\ \sqrt{3}|x| > y - a\sqrt{3}$. Because $y - a\sqrt{3} < \sqrt{3}|x|$ holds for every $(x, y)$ with $y \in (0, a\sqrt{3})$ regardless of $|x|$, the literal set (`Papers.arxiv_2210_12281.literalTriangleSet`) is unbounded, nonconvex, and contains points where $v(x, y) = c y((y - a\sqrt{3})^2 - 3x^2) < 0$. These properties are formalized under standard Lean axioms in [`TriangleBase.lean`](Papers/arxiv_2210_12281/TriangleBase.lean) via `Papers.arxiv_2210_12281.not_bdd_literalTriangleSet`, `Papers.arxiv_2210_12281.not_convex_literalTriangleSet`, and `Papers.arxiv_2210_12281.exists_triangleTorsionPoly_neg_literalTriangleSet`. The intended equilateral triangle has the reversed slanted-edge inequality $\sqrt{3}|x| < a\sqrt{3} - y$ alongside $y > 0$, formalized as `Papers.arxiv_2210_12281.equilateralTriangle`, on which all remaining properties of $v$ and all downstream results (`lemma_initialData`, `instantaneous_convexity_breaking`, and its power-law instantiations) hold and are proved.

# Fine Proprieties of Lemoine Point and the Inscribed Conic (`arXiv:2201.05631v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Liliana Gabriela Gheorghe, *Fine proprieties of Lemoine point and the inscribed conic* (`arXiv:2201.05631v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview & Verification Scope

Every definition, classical lemma, main theorem, geometric reduction, and corollary in `main.tex` (`arXiv:2201.05631v1`) is formalized inside `namespace Papers.arxiv_2201_05631` on canonical `Mathlib` and `PaperLib` Euclidean barycentric and projective conic carriers (`Affine.Triangle`, `EuclideanGeometry.baryPoint`, `EuclideanGeometry.symmedianPoint`, `EuclideanGeometry.baryOrthocenter`, `EuclideanGeometry.baryLine`, `EuclideanGeometry.IsOnConic`, `EuclideanGeometry.IsTangentToConic`), with zero `sorry`s and under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Standing geometric non-degeneracy assumptions (non-collinear triangle vertices, non-rightness $S_A, S_B, S_C \ne 0$ when forming the orthic triangle or orthic conic, and non-parabolicity $p q + q r + r p \ne 0$ for an inscribed conic to admit an affine center, proved sharp via `not_exists_isConicCenter_of_parabola`) are stated explicitly on each theorem. See `## Formalization Notes` for the sharp non-obtuse characterization (`lemma_isotomico_segment_A_iff`) and explicit obtuse-triangle counterexample (`obtuse_counterexample_isotomico_segment`) clarifying the closed-segment statement in Lemma 3.

## Module Map

| Module | Contents & Paper Correspondence |
|:--- |:--- |
| `Papers/arxiv-2201.05631.lean` | Top-level entry point re-exporting all six submodules. |
| `Papers/arxiv-2201.05631/Basic.lean` | Affine complement (`complement`), non-right triangle predicate (`IsNonRightTriangle`), side midpoints, altitude feet (`baryAltitudeFootA/B/C`, bridged to `Affine.Simplex.altitudeFoot`), orthic and altitude midpoints, isotomic conjugation (`isotomicConjugate`), symmedians, antiparallel segments (`IsAntiparallelToBC`), and Lemoine hexagon vertices (`lemoineHexA₁`–`lemoineHexC₂`). |
| `Papers/arxiv-2201.05631/Conics.lean` | Projective-barycentric transition calculus on $\mathbb{R}^2$, affine centers of nonsingular conics (`IsConicCenter`), Lemma 2 (`lemma_polo_tang`), and vertex-tangency midpoint concurrence (Figure 2). |
| `Papers/arxiv-2201.05631/InscribedConics.lean` | Unique inscribed conic with perspector $\mathrm{bary}_{A,B,C}(p, q, r)$ (`inscribedConicProjMatrix`, `existsUnique_inscribedConicProjMatrix_up_to_scale`), perspector construction from sideline tangency points (`exists_perspector_of_tangent_sides`, Figure 1), parabola non-center sharpness (`not_exists_isConicCenter_of_parabola`), orthic conic (`orthicConicProjMatrix`), and Steiner inellipse (`steinerInconicProjMatrix`). |
| `Papers/arxiv-2201.05631/LemoineGeometry.lean` | Antiparallelism of orthic triangle sides, Lemma 1 (`lemma_simedian_mid`), Lemma 3 (`lemma_isotomico_A/B/C`, `lemma_isotomico_segment_A_iff`, and `obtuse_counterexample_isotomico_segment`), and Theorem 2 (`thm_anticomplement`, `thm_anticomplement_via_homothety`, `thm_anticomplement_triangle`). |
| `Papers/arxiv-2201.05631/OrthicConic.lean` | Theorem 1 (`thm_ortic_synthetic_unique`, `thm_ortic`), proving that the Lemoine point is the unique affine center of the orthic conic, and Lemma 4 (`lemma_ortic_hexagon`, `lemma_ortic_hexagon_opp_sides`), proving that the Lemoine hexagon is inscribed in Lemoine's second circle and circumscribes the orthic conic. |
| `Papers/arxiv-2201.05631/MainTheorems.lean` | Lemma 5 (`exists_affineEquiv_inscribedEllipse_to_orthicConic`, Figure 7), Theorem 3 (`thm_perspector_ellipse`, `thm_perspector`), the Steiner inellipse uniqueness corollary (`corollary_steiner_unique_fixed_perspector`), and non-degenerate planar witnesses (`nonvacuity_witness_acute_triangle`). |
| `## Formalization Notes` | Formalization note on the closed-segment vs. affine-line formulation of Lemma 3, with explicit obtuse counterexample and sharp non-obtuse characterization. |

## Formalization Notes

### 1. Closed Segment vs. Affine Line in Lemma 3

- **Source location**: `main.tex` (`arXiv:2201.05631v1`), Section 2, Lemma 3 (lines 245–247), and Figure 5 caption item I (lines 266–267).
- **Source statement**: States that in any triangle, the *segment* joining the midpoint $M_a$ of side $BC$ to the midpoint $A'_m$ of the corresponding altitude $A A_h$ passes through the Lemoine point $K$ (and symmetrically for the remaining two sides).
- **Formalization note**: Along the affine line $M_a A'_m$, the Lemoine point satisfies
  $$K = \left(1 - \frac{2a^2}{a^2 + b^2 + c^2}\right) M_a + \frac{2a^2}{a^2 + b^2 + c^2} A'_m$$
  (`symmedianPoint_eq_lineMap_sideMidpointA_altitudeMidpointA`). Thus the *affine line* $M_a A'_m$ passes through $K$ in every non-degenerate triangle (`lemma_isotomico_A`, `lemma_isotomico_B`, `lemma_isotomico_C`, matching the paper's subsequent invocation for lines in Section 3.2, line 288), whereas $K$ belongs to the *closed segment* $[M_a, A'_m]$ if and only if $S_A = \frac{1}{2}(b^2 + c^2 - a^2) \ge 0$, i.e., the triangle is non-obtuse at $A$ (`lemma_isotomico_segment_A_iff`, `lemma_isotomico_segment_B_iff`, `lemma_isotomico_segment_C_iff`). When the angle at $A$ is obtuse ($S_A < 0$), $K$ lies on the line $M_a A'_m$ beyond $A'_m$.
- **Counterexample and formalization**: `Papers.arxiv_2201_05631.obtuse_counterexample_isotomico_segment` in `Papers/arxiv-2201.05631/LemoineGeometry.lean` instantiates the non-degenerate planar triangle $A = (0, 0)$, $B = (1, 0)$, $C = (-1, 1)$ (obtuse at $A$, with $S_A = -1 < 0$) and proves $K \notin [M_a, A'_m]$, while `lemma_isotomico_segment_A_iff` proves the sharp non-obtuse characterization.

## Source & Attribution

- **Title**: *Fine proprieties of Lemoine point and the inscribed conic*
- **Author / Creator**: Liliana Gabriela Gheorghe
- **Original Copyright Notice**: Copyright © 2022 Liliana Gabriela Gheorghe
- **Source Identifier & URL**: `arXiv:2201.05631v1` (`https://arxiv.org/abs/2201.05631`; LaTeX source archived in `main.tex`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), `https://creativecommons.org/licenses/by/4.0/` (Legal Code: `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Warranty Disclaimer**: The original work and this adapted formalization are provided without warranties or representations of any kind (see Section 5 of the CC BY 4.0 Legal Code at `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modification / Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original preprint `arXiv:2201.05631v1`.
- **Non-Endorsement Notice**: No endorsement of this adaptation by the original author or arXiv is implied.

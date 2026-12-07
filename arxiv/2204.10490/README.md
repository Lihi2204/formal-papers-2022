# Piercing Families of Convex Sets in the Plane That Avoid a Certain Subfamily with Lines

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel McGinnis, *"Piercing families of convex sets in the plane that avoid a certain subfamily with lines"* (`arXiv:2204.10490v1`, submitted 2022-04-22).

## Source & Attribution

- **Title**: *Piercing families of convex sets in the plane that avoid a certain subfamily with lines*
- **Author(s)**: Daniel McGinnis
- **Copyright**: Copyright © 2022 Daniel McGinnis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.10490 (`arXiv:2204.10490v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Convex.CkFreePiercingConjecture` (`PaperLib.Geometry.Convex.Transversal.CkFreePiercing`, aliased in `Papers.arxiv_2204_10490.Defs` as `piercingNumberConjecture`), formalizing the concluding open conjecture $L(k) = \lceil k/2 \rceil$ (`k ≥ 4`, `main.tex:308-310`), proved unconditionally at $k = 4, 5$ (`piercingNumber_four_eq_ceil_div_two`, `piercingNumber_five_eq_ceil_div_two`) and passed as an explicit `Prop` hypothesis to `piercingNumber_eq_of_conjecture`.

## Scope and Canonical Carriers

- **Topological core**: The open-cover Knaster–Kuratowski–Mazurkiewicz (KKM) theorem (`open_kkm_theorem`, `open_kkm_theorem_simplex`) is derived from Gale's colorful KKM theorem (`PaperLib.Topology.FixedPoint.ColorfulKKM.gale_kkm_open_of_colorful`) under standard Lean axioms.
- **Canonical carriers**: Planar sets and compact convex bodies use Mathlib's `EuclideanSpace ℝ (Fin 2)`, `ConvexBody (EuclideanSpace ℝ (Fin 2))`, and `AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))`, wired to canonical `PaperLib` carriers in `PaperLib.Geometry.Convex.Transversal.CkFreePiercing` (`Convex.HasLineTransversalProperty`, `Convex.IsFamilyOfTightTriples`, `Convex.IsCkConfig`, `Convex.IsCkFree`, `Convex.ckFreePiercingNumber`, `Convex.CkFreePiercingConjecture`), `PaperLib.Geometry.Convex.Transversal.Basic.Convex.HasLineTransversal`, and `PaperLib.Geometry.Euclidean.AnnulusTrilateration.EuclideanGeometry.planarCross`.

## Formalization Notes

- **Displayed ellipsis term in $\mathcal{F}_3$ (`main.tex:182`, `arXiv:2204.10490v1`)**: In Section 2, the displayed list for $\mathcal{F}_3$ prints $[p_{10}, p_{12}]$ as its third illustrative term, whereas the surrounding step-$3$ progression $[p_3^r, p_5], [p_6, p_8], \dots, [p_{3(k-1)-3}, p_{3(k-1)-1}]$ and Figure `fig:example` (`main.tex:200-203`, green segment from `8*360/12` to `6*360/12`) use $[p_9, p_{11}]$. Taking $[p_{10}, p_{12}]$ literally at $k = 5$ yields a family pierced by $\lceil 5/2 \rceil - 1 = 2$ lines, as verified under standard Lean axioms in `Papers.arxiv_2204_10490.literalLowerBoundFamilyFive_isPiercedByLines_two` (on `literalLowerBoundFamilyFive`). The lower-bound formalization (`lowerBoundFamily`, `lowerBoundFamily_isCkFree`, `lowerBoundFamily_isCkFree_succ`, `lowerBoundFamily_not_isPiercedByLines`, and all downstream results including `main_theorem`) uses the intended step-$3$ progression $[p_{3j+3}, p_{3j+5}]$.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2204_10490.lean` | Public umbrella exporting all paper submodules |
| `Papers/arxiv_2204_10490/Defs.lean` | Planar lines, $T^n$, $T(r)$, tight triples, $C(k)$, $C(k)$-freeness, $L(k)$, and concluding conjecture (bridged to `PaperLib.Geometry.Convex.Transversal.CkFreePiercing`) |
| `Papers/arxiv_2204_10490/CircleGeometry.lean` | Unit-circle parametrization, chord orientations (`planarCross`), half-planes, line-circle intersections |
| `Papers/arxiv_2204_10490/LowerBoundDefs.lean` | Perturbed $3k$-point unit-circle configuration, families $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3$, and arc index sets |
| `Papers/arxiv_2204_10490/LowerBound.lean` | $C(k)$- and $C(k+1)$-freeness and $\lceil k/2 \rceil$ lower bound (`k ≥ 5`), even-`k` singletons, literal `main.tex:182` witness |
| `Papers/arxiv_2204_10490/Regions.lean` | Simplex chords $\ell_j(x)$, open regions $R^i_x \subseteq B(0, 1)$, `extra_region`, `covers`, `C(k)` extraction, and `exists_nonempty_regions` |
| `Papers/arxiv_2204_10490/Compactness.lean` | Eckhoff compactness reduction, unit-ball scaling reduction, and 5-set Figure `fig:C(5)-free` non-monotonicity family |
| `Papers/arxiv_2204_10490/KkmBound.lean` | Open KKM theorem, $k = 4$ open-disk quadrant witness, and open-disk `k - 2` piercing bound |
| `Papers/arxiv_2204_10490/UpperBound.lean` | General `k - 2` upper bound, `main_theorem`, $L(4) = 2$, $L(5) = 3$, non-vacuity witnesses, and conjecture base cases |

## Main Results (`namespace Papers.arxiv_2204_10490`)

- **Tight triples & $C(k)$ basics (`Defs.lean`)**: `isPiercedByLines_one_iff_hasLineTransversal`, `isTightTriple_of_isPiercedByLines_one`, `IsCk.pairwise_disjoint`, `IsCk.not_isPiercedByLines_one`, `isCkFree_four_of_hasTrProperty`.
- **Non-monotonicity (`Compactness.lean`, `LowerBound.lean`)**: `nonMonotoneWitnessFamily_isCkFree_five`, `nonMonotoneWitnessFamily_isCkFree_three`, `nonMonotoneWitnessFamily_not_isCkFree_four` (5-set Figure `fig:C(5)-free` configuration of 4 squares and separating segment), plus `evenPointFamily_isCkFree` and `evenPointFamily_not_isCkFree_pred` for general `k ≥ 4`.
- **Lower bound (`LowerBound.lean`)**: `lowerBoundFamily_isCkFree`, `lowerBoundFamily_isCkFree_succ`, `lowerBoundFamily_not_isPiercedByLines` (`k ≥ 5`), `exists_isCkFree_four_not_isPiercedByLines_one` (`k = 4`), and `lowerBound_of_forall_isPiercedByLines`.
- **Upper bound & KKM geometry (`Regions.lean`, `Compactness.lean`, `KkmBound.lean`, `UpperBound.lean`)**: `isPiercedByLines_convexBody_of_forall_finite_subset`, `isPiercedByLines_convexBody_of_ball`, `open_kkm_theorem`, `extra_region`, `covers`, `isCk_of_subset_regions`, `exists_nonempty_regions`, `exists_quadrant_witnesses_of_not_isPiercedByLines_two`, `upperBound_of_four_le`, `isPiercedByLines_sub_two_of_isCkFree`, `exists_isCkFree_convexBody_witness`, `exists_not_isPiercedByLines_two_witness`.
- **Main theorem & corollaries (`UpperBound.lean`)**: `main_theorem` ($\lceil k/2 \rceil \le L(k) \le k - 2$ for $k \ge 4$), `piercingNumber_five` ($L(5) = 3$), `piercingNumber_four` ($L(4) = 2$), `piercingNumber_realizes_bound`, `piercingNumber_four_eq_ceil_div_two`, `piercingNumber_five_eq_ceil_div_two`, and `piercingNumber_eq_of_conjecture`.

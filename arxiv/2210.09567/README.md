# Formalization of `arXiv:2210.09567v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Liudmyla Kryvonos, *Almost optimal polynomial approximation on convex sets in $\mathbb{C}$* (`arXiv:2210.09567v1`, `main.tex`).

All compiled definitions, constructions, intermediate lemmas, and main theorems of `arXiv:2210.09567v1` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatic pillars or unproved conjecture hypotheses.

## Source & Attribution

- **Title**: *Almost optimal polynomial approximation on convex sets in $\mathbb{C}$*
- **Author(s)**: Liudmyla Kryvonos
- **Copyright**: Copyright © 2022 Liudmyla Kryvonos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09567 (`arXiv:2210.09567v1`); arXiv math.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2210_09567`) | Module |
|:--- |:--- |:--- |
| §1 Eq. (1) & Near-Best Polynomials (L55–68) | `Complex.supNormOn`, `MemDiskAlgebraOn`, `supNormOn_eq_frontier_of_memDiskAlgebraOn`, `Complex.polyBestError`, `exists_bestPolyApprox`, `tendsto_bestPolyApproxError_zero`, `IsNearBestPolySeq`, `IsRationalOfDegOn` | [`Defs.lean`](Papers/arxiv_2210_09567/Defs.lean) |
| §2 Definition 2.1 (Class $B_k$, L133–167) | `exteriorLevelCurve`, `exteriorLevelDist`, `IsClassBk`, `isClassBk_one_closedBall`, `not_isClassBk_singleton` | [`ClassBk.lean`](Papers/arxiv_2210_09567/ClassBk.lean) |
| §2 Lemma 1 & Eqs. (2)–(3) (Shirokov Polynomials, L171–226) | `shirokovSquare`, `shirokovPoly`, `norm_eval_shirokovPoly_le_one`, `norm_eval_shirokovPoly_fattened_le`, `norm_eval_shirokovPoly_le_exp_of_re_le`, `exists_shirokovImprovingPoly`, `shirokovTranslatedPoly` | [`FastDecreasing.lean`](Papers/arxiv_2210_09567/FastDecreasing.lean) |
| §1 & §3 Theorem 1 (Convex Sets, L85–91, L228–308) | `exists_nearBestPolySeq_convex`, `nonvacuous_exists_nearBestPolySeq_convex` | [`ConvexNearBest.lean`](Papers/arxiv_2210_09567/ConvexNearBest.lean) |
| §3 Theorem 4 (Harmonic Space $H(K)$ & Best Approximation, L314–322) | `Complex.uniformNormOn`, `MemHarmonicSpaceOn`, `uniformNormOn_eq_frontier_of_memHarmonicSpaceOn`, `IsHarmonicPolyOfDeg`, `bestHarmonicPolyApproxError`, `IsNearBestHarmonicPolySeq` | [`Defs.lean`](Papers/arxiv_2210_09567/Defs.lean) |
| §3 Theorem 4 (Near-Best Harmonic Polynomials, L314–322) | `exists_nearBestHarmonicPolySeq_convex`, `nonvacuous_exists_nearBestHarmonicPolySeq_convex` | [`HarmonicNearBest.lean`](Papers/arxiv_2210_09567/HarmonicNearBest.lean) |
| §1 & §4 Theorem 2 (Double Sector, case $\alpha \le 1-\alpha$, L96–102, L330–347) | `exists_nearBestPolySeq_doubleSector_le`, `exists_nearBestPolySeq_rightSectorId_third` | [`DoubleSectorPositive.lean`](Papers/arxiv_2210_09567/DoubleSectorPositive.lean) |
| §4 Lemma 2 (Two-Constants Polynomial Estimate, L352–438) | `exists_doubleSector_poly_exp_bound` | [`DoubleSectorImpossibility.lean`](Papers/arxiv_2210_09567/DoubleSectorImpossibility.lean) |
| §1 & §4 Theorem 2 (Double Sector, case $\alpha > 1-\alpha$ & dichotomy, L100–102, L349–456) | `not_exists_nearBestPolySeq_doubleSector_gt`, `doubleSector_nearBest_dichotomy`, `not_exists_nearBestPolySeq_rightSectorId_two_thirds` | [`DoubleSectorImpossibility.lean`](Papers/arxiv_2210_09567/DoubleSectorImpossibility.lean) |
| §5 Theorem 5 (Sector Disc Rational Approximation, L460–536) | `exists_rational_approx_rayCauchyIntegral`, `slitUnitDisc_cauchy_eq`, `exists_rational_approx_sectorDisc`, `exists_rational_approx_sectorDisc_sqrt_witness` | [`SectorRational.lean`](Papers/arxiv_2210_09567/SectorRational.lean) |
| §1 & §5 Theorem 3 (Convex Polygons, L107–118, L459) | `exists_rational_approx_convexPolygon`, `exists_rational_approx_convexPolygon_witness` | [`PolygonRational.lean`](Papers/arxiv_2210_09567/PolygonRational.lean) |

## Module Map

- [`Papers/arxiv-2210.09567.lean`](Papers/arxiv_2210_09567/) — root umbrella re-exporting all 18 modules.
- [`Defs.lean`](Papers/arxiv_2210_09567/Defs.lean) — $E$-real limsup decay helpers, $A(K)$, $H(K)$, boundary maximum principles, best/near-best approximation existence on `PaperLib` uniform norms (`Complex.supNormOn`, `Complex.uniformNormOn`, `Complex.polyBestError`), and degree-bounded rational predicates.
- [`Domains.lean`](Papers/arxiv_2210_09567/Domains.lean) — symmetric double-sector sets `doubleSectorSet`, `rightSectorId`, `openSectorDisc`, `slitUnitDisc`, and convex polygon boundary predicates (`IsConvexPolygon`, `openPolygonSide`, `exteriorBisectorRay`).
- [`ClassBk.lean`](Papers/arxiv_2210_09567/ClassBk.lean) — conformal level curves and Dzjadyk–Andrievskii–Belyi class $B_k$ with concrete positive/negative domain witnesses.
- [`FastDecreasing.lean`](Papers/arxiv_2210_09567/FastDecreasing.lean) — Shirokov fast-decreasing polynomials on squares in the left half-plane.
- [`FastCauchyKernel.lean`](Papers/arxiv_2210_09567/FastCauchyKernel.lean) — squared-needle Cauchy kernel polynomials (`fastCauchyKernelSqPoly`, `fastCauchyKernelQuadSqPoly`) and coefficient-wise polynomial interval integration (`polyIntervalIntegral`).
- [`ConvexCurve.lean`](Papers/arxiv_2210_09567/ConvexCurve.lean) — origin-centering shifts, convex support functions, $C^3$ periodic smoothing, and support-envelope curve/domain geometry.
- [`ConvexNearBest.lean`](Papers/arxiv_2210_09567/ConvexNearBest.lean) — winding number, polar angle parameterization, uniform Ahlfors–David chord-arc bounds, dyadic kernel remainder estimates, and Theorem 1 (`exists_nearBestPolySeq_convex`).
- [`HarmonicDoubleLayer.lean`](Papers/arxiv_2210_09567/HarmonicDoubleLayer.lean) — double-layer boundary kernel, interior/boundary mass identities, harmonic potential continuity up to the boundary, and exterior total variation bound $\le 2$.
- [`HarmonicNearBest.lean`](Papers/arxiv_2210_09567/HarmonicNearBest.lean) — uniform multi-step Dobrushin contraction of the double-layer operator, finite Neumann boundary density, and Theorem 4 (`exists_nearBestHarmonicPolySeq_convex`).
- [`DoubleSectorContour.lean`](Papers/arxiv_2210_09567/DoubleSectorContour.lean) — quadratic pullback characterization, right half-plane square-root branch, lifted 3-piece sector contours, and Cauchy integral formula on double sectors.
- [`DoubleSectorPieceBounds.lean`](Papers/arxiv_2210_09567/DoubleSectorPieceBounds.lean) — 3-piece contour derivatives, normal real-part bounds, chord-arc estimates, and uniform frontier piece integral estimate.
- [`DoubleSectorPositive.lean`](Papers/arxiv_2210_09567/DoubleSectorPositive.lean) — Theorem 2 ($\alpha \le 1 - \alpha$) near-best polynomial approximation on narrow double sectors (`exists_nearBestPolySeq_doubleSector_le`).
- [`DoubleSectorHarmonicBounds.lean`](Papers/arxiv_2210_09567/DoubleSectorHarmonicBounds.lean) — truncated log-modulus subharmonicity, Joukowski polynomial Bernstein bound, odd-extended Poisson exterior sector barrier, and two-constants arc-box propagation.
- [`DoubleSectorImpossibility.lean`](Papers/arxiv_2210_09567/DoubleSectorImpossibility.lean) — shifted-cone harmonic barrier proof of Lemma 2 (`exists_doubleSector_poly_exp_bound`), Theorem 2 ($\alpha > 1 - \alpha$) impossibility (`not_exists_nearBestPolySeq_doubleSector_gt`), and `doubleSector_nearBest_dichotomy`.
- [`NewmanKernel.lean`](Papers/arxiv_2210_09567/NewmanKernel.lean) — Newman exponential-node Blaschke rational factors and Shirokov ray-Cauchy numerator polynomials.
- [`SectorRational.lean`](Papers/arxiv_2210_09567/SectorRational.lean) — reusable ray-Cauchy rational kernel approximation, keyhole Cauchy decomposition on `slitUnitDisc`, and the Section 5 sector-disc theorem (`exists_rational_approx_sectorDisc`).
- [`PolygonGeometry.lean`](Papers/arxiv_2210_09567/PolygonGeometry.lean) — convex polygon vertex-cone bounds, exterior bisector disjointness, Identity-Theorem holomorphic gluing on open thickenings, and concrete triangle witness domain.
- [`PolygonRational.lean`](Papers/arxiv_2210_09567/PolygonRational.lean) — per-vertex keyhole ray subtraction, global remainder approximation on convex thickenings, degree budgeting for Theorem 3 (`exists_rational_approx_convexPolygon`), and square-root corner singularity witness.

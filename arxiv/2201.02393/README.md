# Formalization of `arXiv:2201.02393v1`: Indicator Function of NURBS-Shaped Planar Domains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alvise Sommariva and Marco Vianello, *"inRS: implementing the indicator function of NURBS-shaped planar domains"*, `arXiv:2201.02393v1` (`inrs0.tex`).

## Formalization Notes

**Paper**: Alvise Sommariva and Marco Vianello, *"inRS: implementing the indicator function of NURBS-shaped planar domains"*, `arXiv:2201.02393v1` (`inrs0.tex`).

### 1. Winding-Number Normalization Prefactor in Equation (10)

- **Compiled location**: Section 2, Equation (10) (`inrs0.tex`, lines 438–450), citing S. G. Krantz, *Handbook of Complex Variables* (1999), §4.4.4.
- **Source statement**: For a query point $P = (\overline{x}, \overline{y}) \notin \partial\Omega$ and a closed piecewise rational spline boundary parametrization $\Gamma(t) = (\alpha(t), \beta(t))$ on $I = [t_{\min}, t_{\max}] = \bigcup_{k,j} I_{k,j}$, Equation (10) writes the integer-valued winding number $\mathrm{wind}(P) \in \mathbb{Z}$ as
  $$
  \mathrm{wind}(P)
  = \frac{1}{\mathrm{length}(I)} \sum_{k,j} \int_{I_{k,j}}
    \frac{\beta'(t)(\alpha(t) - \overline{x}) - \alpha'(t)(\beta(t) - \overline{y})}
         {(\alpha(t) - \overline{x})^2 + (\beta(t) - \overline{y})^2}\,dt,
  $$
  and Equation (11) (`inrs0.tex`, lines 452–456) states that $\chi_\Omega(P) = \mathrm{wind}(P)$ when $\partial\Omega$ is counterclockwise oriented.
- **Note**: The integrand is the angular derivative $d\theta / dt = \mathrm{Im}(\Gamma'(t) / (\Gamma(t) - P))$, whose integral around a simple counterclockwise loop enclosing $P$ equals $2\pi$ independently of the parameter-interval length $\mathrm{length}(I) = t_{\max} - t_{\min}$ (as in Krantz, §4.4.4). Writing $1 / \mathrm{length}(I)$ in place of $1 / (2\pi)$ scales the topological winding number by $2\pi / (t_{\max} - t_{\min})$, which agrees with the integer winding number at interior points $P \in \Omega$ if and only if $t_{\max} - t_{\min} = 2\pi$.
- **Counterexample**: In `Papers/arxiv_2201_02393/WindingFallback.lean`, `Papers.arxiv_2201_02393.literalSourceWindingEq10` transcribes Equation (10) with prefactor $1 / (t_{\max} - t_{\min})$.
  - `Papers.arxiv_2201_02393.literalSourceWindingEq10_eq_mul` proves the exact identity
    `literalSourceWindingEq10 c P = ((2 * Real.pi) / (c.tMax - c.tMin)) * c.windingNumber P`.
  - `Papers.arxiv_2201_02393.literalSourceWindingEq10_eq_windingNumber_iff` proves that for any $P \in \Omega$, `literalSourceWindingEq10 c P = c.windingNumber P ↔ c.tMax - c.tMin = 2 * Real.pi`.
  - `Papers.arxiv_2201_02393.literalSourceWindingEq10_unitCircleNurbsCurve_zero` instantiates the counterclockwise four-arc degree-2 NURBS unit circle `unitCircleNurbsCurve` on $I = [0, 4]$ (`jordanSign = 1`, $0 \in \Omega = B(0, 1)$) and verifies that `literalSourceWindingEq10 unitCircleNurbsCurve 0 = Real.pi / 2`, which neither equals $1$ nor belongs to $\mathbb{Z}$.
- **Formalization**: `Papers.arxiv_2201_02393.RationalSplineCurve.windingNumber` normalizes the piecewise-span sum of rational integrals by $1 / (2\pi)$, for which Equation (11) (`RationalSplineCurve.windingNumber_eq_ite_of_jordanSign_eq_one`) and the $< 1/2$ quadrature-rounding guarantee (`RationalSplineCurve.round_approx_eq_windingNumber`) hold unconditionally for every parameter interval $[t_{\min}, t_{\max}]$.

## Source & Attribution

- **Title**: *InRS: implementing the indicator function of NURBS-shaped planar domains*
- **Author(s)**: Alvise Sommariva, Marco Vianello
- **Copyright**: Copyright © 2022 Alvise Sommariva, Marco Vianello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.02393 (`arXiv:2201.02393v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2201_02393` and the companion planar-curve module `PaperLib.Geometry.PlanarCurve.RayCrossing` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem`s and no unproved conjecture or preprint hypotheses:

- **Formalized mathematical content (`inrs0.tex`, Section 2)**:
  - Piecewise rational spline and $p$-th degree NURBS Jordan boundary parametrizations $\Gamma(t) = (\alpha(t), \beta(t))$ enclosing bounded planar Jordan domains $\Omega = \mathrm{filledHull}(\partial\Omega) \setminus \partial\Omega \subset \mathbb{C}$ (Equations (1)–(4)).
  - Polynomial Wronskian critical-point equations of degree $\le p_k + q_k - 1$, local monotone bounding boxes $\mathcal{B}_{k,j,s} = [a_{k,j,s}, b_{k,j,s}] \times [c_{k,j,s}, d_{k,j,s}]$, local monotone Cartesian graph representations, global bounding-box exterior exclusion, polynomial section root uniqueness of degree $\le \max\{p_k, q_k\}$, over-box ray shortcuts, and Remark 2.1 sub-box refinements (Equations (5)–(8) and (12)).
  - Critical abscissa and ordinate sets (vertical/horizontal tangencies, constant-coordinate spans, and $x$-/$y$-turning vertices), downward vertical and leftward horizontal ray-crossing parity $\chi_\Omega(P) = \mathrm{cross}(P) \bmod 2$, boundary coincidence detection, and refinement invariance (Equation (9)).
  - Piecewise-span rational winding-number decomposition, $C^\infty$ integrand regularity off $\partial\Omega$, counterclockwise indicator identity $\chi_\Omega(P) = \mathrm{wind}(P)$, orientation-general signed winding indicator, exact integer recovery under quadrature error $< 1/2$, and normalization analysis for Equation (10) (Equations (10)–(11); see `## Formalization Notes`).
  - Pointwise and batch point-cloud indicator algorithms (`inRS`, `locatePoint`, `inRS1`, `inRS2`), midpoint binary-search index slices with $2 N \lceil \log_2(M + 1) \rceil$ comparison bounds and $M\nu$ mean box-membership identity, concrete benchmark curves (`unitCircleNurbsCurve`, `circleNurbsArc1`, `unitCircleNurbsClockwise`, `unitDiamondCurve`), and Remark 2.2 piecewise-linear polygonal approximation error $\mathcal{O}(\Delta t^2)$ and $\mathcal{O}(\varepsilon^{-1/2})$ side-count bounds.
- **Empirical benchmark boundary**: The Matlab R2021b wall-clock CPU timing measurements on M1 hardware in Tables 1 and 2 and external Matlab demo scripts are empirical runtime benchmarks rather than mathematical claims; their underlying algorithmic equivalence (`inRS1` vs. `inRS2`), operation-count bounds, and polygonal side-count asymptotics are formalized in `PointCloudSearch.lean` and `InRSAlgorithm.lean`.

## Module Map

All paper declarations reside in `namespace Papers.arxiv_2201_02393` and are exported by `Papers/arxiv_2201_02393.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2201_02393/Defs.lean` | `RationalSplineSpan`, `RationalSplinePiece`, `RationalSplineCurve`, Wronskian polynomials and degree bounds, piecewise-$C^1$ regularity, Jordan curve trace, and one-sided coordinate derivatives (`inrs0.tex`, Eqs. (1)–(3), (5)). |
| `Papers/arxiv_2201_02393/NurbsCurves.lean` | `NurbsSpan` bridge to `BSpline.basis`/`BSpline.basisPoly`/`NURBS.point` and concrete benchmark curves `unitCircleNurbsCurve`, `circleNurbsArc1`, `unitCircleNurbsClockwise`, and `unitDiamondCurve` (`inrs0.tex`, Eq. (4)). |
| `Papers/arxiv_2201_02393/MonotoneBoxes.lean` | `xSectionPoly`, `ySectionPoly`, `MonotoneBox`, Wronskian breakpoint partition, Cartesian graph representation, global bounding box `globalBoxRect`, unique section roots `vertRoot`/`horizRoot`, and Remark 2.1 `IsRefinement`/`uniformRefine` (`inrs0.tex`, Eqs. (5)–(8), (12)). |
| `Papers/arxiv_2201_02393/WindingFallback.lean` | `windingIntegrand`, `RationalSplineCurve.windingNumber`, `signedWindingNumber`, $< 1/2$ quadrature rounding `round_approx_eq_windingNumber`, `jordanSign` on NURBS unit circles, and `literalSourceWindingEq10` analysis (`inrs0.tex`, Eqs. (10)–(11); `## Formalization Notes`). |
| `Papers/arxiv_2201_02393/PointCloudSearch.lean` | `bisectSteps`, `lowerBoundIdx`, `upperBoundIdx`, `sortedBoxCandidates`, `sortPointsByRe`, `inBoxCount`, `meanInBoxCount`, and Remark 2.2 `RationalSplineSpan.linearApprox` $\mathcal{O}(\Delta t^2)$ / $\mathcal{O}(\varepsilon^{-1/2})$ bounds (`inrs0.tex`, `inRS2` & Remark 2.2). |
| `Papers/arxiv_2201_02393/CrossingParity.lean` | `vertCritAbscissas`, `horizCritOrdinates`, `downwardHitPoint?`, `leftwardHitPoint?`, `vertCrossPoints`, `cross`, `horizCross`, refinement invariance, and vertical/horizontal crossing-parity theorems (`inrs0.tex`, Eq. (9)). |
| `Papers/arxiv_2201_02393/InRSAlgorithm.lean` | `inRS`, `inRSSigned`, `locatePoint`, `inRS1`, `inRS2Sorted`, `inRS2`, unconditional indicator correctness for all $P \in \mathbb{C}$, and concrete branch witnesses on `unitCircleNurbsCurve`, `unitCircleNurbsClockwise`, and `unitDiamondCurve` (`inrs0.tex`, Algorithm `inRS`). |

Shared planar-curve foundations (bounding-box filled-hull enclosure, real/signed contour winding indicators on `TauCeti.IsPiecewiseC1On`, segment and ray crossing-parity theorems on `TauCeti.IsJordanCurve`, and one-sided derivative transversality) live in `PaperLib/Geometry/PlanarCurve/RayCrossing.lean`.

# Analytical Expression for the Exact Curved Surface Area and Volume of a Hyperboloid of One Sheet

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. A. Pathan, M. I. Qureshi, and Javid Majid, *"Analytical expression for the exact curved surface area and volume of a hyperboloid of one sheet via Mellin-Barnes type contour integration"* (`arXiv:2210.08446v1`, `Hyperboloidofonesheet.tex`), formalized inside `namespace Papers.arxiv_2210_08446` and exported via `Papers/arxiv_2210_08446.lean`.

Every declaration in this formalization is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms and no megatheorem dependencies. All compiled mathematical definitions, propositions, and theorems of `Hyperboloidofonesheet.tex`—including Theorems 1, 2, and 3 on elliptic trigonometric and radial hypergeometric integrals, Theorem 4 expressing the exact curved surface area $\hat{S}$ of a frustum of the hyperboloid of one sheet $\frac{x^2}{a^2} + \frac{y^2}{b^2} - \frac{z^2}{c^2} = 1$ ($0 \le z \le H$) in terms of the three-variable Srivastava–Daoust generalized Lauricella function $F_{2:1;0;0}^{1:1;1;2}$ (with the sharp coupled convergence hypothesis documented under `## Formalization Notes`), and the Section 4 closed-form volume formula $V = \pi a b H \left(1 + \frac{H^2}{3 c^2}\right)$—are formalized and verified in full.

## Source & Attribution

- **Title**: *Analytical expression for the exact curved surface area and volume of a hyperboloid of one sheet via Mellin-Barnes type contour integration*
- **Author(s)**: M. A. Pathan, M. I. Qureshi, Javid Majid
- **Copyright**: Copyright © 2022 M. A. Pathan, M. I. Qureshi, Javid Majid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.08446 (`arXiv:2210.08446v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Theorem 4 (`Hyperboloidofonesheet.tex:500-512`, `arXiv:2210.08446v1`, Eq. (3.1)) — missing coupled convergence hypothesis**: The source paper states $|1 - 1/\lambda^2| < 1$, $|b^2/a^2 - 1| < 1$, and $|a^2(1 - \lambda^2)/(c^2\lambda^2)| < 1$ as convergence hypotheses for $F_{2:1;0;0}^{1:1;1;2}$. Because the weight $\psi_1^{(1)} = -1$ in `[-1/2 : -1, 0, 1]` is negative (outside the positive-weight hypothesis of Srivastava–Daoust's criterion in Eq. (1.8)), those three separate bounds do not suffice for convergence of the triple series: for $(a, b, c, H) = (2, 1, 1, 1/2)$ ($\lambda^2 = 5/4$, $b^2/a^2 - 1 = -3/4$, $1 - 1/\lambda^2 = 1/5$, $a^2(1-\lambda^2)/(c^2\lambda^2) = -4/5$), all hypotheses printed in Theorem 4 hold, yet the diagonal $(k, 0, 2k)$ terms exceed $1$ in magnitude for all $k \ge 40$, the triple series diverges, and the literal identity fails (`Papers.arxiv_2210_08446.theorem4_literal_counterexample`). Adding the sharp coupled convergence condition $(1 + (1 - b^2/a^2)) \cdot |a^2(1 - \lambda^2)/(c^2\lambda^2)| \le 1$ ensures absolute summability (`summable_tripleSurfaceTerm`) and makes both `curvedSurfaceArea_eq_tsum_triple` and `theorem4` hold in full, as witnessed in the interior (`theorem4_hypotheses_witness`) and on the exact boundary (`theorem4_boundary_witness`).
- **Theorem 3 (`Hyperboloidofonesheet.tex:370-378`, `arXiv:2210.08446v1`, Eq. (2.3)) — Gamma poles at nonpositive integers**: `theorem3_complex` carries the standard non-pole exclusion $s \notin -\mathbb{N}$ on the Gamma-ratio factor $\Gamma(s - 1) / \Gamma(s)$, while `theorem3_complex_analytic` establishes the analytically continued form replacing $\Gamma(s - 1) / \Gamma(s)$ by $(s - 1)^{-1}$ for all $\mathfrak{R}(s) < 1$.

## Main Results & Module Map

### Reusable Upstream Module (`PaperLib`)

- `PaperLib/Analysis/SpecialFunctions/Hypergeometric/SrivastavaDaoust.lean`: integer-indexed Pochhammer symbols $(a)_k$ over arbitrary fields (`Hypergeometric.intPochhammer`, `Hypergeometric.intPochhammer_neg_natCast_add_natCast`), real and complex Gamma-ratio generalized Pochhammer symbols (`Hypergeometric.realPochhammer`, `Hypergeometric.complexPochhammer`, `Hypergeometric.realPochhammer_neg_half_intCast`), multivariate Srivastava–Daoust generalized Lauricella coefficients and series (`Hypergeometric.srivastavaDaoustCoeff`, `Hypergeometric.srivastavaDaoust`, `Hypergeometric.srivastavaDaoustComplexCoeff`, `Hypergeometric.srivastavaDaoustComplex`), reduction of unit-weight two-variable coefficients to Kampé de Fériet coefficients (`Hypergeometric.srivastavaDaoustCoeff_two_eq_kampeDeFerietCoeff`), and iterated triple-series decomposition (`Hypergeometric.srivastavaDaoust_triple_eq_tsum`).

### Paper Modules (`Papers/arxiv_2210_08446/`)

- `Papers/arxiv_2210_08446.lean`: top-level umbrella importing all five paper modules.
- `Volume.lean` (Section 4):
  - `scaleFactor` ($\lambda = \sqrt{1 + H^2 / c^2}$), `semiAxisRatio_eq` (Eq. (4.3), semi-axis ratios $(a\lambda)/a = (b\lambda)/b = \lambda$ and $c^2 = H^2 / (\lambda^2 - 1)$).
  - `hyperboloidSolid`, `enclosingCylinder`, `complementaryRegion`, `cylinderVolume` ($V_c = \pi a b \lambda^2 H$), `complementaryVolume` ($V_b$), `enclosingCylinder_eq_union`, and `volume_hyperboloidSolid_inter_complementaryRegion`.
  - `complementaryVolume_eq` (Eq. (4.8), $V_b = \frac{2\pi a b c (\lambda^2 - 1)^{3/2}}{3}$), `cylinderVolume_sub_complementaryVolume_eq_lambda` (Eq. (4.9)), `hyperboloid_volume_formula` (Eq. (4.1), $V_c - V_b = \pi a b H (1 + H^2 / (3 c^2))$), three-dimensional Lebesgue measure evaluations (`volume_real_enclosingCylinder`, `volume_real_hyperboloidSolid`, `volume_real_complementaryRegion`), and non-vacuity witness `hyperboloid_volume_witness`.
- `SurfaceAreaDefs.lean` (Section 1 Eq. (1.21) and Section 3 Eqs. (3.5)–(3.12)):
  - `hyperboloidHeight`, `ellipticAnnulus`, `surfaceAreaIntegrand`, `curvedSurfaceArea`, `surfaceAreaIntegrand_eq_sqrt_one_add_gradSq`, the elliptic-to-polar double integral transformation `curvedSurfaceArea_eq_polar_integral` (Eq. (3.12)), and strict positivity `curvedSurfaceArea_pos`.
- `Integrals.lean` (Section 2):
  - `theorem1_complex` and `theorem1` (Eq. (2.1)): $\int_{-\pi}^{\pi} (\cos^2\theta / \sigma^2 + \sin^2\theta / \lambda^2)^s\,d\theta = \frac{2\pi\lambda}{\sigma^{1+2s}}\,{}_2F_1(\frac{1}{2}, 1+s; 1; 1 - \frac{\lambda^2}{\sigma^2})$ for $0 < \lambda \le \sigma$.
  - `theorem2_complex` and `theorem2` (Eq. (2.2)): symmetric case $0 < \sigma \le \lambda$.
  - `theorem3_complex` (Eq. (2.3)) and `theorem3_complex_analytic`: $\int_1^\lambda r^{2s+1} (1 - r^2)^{-s}\,dr = \frac{\lambda^{2s}(1-\lambda^2)^{1-s}\Gamma(s-1)}{2\lambda^2\Gamma(s)}\,{}_2F_1(2, 1-s; 2-s; 1 - \frac{1}{\lambda^2})$ for $1 \le \lambda$, $\mathfrak{R}(s) < 1$ (with $s \notin -\mathbb{N}$ for the Gamma-ratio form, and all $\mathfrak{R}(s) < 1$ for the $(s-1)^{-1}$ analytic form), together with the positive-branch radial integrals `integral_cpow_div_cpow_sub_one` and `integral_rpow_div_rpow_sub_one`.
- `SurfaceAreaSeries.lean` (Section 3):
  - `tripleSurfaceTerm`, `summable_tripleSurfaceTerm`, and `curvedSurfaceArea_eq_tsum_triple` (Eq. (3.22)): absolute summability and triple hypergeometric series expansion on the sharp domain $(1 + (1 - b^2/a^2)) \cdot |a^2(1 - \lambda^2)/(c^2\lambda^2)| \le 1$.
- `SurfaceArea.lean` (Section 3):
  - `theorem4` (Eq. (3.1)): closed-form expression for $\hat{S}$ in terms of `Hypergeometric.srivastavaDaoust` ($F_{2:1;0;0}^{1:1;1;2}$) under the sharp convergence condition, together with interior and boundary non-vacuity witnesses (`theorem4_hypotheses_witness`, `theorem4_boundary_witness`) and the Case-1 counterexample (`theorem4_literal_counterexample`).

## Notes on Scope

- Numerical Mathematica verification remarks (`Hyperboloidofonesheet.tex:380, 516`) and the prose conclusion (`Hyperboloidofonesheet.tex:783--786`) contain no additional formal theorem statements beyond Theorems 1–4 and the Section 4 volume identity.

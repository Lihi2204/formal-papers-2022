# Regions Exhibiting Stationary Values of Average Cross Section

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Kyeong Min Kim, *"Regions exhibiting stationary values of average cross
section"* ([arXiv:2211.09704v1](https://arxiv.org/abs/2211.09704), 2022) in Lean 4 on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `Metric.ball`,
`Metric.closedBall`, `Metric.sphere`, `MeasureTheory.volume`, `Measure.toSphere`,
`EuclideanSpace.unitBallVolume`, `TauCeti.roundSphereVolume`, `TauCeti.orthogonalGroupMeasure`,
`Convex.IsGroupInvariantSet`, `Convex.starSetOfSphereFun`, and `Convex.centroid`).

## Source & Attribution

- **Title**: *Regions exhibiting stationary values of average cross section*
- **Author(s)**: Kyeong Min Kim
- **Copyright**: Copyright © 2022 Kyeong Min Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.09704 (`arXiv:2211.09704v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2211_09704` and are exported through
[Papers/arxiv-2211.09704.lean](Papers/arxiv_2211_09704/):

- [Defs.lean](Papers/arxiv_2211_09704/Defs.lean): Canonical Euclidean/spherical/orthogonal-group measure bridges, average
  $m$-dimensional cross section `avgCrossSection`, radial-kernel thickness
  `radialKernelThickness`, star-shaped thickness `starThickness`, volume moment `regionMoment` and
  `axialMoment`, stationary boundary equations `IsStationaryBoundaryPoint` and
  `polarStationaryEq`, hyper-cylindrical coordinates (`cylRadiusSq`, `axialCoord`,
  `transverseRadiusSq`, `cylindricalRegion`), and multiplier parametrizations `criticalMu` and
  `eccentricityMu`.
- [SphereCoordinates.lean](Papers/arxiv_2211_09704/SphereCoordinates.lean): Section 2 — standard and split $n$-dimensional
  spherical coordinates (`sphericalCoordMap`, `sphericalCoordTuple`, `splitSphericalCoordMap`,
  `splitSphericalCoordTuple`), exact Jacobian determinants (Eqs. 2.1–2.8), ball/sphere volume and
  surface area recurrences, closed forms, Gamma formulas, and $n$-dimensional Gaussian integral
  derivations (Eqs. 2.9–2.23).
- [CrossSection.lean](Papers/arxiv_2211_09704/CrossSection.lean): Section 3 & Eqs. 1.4, 4.1 — equivalence of
  `avgCrossSection`, `radialKernelThickness`, and `starThickness` for general bounded measurable
  sets and star-shaped bodies (Eqs. 3.3, 3.13–3.14), star-shaped volume and centroid formulas
  (Eqs. 1.4, 4.1), scaling/isometry invariance, 2D and 3D specializations (Eqs. 3.1–3.11), and
  $(m-1)$-frame cross-sectional averaging `frameAvgCrossSection` with repaired normalization
  (Eq. 3.12).
- [VariationalTheory.lean](Papers/arxiv_2211_09704/VariationalTheory.lean): Section 4.1 — pointwise star-shaped Lagrangian
  `starLagrangian`, Euler–Lagrange equivalence, and Fréchet-derivative Lagrange multiplier
  derivation on $C(S^{n-1}, \mathbb{R})$ (Eqs. 4.2–4.6).
- [BallMaximality.lean](Papers/arxiv_2211_09704/BallMaximality.lean): Section 4.2 — centered-ball global maximization of
  `avgCrossSection`, strict inequality for non-radial sets and nonzero centroids (Eq. 4.7, Fig. 2),
  2D dumbbell algebraic and Taylor expansions (Eqs. 4.8–4.13), and $n$-dimensional two-ball and
  path-connected thin-neck dumbbell constructions proving non-attainment of the supremum
  `maxBallThickness m n V` when `Convex.centroid Ω ≠ 0` (Fig. 3).
- [DeformationMethod.lean](Papers/arxiv_2211_09704/DeformationMethod.lean): Section 5 — $(n+2)$-point deformation matrix
  `deformMatrix` and linear-algebraic singularity (Eqs. 5.1–5.7), universal multiplier existence on
  arbitrary (possibly non-star-shaped) boundary sets `IsDeformationStationaryOn` (Eq. 5.8), and
  localized volume-perturbation first-variation justification (Fig. 4).
- [AxisymmetricSymmetry.lean](Papers/arxiv_2211_09704/AxisymmetricSymmetry.lean): Section 6 — $O(n-1)$ axial stabilizer
  symmetry, centroid collinearity, Schwarz slice symmetrization inequality `radialKernelThickness_le_sliceSymmetrize`
  (Eqs. 6.1–6.4, Fig. 5), and hyper-cylindrical volume and moment formulas (Eqs. 6.5–6.8,
  7.36–7.37).
- [EccentricityRegimes.lean](Papers/arxiv_2211_09704/EccentricityRegimes.lean): Sections 7.1 & 7.6 — critical double-root
  analysis (`criticalZPlus`, `criticalMu`), classification of $e = 0$ (ball), $0 < e < 1$ (egg),
  $e = 1$ (critical cusped shape), and $e > 1$ (opened infinite-volume region) regimes
  (Eqs. 7.1–7.4, Figs. 6–7), virial identity (Eqs. 7.5–7.6), and rescaled polynomial factorization
  with even- vs. odd-codimension negative-root parity (Eqs. 7.34–7.35).
- [PlanarStationary.lean](Papers/arxiv_2211_09704/PlanarStationary.lean): Section 7.2 (part 1) — $n = 2, m = 1$ quadratic
  polar branches `planarRadialProfile`, critical profile `criticalPlanarProfile`, and exact
  critical thickness $T(1, 2)$ and area $A$ (Eqs. 7.7–7.11, Fig. 8).
- [PlanarCusp.lean](Papers/arxiv_2211_09704/PlanarCusp.lean): Section 7.2 (part 2) — repaired $n = 2, m = 1$ critical axial
  moment $M$, Cartesian inverse-parabola equivalence (Eq. 7.13), and cusp opening angle
  $2\arctan\sqrt{2}$ at $(-2/\lambda, 0)$.
- [CubicStationary.lean](Papers/arxiv_2211_09704/CubicStationary.lean): Section 7.3 — $n = 3, m = 1$ depressed cubic
  reduction, complex Cardano sextic roots, three trigonometric secant branches `cubicSecantBranch`
  with sign/ordering classification (Eqs. 7.14–7.19, Fig. 9), and exact critical volume $V$,
  moment $M$, and thickness $T(1, 3)$ (Eqs. 7.20–7.22).
- [IntegrableStationary.lean](Papers/arxiv_2211_09704/IntegrableStationary.lean): Sections 7.4 & 7.5 — elementary closed
  forms for $V$, $M$, and $T(2, 3)$ across all $0 < e \le 1$ when $n = 3, m = 2$
  (`stationaryProfile32`, Eqs. 7.23–7.29, Fig. 10), and $n = 5, m = 1$ critical volume, repaired
  axial moment, quintic factorization, and Cardano negative root `criticalZNegFour`
  (Eqs. 7.30–7.33).

## Formalization Notes

During formalization of `arXiv:2211.09704v1` (`Regionsexhibitingstationaryvaluesofaveragecrosssection.tex`),
several minor typographical sign/prefactor/index slips in intermediate or closed-form formulas were
identified, repaired in the main theorems, and paired with explicit standard-Lean-axiom
counterexamples:

1. **Missing normalization prefactor in $(m-1)$-frame cross-sectional integral (Eq. 3.12, `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex:287–291`)**:
   Eq. (3.12) omits the factor $\frac{2}{m S_{n-m}}$ in front of the spherical integral over
   $S^{n-1}$. The repaired definition `Papers.arxiv_2211_09704.frameAvgCrossSection` includes
   $\frac{2}{m S_{n-m}}$, `Papers.arxiv_2211_09704.integral_frameAvgCrossSection_eq_starThickness`
   proves that its $O(n)$ average equals $T(m, n)$, and
   `Papers.arxiv_2211_09704.erratum_eq312_unnormalized_counterexample` proves that on the unit ball
   $\overline{B}(0, 1) \subset \mathbb{R}^3$ ($n = 3, m = 2$) the unnormalized integral evaluates to
   $2\pi^2 \ne \pi$.
2. **Parenthesized sign in spherical Euler–Lagrange equation (Eq. 4.6, `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex:341–347`)**:
   Eq. (4.6) prints `-r^n(\mu_1 \cos\phi_1 - \mu_2 \sin\phi_1\cos\phi_2 - \cdots)` with minus signs
   instead of plus signs inside the parenthesized inner product $\mu \cdot x$ (compare Eqs. 4.5 and
   5.8). The positive-sum inner-product form is proved in
   `Papers.arxiv_2211_09704.isStationaryBoundaryPoint_smul_sphericalUnitVec_iff` and
   `Papers.arxiv_2211_09704.isStationaryBoundaryPoint_of_isLocalExtrOn_starThickness`, and
   `Papers.arxiv_2211_09704.erratum_eq46_sign_counterexample` exhibits an explicit counterexample
   in $\mathbb{R}^2$.
3. **Row index and angle subscript typography in deformation matrix (Eq. 5.7, `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex:458–464`)**:
   Eq. (5.7) prints $r_n$ instead of $r_{n+2}$ in the final row of the $(n+2) \times (n+2)$ matrix
   $R$ and omits the point index $i$ on $\phi_1, \dots, \phi_{n-1}$. The exact $(n+2)$-row matrix is
   defined in `Papers.arxiv_2211_09704.deformMatrix` and verified in
   `Papers.arxiv_2211_09704.deformMatrix_smul_sphericalUnitVec` and
   `Papers.arxiv_2211_09704.deformMatrix_det_eq_zero_of_isDeformationStationaryOn`.
4. **Signs in the stationary virial identity (Eqs. 7.5–7.6, `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex:588–599`)**:
   Eq. (7.5) writes minus signs before $\lambda r^n$ and $\mu r^{n+1}\cos\theta$, whereas Eq. (7.6)
   prints `+ \lambda n V + \mu (n + 1) M` instead of `- \lambda n V - \mu (n + 1) M`. The exact
   virial identity $\frac{S_{n-1}}{V_m} T(m, n) - \lambda n V - \mu (n + 1) M = 0$ is proved in
   `Papers.arxiv_2211_09704.stationary_virial_identity` and
   `Papers.arxiv_2211_09704.stationary_virial_identity_of_polar`, and
   `Papers.arxiv_2211_09704.erratum_eq76_plus_sign_counterexample` refutes the plus-sign form on
   the unit disc $\overline{B}(0, 1) \subset \mathbb{R}^2$.
5. **Prefactor in critical planar axial moment (Eq. 7.12, `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex:632–633`)**:
   Eq. (7.12) prints a leading prefactor of $4 / \lambda^3$ instead of $8 / (3\lambda^3)$ when
   integrating $\frac{1}{3} r(\theta)^3 \cos\theta$, giving $3/2$ times the true axial moment. The
   exact axial moments $M_\pm = \pm \frac{48\ln(3 + 2\sqrt{2}) - 64\sqrt{2}}{3\lambda^3}$ and their
   consistency with the virial identity are proved in
   `Papers.arxiv_2211_09704.axialMoment_criticalPlanarProfile`, paired with
   `Papers.arxiv_2211_09704.erratum_eq712_moment_prefactor_counterexample`.
6. **Overall signs in closed-form $n = 3, m = 2$ integrals (Eqs. 7.27–7.29, `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex:715–742`)**:
   Eqs. (7.27)–(7.29) carry reversed overall signs on $V$, $M$, and $T(2, 3)$ (producing negative
   values for $0 < e < 1$). The positive closed forms are proved in
   `Papers.arxiv_2211_09704.volume_real_stationaryProfile32_closed`,
   `Papers.arxiv_2211_09704.axialMoment_stationaryProfile32_closed`, and
   `Papers.arxiv_2211_09704.avgCrossSection_stationaryProfile32_closed`, with counterexamples in
   `Papers.arxiv_2211_09704.erratum_eq727_volume_counterexample`,
   `Papers.arxiv_2211_09704.erratum_eq728_moment_counterexample`, and
   `Papers.arxiv_2211_09704.erratum_eq729_thickness_counterexample`.
7. **Missing term and denominator power in $n = 5, m = 1$ axial moment, and sign of $z_-$ (Eq. 7.32 & line 776, `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex:763–776`)**:
   Eq. (7.32) omits $z / \mu$ inside the antiderivative bracket and prints $210 \mu^3$ instead of
   $210 \mu^4$ in the denominator, while line 776 prints a spurious leading minus sign on
   $z_- = \left(\frac{5}{\lambda}\right)^{1/4} \frac{1}{12}\left(\sqrt[3]{15(4\sqrt{6}-9)} - \sqrt[3]{15(4\sqrt{6}+9)} - 3\right)$
   (making $z_- > 0$). Both are repaired and verified in
   `Papers.arxiv_2211_09704.axialMoment_cylindricalRegion_four` and
   `Papers.arxiv_2211_09704.criticalZNegFour_spec`, with counterexamples in
   `Papers.arxiv_2211_09704.erratum_eq732_moment_counterexample` and
   `Papers.arxiv_2211_09704.erratum_sec75_zNeg_sign_counterexample`.
8. **Sign in rescaled critical polynomial for odd codimension $n - m$ (Eqs. 7.34–7.35, `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex:780–789`)**:
   Eq. (7.34) prints `-` instead of `+` before $(n - m) z^{n - m + 1}$ (because $\mu_{\mathrm{crit}} < 0$),
   and the factorization $(w - 1)^2 \sum_{j=0}^{k-1} (j + 1) w^j = 0$ of Eq. (7.35) matches
   `cylRadiusSq k lam (criticalMu k lam) z = 0` for $z < 0$ only when $k = n - m$ is even (for odd
   $k$, $|w|^k = -w^k$ gives $1 + (k + 1)w^k - k w^{k+1} = 0$, whereas Eq. (7.35) is strictly $> 1$
   for all $w < 0$). Both cases are proved in
   `Papers.arxiv_2211_09704.even_codim_neg_root_iff_and_unique`,
   `Papers.arxiv_2211_09704.odd_codim_rescaled_poly_gt_one_of_neg`, and
   `Papers.arxiv_2211_09704.odd_codim_neg_root_iff_and_unique`, with counterexample
   `Papers.arxiv_2211_09704.erratum_eq734_735_odd_codim_counterexample`.

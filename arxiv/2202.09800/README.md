# Marginally Trapped Surfaces in $\mathbb{L}^4$ and Three Weierstrass Representations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hojoo Lee, *Marginally trapped surfaces in ${\mathbb{L}}^{4}$ and three
Weierstrass representations* (`arXiv:2202.09800v1`, 2022-02-20). All definitions, lemmas,
propositions, theorems, corollaries, mathematical remarks, and explicit surface families in the
compiled source `main.tex` are formalized inside
`namespace Papers.arxiv_2202_09800` and verified **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms or unproven assumptions.

Three minor formula discrepancies in Section 6 of `arXiv:2202.09800v1` (,
, and ) are repaired in the formalized examples and proved false
as printed by standalone counterexample theorems; see [`## Formalization Notes`](#formalization-notes).

## Source & Attribution

- **Title**: *Marginally trapped surfaces in ${\mathbb{L}}^{4}$ and three Weierstrass representations*
- **Author(s)**: Hojoo Lee
- **Copyright**: Copyright © 2022 Hojoo Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.09800 (`arXiv:2202.09800v1`); arXiv math.DG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| [`Papers.arxiv_2202_09800`](Papers/arxiv_2202_09800/) | Full paper | Top-level module re-exporting all formalization modules |
| [`IntegrableSystems`](Papers/arxiv_2202_09800/IntegrableSystems.lean) | Section 2 | First- and second-kind Weierstrass integrable systems, equivalence theorems, round-trip uniqueness, parabolic/elliptic/hyperbolic deformations |
| [`LiuReduction`](Papers/arxiv_2202_09800/LiuReduction.lean) | Section 3 | Liu's complex null frame `F_0, F_1, F_2`, reconstruction and automatic `C^1` regularity, Liu's lemma, and reduction of the `f_{2,\bar z} = 0` branch to second-kind Weierstrass data |
| [`WeierstrassRepresentations`](Papers/arxiv_2202_09800/WeierstrassRepresentations.lean) | Section 4 (4.1–4.2) | First Weierstrass representation, second Weierstrass representation, translation equivalence, and Kobayashi maximal reduction |
| [`ThirdWeierstrassRepresentation`](Papers/arxiv_2202_09800/ThirdWeierstrassRepresentation.lean) | Section 4 (4.3) | Third Weierstrass representation, translation equivalence, Euclidean minimal and Lorentzian maximal reductions, and 3D subspace reductions |
| [`ParameterGeometry`](Papers/arxiv_2202_09800/ParameterGeometry.lean) | Section 5 | Parabolic, elliptic, and hyperbolic Lorentz matrices in `SO^+(1, 3)` / `O(2) × O(1, 1)`, Wirtinger equivariance, and geometric congruence theorems (Propositions , , ) |
| [`PoissonExamples`](Papers/arxiv_2202_09800/PoissonExamples.lean) | Section 6 | Linear Poisson basis for `h(z) = e^{iz}`, one-parameter quadric family `X_\theta`, catenoid cousin, hyperbolic catenoid cousin, and light-cone remarks, two-parameter deformation `X_{(\alpha,\beta)}`, and Section 6 counterexamples |

## Formalization Notes

### Section 6 Statement Discrepancies (Counterexamples and Repairs)

All compiled line numbers below refer to `main.tex`
(`arXiv:2202.09800v1`, 2022-02-20). All repairs and counterexamples are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Unbound parameter $\beta$ in $\mathcal{N}_\theta$ (, `main.tex:1314`)**:
   - *Printed statement*: In Example 6.1, $\mathcal{N}_\theta(z)$ is printed as
     $e^v (\cos\theta \cosh u + \beta \sin v)$ with an unbound coefficient $\beta$ instead of
     $\sin\theta$.
   - *Discrepancy*: $\mathcal{N}_\theta$ is the linear combination
     $\cos\theta\,\mathcal{N}_1 + \sin\theta\,\mathcal{N}_2$ of the basis solutions
     $\mathcal{N}_1 = e^v \cosh u$ and $\mathcal{N}_2 = e^v \sin v$ (,
     `main.tex:1282–1283`), matching $\mathcal{M}_\theta = \cos\theta\sinh u\sin u - \sin\theta\cos u\cos v$.
     For $\beta \neq \sin\theta$, $(\mathcal{M}_\theta, \mathcal{N}_\theta)$ fails the Poisson PDE
     $(\mathcal{M}_\theta)_{z\bar z} = (\mathrm{Re}\,h)(\mathcal{N}_\theta)_{z\bar z}$.
   - *Counterexamples and repair*:
     `Papers.arxiv_2202_09800.erratum_exampleFamily_beta_typo` (for any $\beta \neq \sin(\pi/2) = 1$ at
     $\theta = \pi/2, z = 0 \in \Omega_{\pi/2}$) and
     `Papers.arxiv_2202_09800.not_isWeierstrassSecondKind_exampleFamily_printed` refute the printed
     claim; `Papers.arxiv_2202_09800.exampleFamilyN` and
     `Papers.arxiv_2202_09800.isWeierstrassSecondKind_exampleFamily_exampleDomain` formalize the
     repaired family on $\Omega_\theta$.

2. **Omitted factor $2$ in $4(\mathcal{N}_\theta)_{z\bar z}$ and $4(\mathcal{M}_\theta)_{z\bar z}$ (, `main.tex:1319–1320`)**:
   - *Printed statement*: In Example 6.1, the mixed second derivatives are
     printed as $4(\mathcal{N}_\theta)_{z\bar z} = e^v(2\cos\theta\cosh u + \sin\theta\cos v)$ and
     $4(\mathcal{M}_\theta)_{z\bar z} = \cos u(2\cos\theta\cosh u + \sin\theta\cos v)$, placing the
     factor $2$ only on $\cos\theta\cosh u$ rather than the entire sum.
   - *Discrepancy*: Since $4\varphi_{z\bar z} = \varphi_{uu} + \varphi_{vv}$, we have
     $4(\mathcal{N}_2)_{z\bar z} = (e^v \sin v)_{vv} = 2 e^v \cos v$ and
     $4(\mathcal{M}_2)_{z\bar z} = 2\cos u\cos v$, so the exact identities are
     $4(\mathcal{N}_\theta)_{z\bar z} = 2 e^v(\cos\theta\cosh u + \sin\theta\cos v)$ and
     $4(\mathcal{M}_\theta)_{z\bar z} = 2\cos u(\cos\theta\cosh u + \sin\theta\cos v)$. Because the
     factor $2$ scales both sides equally, the Poisson PDE
     $\mathcal{M}_{z\bar z} = (\mathrm{Re}\,h)\mathcal{N}_{z\bar z}$ still holds.
   - *Counterexample and repair*: `Papers.arxiv_2202_09800.erratum_exampleFamily_zzbar_factor_two`
     proves $4(\mathcal{N}_{\pi/2})_{z\bar z}(0) = 2 \neq 1$ and
     $4(\mathcal{M}_{\pi/2})_{z\bar z}(0) = 2 \neq 1$ at $z = 0 \in \Omega_{\pi/2}$;
     `Papers.arxiv_2202_09800.four_mul_realWirtingerZZBar_exampleFamilyN` and
     `Papers.arxiv_2202_09800.four_mul_realWirtingerZZBar_exampleFamilyM` prove the exact identities.

3. **Omitted factor $1/2$ in $\mathcal{M}_z - (\mathrm{Re}\,h)\mathcal{N}_z$ (, `main.tex:1445`)**:
   - *Printed statement*: In Example 6.2, the nondegeneracy derivative is
     printed as $\mathcal{M}_z - (\mathrm{Re}\,h)\mathcal{N}_z = (\alpha + \cosh u\sin u) + i(-\beta + \cosh u\cos u)$.
   - *Discrepancy*: Under the Wirtinger convention $\partial_z = \frac{1}{2}(\partial_u - i\partial_v)$,
     the right-hand side carries an overall factor of $1/2$:
     $\mathcal{M}_z - (\mathrm{Re}\,h)\mathcal{N}_z = \frac{1}{2}((\alpha + \cosh u\sin u) + i(-\beta + \cosh u\cos u))$,
     consistent with the induced metric $4|\mathcal{M}_z - (\mathrm{Re}\,h)\mathcal{N}_z|^2 = (\alpha + \cosh u\sin u)^2 + (-\beta + \cosh u\cos u)^2$
     in  (`main.tex:1468–1469`).
   - *Counterexample and repair*:
     `Papers.arxiv_2202_09800.erratum_twoParam_nondegenerate_half_factor` proves at
     $(\alpha, \beta) = (0, 0)$ and $z = 0$ that
     $\mathcal{M}_z(0) - (\mathrm{Re}\,h(0))\mathcal{N}_z(0) = i/2 \neq i$;
     `Papers.arxiv_2202_09800.twoParam_nondegenerate_expr` and
     `Papers.arxiv_2202_09800.twoParam_nondegenerate_ne_zero` prove the exact formula and
     nonvanishing for $\alpha^2 + \beta^2 < 1$.

### Formalization Conventions and Minor Cross-Reference Notes

- **Mean curvature normalization**: `main.tex` defines the mean
  curvature vector as $\mathbf{H} = \triangle_{ds^2_\Sigma}\mathbf{X} = \Lambda^{-1}(\mathbf{X}_{uu} + \mathbf{X}_{vv})$,
  whereas the shared surface API `PseudoEuclidean.surfaceMeanCurvatureVec` uses the standard
  surface-average normalization $\mathbf{H} = \frac{1}{2}\vec{\tau} = \frac{1}{2\Lambda}(\mathbf{X}_{uu} + \mathbf{X}_{vv})$.
  Because the factor $1/2$ is strictly positive, nullity ($\langle\mathbf{H}, \mathbf{H}\rangle = 0$)
  and nowhere-vanishing ($\mathbf{H} \neq 0$) coincide under both conventions.
- **Light-cone domain in Remark  (3)**: `main.tex:1423` lists
  $(u, v) \in \mathbb{R} \times (-\pi/2, \pi/2)$ for $\theta = \pi/4$, whereas 
  (`main.tex:1304`) specifies $\Omega_{\pi/4} = \{u > 0,\ v \in (-\pi, \pi)\}$.
  `Papers.arxiv_2202_09800.exampleFamilyX_pi_div_four_lightCone` establishes conformality, null
  quadric containment, marginal trappedness, and nowhere-vanishing mean curvature on both domains.
- **Minor prose cross-reference slips in `main.tex`**: `main.tex:324` refers to `Proposition \ref{FIS02}`
  when quoting  from Proposition ; `main.tex:365` and `444` write
  `"second kind"` for first-kind triples; `main.tex:912, 936, 1020, 1021` swap
  `Theorem`/`Corollary` prefixes between , , and
  ; `main.tex:1215` prints subscript $\lambda$ for $\eta$ on
  $\mathcal{L}^{\mathrm{hyperbolic}}$; and `main.tex:1452` writes $a^2 + b^2 < 1$ for
  $\alpha^2 + \beta^2 < 1$.

## Shared Carriers and Upstream Dependencies

The formalization uses canonical shared infrastructure from `Mathlib`, `TauCeti`, and
`PaperLib`:

- Complex Wirtinger calculus: `TauCeti.Analysis.Complex.Wirtinger.{Basic,Holomorphic,LeviForm}`
  (`TauCeti.wirtingerDeriv`, `TauCeti.conjWirtingerDeriv`) and
  `PaperLib.Analysis.Complex.WirtingerPoincare` (planar `realWirtingerZ`, `realWirtingerBarZ`,
  `realWirtingerZZBar`, and Poincaré integration on simply connected domains).
- Lorentz--Minkowski space $\mathbb{R}_1^4$ and surface geometry:
  `PaperLib.Geometry.PseudoRiemannian.StationaryWeierstrass` (`PseudoEuclidean.minkowski31Sign`,
  `minkowski31Inner`, `minkowski31Quad`, `complexMinkowski31Bilinear`, `IsLorentz31Transformation`,
  `IsLorentz31Isometry`, `weierstrassVec`) and
  `PaperLib.Geometry.PseudoRiemannian.SpacelikeSurface` (`surfaceInducedMetric`,
  `surfaceMetricE`, `surfaceMetricF`, `surfaceMetricG`, `IsConformalSpacelikeOn`,
  `surfaceTensionVec`, `surfaceMeanCurvatureVec`, `IsMarginallyTrappedOn`,
  `surfaceQuadricMeanCurvatureVec`).

## Verification

Build the full formalization and run the linter and module-system checks via Lake:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2202_09800'
```

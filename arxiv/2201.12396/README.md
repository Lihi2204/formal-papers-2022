# Tubular Surfaces Whose Gauss Map $N$ Satisfies $\Delta^{II}\boldsymbol{N} = \varLambda\boldsymbol{N}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Hassan Al-Zoubi
- **Source**: `arXiv:2201.12396v1` ([https://arxiv.org/abs/2201.12396](https://arxiv.org/abs/2201.12396))
- **Formalization**: Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2201_12396`

## Overview

This formalization establishes the differential-geometric formulas and classification theorems of `arXiv:2201.12396v1` for tubular surfaces and anchor rings in Euclidean 3-space $\mathbb{E}^3$:

1. **Second-form Beltrami Laplacian** (`PaperLib.Geometry.DifferentialGeometry.ParametricSurface.SecondFundamentalLaplacian`): defines the Beltrami differential parameter $\Delta^{II}$ associated with a nondegenerate second fundamental form $II$, proves linearity and Leibniz properties, establishes the Mainardi–Codazzi identity, and proves the general formula $\Delta^{II}\mathbf{N} = \nabla^I(2H) - \frac{1}{K}\nabla^I K \cdot d\mathbf{x} - 2H\mathbf{N}$ on any $C^3$ regular surface with $K \neq 0$.
2. **Tubular surfaces and anchor rings** (`Papers/arxiv_2201_12396/Defs.lean`, `TubeGeometry.lean`, `AnchorRing.lean`): models tubular surfaces $\mathbf{x}(u,\phi) = \gamma(u) + r\cos\phi\,\mathbf{h}(u) + r\sin\phi\,\mathbf{b}(u)$ around $C^5$ unit-speed space curves with $\kappa > 0$ and $0 < r < 1/\kappa$, together with anchor rings $\mathbf{x}(u,\phi) = ((R + r\cos\phi)\cos u, (R + r\cos\phi)\sin u, r\sin\phi)$ ($0 < r < R$). Computes $I$, $II$, $K$, $2H$, the Gauss map $\mathbf{N}$, and $\Delta^{II}\mathbf{N}$.
3. **Classification theorems** (`Papers/arxiv_2201_12396/MainTheorem.lean`):
   - **Corollary 1** (, `not_hasCoordFiniteSecondFundGaussMap_anchorRingParam`): every anchor ring in $\mathbb{E}^3$ has a Gauss map of coordinate infinite type with respect to the second fundamental form.
   - **Case II reduction** (, `tubeBeta_eq_zero_of_hasCoordFiniteSecondFundGaussMap`): if $\Delta^{II}\mathbf{N} = A\mathbf{N}$ holds on a nonempty open subset where $\cos\phi \neq 0$, then $\beta(u,\phi) = \kappa'(u)\cos\phi + \kappa(u)\tau(u)\sin\phi = 0$, hence $\kappa'(u) = 0$ and $\tau(u) = 0$.
   - **Main Theorem** (Section 3, `not_hasCoordFiniteSecondFundGaussMap_tubeParam`): every regular tubular surface in $\mathbb{E}^3$ has a Gauss map of coordinate infinite type with respect to the second fundamental form.
   - **Non-vacuity and formalization note counterexample**: `exists_admissible_twisted_tube` verifies all standing and local hypotheses jointly on the twisted circular helix `InnerProductGeometry.circularHelix (3/5) (4/5)` with $r = 5/6$, and `eq20_counterexample_circularHelix` disproves the intermediate step  (see `## Formalization Notes`).

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2201_12396.lean` | Umbrella export module for `Papers.arxiv_2201_12396` |
| `Papers/arxiv_2201_12396/Defs.lean` | Regularity predicates (`IsUnitSpeedOn`, `IsPositiveCurvatureOn`, `IsAdmissibleTubeRadius`), `tubeParam`, `tubeDelta`, `tubeBeta`, `anchorRingParam`, and `tubeDelta_pos` |
| `Papers/arxiv_2201_12396/TubeGeometry.lean` | $C^3$ regularity of the Frenet apparatus, tangents, Gauss map $\mathbf{N}$, $I$, $II$, $K$, $2H$, and $\Delta^{II}\mathbf{N}$ on `tubeParam` |
| `Papers/arxiv_2201_12396/AnchorRing.lean` | Tangents, Gauss map, fundamental forms, curvatures, and third coordinate of $\Delta^{II}\mathbf{N}$ on `anchorRingParam` |
| `Papers/arxiv_2201_12396/MainTheorem.lean` | Trigonometric polynomial uniqueness, **Corollary 1**, Case II reduction, **Main Theorem**, non-vacuity witness, and  counterexample |

## Formalization Notes

Source: Hassan Al-Zoubi, *"Tubular Surfaces Whose Gauss Map $N$ Satisfies $\Delta^{II}N = \Lambda N$"*, `arXiv:2201.12396v1` (`main.tex`).

### 1. Intermediate Polynomial Coefficient Identity (, Section 3, line 400)

- **Location in compiled source**: Section 3 (`Tubes in \mathbb{E}^3`), Case II ($\beta \neq 0$), equation, line 400 of `main.tex` (`arXiv:2201.12396v1`).
- **Statement in source**: Treating the expressions in as polynomials in $\cos\phi$ and $\sin\phi$ with coefficients depending only on $u$, the source asserts
  $$\kappa\delta\bigl(1 + (1 - 4\delta)\cos^2\phi\bigr) h_i = 0 \qquad (i = 1, 2, 3),$$
  where $\delta = 1 - r\kappa\cos\phi$.
- **Details**: Both $\delta = 1 - r\kappa(u)\cos\phi$ and $\beta = \kappa'(u)\cos\phi + \kappa(u)\tau(u)\sin\phi$ depend explicitly on $\phi$. Expanding in powers of $\cos\phi$ and $\sin\phi$ does not isolate $\kappa\delta(1 + (1 - 4\delta)\cos^2\phi) h_i = 0$ as an independent coefficient; instead, the $\mathbf{h}$-component of $\Delta^{II}\mathbf{N} = A\mathbf{N}$ after substituting $\beta = 0$ is
  $$\sin^2\phi + 2\cos^2\phi - 4\delta\cos^2\phi = 2r\delta\cos\phi\,\langle A\mathbf{N}, \mathbf{h}\rangle,$$
  whose $\cos^0\phi$ coefficient is $1 \neq 0$.
- **Compiling counterexample**: `Papers.arxiv_2201_12396.eq20_counterexample_circularHelix` in `Papers/arxiv_2201_12396/MainTheorem.lean` instantiates the unit-speed twisted circular helix $\gamma(u) = (\tfrac{3}{5}\cos u, \tfrac{3}{5}\sin u, \tfrac{4}{5}u)$ ($\kappa = 3/5$, $\tau = 4/5$) with admissible tube radius $r = 5/6$ at $(u, \phi) = (0, \pi/3)$, proving $\beta(0, \pi/3) \neq 0$ while the left-hand side of for $i = 1$ (`principalNormal γ 0 0 = -1`) evaluates to $-9/40 \neq 0$.
- **Formalization**: The final conclusions ($\beta = 0$) and the **Main Theorem** remain true. In `Papers.arxiv_2201_12396.tubeBeta_eq_zero_of_hasCoordFiniteSecondFundGaussMap` and `Papers.arxiv_2201_12396.not_hasCoordFiniteSecondFundGaussMap_tubeParam`, we take inner products of $\Delta^{II}\mathbf{N} = A\mathbf{N}$ with $\mathbf{t}$ and $\mathbf{h}$, expand all occurrences of $\delta = 1 - r\kappa\cos\phi$ and $\beta = \kappa'\cos\phi + \kappa\tau\sin\phi$ explicitly as polynomials in $\cos\phi$ and $\sin\phi$, and apply linear independence over $\mathbb{R}[\cos\phi]$ (`trigPoly_coeffs_eq_zero_of_eq_zero_on_Ioo`).

### 2. Orientation and Unit-Radius Normalization in Anchor-Ring Formula (, Section 3, line 360)

- **Location in compiled source**: Section 3, equations and–, lines 346 and 360–388 of `main.tex` (`arXiv:2201.12396v1`).
- **Note**: In line 346, the source uses the inward unit normal $\mathbf{N} = (-\cos u\cos\phi, -\sin u\cos\phi, -\sin\phi)$ and normalizes the base circle radius to $R = 1$ (writing $4\delta - 1$ with $\delta = 1 + r\cos\phi$ in). For general radii $0 < r < R$ and the canonical outward unit normal `ParametricSurface.unitNormal`, `Papers.arxiv_2201_12396.beltramiSecondParamVec_unitNormal_anchorRingParam_two` proves
  $$\Delta^{II} N_3(u, \phi) = -\frac{(4(R + r\cos\phi) - R)\sin\phi}{2r(R + r\cos\phi)},$$
  and `Papers.arxiv_2201_12396.not_hasCoordFiniteSecondFundGaussMap_anchorRingParam` establishes **Corollary 1** for all $0 < r < R$.

## Source & Attribution

- **Title**: *Tubular Surfaces Whose Gauss Map N Satisfies $\Delta^{II}N = \Lambda N$*
- **Author(s)**: Hassan Al-Zoubi
- **Copyright**: Copyright © 2022 Hassan Al-Zoubi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.12396 (`arXiv:2201.12396`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

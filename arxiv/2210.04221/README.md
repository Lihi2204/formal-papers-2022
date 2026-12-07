# Formalization of `arXiv:2210.04221v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christopher K I Williams, *The Elliptical Quartic Exponential Distribution: An Annular Distribution Obtained via Maximum Entropy* (`arXiv:2210.04221v1`).

## Source & Attribution

- **Title**: *The Elliptical Quartic Exponential Distribution: An Annular Distribution Obtained via Maximum Entropy*
- **Author(s)**: Christopher K I Williams
- **Copyright**: Copyright © 2022 Christopher K I Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.04221 (`arXiv:2210.04221v1`); arXiv stat.ME (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Every compiled mathematical definition, identity, and claim in `ms.tex` (Sections 1 and 1.1–1.5, Eqs. (1)–(15), plus the Figure 1 benchmark parameters $D = 2, R = 1, \alpha = 8$ and bimodality of the 1D marginal).
- **Errata**: Three minor typographical discrepancies in `arXiv:2210.04221v1` (the missing $1 / Z_D$ factor in Eq. (11), the $(\mathbf{x}_2^\top \mathbf{x}_2)^4$ exponent typo in Eq. (12), and the omitted absolute value in the 3D slice condition $c < R$ vs. $|c| < R$) are formally disproved and sharply repaired; see [Formalization Notes](#formalization-notes).

## Module Map

- **`PaperLib.Analysis.SpecialFunctions.ParabolicCylinder`**: Reusable paper-independent definition and theory of Weber's negative-order parabolic cylinder function $D_{-\nu}(z)$ ($\nu > 0$), integrability and positivity, Gradshteyn–Ryzhik 3.462.1 (`Real.integral_rpow_mul_exp_neg_sq_sub`), and special values at $z = 0$ and $\nu = 1$ (Gradshteyn–Ryzhik 9.254.1 via `TauCeti.Real.erf` and `TauCeti.Real.erfc`).
- **`Papers.arxiv_2210_04221.Defs`**: Section 1 (`ms.tex:52-101`) — radially symmetric quartic exponential density (Eq. (1)), spherical-shell integration via `TauCeti.roundSphereVolume`, normalizability ($\lambda_2 > 0$) and non-normalizability ($\lambda_2 < 0$, or $\lambda_2 = 0, \lambda_1 \ge 0$), radial differentiation, annularity ($\lambda_1 > 0$, mode $R = \sqrt{\lambda_1 / (2\lambda_2)}$) vs. monotonic decay ($\lambda_1 \le 0$), $(\alpha, R)$ reparameterization (Eq. (2)), ring-thickness monotonicity, and maximum entropy optimality and almost-everywhere uniqueness.
- **`Papers.arxiv_2210_04221.EllipticalAndRelated`**: Section 1 (`ms.tex:102-107`) and Section 1.1 (`ms.tex:115-169`) — Elliptical Quartic Exponential distribution (Mahalanobis quadratic form for SPD $\Sigma$, linear change of variables, normalization, elliptical contours, mean $\boldsymbol{\mu}$), univariate and multivariate degree-$k$ homogeneous polynomial expansions (Eq. (3)), exact parameter count $(D + k)! / (D!\, k!) - 1$, and the Elliptical Gamma distribution (Eq. (4)) with normalization and radial mode $r^2 = b(a - D / 2)$ for $a > D / 2$.
- **`Papers.arxiv_2210_04221.Normalization`**: Section 1.2 (`ms.tex:171-228`) — spherical-shell integral (Eq. (5)), $S_0 = 2$ and $S_1 = 2\pi$, change of variables $y = r^2$ (Eq. (6)), Gradshteyn–Ryzhik 3.462.1 (Eq. (7)), general parabolic cylinder expression (Eq. (8)), 2D closed form in `TauCeti.Real.erf`/`erfc` (Eq. (9)), and 1D specialization with O'Toole's convergent power series expansion.
- **`Papers.arxiv_2210_04221.Entropy`**: Section 1.3 (`ms.tex:229-245`) — negative log-density and differential entropy formula (Eq. (10)), disproof and sharp repair of Eq. (11), parabolic cylinder formulas for radial moments ($k \in \mathbb{N}$, $k = 2$, $k = 4$) and entropy, and closed-form 1D marginal.
- **`Papers.arxiv_2210_04221.ConditionalMarginal`**: Sections 1.4–1.5 (`ms.tex:246-309`) — measure-preserving block splitting $\mathbb{R}^{D_1} \times \mathbb{R}^{D_2} \simeq \mathbb{R}^{D_1 + D_2}$, disproof and sharp repair of Eq. (12), conditional distribution (Eq. (13)), annular-to-unimodal phase transition at $\|\mathbf{x}_2\|^2 = R^2$, disproof and sharp repair of the 3D slice condition ($|c| < R$ vs. $|c| \ge R$), 2D and multivariate marginals (Eqs. (14)–(15)), and bimodality with symmetric peaks strictly inside $\pm R$ plus joint non-vacuity for Figure 1 ($D = 2, R = 1, \alpha = 8$).
- **`Papers.arxiv_2210_04221`**: Top-level umbrella re-exporting all paper modules.

## Formalization Notes

Source: Christopher K I Williams, *The Elliptical Quartic Exponential Distribution: An Annular Distribution Obtained via Maximum Entropy*, `arXiv:2210.04221v1` (`ms.tex`).

All three items below are minor, locally repairable typographical discrepancies in the compiled source. For each item, the literal compiled claim is disproved under standard Lean axioms, and the sharp repaired statement together with all downstream results is proved under standard Lean axioms.

### 1. Missing Normalization Factor in Radial Moments (Eq. (11), `ms.tex:238-241`)

- **Compiled statement (`ms.tex:238-241`, `arXiv:2210.04221v1`)**:
  $$\mathbb{E}_p[r^k] = S_{D-1} \int_0^\infty r^{k + D - 1} e^{\lambda_1 r^2 - \lambda_2 r^4}\,dr.$$
- **Discrepancy**: The normalizing factor $1 / Z_D(\lambda_1, \lambda_2)$ from Eq. (1) is omitted on the right-hand side, so the right-hand side equals $Z_D(\lambda_1, \lambda_2)\, \mathbb{E}_p[r^k]$ rather than $\mathbb{E}_p[r^k]$. Whenever $Z_D(\lambda_1, \lambda_2) \ne 1$ (for instance at $D = 2, \lambda_1 = 0, \lambda_2 = 1$, where $Z_2(0, 1) = \pi^{3/2} / 2 > 1$), the literal equality fails for every $k \in \mathbb{N}$ (in particular for $k = 2$ and $k = 4$).
- **Formal disproof (standard Lean axioms)**:
  `Papers.arxiv_2210_04221.erratum_eq11_radialMoment_ne` and
  `Papers.arxiv_2210_04221.erratum_eq11_radialMoment_false` (`Papers/arxiv_2210_04221/Entropy.lean`).
- **Sharp repair and downstream results**:
  $$\mathbb{E}_p[r^k] = \frac{S_{D-1}}{Z_D(\lambda_1, \lambda_2)} \int_0^\infty r^{k + D - 1} e^{\lambda_1 r^2 - \lambda_2 r^4}\,dr,$$
  proved in `Papers.arxiv_2210_04221.radialMoment_eq_spherical_integral`, along with the $y = r^2$ substitution (`radialMoment_eq_half_y`), Gradshteyn–Ryzhik 3.462.1 parabolic cylinder evaluations (`radialMoment_eq_parabolicCylinder`, `radialMoment_eq_ratio_parabolicCylinder`, `radialMoment_two_eq_parabolicCylinder`, `radialMoment_four_eq_parabolicCylinder`), and closed-form differential entropy (`differentialEntropy_annularDensity_eq_parabolicCylinder`).

### 2. Exponent Typo in Split Quadratic-Quartic Form (Eq. (12), `ms.tex:252-255`)

- **Compiled statement (`ms.tex:252-255`, `arXiv:2210.04221v1`)**:
  $$J(\mathbf{x}_1, \mathbf{x}_2) = \lambda_1 (\mathbf{x}_1^\top \mathbf{x}_1 + \mathbf{x}_2^\top \mathbf{x}_2) - \lambda_2 \left((\mathbf{x}_1^\top \mathbf{x}_1)^2 + (\mathbf{x}_2^\top \mathbf{x}_2)^4 + 2(\mathbf{x}_1^\top \mathbf{x}_1)(\mathbf{x}_2^\top \mathbf{x}_2)\right).$$
- **Discrepancy**: Expanding $(\mathbf{x}_1^\top \mathbf{x}_1 + \mathbf{x}_2^\top \mathbf{x}_2)^2$ produces $(\mathbf{x}_2^\top \mathbf{x}_2)^2$, not $(\mathbf{x}_2^\top \mathbf{x}_2)^4$. For every $D_1, D_2 \ge 1$ and $\lambda_2 > 0$, the literal identity fails whenever $\|\mathbf{x}_2\|^2 \notin \{0, 1\}$.
- **Formal disproof (standard Lean axioms)**:
  `Papers.arxiv_2210_04221.erratum_eq12_split_exponent_false` (`Papers/arxiv_2210_04221/ConditionalMarginal.lean`).
- **Sharp repair and downstream results**:
  Replacing $(\mathbf{x}_2^\top \mathbf{x}_2)^4$ by $(\mathbf{x}_2^\top \mathbf{x}_2)^2$ is proved in `Papers.arxiv_2210_04221.annularExponent_split`. Because the $\mathbf{x}_2$-only term is constant when conditioning on $\mathbf{x}_2$, the subsequent conditional density Eq. (13) (`conditionalDensity_eq_annularDensity`) is unaffected.

### 3. Omitted Absolute Value in the 3D Slice Condition (Section 1.4, `ms.tex:271-273`)

- **Compiled statement (`ms.tex:269-273`, `arXiv:2210.04221v1`)**: When conditioning a $D = 3$ annular distribution with mode radius $R > 0$ on $x_3 = c$, the text states: *"If $c < R$ then this is an annular distribution, while for $c \ge R$ it is a unimodal distribution centered at the origin."*
- **Discrepancy**: Since the third coordinate $c = x_3 \in \mathbb{R}$ may be negative and $\lambda'_1 = \lambda_1 (1 - c^2 / R^2)$ depends on $c^2$, the literal condition $c < R$ fails for $c \le -R$ (for example at $c = -R$, where $c < R$ holds while $\lambda'_1 = 0$, giving a distribution strictly decreasing from the origin rather than an annular distribution).
- **Formal disproof (standard Lean axioms)**:
  `Papers.arxiv_2210_04221.erratum_slice3d_literal_c_lt_R_false` (`Papers/arxiv_2210_04221/ConditionalMarginal.lean`).
- **Sharp repair**: Replacing $c < R$ and $c \ge R$ with $|c| < R$ and $|c| \ge R$ (matching the preceding general condition $\mathbf{x}_2^\top \mathbf{x}_2 < R^2$ vs. $\ge R^2$) is proved in `Papers.arxiv_2210_04221.slice3d_annular_of_abs_lt` and `Papers.arxiv_2210_04221.slice3d_strictAnti_of_abs_ge`.

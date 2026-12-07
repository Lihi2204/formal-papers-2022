# Moduli space with a boundary (`arXiv:2210.09068v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical results in *"Moduli space with a boundary"* (`arXiv:2210.09068v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2210_09068`.

## Source & Attribution

- **Title**: *Moduli space with a boundary*
- **Author(s)**: C. Adam, K. Oles, T. Romanczukiewicz, A. Wereszczynski
- **Copyright**: Copyright © 2022 C. Adam, K. Oles, T. Romanczukiewicz, A. Wereszczynski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09068 (`arXiv:2210.09068v1`); DOI: https://doi.org/10.1016/j.physletb.2022.137611; arXiv hep-th (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Content

Every compiled analytical definition, identity, inequality, ODE classification, metric asymptotic, finite-time geodesic collapse and creation theorem, self-similarity bound, and multi-field generalization in `moduli_space_with_boundary.tex` (`arXiv:2210.09068v1`) is formalized under standard Lean axioms, with three minor statement typos documented and repaired in [Formalization Notes](#formalization-notes). The time-dependent partial differential equation color maps and snapshot plots in Figures 3–8 of the paper are numerical PDE simulations (`a₀ = 10`, `v = 0.1`, `a = -40`, etc.) and are not replicated numerically, while the analytical collision and creation initial-condition profiles and energy-lump properties (Eq. (21) and line 254), time-reflection creation dynamics (lines 254 and 331), and the static profile and metric properties illustrated in Figures 1–2 are verified in full.

## Module Inventory

| Module | Paper Section | Key Formalized Results |
| :--- | :--- | :--- |
| [CollectiveCoordinates.lean](Papers/arxiv_2210_09068/CollectiveCoordinates.lean) | Section 2, Eqs. (1)–(5) | General `N`-dimensional collective coordinate reduction (`moduliMetricTensor`, `effectivePotential`, `scalarLagrangian_comp_ccm`), 1D translational moduli space (`g_aa = V = 2 ∫ U`, factor-of-2 discrepancy note & repair), constant-metric CCM motion via `TauCeti.eulerLagrange1D`, and 2D relativistic Lorentz-boost solution `b = 1 / √(1 - v²)`. |
| [ImpurityModel.lean](Papers/arxiv_2210_09068/ImpurityModel.lean) | Section 3, Eqs. (6)–(16) | `sG²` potential/prepotential, fat-tailed kink/antikink profiles (`x (Φ_K - 2π) → -2`, `x Φ_K → -2`), general BPS-impurity Bogomol'nyi bound & saturation, second-order Euler–Lagrange PDE/ODE implication, exact 1-parameter BPS family `phiAKK`, zero static energy, and global ODE uniqueness/classification. |
| [ModuliMetric.lean](Papers/arxiv_2210_09068/ModuliMetric.lean) | Section 3, Eqs. (17)–(20) | Moduli metric `moduliMetric`, `C^1` smoothness and positivity, limits `4π` (`a → +∞`) and `(-a)³ g(a) → 8/3` (`a → -∞`, sign discrepancy note & repair), finite `L²` distance `l2DistanceSq`, `4 / x²` tail rate, and `L²` convergence to `2π`. |
| [ModuliGeodesics.lean](Papers/arxiv_2210_09068/ModuliGeodesics.lean) | Section 3, Eqs. (20)–(21) & Sec. 6 | Finite geodesic arc length on `(-∞, a₀]` vs infinite length on `[a₀, ∞)`, time-reflection invariance of `TauCeti.eulerLagrange1D moduliCCMLagrangian`, exact finite-time collapse and reverse creation geodesics, `a = -b⁻²` asymptotic flattening (`v_b < 0` collapse & `v_b > 0` creation), Eq. (21) collision initial data, and line-254 creation initial-data energy lump (`a = -40`). |
| [SelfSimilarity.lean](Papers/arxiv_2210_09068/SelfSimilarity.lean) | Section 4, Eqs. (22)–(24) | Asymptotic peakon approximation `phiInfty`, algebraic scaling identity, uniform `O(|a|⁻²)` and `L²` `O(|a|⁻³/²)` convergence bounds (plus relative `L²` error `O(a⁻²)`), and generalized self-similarity scaling `deltaPhiInfty_scaling`. |
| [Generalizations.lean](Papers/arxiv_2210_09068/Generalizations.lean) | Section 5, Eqs. (25)–(26) | Chirality/monotonicity mechanism for nonnegative prepotentials (`W = (1 - φ²)²` with explicit global `(-1, 1)` ODE witness, and `sG²`), and `4π`-periodic sign-changing prepotential gluing across `2π` yielding a boundary-free extended metric bounded away from `0` with infinite geodesic length. |
| [TwoScalarChiral.lean](Papers/arxiv_2210_09068/TwoScalarChiral.lean) | Section 5, Eqs. (27)–(28) | Two-scalar chiral Bogomol'nyi models with energy saturation, variational and static Euler–Lagrange equations, monotonicity and global witness for `(1 - ψ²)²`, and 2-parameter chiral BPS kink/antikink families for `1 - ψ²` and `1 - cos ψ`. |

## Formalization Notes

All findings below compare against the compiled source `moduli_space_with_boundary.tex` (`arXiv:2210.09068v1`). Each item is a minor notation or sign discrepancy that admits a direct repair, verified alongside a counterexample theorem under standard Lean axioms.

### 1. Missing Factor of 2 in 1D Bogomol'nyi Soliton Mass (`moduli_space_with_boundary.tex:129`)

- **Compiled source statement**: After writing the Bogomol'nyi equation $\phi_x = \pm \sqrt{2 U}$ (`Eq. (5)`), the text states $g_{aa} = V = M$, where $M = \int_{-\infty}^\infty U(\Phi)\, dx$ is the mass of the soliton.
- **Discrepancy**: For a static Bogomol'nyi solution satisfying $\frac{1}{2}(\Phi_0')^2 = U(\Phi_0)$, gradient energy equals potential energy, so both the translational metric component $g_{aa} = \int_{-\infty}^\infty (\Phi_0'(x))^2\, dx$ and the effective potential $V = \int_{-\infty}^\infty (\frac{1}{2}(\Phi_0'(x))^2 + U(\Phi_0(x)))\, dx$ equal $2 \int_{-\infty}^\infty U(\Phi_0(x))\, dx$, not $\int_{-\infty}^\infty U(\Phi_0(x))\, dx$.
- **Lean witness & repair**:
  - `Papers.arxiv_2210_09068.erratum_oneD_solitonMass_missing_two` (`CollectiveCoordinates.lean`): proves for the $sG^2$ kink $\Phi_K(x) = \pi + 2\arctan x$ that $g_{aa} = V = 2\pi$ while $\int_{-\infty}^\infty U_{sG^2}(\Phi_K(x))\, dx = \pi$.
  - `Papers.arxiv_2210_09068.moduliMetricTensor_translAnsatz_eq_effectivePotential`: proves the repaired identity $g_{aa} = V = 2 \int_{-\infty}^\infty U(\Phi_0(x))\, dx$ for any integrable 1D Bogomol'nyi profile.

### 2. Sign Pairing of Kink and Antikink Profiles (`moduli_space_with_boundary.tex:153, 157, 159`)

- **Compiled source statement**: `Eq. (8)` prints $\Phi_{K(AK)} = \mp(\pi + 2\arctan(x - a))$, immediately followed by `Eq. (9)` $\phi_x = \pm(1 - \cos\phi)$ and the asymptotic description $\Phi_K \approx 2\pi - \frac{2}{x}$ as $x \to \infty$ and $\Phi_K \approx -\frac{2}{x}$ as $x \to -\infty$.
- **Discrepancy**: Taking the top sign throughout `Eqs. (8)–(9)` yields $-(\pi + 2\arctan(x - a))$ for $\Phi_K$, which has strictly negative derivative (solving $\phi_x = -(1 - \cos\phi)$) and limit $-2\pi$ as $x \to +\infty$, whereas `Eq. (9)`'s top sign and the asymptotics at line 159 describe $+(\pi + 2\arctan(x - a))$.
- **Lean witness & repair**:
  - `Papers.arxiv_2210_09068.erratum_antikinkSG2Neg_ne_kinkODE` and `Papers.arxiv_2210_09068.erratum_antikinkSG2Neg_tendsto_ne_two_pi` (`ImpurityModel.lean`): verify that `antikinkSG2Neg a x = -(π + 2 * Real.arctan (x - a))` does not satisfy $\phi_x = 1 - \cos\phi$ and does not converge to $2\pi$ as $x \to +\infty$.
  - `Papers.arxiv_2210_09068.hasDerivAt_kinkSG2`, `tendsto_kinkSG2_fatTail_atTop`, and `hasDerivAt_antikinkSG2`: verify the paired profiles $\Phi_K(x;a) = \pi + 2\arctan(x - a)$ (solving $\phi_x = +(1 - \cos\phi)$) and $\Phi_{AK}(x;a) = \pi - 2\arctan(x - a)$ / $-(\pi + 2\arctan(x - a))$ (solving $\phi_x = -(1 - \cos\phi)$).

### 3. Sign in the Boundary Asymptotic of the Moduli Metric (`moduli_space_with_boundary.tex:231–233`, `Eq. (20)`)

- **Compiled source statement**: Close to the boundary $a \to -\infty$, line 231 writes $g(a) \approx \frac{8}{3} a^{-3}$ and `Eq. (20)` writes $L[a] \approx \frac{4 \dot{a}^2}{3 a^3}$.
- **Discrepancy**: For $a < 0$, both $\frac{8}{3} a^{-3}$ and $\frac{4 \dot{a}^2}{3 a^3}$ are strictly negative, whereas $g(a) > 0$ and the kinetic energy $\frac{1}{2} g(a)\dot{a}^2 \ge 0$ for all $a \in \mathbb{R}$. The positive leading behavior is $g(a) \sim \frac{8}{3}(-a)^{-3} = \frac{8}{3}|a|^{-3}$ and $L[a] \approx \frac{4\dot{a}^2}{3(-a)^3}$, which matches the subsequent transformation $a = -b^{-2}$ to $L[b] \sim \dot{b}^2 > 0$ on line 235.
- **Lean witness & repair**:
  - `Papers.arxiv_2210_09068.erratum_moduliMetric_asymp_sign` (`ModuliMetric.lean`): proves that for all $a < 0$, $\frac{8}{3} a^{-3} < 0 < g(a)$, and $\lim_{a \to -\infty} a^3 g(a) = -\frac{8}{3} \ne \frac{8}{3}$.
  - `Papers.arxiv_2210_09068.tendsto_neg_cube_mul_moduliMetric_atBot`, `tendsto_moduliMetric_div_repaired_atBot` (`ModuliMetric.lean`), and `repairedAsympKinetic_flatteningCoord` (`ModuliGeodesics.lean`): prove $\lim_{a \to -\infty} (-a)^3 g(a) = \frac{8}{3}$ and the exact coordinate reduction under $a = -b^{-2}$ to $\frac{16}{3}\dot{b}^2$.

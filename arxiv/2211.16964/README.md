# A Filtered Hénon Map (`arXiv:2211.16964`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound`) of Vinícius S. Borges and Marcio Eisencraft,
*A filtered Hénon map*.

## Formalization Notes

Reference source: Vinícius S. Borges and Marcio Eisencraft, *A filtered Hénon map*,
`CSF-Vinicius-Marcio-Final.tex` (`arXiv:2211.16964`,
published in *Chaos, Solitons & Fractals*, DOI `10.1016/j.chaos.2022.112865`).
All counterexamples and amended statements below hold under the paper's standing parameter
choices $\alpha = 1.4 = 7/5$ and $\beta = 0.3 = 3/10$.

---

### 1. Fixed-Point Uniqueness on the Anti-Diagonal $c_0 + c_1 = 0$ (Section 3.1, line 153)

* **Source statement (`line 153`)**: *"This way, except for the case $c_0 = c_1 = 0$, we have two fixed points $\bm{P}_1 = (p_1, p_1)$ and $\bm{P}_2 = (p_2, p_2)$ that depends only on the squared sum of the filter coefficients $(c_0 + c_1)^2$. For $c_0 = c_1 = 0$ the system has only one fixed point at $(\frac{\alpha}{1-\beta}, \frac{\alpha}{1-\beta})$."*
* **Note**: The quadratic fixed-point equation $(c_0 + c_1)^2 p^2 + (1 - \beta) p - \alpha = 0$ degenerates whenever $c_0 + c_1 = 0$, not solely at $c_0 = c_1 = 0$. Along the entire anti-diagonal $c_0 + c_1 = 0$, the denominator $2(c_0 + c_1)^2$ in Eqs. (8)–(9) vanishes and the map admits a unique fixed point $(\frac{\alpha}{1-\beta}, \frac{\alpha}{1-\beta}) = (2, 2)$.
* **Lean counterexample & adjusted formulation (`Papers/arxiv_2211_16964/FixedPoints.lean`)**:
  * Witness at $(c_0, c_1) = (1, -1) \neq (0, 0)$: `Papers.arxiv_2211_16964.erratum_line153_single_fixedPoint_nonzero_coeffs`.
  * Sharp classification: `Papers.arxiv_2211_16964.fixedPoints_filteredHenonMap_paper_iff` proves that the fixed-point set has two distinct points $\{\bm{P}_1, \bm{P}_2\}$ if and only if $c_0 + c_1 \neq 0$, and is the singleton $\{(2, 2)\}$ if and only if $c_0 + c_1 = 0$.

---

### 2. Domain and Stability Along $c_0 + c_1 = 0$ for $\bm{P}_1$ (Section 3.1, line 169)

* **Source statement (`line 169`)**: *"For $\bm{P}_1$ we numerically found that $\lambda > 1$ for all values of $c_0$ and $c_1$ so that it is always unstable."*
* **Note**: Whenever $c_0 + c_1 = 0$ (including $(0, 0)$ and $(1, -1)$), $\bm{P}_1$ does not exist; the unique fixed point $(2, 2)$ has Jacobian eigenvalues $\pm \sqrt{\beta} = \pm \sqrt{0.3}$, giving $\lambda = \sqrt{3/10} < 1$, and is locally exponentially stable.
* **Lean counterexample & analytical proof (`Papers/arxiv_2211_16964/JacobianAndStability.lean`)**:
  * Witness along $c_0 + c_1 = 0$: `Papers.arxiv_2211_16964.erratum_line169_degFixedPoint_stable_paper`.
  * Repaired analytical proof for all $c_0 + c_1 \neq 0$: `Papers.arxiv_2211_16964.fixedPoint1_always_unstable_paper` proves analytically (without numerical grid evaluation) that $\lambda(\bm{P}_1) > 1$ and $\bm{P}_1$ is discrete Lyapunov-unstable for every $(c_0, c_1)$ with $c_0 + c_1 \neq 0$.

---

### 3. Symmetry of the $\bm{P}_2$ Stability Region (Section 3.1, line 170)

* **Source statement (`line 170`)**: *"It presents an odd symmetry with respect to the axis $c_1 = 0$..."*
* **Note**: If read as reflection symmetry across the line $c_1 = 0$, $(c_0, c_1) \mapsto (c_0, -c_1)$, stability is not preserved. The exact invariance of $\bm{P}_2$ and its Jacobian eigenvalues is central inversion $(c_0, c_1) \mapsto (-c_0, -c_1)$ through the origin (which negates $c_0$ whenever $c_1$ is negated).
* **Lean counterexample & exact invariance (`Papers/arxiv_2211_16964/JacobianAndStability.lean`)**:
  * Counterexample: `Papers.arxiv_2211_16964.erratum_line170_not_symm_neg_snd` shows $(3/5, 2/5)$ lies inside `Papers.arxiv_2211_16964.inP2StabilityRegion`, whereas $(3/5, -2/5)$ has $\lambda(\bm{P}_2) > 1$.
  * Exact invariance: `Papers.arxiv_2211_16964.inP2StabilityRegion_neg_neg` and `Papers.arxiv_2211_16964.maxEigModulus_neg_neg`.

---

### 4. Period-2 Orbits and the $h < 0$ Region Along $c_0 = 0$ (Section 3.2, line 238, Fig. 3(d))

* **Source statement (`line 238`)**: *"In figure 3(d), the diagram was obtained for $c_0 = 0$. In this case, the part of the cutting in the $c_1 \times c_2$ plane that crosses the blue region in Figure 2 is completely contained in the stability region of $\bm{P}_2$ (black region in Figure 1). This way, there is no period-2 orbits and the fixed point $\bm{P}_2$ is present along all this part."*
* **Note**:
  1. For every $c_1 \neq 0$ at $c_0 = 0$, $(p_1, p_2)$ and $(p_2, p_1)$ form a minimal period-2 orbit of the map; however, its two-step Jacobian has eigenvalue $1 + \sqrt{(1-\beta)^2 + 4\alpha c_1^2} > 1$, so every minimal period-2 orbit at $c_0 = 0$ is linearly and Lyapunov unstable under $F^2$ (hence no *stable* period-2 attractor appears in Fig. 3(d)).
  2. Along $c_0 = 0$, $\bm{P}_2$ is stable precisely for $c_1^2 < 351/560$ ($\approx 0.7917^2$). Past this boundary (e.g., at $c_1 = 9/10$), $\bm{P}_2$ is Lyapunov-unstable with positive largest Lyapunov exponent, yet $F^4$ admits a locally exponentially stable period-4 orbit whose basin has strictly negative largest Lyapunov exponent $h < 0$. Thus the $h < 0$ region along $c_0 = 0$ extends strictly beyond the $\bm{P}_2$ stability region (and $c_1 \times c_2$ is a notation slip for $c_0 \times c_1$).
* **Lean counterexamples & sharp classification (`Papers/arxiv_2211_16964/PeriodTwoAndDecoupling.lean`, `Papers/arxiv_2211_16964/LyapunovExponents.lean`)**:
  * Unstable period-2 orbits for all $c_1 \neq 0$: `Papers.arxiv_2211_16964.minimalPeriod_two_filteredHenonMap_c0_zero_iff`, `Papers.arxiv_2211_16964.erratum_line238_exists_unstable_periodTwo_c0_zero`, `Papers.arxiv_2211_16964.erratum_line238_unstable_periodTwo_half`, and `Papers.arxiv_2211_16964.not_exists_stable_periodTwo_c0_zero`.
  * Exact threshold & stable period-4 witness at $(0, 9/10)$: `Papers.arxiv_2211_16964.p2_stability_threshold_c0_zero`, `Papers.arxiv_2211_16964.erratum_line238_stable_periodFour_c0_zero`, and `Papers.arxiv_2211_16964.largestLyapunovExponent_neg_periodFour_0_09`.

---

### 5. Formalization Note on Real Eigenvectors in Eq. (12) (Section 3.2, lines 185–191)

* **Source definition (`lines 185–191`)**: Equation (12) writes $h_k(\bm{x}_0) = \lim_{n \to \infty} \frac{1}{n}\ln(\|\bm{J}^n(\bm{x}(0))\bm{u}_k\|)$, describing $\bm{u}_k$ as an eigenvector of the Jacobian matrix $\bm{J}^n$.
* **Formalization note**: For $2 \times 2$ real Jacobians with non-real complex-conjugate eigenvalues—such as $\bm{J}(\bm{P}_2)$ at $(c_0, c_1) = (1/2, 1/2)$ in Fig. 1(b)—there exist no nonzero real eigenvectors in $\mathbb{R}^2$ (`Papers.arxiv_2211_16964.no_real_eigenvector_half_half_P2`). Interpreting Eq. (12) via the operator norm $\lim_{n \to \infty} \frac{1}{n} \ln \|DF^n(\bm{x}_0)\|$ (equivalently via the largest singular value $\sigma_0(\bm{J}^n) = \sqrt{\lambda_0((\bm{J}^n)^{\mathsf{T}} \bm{J}^n)}$ used in tangent-map computations, `Papers.arxiv_2211_16964.opNorm_tangentCocycle_sq_eq_eigenvalues₀`) or over $\mathbb{C}^2$ avoids real-eigenvector nonexistence and recovers $h(\bm{P}_2) = \ln \lambda(\bm{P}_2) < 0$ (`Papers.arxiv_2211_16964.largestLyapunovExponent_neg_P2_half_half`).

## Source & Attribution

- **Title**: *A filtered Hénon map*
- **Author(s)**: Vinícius S. Borges, Marcio Eisencraft
- **Copyright**: Copyright © 2022 Vinícius S. Borges, Marcio Eisencraft (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16964 (`arXiv:2211.16964v1`); DOI: https://doi.org/10.1016/j.chaos.2022.112865; *Chaos, Solitons & Fractals*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

* **Formalized analytical and computer-assisted results (under standard Lean axioms)**:
  * **Sections 1–2**: the classical Hénon map (Eq. (1)), the general $N_S$-tap FIR
    filter (Eq. (2)) and its BIBO stability (`line 73`), the coupled $N_S$-tap filtered
    Hénon system (Eq. (3)) and its delay / finite-dimensional shift-register forms,
    the two-coefficient 3D map (Eq. (5)) and reduced 2D map
    (Eq. (6)) with exact 1-step invariant-manifold reduction, recovery of the
    original Hénon map at $(c_0, c_1) = (1, 0)$, and quadratic scaling semiconjugacies.
  * **Section 3.1**: closed-form fixed points $\bm{P}_1, \bm{P}_2$ (Eqs. (8)–(9)),
    complete fixed-point classification across all $(c_0, c_1)$
    (including the unique fixed point along the entire line $c_0 + c_1 = 0$), exact Fréchet
    Jacobian and complex eigenvalue modulus (Eq. (11)), analytical proof that
    $\lambda(\bm{P}_1) > 1$ for all $c_0 + c_1 \neq 0$, exact Schur–Cohn characterization of the
    $\bm{P}_2$ stability region with central inversion symmetry $(c_0, c_1) \mapsto (-c_0, -c_1)$
    and unboundedness along $c_0 + c_1 = 0$, local exponential stability vs. nonlinear Lyapunov
    instability, and Figure 1(b)–(c) witnesses at $(0.5, 0.5)$ and $(1, 0)$.
  * **Section 3.2**: tangent cocycle and guarded extended-real Lyapunov exponents
    (Eq. (12)) bridged to Gram singular values, fixed-point and basin Lyapunov theorems,
    chaos predicates (`line 67`, `line 192`), closed-form period-2 classification (including the
    stable period-2 orbit at $(0.7, 0.2)$ and nonexistence at $(0.7, 0.4)$ and $c_0^2 = c_1^2$),
    exact decoupling along $c_0 = 0$ with unstable period-2 classification and stable period-4
    bifurcation past $c_1^2 = 351/560$ (at $(0, 0.9)$), rigorous Newton-Banach proofs of the
    stable period-3 attractors at $(0.5, 0.708)$ and $(0.5, 0.707)$, and escape-quadrant
    divergence from $(0, 0)$ at $(1.5, 1.5)$ vs. persistent local stability on $c_0 + c_1 = 0$.
* **Outside formalization scope**:
  * Empirical numerical parameter-space scans and Lyapunov-exponent color maps (Figs. 2, 5, 6, 7),
    attractor-following bifurcation diagrams (Figs. 3, 7(b)), fractal shrimp geometry, and
    empirical quasi-periodic basin-volume estimates at $(0.5, 0.707)$ (Fig. 4(b)).

## Module Overview

| Module | Paper Coverage | Main Highlights (`Papers.arxiv_2211_16964.*`) |
|:--- |:--- |:--- |
| `Papers.arxiv_2211_16964.MapsAndFilter` | Sections 1–2 (`lines 64–131`) | `henonMap`, `firFilter`, `abs_firFilter_le`, `IsFilteredHenonRecurrence`, `filteredHenon3DMap`, `filteredHenonMap`, `iterate_filteredHenon3DMap_proj`, `filteredHenonMap_one_zero` |
| `Papers.arxiv_2211_16964.PlanarStability` | Planar stability & spectral radius engine | `quadSpectralRadius_lt_one_iff`, `one_lt_quadSpectralRadius_of_eval_one_neg`, `tendsto_log_opNorm_pow_div`, `isDiscreteExpStable_of_matrixMaxEigModulus_lt_one`, `not_isDiscreteLyapunovStable_of_one_lt_matrixMaxEigModulus` |
| `Papers.arxiv_2211_16964.FixedPoints` | Section 3.1 (`lines 136–154`) | `fixedPoint1`, `fixedPoint2`, `degFixedPoint`, `fixedPoints_filteredHenonMap_eq_pair`, `fixedPoints_filteredHenonMap_eq_singleton_of_sum_eq_zero`, `fixedPoints_filteredHenonMap_paper_iff`, `erratum_line153_single_fixedPoint_nonzero_coeffs` |
| `Papers.arxiv_2211_16964.JacobianAndStability` | Section 3.1 (`lines 155–180`, Fig. 1) | `filteredHenonJacobian`, `hasFDerivAt_filteredHenonMap`, `maxEigModulus`, `fixedPoint1_always_unstable_paper`, `inP2StabilityRegion`, `maxEigModulus_fixedPoint2_lt_one_iff`, `exists_inP2StabilityRegion_gt`, `inP2StabilityRegion_half_half`, `one_lt_maxEigModulus_fixedPoint2_one_zero` |
| `Papers.arxiv_2211_16964.PeriodTwoAndDecoupling` | Section 3.2 (`lines 205–239`, Figs. 3(b), 3(d)) | `minimalPeriod_two_filteredHenonMap_iff`, `isDiscreteExpStable_periodTwoPoint0702`, `iterate_two_filteredHenonMap_c0_zero`, `p2_stability_threshold_c0_zero`, `erratum_line238_exists_unstable_periodTwo_c0_zero`, `erratum_line238_stable_periodFour_c0_zero` |
| `Papers.arxiv_2211_16964.PeriodThreeAndEscape` | Section 3.2 (`lines 220–237`, Figs. 2, 4) | `existsUnique_periodThree_of_ball`, `exists_stable_periodThree_05_0708`, `exists_stable_periodThree_05_0707`, `tendsto_norm_iterate_atTop_threeHalves`, `bisector_always_locally_stable_paper` |
| `Papers.arxiv_2211_16964.LyapunovExponents` | Section 1 (`line 67`) & Section 3.2 (Eq. (12)) | `filteredHenonTangentCocycle`, `lyapunovExponentAlong`, `largestLyapunovExponent`, `hasLargestLyapunovExponent_fixedPt`, `largestLyapunovExponent_lt_zero_of_expStable_basin`, `largestLyapunovExponent_lt_zero_of_periodic_basin`, `IsChaoticTrajectory`, `no_real_eigenvector_half_half_P2` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2211_16964
```

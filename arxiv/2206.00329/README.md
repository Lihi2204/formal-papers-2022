# Formalization of `arXiv:2206.00329v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Paper**: Pierre Degond, Angelika Manhart, Sara Merino-Aceituno, Diane Peurichard, and Lorenzo Sala, *How environment affects active particle swarms: a case study*, `arXiv:2206.00329v1` (https://arxiv.org/abs/2206.00329; DOI: https://doi.org/10.1098/rsos.220791).

### 1. Extraneous Factor $\rho_0$ in Proposition 1, Equation (23)

- **Source location**: `main.tex`, Section 4.1, Proposition 1, Case B ($k \nparallel \Omega_0$), Equation (23) (lines 604–605).
- **Printed expression**:
  $$\alpha^2 G + \alpha \big[G |k|^2 \gamma_s - F + i k_0 (G d_2 + d_1)\big] + d_1(\rho_0 d_3 k_1^2 - d_2 k_0^2) - |k|^2 \gamma_s F + i(d_1 k_0 |k|^2 \gamma_s - d_2 k_0 F) = 0.$$
- **Note**: In the proof of Proposition 1 (`main.tex`, lines 633–640), the $2 \times 2$ homogeneous linear system in $(\tilde\rho, \omega)$ is
  $$\begin{cases}
  (G(|k|)\alpha - F(|k|) + i d_1 k_0)\tilde\rho + i \rho_0 d_1 k_1 \omega = 0,\\
  i d_3 k_1 \tilde\rho + \rho_0(\alpha + i d_2 k_0 + |k|^2 \gamma_s)\omega = 0.
  \end{cases}$$
  Dividing the determinant by $\rho_0 > 0$ yields Equation (27) (line 639):
  $$(G(|k|)\alpha - F(|k|) + i d_1 k_0)(\alpha + i d_2 k_0 + |k|^2 \gamma_s) + d_1 d_3 k_1^2 = 0.$$
  Expanding Equation (27) gives constant real part $d_1(d_3 k_1^2 - d_2 k_0^2) - |k|^2 \gamma_s F$ without $\rho_0$ in front of $d_3 k_1^2$. The subsequent Routh–Hurwitz discriminant $H(k)$ in Equation (25) (lines 615–616) uses the exact coefficient $d_1 d_3 k_1^2$ without $\rho_0$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2206_00329.dispPolySource` (`Papers/arxiv_2206_00329/Dispersion.lean`) encodes the literal printed expression, and `Papers.arxiv_2206_00329.exists_counterexample_dispPolySource` (`Papers/arxiv_2206_00329/PlaneWaveStability.lean`) exhibits positive parameters ($\rho_0 = 1/4 \neq 1$, $\Omega_0 \in \mathbb{S}^1$, $k \nparallel \Omega_0$, and `obstacleRepulsionPotential 5 (3 / 20)`) satisfying both Routh–Hurwitz conditions where every true plane-wave mode has $\mathrm{Re}(\alpha) < 0$, yet `dispPolySource` does not vanish on true plane-wave modes and admits a spurious root with $\mathrm{Re}(\alpha) > 0$.
  - `Papers.arxiv_2206_00329.dispPoly` (`Papers/arxiv_2206_00329/Dispersion.lean`) removes the extraneous $\rho_0$ and matches `HasNontrivialPlaneWave` (`hasNontrivialPlaneWave_iff_dispPoly_eq_zero`) and the Routh–Hurwitz equivalence (`forall_planeWave_re_neg_iff_routhHurwitz`), preserving all downstream results (Theorem 1 and Corollary 1).

### 2. Overlapping Closed Histogram Bins in Equation (28) and Section 5.1.2

- **Source location**: `main.tex`, Section 5.1.2, Step 2 (Equation (28), lines 837–838) and Step 3 (pseudometric claim, line 875).
- **Printed definition & claim**: For grid values $\rho_{ij}$ ($1 \le i, j \le N_h$) and thresholds $p_k = k M / n_b$ ($M = \|\rho\|_\infty$), the signature weights are defined using closed intervals
  $$\omega_k = \sum_{i=1}^{N_h} \sum_{j=1}^{N_h} \mathds{1}_{[p_{k-1}, p_k]}(\rho_{ij}), \qquad k = 1, \dots, n_b,$$
  and Section 5.1.2 Step 3 (line 875) states that the resulting Earth Mover's Distance between signatures is a pseudometric on grid density distributions.
- **Note**: Any grid entry equal to an interior threshold $p_k$ ($1 \le k < n_b$) belongs to both $[p_{k-1}, p_k]$ and $[p_k, p_{k+1}]$, inflating the total signature weight above $N_h^2$. Because two $N_h \times N_h$ grids can then have unequal total signature weights, the equal-total-weight hypothesis of Rubner–Tomasi–Guibas cited at line 875 fails, and the triangle inequality fails for the induced EMD.
- **Counterexample and formalization**:
  - `Papers.arxiv_2206_00329.densitySignature` (`Papers/arxiv_2206_00329/EmpiricalDissimilarity.lean`) encodes the literal closed-interval definition. `Papers.arxiv_2206_00329.exists_grid_densitySignature_weight_gt` constructs a nonnegative $2 \times 2$ grid whose total `densitySignature` weight exceeds $4$, and `Papers.arxiv_2206_00329.exists_triangle_fail_grid_densitySignature` exhibits three nonnegative $2 \times 2$ grids $\rho_1, \rho_2, \rho_3$ ($n_b = 2$) violating the triangle inequality:
    $$\mathrm{EMD}(P[\rho_1], P[\rho_2]) + \mathrm{EMD}(P[\rho_2], P[\rho_3]) < \mathrm{EMD}(P[\rho_1], P[\rho_3])$$
    ($0 + 1/2 < 5/4$).
  - `Papers.arxiv_2206_00329.densityHistogram` (`Papers/arxiv_2206_00329/EmpiricalDissimilarity.lean`) uses disjoint partition bins $[0, p_1]$ for $k = 0$ and $(p_k, p_{k+1}]$ for $k \ge 1$ (`histBinPred`), ensuring constant total weight $N^2$ (`densityHistogram_sum_weights`) and yielding a genuine pseudometric (`grid_histogram_emdDist_pseudometric`), while confirming non-injectivity on distinct grids (`exists_ne_grid_histogram_emdDist_eq_zero`).

## Source & Attribution

- **Title**: *How environment affects active particle swarms: a case study*
- **Author(s)**: Pierre Degond, Angelika Manhart, Sara Merino-Aceituno, Diane Peurichard, Lorenzo Sala
- **Copyright**: Copyright © 2022 Pierre Degond, Angelika Manhart, Sara Merino-Aceituno, Diane Peurichard, Lorenzo Sala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.00329 (`arXiv:2206.00329`, pinned to `arXiv:2206.00329v1`); DOI: https://doi.org/10.1098/rsos.220791; Published (math-ph, DOI 10.1098/rsos.220791)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, and remarks in `main.tex` are formalized inside `namespace Papers.arxiv_2206_00329` on canonical `Mathlib` and `TauCeti` carriers (`EuclideanSpace ℝ (Fin 2)`, `InnerProductSpace.laplacian`, `MeasureTheory.convolution`) plus the PaperLib Routh–Hurwitz lemma (`ODE.forall_re_neg_of_complex_quadratic_iff` in `PaperLib.Analysis.ODE.ComplexQuadratic`). Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Computational simulation outputs, MATLAB supplementary code descriptions, and video tables (Sections 3, 4.2, 5.2, and Appendices A–B) are empirical/computational descriptions rather than mathematical theorems; all analytical definitions and properties appearing alongside them (potentials in Equation (12), parameter rescaling, discrete $\ell^2$/PIC and EMD histogram pseudometric in Section 5.1, and relaxation projection cancellation in Appendix C) are formalized. Two verified mathematical discrepancies in the preprint are refuted by standard-Lean-axioms counterexamples and repaired cleanly so all downstream results hold (see [Formalization Notes](#formalization-notes)).

## Module Map

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2206_00329.lean`](Papers/arxiv_2206_00329/) | Top-level paper umbrella | Re-exports all modules below |
| [`Defs.lean`](Papers/arxiv_2206_00329/Defs.lean) | 2D geometry, operators, continuum/linearized PDEs | `rot90`, `projPerpReal`, `projPerpComplex`, `meanDirection`, `radialFourierTransform`, `spatialConv`, `biLaplacian`, `hessianDet`, `vonMisesDensity`, `IsOrientClosureProfile`, `orientCoeff1`, `orientCoeff2`, `orientCoeff3`, `obstacleDensity`, `fluxVelocity`, `IsContinuumSolution`, `IsLinearizedSolution` |
| [`Dispersion.lean`](Papers/arxiv_2206_00329/Dispersion.lean) | Plane-wave modes, dispersion polynomials, explicit potentials | `planeWaveScalar`, `planeWaveVec`, `HasNontrivialPlaneWave`, `IsLinearlyUnstable`, `IsLinearlyStable`, `IsStrictlyLinearlyStable`, `dispF`, `dispG`, `dispPoly`, `dispPolySource`, `routhHurwitz1`, `routhHurwitz2`, `agentRepulsionPotential`, `obstacleRepulsionPotential`, `stabilityConst`, `normalizedStabilityConst`, `bifurcationParam` |
| [`ContinuumModel.lean`](Papers/arxiv_2206_00329/ContinuumModel.lean) | Discrete alignment, von Mises closure, rescaling, uniform steady states | `norm_meanDirection`, `norm_eq_one_of_hasDerivAt_projPerpReal`, `orientCoeff1_pos`, `exists_orientClosureProfile_pos_coeff2_zero_endpoints`, `viscosityCoeff_pos_of_closure`, `*_rescale`, `obstacleDensity_const`, `tendsto_obstacleDensity_atTop`, `isContinuumSolution_const`, `exists_positive_density_negative_obstacleDensity` |
| [`Linearization.lean`](Papers/arxiv_2206_00329/Linearization.lean) | Gateaux first-order linearization of Equation (6) & `κ`-decomposition | `hasDerivAt_hessianDet_perturbation`, `hasDerivAt_obstacleDensity_perturbation`, `hasDerivAt_continuum_mass_perturbation`, `hasDerivAt_continuum_orient_perturbation`, `isLinearizedSolution_ofReal_of_firstOrder_zero`, `gradient_spatialConvReal_obstacleDensity_eq` |
| [`RadialFourier.lean`](Papers/arxiv_2206_00329/RadialFourier.lean) | Radial Fourier symmetry, slice integration by parts, Riemann–Lebesgue decay, attained maximum `c₀` | `fourierTransform2D_eq_radialFourierTransform`, `continuous_radialFourierTransform`, `fourier_slice_integration_by_parts`, `abs_mul_radialFourierTransform_le`, `tendsto_mul_radialFourierTransform_atTop`, `isGreatest_stabilityConst` |
| [`PlaneWaveStability.lean`](Papers/arxiv_2206_00329/PlaneWaveStability.lean) | Proposition 1, Theorem 1 (abstract positive coefficients), counterexample to Equation (23) | `isLinearizedSolution_planeWave_iff`, `hasNontrivialPlaneWave_parallel_iff`, `hasNontrivialPlaneWave_iff_dispPoly_eq_zero`, `forall_planeWave_re_neg_iff_routhHurwitz`, `isLinearlyUnstable_iff`, `isStrictlyLinearlyStable_of_forall_lt`, `exists_counterexample_dispPolySource` |
| [`RepulsionPotentials.lean`](Papers/arxiv_2206_00329/RepulsionPotentials.lean) | Integrals, slice absolute continuity, Fourier scaling, `c₀'` invariance, `b_p` equivalence | `integral_agentRepulsionPotential`, `integral_norm_gradient_obstacleRepulsionPotential`, `radialFourierTransform_obstacleRepulsionPotential_scale`, `stabilityConst_obstacleRepulsionPotential_eq`, `normalizedStabilityConst_indep`, `normalizedStabilityConst_pos`, `one_lt_bifurcationParam_iff_stabilityConst_lt` |
| [`ContinuumStability.lean`](Papers/arxiv_2206_00329/ContinuumStability.lean) | Closure ODE uniqueness, SOHR limit, Theorem 1 & Corollary 1 wired to closure, Remark 2, Appendix C | `eqOn_of_isOrientClosureProfile`, `existsUniqueOn_orientClosureProfile`, `sohrFluxVelocity`, `fluxVelocity_eq_sohrFluxVelocity`, `isStrictlyLinearlyStable_zero_potential`, `theorem1_linear_stability_closure`, `cor_stability_general`, `cor_stability_obstacleRepulsionPotential`, `tendsto_fluxVelocity_atTop`, `eventually_isStrictlyLinearlyStable_atTop`, `orthProj_relaxationSource_eq_zero` |
| [`EmpiricalDissimilarity.lean`](Papers/arxiv_2206_00329/EmpiricalDissimilarity.lean) | Grid `ℓ²`, Earth Mover's Distance (LP transport), histogram pseudometric, counterexamples to Equation (28) | `densitySignature`, `densityHistogram`, `exists_grid_densitySignature_weight_gt`, `exists_triangle_fail_grid_densitySignature`, `emdDist_symm`, `emdDist_triangle`, `emdDist_eq_zero_iff_of_strictMono`, `grid_histogram_emdDist_pseudometric`, `exists_ne_grid_histogram_emdDist_eq_zero` |

## Source Correspondence Notes

- **Theorem 1 (Section 4.1, `main.tex:497–504`) & Proposition 1 (Section 4.1, `main.tex:586–619`)**: Formalized in full generality (`isLinearlyUnstable_iff`) and wired directly to the Section 2.2.2 Dirichlet orientation closure constants `(d₁, d₂, d₃, γ_s)` (`theorem1_linear_stability_closure`, `theorem1_linear_stability_exists_closure`). See [Formalization Notes](#formalization-notes) §1 regarding the extraneous $\rho_0$ in printed Equation (23).
- **Corollary 1 (Section 4.1, `main.tex:510–534`) & bifurcation parameter (Equation (15))**: Formalized for both general radial $L^1$ potentials with $L^1$ gradient and absolutely continuous Cartesian slices (`cor_stability_general`, proving the sharp threshold `IsLinearlyStable ↔ stabilityConst ϕ ≤ μ * κ` and strict damping `stabilityConst ϕ < μ * κ → IsStrictlyLinearlyStable`) and the explicit potential in Equation (12) (`cor_stability_obstacleRepulsionPotential`, `cor_stability_obstacleRepulsionPotential_closure`). Minor typographical conventions in the source text — `main.tex:339–345` ($x_+^2$ piecewise display), `main.tex:531` ($C_\phi^2 c_0$ in place of $c_0 = C_\phi^2 c_0'$), and `main.tex:855` (summation index in the EMD constraint) — do not affect the formal definitions or theorems.
- **Section 5.1.2 EMD on density histograms (`main.tex:835–875`)**: See [Formalization Notes](#formalization-notes) §2 regarding closed-interval signature overlap in Equation (28) and the partition-safe `densityHistogram` repair (`grid_histogram_emdDist_pseudometric`).

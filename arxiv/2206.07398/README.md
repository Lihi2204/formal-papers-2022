# Detecting Minimum Energy States and Multi-Stability in Nonlocal Advection-Diffusion Models (`arXiv:2206.07398v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical definitions, propositions, remarks, local-limit step-ansatz
classifications, and Gröbner-basis steady-state constancy proofs from Valeria Giunta, Thomas Hillen,
Mark A. Lewis, and Jonathan R. Potts, *"Detecting minimum energy states and multi-stability in
nonlocal advection-diffusion models for interacting species"* (`arXiv:2206.07398v2`), verified
under standard Lean axioms.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Valeria Giunta, Thomas Hillen, Mark A. Lewis, and Jonathan R. Potts,
*"Detecting minimum energy states and multi-stability in nonlocal advection-diffusion models for
interacting species"* (`arXiv:2206.07398v2`, compiled source
`ems_giuntaetal.tex`), together with the corresponding compiling
counterexamples and amended theorems proved in Lean 4 under standard Lean axioms.

---

### 1. Lemma 6 (Case A.2) & Appendix A.1: Instability of $\mathcal{S}_H$ When $0 < \gamma_{11} < \gamma_{12} - 1$

- **Source location (`arXiv:2206.07398v2`)**: Section 4.3, Lemma 6 (Case A.2,
  `ems_giuntaetal.tex` lines 971–977) and Appendix A.1 (line 1505).
- **Source statement**: For symmetric unit parameters ($\gamma_{22} = \gamma_{11} > 0$,
  $\gamma_{21} = \gamma_{12} > 0$, $p_1 = p_2 = D_1 = D_2 = L = 1$), Lemma 6 Case A.2 states that
  if $0 < \gamma_{11} < 2\gamma_{12} - 1$, then both the homogeneous state $\mathcal{S}_H$ and the
  segregated state $\mathcal{S}_S^{2,2}$ are local minimum energy states (with `"minimum energy"`
  defined on line 972 as `"local minimum energy"`). By contrast, Lemma 6 Cases C.2 and C.3
  (lines 986–987) split along the linear-stability threshold $\gamma_{11} = \gamma_{12} - 1$.
- **Note**: Although $\mathcal{M}_H = (1, 1)$ is a local minimum of the restricted
  two-parameter step-height function $\mathcal{E}(u_1^c, u_2^c)$ whenever $\gamma_{11} > -2$, the
  homogeneous profile $\mathcal{S}_H = (1, 1)$ is not a local minimum of the local energy
  functional $E_{\mathrm{local}}$ (Section 4, `ems_giuntaetal.tex` line 501; Appendix A, line 1406)
  when $\gamma_{11} < |\gamma_{12}| - 1$. Specifically, on the nonempty Case A.2 subregion
  $0 < \gamma_{11} < \gamma_{12} - 1$ — for instance $(\gamma_{11}, \gamma_{12}) = (1/5, 3/2)$,
  which satisfies $0 < 1/5 < 2(3/2) - 1 = 2$ — smooth $C^2$ positive unit-mass sinusoidal
  perturbations $u_\varepsilon(x) = (1 + \varepsilon \cos(2\pi x), 1 - \varepsilon \cos(2\pi x))$
  lie arbitrarily close to $\mathcal{S}_H$ in $(L^\infty(\mathbb{T}))^2$ and satisfy
  $E_{\mathrm{local}}[u_\varepsilon] < E_{\mathrm{local}}[\mathcal{S}_H]$.
- **Lean counterexample & amended theorems**
  (`Papers/arxiv_2206_07398/MultiStabilityClassification.lean`):
  - Counterexample at $(\gamma_{11}, \gamma_{12}) = (1/5, 3/2)$:
    `Papers.arxiv_2206_07398.caseA2_homogeneous_instability_counterexample` (general instability
    for $\gamma_{11} < |\gamma_{12}| - 1$:
    `Papers.arxiv_2206_07398.exists_smooth_strictly_lower_energy_near_patternHomogeneous`).
  - Repaired full-functional $L^\infty$ local minimality for $|\gamma_{12}| - 1 < \gamma_{11}$:
    `Papers.arxiv_2206_07398.isLocalMin_localEnergy_patternHomogeneous` and
    `Papers.arxiv_2206_07398.multiStability_classification_repaired` (with the step-ansatz
    threshold $-2 < \gamma_{11}$ proved separately in
    `Papers.arxiv_2206_07398.isLocalMinOn_stepAvoidanceEnergy_unit_homogeneousPoint_iff`).

---

### 2. Lemma 6 (Case B.1) & Appendix A.2: Co-Aggregation Spike $\mathcal{S}_A^\infty$ Requires $\gamma_{11} + \gamma_{12} < 0$

- **Source location (`arXiv:2206.07398v2`)**: Section 4.3, Lemma 6 (Case B.1,
  `ems_giuntaetal.tex` lines 978–982) and Appendix A.2 (line 1509).
- **Source statement**: For mutual attraction ($\gamma_{12} < 0$) and unit parameters
  ($\gamma_{22} = \gamma_{11}$, $\gamma_{21} = \gamma_{12}$, $p_1 = p_2 = D_1 = D_2 = L = 1$),
  Appendix A.2 (line 1509) states for $\gamma_{11} \in \mathbb{R}$ that
  $E[u_1, u_2] \to -\infty$ as $\min\{u_1^c, u_2^c\} \to \infty$ (yielding $\mathcal{S}_A^\infty$),
  and Lemma 6 Case B.1 states that if $\gamma_{11} > -\gamma_{12} - 1$, then both $\mathcal{S}_H$
  and $\mathcal{S}_A^\infty$ are minimum energy states.
- **Note**: For nonzero $\gamma_{11}$, the self-interaction and mutual-attraction terms on
  nested-support equal-height spikes $u_1^c = u_2^c = M$ sum to
  $E_{\mathrm{local}} = 2 \ln M + (\gamma_{11} + \gamma_{12}) M$, which diverges to $-\infty$ if
  and only if $\gamma_{11} + \gamma_{12} < 0$. Whenever $\gamma_{12} < 0 \le \gamma_{11} + \gamma_{12}$
  — a nonempty sub-cone of Case B.1 $\gamma_{11} > -\gamma_{12} - 1$, witnessed at
  $(\gamma_{11}, \gamma_{12}) = (2, -1)$ — the step-ansatz energy satisfies the coercive lower
  bound $\mathcal{E}(u_1^c, u_2^c) \ge 2 \ln(\min\{u_1^c, u_2^c\}) \to +\infty$ as
  $\min\{u_1^c, u_2^c\} \to \infty$, and $\mathcal{S}_H = (1, 1)$ is the global minimizer of
  $E_{\mathrm{local}}$ over all bounded measurable positive unit-mass profiles. Thus in Case B
  ($\gamma_{12} < 0$), $\mathcal{S}_A^\infty$ occurs on $\gamma_{11} + \gamma_{12} < 0$ (giving
  bistability with $\mathcal{S}_H$ on $-\gamma_{12} - 1 < \gamma_{11} < -\gamma_{12}$), while
  $\mathcal{S}_H$ is globally minimal on $\gamma_{11} + \gamma_{12} \ge 0$.
- **Lean counterexample & amended theorems**
  (`Papers/arxiv_2206_07398/MultiStabilityClassification.lean`):
  - Counterexample at $(\gamma_{11}, \gamma_{12}) = (2, -1)$:
    `Papers.arxiv_2206_07398.caseB1_coAggregation_counterexample` (general coercivity and global
    minimality for $\gamma_{12} < 0 \le \gamma_{11} + \gamma_{12}$:
    `Papers.arxiv_2206_07398.stepAttractionEnergy_ge_two_log_min_of_sum_nonneg` and
    `Papers.arxiv_2206_07398.globalMin_localEnergy_patternHomogeneous_of_sum_nonneg`).
  - Repaired spike blow-down for $\gamma_{11} + \gamma_{12} < 0$:
    `Papers.arxiv_2206_07398.tendsto_coAggregationSpike_atBot` and
    `Papers.arxiv_2206_07398.multiStability_classification_repaired`.

---

### 3. Lemma 6 (Cases C.2–C.3) & Appendix A.3: Sharp Lower Threshold $-\frac{1}{2} < \gamma_{11}$ for $\mathcal{S}_S^{2,2}$

- **Source location (`arXiv:2206.07398v2`)**: Section 4.3, Lemma 6 (Cases C.2 and
  C.3, `ems_giuntaetal.tex` lines 986–987) and Appendix A.3 (lines 1546–1552, 1577, 1597).
- **Source statement**: For self-attraction ($\gamma_{11} < 0$) and mutual avoidance
  ($\gamma_{12} > 0$), Appendix A.3 and Lemma 6 Cases C.2–C.3 assert that $\mathcal{M}_S = (2, 2)$
  (and the segregated pattern $\mathcal{S}_S^{2,2}$) is a local minimum energy state whenever
  $-1 < \gamma_{11} < 2\gamma_{12} - 1$, deduced from the first-order Taylor term
  $\frac{1}{2}(1 + \gamma_{11})(\epsilon + \delta) \ge 0$ for $\epsilon + \delta \ge 0$.
- **Note**: Along the curved partition boundary $1/u_1^c + 1/u_2^c = 1$ parameterized by
  $u_h = ((1/2 + h)^{-1}, (1/2 - h)^{-1})$ ($|h| < 1/2$), $\epsilon + \delta$ vanishes to first
  order in $h$, and the exact variation is
  $$\mathcal{E}(u_h) - \mathcal{E}(2, 2) = -\ln(1 - 4h^2) + 2\gamma_{11}\frac{4h^2}{1 - 4h^2}
    = (1 + 2\gamma_{11})(4h^2) + O(h^4).$$
  Hence for every $\gamma_{11} \le -1/2$ — including the entire strip $-1 < \gamma_{11} \le -1/2$
  within Case C.2 (e.g. $(\gamma_{11}, \gamma_{12}) = (-3/5, 3/10)$) and Case C.3 (e.g.
  $(\gamma_{11}, \gamma_{12}) = (-3/5, 1)$) — $\mathcal{M}_S = (2, 2)$ fails to be a local
  minimum of $\mathcal{E}$, and disjoint-support unit-mass step profiles arbitrarily close in
  $(L^1(\mathbb{T}))^2$ to $\mathcal{S}_S^{2,2}$ achieve strictly lower $E_{\mathrm{local}}$.
  The sharp necessary and sufficient condition for $\mathcal{M}_S = (2, 2)$ to be a local minimum
  of `stepAvoidanceEnergy` when $\gamma_{12} > 0$ is $-\frac{1}{2} < \gamma_{11} < 2\gamma_{12} - 1$
  (preserving the four-fold coexistence region on $-\frac{1}{2} < \gamma_{11} < 0$, witnessed at
  $(\gamma_{11}, \gamma_{12}) = (-3/20, 3/5)$).
- **Lean counterexample & amended theorems**
  (`Papers/arxiv_2206_07398/MultiStabilityClassification.lean`):
  - Counterexamples: `Papers.arxiv_2206_07398.caseC_segregatedTwoTwo_counterexamples`,
    `Papers.arxiv_2206_07398.stepAvoidanceEnergy_boundary_curve_lt_of_le_neg_half`, and
    `Papers.arxiv_2206_07398.exists_L1_close_strictly_lower_energy_near_segregatedTwoTwo`.
  - Sharp threshold equivalence and four-fold coexistence witness:
    `Papers.arxiv_2206_07398.isLocalMinOn_stepAvoidanceEnergy_unit_segregationPoint_iff`,
    `Papers.arxiv_2206_07398.multiStability_classification_repaired`, and
    `Papers.arxiv_2206_07398.fourFold_coexistence_witness`.

---

### 4. Section 5.2 & Appendix B: Decoupled Case $\gamma_{12}\gamma_{21} = 0$ in the Algebraic Root Bound vs Unconditional ODE Constancy

- **Source location (`arXiv:2206.07398v2`)**: Section 5 (`ems_giuntaetal.tex` line 1033),
  Section 5.2 (lines 1104, 1112), and Appendix B (line 1623).
- **Source statement**: For $N = 2$ and arbitrary parameter values $D_i$ and $\gamma_{ij}$, the
  paper states that the simultaneous polynomial system
  $\{\det(A_1^{(2)}(u)) = 0, \det(A_2^{(2)}(u)) = 0\}$ has at most three solutions (and hence a
  finite solution set), concluding that every differentiable solution of the local steady-state
  ODE $A_1^{(2)}(u) u' = 0$ (Section 5.1, `ems_giuntaetal.tex` line 1062) is constant on each interval.
- **Note**: When $\gamma_{12} = 0$ or $\gamma_{21} = 0$, the eliminated cubic polynomial in
  Appendix B (`ems_giuntaetal.tex` line 1621) can vanish identically. In particular, for positive diffusions
  $D = (1, 1)$ and the symmetric decoupled self-attraction matrix
  $\gamma = \mathrm{diag}(-1, -1)$ ($\gamma_{11} = \gamma_{22} = -1$, $\gamma_{12} = \gamma_{21} = 0$),
  $\det(A_1^{(2)}(u)) = (1 - u_1)(1 - u_2)$ and $\det(A_2^{(2)}(u)) = (1 - u_1)^2$, so every
  strictly positive state $(1, s)$ with $s > 0$ is a common zero. Adding $\gamma_{12} \neq 0$ and
  $\gamma_{21} \neq 0$ (alongside $D_1 \neq 0$, $D_2 \neq 0$) makes the eliminated cubic nonzero
  and yields the sharp bound of at most $3$ common roots. Meanwhile, the differential constancy
  conclusion of Section 5.2 holds **unconditionally** for all $D_1 \neq 0$, $D_2 \neq 0$ and all
  $\gamma_{ij} \in \mathbb{R}$, because when $\gamma_{12} = 0$ or $\gamma_{21} = 0$ the ODE system
  $A_1^{(2)}(u) u' = 0$ decouples triangularly into scalar equations $(D_i + \gamma_{ii} u_i) u_i' = 0$.
- **Lean counterexample & amended theorems**
  (`Papers/arxiv_2206_07398/LocalLimitSteadyStates.lean`):
  - Counterexample with $D = (1, 1)$, symmetric $\gamma$, and infinitely many positive roots:
    `Papers.arxiv_2206_07398.infinite_positive_localMatrixTwo_zeros_counterexample`.
  - Sharp algebraic root bound ($\le 3$ roots for $D_1, D_2, \gamma_{12}, \gamma_{21} \neq 0$):
    `Papers.arxiv_2206_07398.finite_localMatrixTwo_zeros` and
    `Papers.arxiv_2206_07398.ncard_localMatrixTwo_zeros_le_three`.
  - Unconditional two-species ODE constancy for all $D_1 \neq 0$, $D_2 \neq 0$ and arbitrary $\gamma$:
    `Papers.arxiv_2206_07398.const_of_localSteadyStateMatrix_mulVec_deriv_eq_zero_two`.

---

### Display-Formula Typographical Notes

The following minor typographical slips in intermediate displayed formulas of `arXiv:2206.07398v2`
do not affect the surrounding derivations (in particular, the Mathematica Gröbner basis leading
monomials reported on lines 1189 and 1301 correspond to the exact symbolic matrix determinants
formalized in `LocalLimitThreeSpecies.lean`):

- **Appendix B, eliminated cubic in $u_1$ (`ems_giuntaetal.tex` line 1621)**: the quadratic term of the
  univariate cubic equation in $u_1$ is printed with $u_2^2$ in place of $u_1^2$
  (`Papers.arxiv_2206_07398.appendixBCubicPoly`,
  `Papers.arxiv_2206_07398.appendixB_elimination_identity`).
- **Section 5.3.1, $B_3$ display (`ems_giuntaetal.tex` line 1167)**: in
  $B_3 = \partial_{u_3}(\det A_2^{(3)})$, $+8 u_2$ is omitted and $16 u_1^2 u_2$ is printed as
  $16 u_1^2$ (`Papers.arxiv_2206_07398.example1MatrixA3`,
  `Papers.arxiv_2206_07398.example1Poly2_eq`).
- **Section 5.3.2, $\det A_{22}^{(3)}$ and $B_{22}$ displays (`ems_giuntaetal.tex` lines
  1276, 1287)**: $+16 u_1^2 u_3^2$ in $\det A_{22}^{(3)}$ is printed with a minus sign, and
  $-2 u_1$ in $B_{22} = \partial_{u_2}(\det A_{22}^{(3)})$ is printed as $-2 u_2$
  (`Papers.arxiv_2206_07398.example2Poly22_eq`, `Papers.arxiv_2206_07398.example2MatrixA32`).

## Source & Attribution

- **Title**: *Detecting minimum energy states and multi-stability in nonlocal advection-diffusion models for interacting species*
- **Author(s)**: Valeria Giunta, Thomas Hillen, Mark A. Lewis, Jonathan R. Potts
- **Copyright**: Copyright © 2022 Valeria Giunta, Thomas Hillen, Mark A. Lewis, Jonathan R. Potts (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.07398 (`arXiv:2206.07398v2`, submitted 2022-06-15; `arXiv math.AP`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2206.07398v2`). Mathematical statements and proofs have been translated and formalized in Lean 4, with statement boundary repairs documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Trajectory positivity convention (Section 3)**: Following Section 3 of `arXiv:2206.07398v2` (`ems_giuntaetal.tex` line 319, which explicitly assumes componentwise positivity $u_i(x, t) > 0$ along trajectories in arbitrary spatial dimensions), Propositions 2–4 and the accompanying stationarity remarks are formulated on positive classical trajectories (`IsPositiveClassicalTrajectory`).
- **Open conjecture (Conjecture 5)**: The paper's open problem on global long-time $(L^1(\mathbb{T}))^N$ convergence of every positive trajectory to a steady state (`ems_giuntaetal.tex` line 476) is formalized as the `Prop` definition `SteadyStateConvergenceConjecture` in `EnergyAsymptotics.lean` (not assumed as an axiom or hypothesis in any theorem).
- **Numerical illustrations (Section 4)**: Numerical PDE continuation plots in Sections 4.1.2 and 4.2.2 and Figures 1 and 3–8 are computational illustrations rather than analytical claims; all analytical predictions underlying those bifurcation diagrams (Sections 2, 3, 4.1.1, 4.2.1, 4.3 Lemma 6, 5.1–5.3, Appendix A, and Appendix B) are formalized and proved.
- **Statement discrepancies**: Four boundary discrepancies in Lemma 6 / Appendix A and Section 5.2 / Appendix B of `arXiv:2206.07398v2` are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Architecture

All paper-specific declarations live inside `namespace Papers.arxiv_2206_07398` across the eight modules under `Papers/arxiv_2206_07398/`:

| Module | Source Coverage (`arXiv:2206.07398v2`) | Main Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2206_07398/TorusCalculus.lean` | Section 1.1 | Periodic torus `PeriodicTorus L` ($\prod_j \mathbb{R}/L_j\mathbb{Z}$), set measure, vector $L^p$ and $L^\infty$ norms, periodic differential operators, integration by parts, `torusConv`, and admissible kernels (`topHatKernel`, `cosineKernel`). |
| `Papers/arxiv_2206_07398/ModelAndLinearStability.lean` | Sections 1 & 2 | Nonlocal advection-diffusion operator `advectionDiffusionRHS`, chemical-potential flux identity, mass conservation, homogeneous steady states, Fourier dispersion matrix $\mathcal{L}(\bm{\kappa})$, symmetry and real-eigenvalue theorems, and $N = 2$ Turing instability criteria. |
| `Papers/arxiv_2206_07398/EnergyFunctional.lean` | Section 3 (Propositions 1–2 & Remarks) | Free-energy functional `energyFunctional`, Young's convolution inequality and continuity (`continuous_energyFunctional`, `continuous_energyFunctional_lp_top`, `continuous_integral_comp_lp`), dissipation identity $\frac{d}{dt}E[u(t)] = -\mathcal{D}[u(t)]$, monotonicity, steady-state equivalence, and exclusion of non-stationary time-periodic positive orbits. |
| `Papers/arxiv_2206_07398/EnergyAsymptotics.lean` | Section 3 (Propositions 3–4 & Conjecture 5) | Uniform mass-conservation lower bound (`energyFunctional_ge_lowerBound`), asymptotic limit $\lim_{t \to \infty} E[u(t)] = l_{u_0}$ (`tendsto_trajectoryAsymptoticEnergy`), finite-time stationarity, `SteadyStateConvergenceConjecture`, and concrete kernel/trajectory witnesses. |
| `Papers/arxiv_2206_07398/LocalEnergyStepAnsatz.lean` | Sections 4.0, 4.1.1 & 4.2.1 | Local energy functional `localEnergyFunctional`, 1D zero-dissipation constancy, multi-step and single-step profiles, Fréchet support-overlap bounds and interval attainment, and $\gamma_{11} = \gamma_{22} = 0$ local-minimum classifications for mutual avoidance and mutual attraction (including AM–GM comparison with linear stability). |
| `Papers/arxiv_2206_07398/MultiStabilityClassification.lean` | Section 4.3 (Lemma 6) & Appendix A | Five pattern classes ($\mathcal{S}_H$, $\mathcal{S}_S^{2,2}$, $\mathcal{S}_S^{\infty,\infty}$, $\mathcal{S}_S^{1,\infty}$, $\mathcal{S}_A^\infty$), full-functional $L^\infty$ local minimality vs sinusoidal instability of $\mathcal{S}_H$, sharp thresholds $-\frac{1}{2} < \gamma_{11} < 2\gamma_{12} - 1$ for $\mathcal{S}_S^{2,2}$ and $\gamma_{11} + \gamma_{12} < 0$ for $\mathcal{S}_A^\infty$ with counterexamples, `multiStability_classification_repaired`, and `fourFold_coexistence_witness`. |
| `Papers/arxiv_2206_07398/LocalLimitSteadyStates.lean` | Sections 5.1–5.2 & Appendix B | General $N$-species matrix equation $A_1(u) u' = 0$, multivariate polynomial chain-rule elimination, finite-locus constancy theorem `const_of_deriv_support_subset_finite`, Appendix B cubic elimination and sharp $\le 3$ root bound for $\gamma_{12}, \gamma_{21} \neq 0$, decoupled $\gamma_{12} = 0$ counterexample, and unconditional $N = 2$ ODE constancy `const_of_localSteadyStateMatrix_mulVec_deriv_eq_zero_two`. |
| `Papers/arxiv_2206_07398/LocalLimitThreeSpecies.lean` | Section 5.3 | Three-species Gröbner pure-power leading-monomial certificates and ODE constancy for Example 1 (3 determinant generators) and Example 2 (infinite zero line $(1/2, 1/2, t)$ for 3 generators and finiteness/ODE constancy for 5 determinant generators). |

In addition, the reusable zero-dimensional Gröbner basis Finiteness Theorem cited in Section 5.3
(`Adams & Loustaunau 1994`) is formalized in `PaperLib/RingTheory/Groebner/ZeroDimensional.lean`
(`MonomialOrder.IsGroebnerBasis.finite_zeroLocus_tfae`,
`MonomialOrder.HasPurePowerLeading.finite_setOf_forall_aeval_eq_zero_of_subset_span`).

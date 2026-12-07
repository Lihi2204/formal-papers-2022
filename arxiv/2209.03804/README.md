# Kernel Methods for Regression in Continuous Time over Subsets and Manifolds (`arXiv:2209.03804v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records verified statement discrepancies identified in the compiled LaTeX source `continuousRegression.tex` (`arXiv:2209.03804v1`) during the formalization of Powell, Guo, Parachuri, Burns, Estes, and Kurdila, *Kernel Methods for Regression in Continuous Time over Subsets and Manifolds*. Each discrepancy is accompanied by a compiling Lean 4 counterexample or disproof theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the sharp amended statement proved in the main formalization.

---

### 1. Galerkin Céa Bound Target (`sec:galerkinapprox`, `continuousRegression.tex:379-381`)

- **Source statement**: In Section 2.2 (`continuousRegression.tex:379-381`), applying Céa's Lemma (`th:galerkinerror`) to the continuous regression solution $\hat{g}(t, \cdot)$ is written with $\|(I - \Pi_N) G\|_{\mathcal{H}}$ on the right-hand side:
  $$\|\hat{g}(t, \cdot) - \hat{g}_N(t, \cdot)\| \le \frac{\bar{\mathfrak{K}}^2 \nu([0, t]) + \gamma}{\gamma} \|(I - \Pi_N) G\|.$$
- **Why a modification is needed**: The continuous regression solution $\hat{g}(t, \cdot)$ differs from $G$ (both because $\gamma > 0$ regularizes the problem and because $\hat{g}(t, \cdot)$ depends on values along $\phi$). Taking $G \in \mathcal{H}_N$ gives $(I - \Pi_N) G = 0$, whereas $\hat{g}(t, \cdot)$ need not lie in $\mathcal{H}_N$ when $\phi$ explores outside $\mathcal{H}_N$.
- **Lean counterexample**: `Papers.arxiv_2209_03804.erratum_cea_printed_bound_false` and `Papers.arxiv_2209_03804.not_forall_cea_printed_bound` in `Papers/arxiv_2209_03804/ErrataCounterexamples.lean`, constructed on the two-point RKHS `TwoPtRKHS` over `Bool` (`k(false, false) = 1`, `k(false, true) = 3`, `k(true, true) = 10`) with $S = \{\mathrm{false}\}$, $\phi(\tau) \equiv \mathrm{true}$, $G = k_{\mathrm{false}} \in \mathcal{H}_S$, $\gamma = 1$, and $t = 1$: we obtain $\|(I - \Pi_S) G\| = 0$ while $\|\hat{g}(1, \cdot) - \hat{g}_S(1, \cdot)\|^2 = 981 / 12100 > 0$.
- **Amended formalization**: `Papers.arxiv_2209_03804.norm_optRegressor_sub_galerkinRegressor_le` (and the symmetric square-root refinement `Papers.arxiv_2209_03804.norm_optRegressor_sub_galerkinRegressor_le_sqrt`) in `Papers/arxiv_2209_03804/TrajectoryOperator.lean` prove the exact Céa estimates with $\|(I - \Pi_N) \hat{g}(t, \cdot)\|$ on the right-hand side.

---

### 2. Unprojected Ambient Resolvent Bound and Convergence (`sec:optimalH`, `eq:HSbound`, `continuousRegression.tex:430-432, 466-474`)

- **Source statements**: In Section 3.2, from $(\gamma_1 m + \gamma)\|g\|_{\mathcal{H}}^2 \le \langle (T_\phi(0, t) + \gamma I) g, g \rangle_{\mathcal{H}}$ for all $g \in \mathcal{H}_S$, the paper infers:
  1. (`continuousRegression.tex:430-432`): $\|(T_\phi(0, t) + \gamma I)^{-1} g\|_{\mathcal{H}} \le (\gamma_1 m + \gamma)^{-1} \|g\|_{\mathcal{H}}$ for all $g \in \mathcal{H}_S$;
  2. (`eq:HSbound`, `continuousRegression.tex:466-470`): $\|\hat{g}(t, \cdot) - \Pi_S G\|_{\mathcal{H}} \le \frac{\bar{\mathfrak{K}}^2 m \Delta}{\gamma_1 m + \gamma} \|(I - \Pi_S) G\|_{\mathcal{H}} + \frac{\gamma}{\gamma_1 m + \gamma} \|\Pi_S G\|_{\mathcal{H}} + \frac{1}{\gamma} \bar{\mathfrak{K}}^2 m \Delta \|(I - \Pi_S) G\|_{\mathcal{H}}$;
  3. (`continuousRegression.tex:471-474`): if $(I - \Pi_S) G = 0$, then $\lim_{t \to \infty} \|\hat{g}(t, \cdot) - \Pi_S G\|_{\mathcal{H}} = 0$.
- **Why a modification is needed**: The coercivity hypothesis on $\mathcal{H}_S$ bounds $\|(T_\phi(0, t) + \gamma I)^{-1} g\|_{\mathcal{H}}$ only when $u := (T_\phi(0, t) + \gamma I)^{-1} g$ remains in $\mathcal{H}_S$, i.e., when $\mathcal{H}_S$ is $T_\phi(0, t)$-invariant (for example whenever $\phi([0, t]) \subseteq S$, as in the intended invariant-set setting of Section 4). Without $T_\phi(0, t)$-invariance, $(T_\phi(0, t) + \gamma I)^{-1}$ maps $\mathcal{H}_S$ outside $\mathcal{H}_S$, causing all three claims to fail even when $G \in \mathcal{H}_S$ and $\mathcal{H}_S$ satisfies the exact PE condition.
- **Lean counterexamples**: Proved in `Papers/arxiv_2209_03804/ErrataCounterexamples.lean` on `TwoPtRKHS` (`S = {false}`, `φ(τ) ≡ true`, `G = k_false ∈ H_S`, `γ = 1`, `Δ = 1`, satisfying exact PE `HasSubsetPE TwoPtRKHS phiTrue volume {false} 1 9 9` via `twoPtRKHS_hasSubsetPE`):
  - `Papers.arxiv_2209_03804.erratum_ambient_resolvent_bound_false` and `not_forall_ambient_resolvent_bound`: at $t = 1$, $\|(T_\phi(0, 1) + I)^{-1} G\|^2 = 13 / 121 > 1 / 100 = (9 \cdot 1 + 1)^{-2} \|G\|^2$.
  - `Papers.arxiv_2209_03804.erratum_ambient_HSbound_false`, `not_forall_ambient_HSbound`, and `erratum_ambient_tendsto_zero_false`: for every $t \ge 0$, $\|\hat{g}(t, \cdot) - \Pi_S G\| > 1 / \sqrt{10} > 1 / 10$, disproving both `eq:HSbound` and convergence to $0$.
- **Amended formalization**: In `Papers/arxiv_2209_03804/PersistencyAndConvergence.lean`:
  - `norm_trajResolvent_symm_le_of_hasSubspacePE`, `norm_optRegressor_sub_starProjection_le_of_invariant`, `norm_optRegressor_sub_starProjection_volume_le_of_invariant`, and `tendsto_norm_optRegressor_sub` establish all three ambient results under the sharp hypothesis that $V$ (or $\mathcal{H}_S$) is $T_\phi(0, t)$-invariant.
  - `trajOp_mem_subsetNativeSpace_of_mapsTo` and `norm_optRegressor_sub_subsetProj_le_of_mapsTo` show that invariance holds automatically whenever $\phi([0, t]) \subseteq S$ (in which case $\hat{g} = \hat{g}_S$ and the drift term vanishes).
  - `norm_galerkinRegressor_sub_subsetProj_volume_le_of_hasSubsetPE` proves the projected Galerkin estimate (`eq:galerkinBound`, `continuousRegression.tex:504-507`) unconditionally without invariance. (For general measures $\nu$, splitting the closed-interval Bochner integral $T_\phi(0, m\Delta)$ over $[k\Delta, (k+1)\Delta]$ also requires no atoms at boundary points, formalized as `[NullSingletonClass ν]`, which holds automatically for Lebesgue measure `volume`. Note also two minor printed slips in the derivation of `eq:galerkinBound`: line 498 prints $\mathfrak{K}^2 m \Delta$ for $\bar{\mathfrak{K}}^2 m \Delta$, and line 501 prints $\|G\|_{\mathcal{H}}$ where line 506 uses the sharper $\|\Pi_S G\|_{\mathcal{H}}$; line 202 in the introduction prints $\Pi_{\mathcal{H}}$ for $\Pi_{\mathcal{V}}$, and line 531 in Observation 4 prints $T_\phi(t, \Delta)$ for $T_\phi(t, t + \Delta)$.)

---

### 3. Spectral Approximation Spaces $A^s$ and Infinite-Dimensional PE (`sec:newPE`, Section 3.4, `continuousRegression.tex:414, 672-760`)

- **Source statements**: Section 3.1 (`continuousRegression.tex:414`) refers to $A^s(\mathcal{H})$ as a closed subspace of $\mathcal{H}$; Section 3.4 (`continuousRegression.tex:719`) poses the spectral PE lower bound $\gamma_1 \|h\|_{A^1}^2 \le \langle T_\phi(t, t + \Delta) h, h \rangle_{\mathcal{H}} \le \gamma_2 \|h\|_{A^1}^2$ for all $h \in A^1$; and lines 741–742 infer $\langle (T_\phi(0, t) + \gamma I) h, h \rangle_{\mathcal{H}} \ge (\gamma_1 m + \gamma) \|h\|_{A^1}^2$ by comparing $\gamma \|h\|_{\mathcal{H}}^2$ against $\gamma \|h\|_{A^1}^2$.
- **Why a modification is needed**: Whenever $\mathcal{H}$ is infinite-dimensional and $T : \mathcal{H} \to \mathcal{H}$ is compact, positive, injective, and self-adjoint with eigenvalues $\lambda_k \to 0$:
  1. For every $s > 0$, $A^s$ is dense and strictly proper in $\mathcal{H}$, so it is not closed in the $\mathcal{H}$-norm (though it is a complete Hilbert space in its own intrinsic norm $\|h\|_{A^s} = \|T^{-s} h\|_{\mathcal{H}}$, as proved in Theorem 2 `th:spectralspaces`).
  2. Since $\|b_i\|_{A^s} = \lambda_i^{-s} \to \infty$ while $\langle S b_i, b_i \rangle_{\mathcal{H}} \le \|S\|$, no bounded operator $S \in \mathcal{L}(\mathcal{H})$ can satisfy $\gamma_1 \|h\|_{A^s}^2 \le \langle S h, h \rangle_{\mathcal{H}}$ for all $h \in A^s$ when $s > 0$.
  3. Whenever any eigenvalue satisfies $\lambda_i < 1$, $\|b_i\|_{\mathcal{H}} = 1 < \lambda_i^{-s} = \|b_i\|_{A^s}$, so $\|h\|_{\mathcal{H}} \ge \|h\|_{A^s}$ fails.
- **Lean disproofs and witnesses**: Proved generally in `Papers/arxiv_2209_03804/SpectralSpaces.lean` (`topologicalClosure_spectralSpaceSubmodule_eq_top`, `exists_notMem_spectralSpaceSubmodule`, `not_isClosed_spectralSpaceSubmodule`, `not_spectral_pe_of_bounded`, `exists_norm_lt_spectralSpaceNorm`) and instantiated on $\ell^2(\mathbb{N})$ with $\lambda_n = 2^{-(n+1)}$ in `ell2_spectralSpace_obstruction_witness` (`ErrataCounterexamples.lean`) and `witness_l2_spectralSpaces_and_repairA` (`JointWitnesses.lean`).
- **Amended formalization**: `Papers/arxiv_2209_03804/SpectralConvergence.lean` provides two independent repairs matching Section 3.4's intuition ($T_\phi \approx T$, line 721):
  - **Repair A (Finite-dimensional spectral cutoffs)**: `spectralCutoffSubspace` ($V_\delta = \mathrm{span}\{b_i \mid \lambda_i \ge \delta\}$ for $\delta > 0$) is finite-dimensional and closed, admits two-sided equivalence between $\|\cdot\|_{\mathcal{H}}$ and $\|\cdot\|_{A^s}$ (`spectralSpaceNorm_bounds_spectralCutoffSubspace`), gives the tail estimate $\|(I - \Pi_{V_\delta}) h\|_{\mathcal{H}} \le \delta^s \|h\|_{A^s}$ (`norm_sub_starProjection_spectralCutoffSubspace_le`), and yields full Galerkin convergence (`norm_galerkinRegressor_sub_target_spectralCutoff_le`).
  - **Repair B (Infinite-dimensional $T$-PE)**: Defining operator-form persistency `HasOperatorPE` ($\gamma_1 \langle T h, h \rangle_{\mathcal{H}} \le \langle T_\phi(t, t + \Delta) h, h \rangle_{\mathcal{H}} \le \gamma_2 \langle T h, h \rangle_{\mathcal{H}}$ for all $h \in \mathcal{H}$), `norm_optRegressor_sub_le_of_hasOperatorPE` proves the $O(m^{-1/2})$ convergence rate $\|\hat{g}(t, \cdot) - G\|_{\mathcal{H}} \le \sqrt{\gamma / (\gamma_1 m)} \|G\|_{A^{1/2}}$ for all $G \in A^{1/2}$ (and `norm_optRegressor_sub_le_of_hasOperatorPE_one` for $G \in A^1$), and `tendsto_norm_optRegressor_sub_zero` extends convergence $\hat{g}(t, \cdot) \to G$ to every $G \in \mathcal{H}$ by density. Non-vacuity on an infinite-dimensional RKHS is established in `witness_periodic_pe_and_repairB` (`JointWitnesses.lean`).

---

### 4. Power Function Definition and $L^2$ Error Bound (`sec:resultssummary`, `sec:examples`, `eq:powerFunction`, `eq:powerBound`, `continuousRegression.tex:209, 823-839`)

- **Source statements**: Both the introduction (`continuousRegression.tex:209`) and `eq:powerFunction` (`continuousRegression.tex:823`) print
  $$\mathcal{P}_N(x) := |\mathfrak{K}(x, x) - \mathfrak{K}_N(x, x)|$$
  without a square root, and then state the pointwise bound (`continuousRegression.tex:828`) $|((I - \Pi_N) h)(x)| \le \mathcal{P}_N(x) \|h\|_{\mathcal{H}}$, followed (`continuousRegression.tex:832, 836-839`) by an $L^2(S)$ bound using $\|\mathcal{P}_N\|_{L^2(S)} \|G\|_{\mathcal{H}_S}$.
- **Why a modification is needed**:
  1. The reproducing kernel power function satisfies $\mathcal{P}_N(x)^2 = \mathfrak{K}(x, x) - \mathfrak{K}_N(x, x)$, so the square root $\mathcal{P}_N(x) = \sqrt{\mathfrak{K}(x, x) - \mathfrak{K}_N(x, x)}$ is essential. Whenever $0 < \mathfrak{K}(x, x) - \mathfrak{K}_N(x, x) < 1$, the unsquared expression is strictly smaller than the actual operator norm of $(I - \Pi_N)^* \mathbb{E}_x^*$ and violates the pointwise bound on $h = (I - \Pi_N) \mathfrak{K}_x$.
  2. Furthermore, as noted in Section 4 (`continuousRegression.tex:866`), when $S \subset \mathbb{R}^2$ has Lebesgue measure zero, $\|\mathcal{P}_N\|_{L^2(S, \mathrm{vol})} = 0$; deriving an $L^2$-integrated power-function bound on $\|(I - \Pi_N) h\|_{\mathcal{H}}$ requires a finite measure $\mu$ supported on $S$ together with a kernel-integral source representation $h = \int_S w(x) \mathfrak{K}_x \, d\mu(x)$ ($w \in L^2(S, \mu)$), yielding $\|w\|_{L^2(S, \mu)}$ rather than $\|h\|_{\mathcal{H}_S}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2209_03804.erratum_powerFunction_printed_bound_false` and `not_forall_powerFunction_printed_bound` (`ErrataCounterexamples.lean`) refute the printed pointwise inequality on the Matérn-3/2 RKHS with $\beta = \sqrt{3}$, $\xi_0 = 0$, and $z = (1, 0)$.
  - `Papers.arxiv_2209_03804.powerFunction_sq_eq`, `powerFunction_eq_sqrt`, `abs_sub_starProjection_le_powerFunction`, `norm_sub_starProjection_le_integral_powerFunction`, and `norm_galerkinRegressor_sub_starProjection_powerBound` (`ApproximationMethods.lean`) prove the sharp square-root identity and the source-condition $L^2(S, \mu)$ bounds.

---

### 5. Lorenz Equations (`sec:examples`, `continuousRegression.tex:765-767, 794`)

- **Source statement**: Lines 765–767 print the Lorenz ODE as
  $$\dot{x}(t) = \sigma (y(t) - z(t)), \qquad \dot{y}(t) = r (x(t) - y(t) - x(t) z(t)), \qquad \dot{z}(t) = x(t) y(t) - b z(t),$$
  whereas line 794 gives the orbital derivative of $V(x, y, z) = r x^2 + \sigma y^2 + \sigma (z - 2 r)^2$ as $\dot{V} = -2 \sigma (r x^2 + y^2 + b z^2 - 2 b r z)$.
- **Why a modification is needed**: The orbital derivative $\dot{V}$ on line 794 holds for the standard Lorenz system $\dot{x} = \sigma (y - x)$, $\dot{y} = r x - y - x z$, $\dot{z} = x y - b z$, not for the printed right-hand side on lines 765–767.
- **Lean discrepancy and formalization**: `Papers.arxiv_2209_03804.lorenzLyapunovGrad_apply_lorenzFieldPrinted` (`LorenzSystem.lean`) and `erratum_lorenz_printed_field_deriv_ne` (`ErrataCounterexamples.lean`) compute the difference at $(1, 1, 1)$ with $(\sigma, r, b) = (10, 28, 8 / 3)$ ($3820 / 3 \ne 7060 / 3$), while `LorenzSystem.lean` formalizes the full invariant ellipsoid, global forward existence/uniqueness, and $\omega^+$-limit convergence for the standard Lorenz system `lorenzField`.

---

### 6. Printed Matérn-Sobolev Kernel (`sec:examples`, `continuousRegression.tex:845-848`)

- **Source statement**: Lines 845–848 write the Matérn-Sobolev kernel with $\beta = 5$ on $\mathbb{R}^2$ as
  $$\mathfrak{K}(\xi_{N,j}, x) = \left(1 + \frac{\sqrt{3} \|x - \xi_{M,j}\|_2^2}{\beta}\right) \exp\!\left(-\frac{\sqrt{3} \|x - \xi_{M,j}\|_2^2}{\beta}\right)$$
  (with squared norm $\|x - \xi\|_2^2$ and index typo $\xi_{M,j}$).
- **Why a modification is needed**: The Matérn-$3/2$ kernel uses the Euclidean distance $\|x - \xi\|_2$ rather than $\|x - \xi\|_2^2$. Squaring the norm produces a kernel that fails positive semidefiniteness for every $\beta > 0$ (and hence does not define an RKHS).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2209_03804.not_posSemidef_maternPrintedKernel` (`ApproximationMethods.lean`) and `not_posSemidef_maternPrintedKernel_five` (`ErrataCounterexamples.lean`) prove failure of positive semidefiniteness for every $\beta > 0$ using three collinear points and weights $(1, -2, 1)$. `maternThreeHalvesKernel` and `maternThreeHalvesRKHS` (`ApproximationMethods.lean`) formalize the canonical positive-semidefinite Matérn-$3/2$ kernel and Sobolev RKHS.

---

### 7. Normalization in Discrete ERM vs. `eq:standardApprox` and Method (2) Notation (`sec:approxMethod2`, `sec:learningTheory`, `continuousRegression.tex:594-608, 657, 666`)

- **Source statements**: Section 3.3 (`continuousRegression.tex:657`) defines the regularized empirical risk
  $$E_M(g) := \frac{1}{M} \sum_{i=1}^M |y_i - g(x_i)|^2 + \gamma \|g\|_{\mathcal{U}}^2,$$
  and writes the normal equation `eq:standardApprox` (`continuousRegression.tex:666`) with $\sum_{i=1}^M \mathfrak{K}_{\xi_{N,j}}(x_i) \mathfrak{K}_{\xi_{N,k}}(x_i) + \gamma \langle \mathfrak{K}_{\xi_{N,j}}, \mathfrak{K}_{\xi_{N,k}} \rangle_{\mathcal{U}}$ (omitting the factor $M$ on $\gamma$).
  In Section 3.2.4, `eq:approxN2` (`continuousRegression.tex:595`) prints $\xi_{N,k}$ for $\xi_{N,i}$, and `eq:approxNevolution` (`continuousRegression.tex:603`) prints $(\gamma \mathfrak{K}(\xi_{N,j}, \xi_{N,i}))^{-1}$ instead of the matrix inverse $(\gamma \mathbb{K}(S_N, S_N))^{-1}$ printed in `alg:approx2` (`continuousRegression.tex:637`).
- **Why a modification is needed**: Differentiating $E_M$ on $\mathrm{span}\{\mathfrak{K}_{\xi_j}\}$ gives the matrix $\mathbb{B}\mathbb{B}^T + M\gamma \mathbb{K}$ rather than $\mathbb{B}\mathbb{B}^T + \gamma \mathbb{K}$; `eq:standardApprox` therefore corresponds either to $M E_M$ or to regularization parameter $\gamma / M$ in $E_M$.
- **Lean witness and exact correspondence**:
  - `Papers.arxiv_2209_03804.erratum_discrete_erm_printed_solves_eq`, `erratum_discrete_erm_printed_lt`, and `erratum_discrete_erm_printed_not_minimizer` (`ErrataCounterexamples.lean`) show on `maternThreeHalvesRKHS` ($\beta = 5$, $M = 2$, $x_i = 0$, $y_i = 1$, $\gamma = 1$) that $\alpha = 2 / 3$ solves printed `eq:standardApprox` yet achieves strictly worse empirical risk ($5 / 9$) than the true minimizer $\alpha = 1 / 2$ ($1 / 2$).
  - `Papers.arxiv_2209_03804.isMinOn_discreteEmpiricalRisk_nodal_iff` and `quadApprox_const_weights_iff_erm` (`ApproximationMethods.lean`) give the exact $M \gamma$ normal equation and exact equivalence with uniform-weight `alg:approx1`, while `Method2IntegralSol`, `Method2ODESol`, and `method2IntegralSol_iff_method2ODESol` use the unambiguous matrix formulation matching `alg:approx2`.

## Source & Attribution

- **Title**: *Kernel Methods for Regression in Continuous Time over Subsets and Manifolds*
- **Author(s)**: Nathan Powell, Jia Guo, Sai Tej Parachuri, John Burns, Boone Estes, Andrew Kurdila
- **Copyright**: Copyright © 2022 Nathan Powell, Jia Guo, Sai Tej Parachuri, John Burns, Boone Estes, Andrew Kurdila (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.03804 (`arXiv:2209.03804v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope and Formalization Status

This formalization covers all definitions, theorems, variational formulations, persistency-of-excitation (PE) convergence bounds, spectral approximation theory, approximation algorithms, and dynamical/kernel case studies compiled in `continuousRegression.tex` (`arXiv:2209.03804v1`), proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and all declarations confined to `namespace Papers.arxiv_2209_03804`. Empirical numerical/motion-capture plots in Section 4 (Figures 2–7 and 9) are not re-plotted in Lean, while all underlying dynamical, kernel, power-function, and sagittal kinematic models are formalized.

Seven verified statement discrepancies in the compiled source are documented with compiling standard-Lean-axioms counterexamples/disproofs in [`Papers/arxiv_2209_03804/ErrataCounterexamples.lean`](Papers/arxiv_2209_03804/ErrataCounterexamples.lean) (and [`ApproximationMethods.lean`](Papers/arxiv_2209_03804/ApproximationMethods.lean), [`SpectralSpaces.lean`](Papers/arxiv_2209_03804/SpectralSpaces.lean)) and summarized in [Formalization Notes](#formalization-notes), alongside their sharp amended theorems in the main modules.

## Module Architecture

| Module | Source Coverage | Key Results |
|:--- |:--- |:--- |
| [`Papers.arxiv_2209_03804.SubsetRKHS`](Papers/arxiv_2209_03804/SubsetRKHS.lean) | Sec. 1.4 (`sec:notation`), Appendix Thms 3–4 | `subsetNativeSpace`, `subsetProj`, `restrictionMap`, `minNormExtension` (`Ext_S ∘ Res_S = Π_S`, minimum-norm characterization), `laxMilgram_abs` (`th:laxmilgram`), `cea_galerkin_abs` (`th:galerkinerror`) |
| [`Papers.arxiv_2209_03804.TrajectoryOperator`](Papers/arxiv_2209_03804/TrajectoryOperator.lean) | Sec. 2.1 (`sec:offlineoptimal`, Thm 1 `th:Tphi`), Sec. 2.2 (`sec:galerkinapprox`) | `evalRankOne`, `trajOp`, `theorem_trajOp_properties` (continuity, Borel measurability, Bochner integrability, compactness, positivity, self-adjointness, trace-class), Gâteaux derivative of `errorFunctional`, `optRegressor`, `galerkinRegressor`, repaired Céa bounds (`norm_optRegressor_sub_galerkinRegressor_le`, `_le_sqrt`) |
| [`Papers.arxiv_2209_03804.PersistencyAndConvergence`](Papers/arxiv_2209_03804/PersistencyAndConvergence.lean) | Sec. 3.1 (`eq:PE`), Sec. 3.2.1 (`eq:HSbound`), Sec. 3.2.2 (`eq:galerkinBound`, Obs. 4) | `HasPE`, `HasSubspacePE`, `HasSubsetPE`, invariance-repaired `norm_optRegressor_sub_starProjection_le_of_invariant` and `φ([0, t]) ⊆ S` specialization, unconditional `norm_galerkinRegressor_sub_starProjection_volume_le_of_hasSubspacePE`, `finiteDimensional_of_compact_coercive` / `finiteDimensional_of_hasSubsetPE` |
| [`Papers.arxiv_2209_03804.SpectralSpaces`](Papers/arxiv_2209_03804/SpectralSpaces.lean) | Sec. 3.4 (`th:spectralspaces`), Sec. 3.1 L414 | Spectral decomposition `exists_hilbertBasis_pos_eigenvalues`, fractional powers `spectralOpPow` ($T^s$), spectral spaces `spectralSpaceSubmodule` / `SpectralSpace` ($A^s$), Theorem 2 `spectralOpPowIsometryEquiv` ($T^s : \mathcal{H} \simeq_{\mathrm{li}} A^s$), infinite-dimensional obstructions (`not_isClosed_spectralSpaceSubmodule`, `not_spectral_pe_of_bounded`, `exists_norm_lt_spectralSpaceNorm`) |
| [`Papers.arxiv_2209_03804.SpectralConvergence`](Papers/arxiv_2209_03804/SpectralConvergence.lean) | Sec. 3.4 convergence repairs | Repair A (`spectralCutoffSubspace` norm equivalence, tail estimate, Galerkin rate); Repair B (`HasOperatorPE`, $O(m^{-1/2})$ convergence in `norm_optRegressor_sub_le_of_hasOperatorPE` / `_one`, full-space density convergence `tendsto_norm_optRegressor_sub_zero`, periodic witness `hasOperatorPE_of_periodic`) |
| [`Papers.arxiv_2209_03804.ApproximationMethods`](Papers/arxiv_2209_03804/ApproximationMethods.lean) | Sec. 3.2.3 (`alg:approx1`), Sec. 3.2.4 (`alg:approx2`), Sec. 3.3 (`eq:standardApprox`), Sec. 4 (`eq:powerFunction`, `eq:powerBound`, `fig:kinematicFigure`) | `method1Matrix` & `quadApproxMatrix` equivalence/uniqueness, `Method2IntegralSol` ↔ `Method2ODESol` FTC equivalence + Lyapunov energy nonincrease, `discreteEmpiricalRisk` ($M\gamma$ correspondence), square-root `powerFunction_eq_sqrt` & $L^2$ source bound, Matérn-$3/2$ kernel `maternThreeHalvesRKHS` vs. `not_posSemidef_maternPrintedKernel`, `lorenzObservable`, sagittal kinematics `sagittalAnklePos` / `sagittalAnkleB2Coord` |
| [`Papers.arxiv_2209_03804.LorenzSystem`](Papers/arxiv_2209_03804/LorenzSystem.lean) | Sec. 4 (`sec:examples` L764–812) | Standard Lorenz field `lorenzField` (and `lorenzFieldPrinted`), Lyapunov function `lorenzLyapunov`, compact ellipsoid `lorenzOmega`, dilated invariant set `lorenzOmegaDilated`, global forward existence/uniqueness, `lorenzOmegaLimit`, and `tendsto_infDist_lorenzOmegaLimit` |
| [`Papers.arxiv_2209_03804.JointWitnesses`](Papers/arxiv_2209_03804/JointWitnesses.lean) | Non-vacuity across all main hypotheses | `witness_lorenz_matern_joint_regression` (Lorenz + Matérn-$3/2$), `witness_l2_spectralSpaces_and_repairA` ($\ell^2(\mathbb{N})$ spectral spaces), `witness_periodic_pe_and_repairB` (2-periodic orbit exciting a 2D nodal subspace and an infinite-dimensional $T_S$-PE RKHS) |
| [`Papers.arxiv_2209_03804.ErrataCounterexamples`](Papers/arxiv_2209_03804/ErrataCounterexamples.lean) | Compiling formalization notes disproofs & witnesses | Two-point `Bool` RKHS `TwoPtRKHS`, Formalization notes 1–7 disproofs and witnesses (`## Formalization Notes`) |

## Canonical Upstream Reuse

The formalization builds directly on canonical shared carriers across `Mathlib`, `TauCeti`, and `PaperLib`, including `RKHS` (`Mathlib.Analysis.InnerProductSpace.Reproducing`), `RKHS.PullbackSpace` / `RKHS.RestrictSpace` (`PaperLib.Analysis.PositiveDefinite.Aronszajn`), `RKHS.sampleGramMatrix` / `RKHS.kernelLinComb` (`PaperLib.Analysis.PositiveDefinite.MercerSequence`), `RKHS.nodalSubspace` / `RKHS.powerFunction` (`PaperLib.NumericalAnalysis.Approximation.Kernel`), `Real.MaternRKHS` / `Real.maternKernel` (`PaperLib.Analysis.Fourier.MaternSobolev`, `PaperLib.Analysis.Fourier.MaternKernel`), `IsCoercive` / `galerkinSolution` (`PaperLib.NumericalAnalysis.FiniteElement.Galerkin`), `TauCeti.OperatorIdealFamily.traceClass` / `TauCeti.traceClassTraceCLM` (`TauCeti.Analysis.OperatorIdeal.*`, `PaperLib.Analysis.OperatorIdeal.NuclearTraceClass`), `HilbertBasis.InSpectralSpace` / `spectralPow` (`PaperLib.Analysis.InnerProductSpace.SpectralScale`, `TauCeti.Analysis.InnerProductSpace.Spectrum`), and `ODE.IsGlobalForwardODESol` (`PaperLib.Analysis.ODE.*`).

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2209_03804'
lake exe axioms --module 'Papers.arxiv_2209_03804'
```

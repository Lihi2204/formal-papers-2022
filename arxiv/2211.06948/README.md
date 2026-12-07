# On the convergence of the continuous version of the Moudafi's viscosity approximation method

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ramzi May's paper studying the continuous-time viscosity approximation dynamical system

$$x'(t) + x(t) = \theta(t) f(x(t)) + (1 - \theta(t)) T(x(t)), \qquad x(0) = x_0 \in C,$$

in a real Hilbert space $\mathcal{H}$, where $C \subseteq \mathcal{H}$ is a nonempty closed convex set, $T : C \to C$ is a nonexpansive self-map with $\mathrm{Fix}_C(T) \neq \emptyset$, $f : C \to C$ is an $\alpha$-contraction ($\alpha \in [0, 1)$), and $\theta : [0, \infty) \to (0, 1]$ is a time-dependent damping weight.

## Source & Attribution

- **Title**: *On the convergence of the continuous version of the Moudafi's viscosity approximation method*
- **Author(s)**: Ramzi May
- **Copyright**: Copyright © 2022 Ramzi May (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06948 (`arXiv:2211.06948v2`, staged source `main.tex` dated September 27, 2023); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Paper-to-Module Correspondence

This formalization covers all definitions, preliminary lemmas, propositions, and main theorems of the staged source (`main.tex`, `arXiv:2211.06948v2`, dated September 27, 2023) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. All declarations live inside `namespace Papers.arxiv_2211_06948`.

| Paper Reference | Mathematical Content | Lean 4 Module & Key Declarations |
| :--- | :--- | :--- |
| Section 1 & 3, `(VP)` | Unique solution $q^* \in \mathrm{Fix}_C(T)$ to $\langle f(q^*) - q^*, z - q^* \rangle \le 0$ | [`ConvexPrelims.lean`](Papers/arxiv_2211_06948/ConvexPrelims.lean): `IsViscosityVPSol`, `isViscosityVPSol_iff_isVariationalInequalitySol`, `existsUnique_isViscosityVPSol`, `viscosityVPSol` |
| Section 2, Lemma 2.1 | Metric projection $P_K$ characterization and nonexpansiveness | [`ConvexPrelims.lean`](Papers/arxiv_2211_06948/ConvexPrelims.lean): `metricProj`, `existsUnique_mem_forall_norm_sub_le`, `inner_metricProj_sub_le_zero`, `eq_metricProj_iff_inner_sub_le_zero`, `existsUnique_mem_forall_inner_sub_le_zero`, `norm_metricProj_sub_le` |
| Section 2, Lemma 2.2 | Closedness and convexity of $\mathrm{Fix}_K(A)$ | [`ConvexPrelims.lean`](Papers/arxiv_2211_06948/ConvexPrelims.lean): `fixedPointsOn`, `isClosed_fixedPointsOn`, `convex_fixedPointsOn`, `isClosed_and_convex_fixedPointsOn` |
| Section 2, Lemma 2.3 | Browder demiclosedness principle for $I - A$ | [`ConvexPrelims.lean`](Papers/arxiv_2211_06948/ConvexPrelims.lean): `mem_fixedPointsOn_of_tendsto_toWeakSpace` |
| Section 2, Lemma 2.4 | Square-root Grönwall differential inequality on $[0, \infty)$ | [`IntegralPrelims.lean`](Papers/arxiv_2211_06948/IntegralPrelims.lean): `sqrt_le_exp_neg_integral_of_ae_deriv_le_locallyIntegrable`, `sqrt_le_exp_neg_integral_of_ae_deriv_le` |
| Section 2, Lemma 2.5 | Normalized weighted Bochner integral average in $K$ | [`IntegralPrelims.lean`](Papers/arxiv_2211_06948/IntegralPrelims.lean): `inv_integral_smul_integral_mem` |
| Section 3 & 4, Damped integral limit | Vanishing of $e^{-\gamma \Theta(t)} \int_0^t e^{\gamma \Theta(s)} g(s) \, ds$ | [`IntegralPrelims.lean`](Papers/arxiv_2211_06948/IntegralPrelims.lean): `continuousOn_Ici_of_forall_ac`, `continuousOn_integral_zero_Ici`, `tendsto_exp_neg_mul_integral_zero` |
| Section 3, Def. 3.1 | Global $C^1$ trajectories of `(CDS)` in $C$ | [`Trajectories.lean`](Papers/arxiv_2211_06948/Trajectories.lean): `IsCDSTrajectory`, `viscRhs`, `norm_viscRhs_sub_le`, `exists_and_eqOn_global_projected_ode` |
| Section 3, Theorem 3.1 (, Step 1) | Global existence and uniqueness of `(CDS)` trajectories on $[0, \infty)$ | [`Existence.lean`](Papers/arxiv_2211_06948/Existence.lean): `exists_and_eqOn_isCDSTrajectory`, `cdsTrajectory`, `isCDSTrajectory_cdsTrajectory`, `eqOn_cdsTrajectory_of_isCDSTrajectory` |
| Section 3, Theorem 3.1 (, Steps 2–3) | Boundedness, velocity bound, $x'(t) \to 0$, and residual bound | [`ConvergenceBounds.lean`](Papers/arxiv_2211_06948/ConvergenceBounds.lean): `norm_cdsTrajectory_sub_viscosityVPSol_le`, `exists_bound_cdsTrajectory_and_images`, `norm_derivWithin_cdsTrajectory_le`, `tendsto_derivWithin_cdsTrajectory_zero`, `norm_cdsTrajectory_sub_apply_le` |
| Section 3, Theorem 3.1 (, Steps 4–5) | Asymptotic regularity, weak cluster-point inequality, and strong convergence $x(t) \to q^*$ | [`Convergence.lean`](Papers/arxiv_2211_06948/Convergence.lean): `tendsto_cdsTrajectory_sub_apply_zero`, `limsup_inner_viscosityVPSol_cdsTrajectory_le_zero`, `tendsto_cdsTrajectory_viscosityVPSol`, `exists_and_eqOn_and_tendsto_isCDSTrajectory` |
| Section 4, Theorem 4.1 | Global existence, uniqueness, and strong convergence $y(t) \to q^*$ of perturbed system `(PCDS)` | [`Trajectories.lean`](Papers/arxiv_2211_06948/Trajectories.lean), [`Existence.lean`](Papers/arxiv_2211_06948/Existence.lean), [`Stability.lean`](Papers/arxiv_2211_06948/Stability.lean): `IsPCDSTrajectory`, `exists_and_eqOn_isPCDSTrajectory`, `pcdsTrajectory`, `norm_cdsTrajectory_sub_pcdsTrajectory_le`, `tendsto_pcdsTrajectory_viscosityVPSol`, `exists_and_eqOn_and_tendsto_isPCDSTrajectory` |
| Section 4, Theorem 4.2 (, , –) | Polynomial weight integrals, decay kernel bounds, rate $\|x(t) - T(x(t))\| \le C_\nu / (1 + t)^\nu$, and concrete witnesses | [`RateKernel.lean`](Papers/arxiv_2211_06948/RateKernel.lean), [`ConvergenceRate.lean`](Papers/arxiv_2211_06948/ConvergenceRate.lean): `theta_rpow_continuousOn`, `theta_rpow_hasDerivAt`, `integral_theta_one_eq`, `integral_theta_rpow_ne_one_eq`, `case2_rate_estimates`, `norm_sub_apply_le_of_theta_div_rpow`, `concrete_viscosity_example_converges`, `concrete_viscosity_stability_and_rate_witness` |

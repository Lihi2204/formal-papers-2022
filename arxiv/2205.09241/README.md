# Neural ODE Control for Trajectory Approximation of Continuity Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Karthik Elamvazhuthi, Bahman Gharesifard,
Andrea Bertozzi, and Stanley Osher, *Neural ODE Control for Trajectory Approximation of
Continuity Equation* (`arXiv:2205.09241v1`, `root.tex`, lines
1–554).

## Formalization Notes

Scope: compiled text of `root.tex` (`arXiv:2205.09241v1`,
lines 1–554; stops strictly at `\end{document}`, excluding commented draft blocks).

1. **Proposition 4.4 (`root.tex`, line 351 — time horizon in ball invariance):**
   - *Source statement*: Assumes $\mathrm{supp}\,\mu_0 \subset B_r(0)$,
     $|V_t(x)| < C$ for all $(t, x) \in [0, T] \times B_{R+r}(0)$, and $T < \frac{R+r}{C}$, and
     concludes that the weak solution satisfies $\mathrm{supp}\,\mu_t \subset B_{R+r}(0)$ for all
     $t \in [0, T]$.
   - *Statement discrepancy*: Starting from a point $x_0$ with $|x_0| = r$, a trajectory moving
     with speed $< C$ over $[0, T]$ can reach $|X_t(x_0)|$ arbitrarily close to $r + C T$, which
     is guaranteed to remain in $B_{R+r}(0)$ only when $r + C T \le R + r$, i.e.,
     $T \le \frac{R}{C}$ (rather than $T < \frac{R+r}{C}$).
   - *Lean counterexample*: `prop_propsu_counterexample` in
     [`ContinuityRegularity.lean`](Papers/arxiv_2205_09241/ContinuityRegularity.lean) constructs an explicit counterexample
     in $d = 1$ satisfying `IsCaratheodoryUniformLip V T`, `HasCompactSupportMeasure μ₀`, and
     `IsUniformlyBoundedOn V T`, with $r = 1$, $R = 1$, $C = 1$, $T = 3/2 < 2 = (R + r)/C$,
     $\mu_0 = \delta_1$ ($\mathrm{supp}\,\mu_0 = \{1\} \subseteq [-1, 1]$), and constant velocity
     $V_t(x) \equiv 3/4$ ($|V_t(x)| = 3/4 < 1$). The unique weak solution is
     $\mu_t = \delta_{1 + 3t/4}$, whose support at $t = 3/2$ is $\{17/8\} \not\subseteq [-2, 2]$.
   - *Amended statement*: `existsUnique_isContinuityEquation_of_caratheodory` in
     [`ContinuityRegularity.lean`](Papers/arxiv_2205_09241/ContinuityRegularity.lean) assumes only
     `IsCaratheodoryUniformLip V T`, $\mathrm{supp}\,\mu_0 \subseteq \overline{B_r(0)}$, and the
     local bound $\|V_t(x)\| < C$ on $[0, T] \times \overline{B_{R+r}(0)}$ under the sharp horizon
     condition $T \le \frac{R}{C}$, constructing the Carathéodory flow $X$, weak solution $\mu_t =
     (X_t)_\# \mu_0$, unconditional $W_2$ uniqueness over all weak solutions, and
     $\mathrm{supp}\,\mu_t \subseteq \overline{B_{R+r}(0)}$ for all $t \in [0, T]$.

2. **Section 2 prose typo (`root.tex`, line 193 — dimension of $W(t)$):**
   - *Formalization note*: Line 193 writes $W : [0, T] \to \mathbb{R}^d$, whereas the neural ODE
     equation (line 190) and the definition of $\mathcal{F}_d$ in Section 3
     (line 285) both take $W(t) \in \mathbb{R}^{d \times d}$ so that $W(t) x + \theta(t)$ is
     well-formed in $\mathbb{R}^d$. Consistent with the neural ODE equation and $\mathcal{F}_d$,
     the formalization models $W(t)$ as `Matrix (Fin d) (Fin d) ℝ` in
     [`Defs.lean`](Papers/arxiv_2205_09241/Defs.lean).

## Source & Attribution

- **Title**: *Neural ODE Control for Trajectory Approximation of Continuity Equation*
- **Author(s)**: Karthik Elamvazhuthi, Bahman Gharesifard, Andrea Bertozzi, Stanley Osher
- **Copyright**: Copyright © 2022 Karthik Elamvazhuthi, Bahman Gharesifard, Andrea Bertozzi, Stanley Osher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.09241 (`arXiv:2205.09241v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, assumption, lemma, proposition, theorem, and corollary from Sections
2–4 and Appendix A of `arXiv:2205.09241v1` (`root.tex`, lines
1–554, stopping at `\end{document}`) is proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Proposition 4.4 is proved
under the sharp horizon condition $T \le R/C$ together with an explicit compiling counterexample
to the paper's stated $T < (R + r)/C$ condition (see `## Formalization Notes`).

## Main Results & Module Overview

All declarations live in `namespace Papers.arxiv_2205_09241` and are stated on `EuclideanSpace ℝ (Fin d)`, `Matrix (Fin d) (Fin d) ℝ`, `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))`, and `TauCeti.IsContinuityEquation`.

| Module | Paper Coverage | Main Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2205_09241/Defs.lean) | Sections 2–3 (logistic & ReLU activations, neural ODE, continuity equation, Assumptions 3.1 & 3.2) | `coordMap`, `IsSigmoidal`, `logisticActivation`, `reluActivation`, `neuralODEField`, `PiecewiseConstantControls`, `IsCaratheodoryUniformLip`, `IsAdmissibleActivation`, `exists_mem_singleLayerVectorSet_norm_lt`, `measurable_uncurry_ite_Icc_of_isCaratheodoryUniformLip`, `IsWeakContinuitySolution` |
| [`WeakConvergence.lean`](Papers/arxiv_2205_09241/WeakConvergence.lean) | Appendix A Lemma A.1 (piecewise time-average weak convergence) and Section 4 Lemma 4.7 (oscillating control weak convergence) | `piecewiseTimeAvg`, `tendsto_weak_piecewiseTimeAvg`, `oscillatingControls`, `tendsto_weak_oscillatingControlField` |
| [`CaratheodoryFlow.lean`](Papers/arxiv_2205_09241/CaratheodoryFlow.lean) | Section 4 bounded Carathéodory ODE flow and continuity-equation well-posedness | `caratheodoryFlow`, `caratheodoryMeasureCurve`, `isWeakContinuitySolution_caratheodoryMeasureCurve`, `eq_caratheodoryMeasureCurve_of_isWeakContinuitySolution` |
| [`CaratheodoryLinearGrowth.lean`](Papers/arxiv_2205_09241/CaratheodoryLinearGrowth.lean) | Section 4 radial clamping, linear-growth Carathéodory flows, and unconditional $W_2$ uniqueness | `projBall`, `radiallyClampedVecField`, `caratheodoryLinearGrowthFlow`, `caratheodoryLinearGrowthMeasureCurve`, `eq_caratheodoryLinearGrowthMeasureCurve_of_isWeakContinuitySolution` |
| [`ContinuityRegularity.lean`](Papers/arxiv_2205_09241/ContinuityRegularity.lean) | Lemma 4.3, Proposition 4.4, Pogodaev Lemma 2.8 | `wassersteinDist_le_of_isContinuityEquation`, `prop_propsu_counterexample`, `existsUnique_isContinuityEquation_of_caratheodory`, `tendsto_sup_wassersteinDist_of_tendsto_weak_l1` |
| [`CubeKnotheRosenblatt.lean`](Papers/arxiv_2205_09241/CubeKnotheRosenblatt.lean) | Auxiliary smooth density approximation and Knothe–Rosenblatt transport on $(0,1)^d$ | `exists_smooth_density_l1_approx`, `wasserstein_dist_map_le_of_l1`, `CubeDensity`, `IsCubeTriangularDiff`, `exists_cube_knotheRosenblatt` |
| [`SmoothTransport.lean`](Papers/arxiv_2205_09241/SmoothTransport.lean) | Duprez–Morancey–Rossi (2019, Prop. 3.1) smooth-flow $W_2$ controllability | `exists_smooth_vectorField_transport_wasserstein_le` |
| [`PartitionConcat.lean`](Papers/arxiv_2205_09241/PartitionConcat.lean) | Partition cells and piecewise-constant control concatenation | `partitionCell`, `piecewiseFromPartition`, `measurable_uncurry_piecewiseFromPartition`, `isPiecewiseConstantOn_concat` |
| [`TrajectoryApprox.lean`](Papers/arxiv_2205_09241/TrajectoryApprox.lean) | Propositions 4.5 and 4.6 with unconditional uniqueness | `piecewiseTimeAvgVF`, `tendsto_piecewiseTimeAvg_wasserstein`, `exists_piecewiseConstant_vecField_wasserstein_lt`, `exists_singleLayerVectorSet_piecewiseConstant_wasserstein_lt`, `tendsto_singleLayerVectorSet_piecewiseConstant_wasserstein` |
| [`NeuralODEApprox.lean`](Papers/arxiv_2205_09241/NeuralODEApprox.lean) | Proposition 4.8, Theorem 4.1, Corollary 4.2 with unconditional uniqueness, plus unconditional 2D logistic admissibility and non-vacuity witnesses via Cybenko's UAT | `tendsto_oscillating_neuralODE_wasserstein`, `exists_oscillating_neuralODE_wasserstein_lt`, `neuralODE_trajectory_approx`, `neuralODE_approx_controllable`, `isAdmissibleActivation_logisticActivation`, `nonvacuity_neuralODE_logistic_2d`, `nonvacuity_neuralODE_approx_controllable_2d` |
| [`../arxiv-2205.09241.lean`](Papers/arxiv_2205_09241/) | Root export module | Re-exports all paper submodules under `Papers.arxiv_2205_09241` |

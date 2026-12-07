# Mean-Field Type Discrete Stochastic Linear Quadratic Optimal Control Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arzu Ahmadova and Nazim I. Mahmudov,
*"Mean-field type discrete stochastic linear quadratic optimal control problems"*
(`arXiv:2210.01804v1`, submitted October 3, 2022, https://arxiv.org/abs/2210.01804).

## Scope

This package formalizes all sections (Sections 1–3) of `arXiv:2210.01804v1` over standard Mathlib
measure-theoretic probability spaces, discrete-time filtrations, conditional expectations, and real
matrix / Euclidean-space linear algebra:

- **Section 2 — Mathematical Preliminaries (`Setting.lean`)**:
  - Real symmetric bilinear and quadratic forms `symmBilinForm` and `symmQuadForm` on
    `EuclideanSpace ℝ (Fin n)`, uniform discrete time grid `timeGrid` ($t_k = t_0 + k h$,
    $k = 0, \ldots, N + 1$), and increment operator `noiseIncrement`
    ($w_h(t_k) = w(t_{k+1}) - w(t_k)$).
  - Setting 1: generated filtration `generatedFiltration` ($\mathfrak{F}_0 = \bot$,
    $\mathfrak{F}_k = \sigma\{w(t_1), \ldots, w(t_k)\}$), future increment $\sigma$-field
    `futureSigmaField` ($\widehat{\mathfrak{F}}_k = \sigma\{w_h(t_{k+1}), \ldots, w_h(t_N)\}$),
    mutual independence `indep_generatedFiltration_futureSigmaField` of $\mathfrak{F}_k$ and
    $\widehat{\mathfrak{F}}_k$, coordinate independence `IsCoordIndepNoise` `(wi)`, and
    martingale-difference / conditional-moment hypothesis `IsMartingaleDiffNoise` `(wii)`, together
    with the covariance identity `covariance_of_coordIndep_and_condMoments`
    ($\mathbf{E}[w_h^m(t_k) w_h^l(t_k)] = (t_{k+1} - t_k)\delta_{ml}$).
  - Control perturbation operator `controlPerturbation` ($\Delta f(t_k, v)$), predictability
    `IsPredictable`, and square-integrable adapted spaces `InFilteredL2`
    ($L^2(\Omega, \mathfrak{F}_k, \mathbb{R}^n)$).
- **Section 3 — Problem Formulation, Riccati Synthesis, and Adjoint Equivalence
  (`Setting.lean`, `Riccati.lean`, `Optimality.lean`, `Adjoint.lean`, `Decoupling.lean`)**:
  - Linear mean-field stochastic difference equation `stateTrajectory` (equation (1)), admissibility
    `IsAdmissibleControl`, quadratic cost functional `costFunctional` (equation (2)), extended
    mean-field cost functional `extendedCostFunctional` (retaining $\overline{Q}_N$ and
    $\overline{R}_k$), weighting positivity condition `AssumptionJ`, and global optimality
    predicates `IsOptimalControl` and `IsExtendedOptimalControl` for Problem `(MF-LQ)` (including
    the infimum characterization `IsOptimalControl.cost_eq_sInf`).
  - Coupled backward fluctuation and mean Riccati difference equations `fluctRiccati` ($P_k$) and
    `stdMeanRiccati` / `meanRiccati` ($\Pi_k$), positive semidefiniteness $P_k \ge 0$ and
    $\Pi_k \ge 0$ (`posSemidef_fluctRiccati`, `posSemidef_stdMeanRiccati`,
    `posSemidef_meanRiccati`), strict positive definiteness and invertibility (`IsUnit`) of the
    control Hessians $W_k > 0$ and $\overline{W}_k > 0$ (`posDef_fluctHessian`,
    `posDef_stdMeanHessian`, `posDef_meanHessian`), and single-step completion of squares
    `twoWeight_completion_of_squares`.
  - Exact telescoping completion-of-squares cost identity `costFunctional_eq_stdMeanRiccati_add_sq`
    (and `extendedCostFunctional_eq_riccati_add_sq`), global optimality
    `isOptimalControl_stdOptimalFeedbackControl` of the state-and-mean feedback law
    `stdOptimalFeedbackControl`, optimal value identity `costFunctional_stdOptimalFeedbackControl`
    ($J(\widehat{u}) = \xi^{\intercal} \Pi_0 \xi$), necessary and sufficient almost-everywhere
    uniqueness `isOptimalControl_iff_ae_eq_stdOptimalFeedbackControl` and
    `existsUnique_ae_optimalControl_mfLQ`, and classical non-mean-field reduction
    `stdOptimalFeedbackControl_classical_eq` ($\overline{A}_k = \overline{C}_k = \overline{Q}_k = 0$).
  - Backward stochastic adjoint process `adjointProcess`, Hamiltonian control gradient
    `hamiltonianGrad`, stationarity predicate `IsHamiltonianStationary`, exact variational identity
    `costFunctional_sub_eq_hamiltonianGrad_add`, necessary and sufficient maximum-principle
    equivalence `isOptimalControl_iff_isHamiltonianStationary`, Riccati decoupling representation
    `adjointProcess_stdOptimal_ae_eq`
    ($p_k =^{\mathrm{a.e.}} -P_k(\widehat{x}_k - \mathbf{E}\widehat{x}_k) - \Pi_k \mathbf{E}\widehat{x}_k$),
    and Remark 3 method equivalence `remark3_hamiltonian_riccati_equivalence`.
- **Concrete Realizations, Non-Vacuity, and Counterexamples (`Counterexamples.lean`)**:
  - Complete finite product Rademacher probability space `RademacherGrid` /
    `rademacherGridMeasure` and $d$-dimensional random walk `gridWalk` realizing all axioms of
    Setting 1 simultaneously.
  - Multi-step two-dimensional non-vacuity theorem `setting1_and_repaired_theorem2_joint_nonvacuity`
    with genuinely indefinite $\overline{Q}_k, \overline{R}_k$ satisfying `AssumptionJ`.
  - Four compiled counterexamples on the shared `costFunctional` and `IsOptimalControl` definitions
    isolating each misstatement in the printed Riccati recursion and feedback gain.

## Module Map

| Module | Contents | Source Reference |
| --- | --- | --- |
| `Papers/arxiv_2210_01804.lean` | Umbrella module re-exporting all submodules | Sections 1–3 |
| `Papers/arxiv_2210_01804/Setting.lean` | Setting 1, filtrations, `(wi)`–`(wii)`, state dynamics (1), cost (2), Assumption `(J)`, Problem `(MF-LQ)` | Section 2, Section 3 (`main.tex:60–131`) |
| `Papers/arxiv_2210_01804/Riccati.lean` | Two-weight Riccati operator, completion of squares, coupled $(P_k, \Pi_k)$, Hessians, gains, and literal (3) | Section 3 (`main.tex:134–160`) |
| `Papers/arxiv_2210_01804/Optimality.lean` | Telescoping cost identity, optimal state-and-mean feedback synthesis, global optimality, and a.e. uniqueness | Theorem 2 (`main.tex:134–160`) |
| `Papers/arxiv_2210_01804/Adjoint.lean` | Backward stochastic adjoint process, Hamiltonian gradient, variational identity, and stationarity equivalence | Proof of Theorem 2, Remark 3 (`main.tex:162–356`) |
| `Papers/arxiv_2210_01804/Decoupling.lean` | Coupled Riccati decoupling of the optimal adjoint process and Remark 3 Hamiltonian–Riccati equivalence | Proof of Theorem 2, Remark 3 (`main.tex:162–356`) |
| `Papers/arxiv_2210_01804/Counterexamples.lean` | Complete Rademacher grid space, 2D indefinite-weight non-vacuity witness, and 4 compiled counterexamples | Setting 1, Theorem 2 (`main.tex:66–160`) |

## Source & Attribution

- **Original Work**: *"Mean-field type discrete stochastic linear quadratic optimal control
  problems"*, by **Arzu Ahmadova** and **Nazim I. Mahmudov** (`arXiv:2210.01804v1`,
  https://arxiv.org/abs/2210.01804).
- **Original Copyright & License**: Copyright © 2022 Arzu Ahmadova, Nazim I. Mahmudov. Distributed
  under the Creative Commons Attribution 4.0 International License (**CC BY 4.0**,
  https://creativecommons.org/licenses/by/4.0/, full legal code at
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the original work is provided
  "as-is" and "as-available", without representations or warranties of any kind, whether express,
  implied, statutory, or otherwise.
- **Modifications & Adaptation Notice**: This Lean 4 package (`Papers/arxiv_2210_01804/`) is an
  AI-generated adapted work that translates and formalizes the paper's definitions, assumptions,
  theorems, proofs, and repaired Riccati synthesis in Lean 4 over Mathlib, licensed under the
  Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0). The original authors
  were not contacted (`not-contacted`), and no endorsement by the original authors is implied.

## Formalization Notes

During formalization, four mathematical discrepancies in Section 3 of `main.tex` were identified,
isolated via machine-checked counterexamples on the shared `costFunctional` and `IsOptimalControl`
definitions in `Counterexamples.lean`, and resolved via sharp repaired theorems in `Riccati.lean`,
`Optimality.lean`, `Adjoint.lean`, and `Decoupling.lean`.

### Matrix Dimensions in Section 3 Prose

In `main.tex:103-104`, the prose lists $A_k, B_k \in \mathbb{R}^{n \times n}$ and $C_k, D_k \in
\mathbb{R}^{n \times r}$. Because the state vector satisfies $x_k \in \mathbb{R}^n$ and the control
vector satisfies $u_k \in \mathbb{R}^r$ in equation (1) (`main.tex:96-98`), and because equation
(3) (`main.tex:149-151`) forms $B_k^{\intercal} P_{k+1} B_k + D_k^{\intercal} P_{k+1} D_k$
added to $R_k \in S^r$ and $C_k^{\intercal} P_{k+1} C_k$ added to $Q_k \in S^n$, the dimensions of
$B_k$ and $C_k$ are transposed in that sentence: the consistent dimensions used throughout the
formalization are $A_k, \overline{A}_k, C_k, \overline{C}_k \in \mathbb{R}^{n \times n}$ and
$B_k, D_k \in \mathbb{R}^{n \times r}$.

### Sign Error in the Backward Riccati Difference Equation

Equation (3) (`main.tex:145-151`) prints a `+` sign before the quadratic feedback
term $H_k^{\intercal} W_k^{-1} H_k$:
$$P_k = Q_k + A_k^{\intercal} P_{k+1} A_k + C_k^{\intercal} P_{k+1} C_k +
H_k^{\intercal} W_k^{-1} H_k.$$
In the backward induction proof (`main.tex:257`), the minus sign in $p_N = -Q_N x_N$ is dropped
when substituting $u_{N-1} = L_N x_{N-1}$ with $L_N = -W_N^{-1} H_N$, reversing the Schur-complement
sign. Even in the deterministic classical case ($N = 2, n = r = d = 1, h = 1, \overline{A}_k =
\overline{C}_k = \overline{Q}_k = 0$), `counterexample_riccati_plus_sign_suboptimal` proves that
the literal sequence `paperLiteralRiccati` / `paperLiteralControl` yields $u_0^{\mathrm{lit}} =
-3/5$ instead of the unique optimal control $\widehat{u}_0 = -1/3$ and is strictly suboptimal. The
repaired operator `twoWeightRiccatiStep` restores the `-` sign before $H_k^{\intercal} W_k^{-1}
H_k$.

### Coupled Mean-State Riccati Recursion and State-and-Mean Feedback Law

Theorem 2 (`main.tex:134-160`) states a pure linear state feedback law $\widehat{u}_k =
-W_k^{-1} H_k x_k$ driven by a single Riccati recursion $P_k$ in which $\overline{A}_k,
\overline{C}_k, \overline{Q}_k$ do not appear. In the proof (`main.tex:233-236, 260`), expectations
$\mathbf{E}x_k$ and conditional expectations $\mathbf{E}[\,\cdot \mid \mathfrak{F}_k]$ are collapsed
into non-mean-field expressions. Because `costFunctional` and `stateTrajectory` couple the state
fluctuation $x_k - \mathbf{E}x_k$ and the mean state $\mathbf{E}x_k$ with distinct coefficients,
global optimality requires the coupled backward Riccati pair $(P_k, \Pi_k)$ (`fluctRiccati` and
`stdMeanRiccati`, or `meanRiccati` when $\overline{Q}_N, \overline{R}_k$ are included) and the
orthogonal state-and-mean feedback law (`stdOptimalFeedbackControl` / `optimalFeedbackControl`):
$$\widehat{u}_k = -W_k^{-1} H_k (\widehat{x}_k - \mathbf{E}\widehat{x}_k) -
\overline{W}_k^{-1} \overline{H}_k \mathbf{E}\widehat{x}_k.$$
In `Counterexamples.lean`, `counterexample_omitted_mean_field_drift_diffusion_suboptimal` refutes
pure state feedback without $\overline{A}_k, \overline{C}_k$ already at $N = 1$, and
`counterexample_omitted_coupled_riccati_mean_weight_suboptimal` proves that even when
$\overline{A}_k = \overline{C}_k = 0$ and the `-` sign in $P_k$ is repaired, omitting $\Pi_k$ when
$\overline{Q}_k \neq 0$ (`singleRiccatiControl`) remains strictly suboptimal at $N = 2$. Conversely,
`stdOptimalFeedbackControl_classical_eq` proves that when $\overline{A}_k = \overline{C}_k =
\overline{Q}_k = 0$, $\Pi_k = P_k$ and the optimal law reduces to $\widehat{u}_k = -W_k^{-1} H_k
\widehat{x}_k$.

### Step-Variance Factor in Diffusion Terms

Setting 1 (`main.tex:71, 80`) specifies step size $h > 0$ with conditional second moment
$\mathbf{E}\{(w_h^j(t_k))^2 \mid \mathfrak{F}_k\} = h$, whereas Section 3 (`main.tex:138-151`)
implicitly specializes the diffusion quadratic forms to $h = 1$. Retaining the explicit factor
$h \ge 0$ in $W_k, H_k, \overline{W}_k, \overline{H}_k, P_k, \Pi_k$ covers arbitrary $h \ge 0$ (and
specializes directly to $h = 1$), while `counterexample_omitted_step_size_variance_suboptimal`
proves that omitting $h$ at $h = 2$ is strictly suboptimal.

### Adjoint Equation and Riccati Decoupling in the Proof of Theorem 2 and Remark 3

In the proof of Theorem 2 and Remark 3 (`main.tex:162-279`), three notational and indexing
adjustments are made for consistency with equations (1)–(2):

- **Terminal index**: `main.tex:175` initializes the backward adjoint equation at $p_{N+1} =
  -Q_{N+1} x_{N+1} - \overline{Q}_{N+1} \mathbf{E} x_{N+1}$ for $k = 0, \ldots, N$, whereas
  Problem `(MF-LQ)` controls $u_0, \ldots, u_{N-1}$ with terminal state $x_N$ weighted by $Q_N$.
  `Adjoint.lean` aligns the terminal condition to index $N$ ($p_N = -Q_N x_N$, and
  $-Q_N x_N - \overline{Q}_N \mathbf{E} x_N$ in the extended cost) for $k = 0, \ldots, N - 1$.
- **Diffusion matrix notation**: `main.tex:172-174` writes $B_k^j, \overline{B}_k^j$ in the
  adjoint diffusion sums rather than the state-equation diffusion coefficients $C_k, \overline{C}_k$
  from equation (1) (used later in `main.tex:233-236`); `Adjoint.lean` uses $C_k, \overline{C}_k$
  throughout.
- **Coupled Riccati decoupling sign**: `main.tex:257-273` drops the minus sign from
  $p_N = -Q_N x_N$ and writes a single-matrix ansatz $p_N = P_N x_N$. `Decoupling.lean` establishes
  the exact two-matrix decoupling identity
  $p_k =^{\mathrm{a.e.}} -P_k(\widehat{x}_k - \mathbf{E}\widehat{x}_k) - \Pi_k \mathbf{E}\widehat{x}_k$
  (`adjointProcess_stdOptimal_ae_eq`) and proves the full equivalence between global optimality,
  Hamiltonian stationarity, and the coupled Riccati feedback law
  (`remark3_hamiltonian_riccati_equivalence`).

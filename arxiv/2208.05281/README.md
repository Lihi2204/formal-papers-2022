# Lean 4 Formalization of `arXiv:2208.05281`: Optimal Consensus Control Models on the Sphere

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hui Huang and Hansol Park, *Optimal consensus control models on the sphere* (`arXiv:2208.05281`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

Source: Hui Huang and Hansol Park, *Optimal consensus control models on the sphere*, `arXiv:2208.05281` (`optimal_consensus_HuPa.tex`).

All four discrepancies below are repairable issues in the compiled source equations or proof steps. Each has an explicit, zero-`sorry` counterexample formalized on canonical carriers under standard Lean axioms in [`Papers/arxiv_2208_05281/Errata.lean`](Papers/arxiv_2208_05281/Errata.lean), paired with its exact adjusted formulation used in all downstream theorems.

---

### 1. Sign discrepancy in the first-order $L^2$ gradient (Eq. (2.13))

- **Compiled source**: `optimal_consensus_HuPa.tex:332–334` (`arXiv:2208.05281`), Eq. (2.13):
  $$\nabla \tilde{\mathcal{J}} = \frac{2\lambda}{N}\mathbf{u} + [p_j + \langle p_j, x_j \rangle x_j]_{j=1}^N.$$
- **Note**: The compiled expression writes $+ \langle p_j, x_j \rangle x_j$ instead of $- \langle p_j, x_j \rangle x_j$.
- **Mathematical reason & adjusted formulation**: Since the control enters Eq. (2.10) through the tangential projection $u_j - \langle u_j, x_j \rangle x_j$, computing the directional Fréchet derivative of $\tilde{\mathcal{J}}$ pairs $p_j$ with $\delta u_j - \langle \delta u_j, x_j \rangle x_j$, yielding the tangential gradient component $p_j - \langle p_j, x_j \rangle x_j$. This matches the stationarity condition at `optimal_consensus_HuPa.tex:326–330` and the corresponding second-order gradient Eq. (2.9) at lines 290–292.
- **Lean declarations**:
  - Compiled expression: `Papers.arxiv_2208_05281.paperFirstOrderGradErroneous`
  - Counterexample on $\mathbb{S}^0$ ($N = 1, d = 1$): `Papers.arxiv_2208_05281.erratum_gradfirst_sign_counterexample`
  - Corrected expression used in `firstOrderCost_hasDerivAt_perturbation`, `firstOrder_pmp_grad_eq_zero`, and `firstOrderGradOp`: `Papers.arxiv_2208_05281.firstOrderGrad`

---

### 2. Coupling-index and running-cost discrepancies in the first-order adjoint equation (Eq. (2.12))

- **Compiled source**: `optimal_consensus_HuPa.tex:320–324` (`arXiv:2208.05281`), Eq. (2.12):
  $$-\frac{\mathrm{d}}{\mathrm{d}t}p_i^* = \frac{\kappa}{N}\sum_{j=1}^N \bigl(p_j^* - \langle x_i^*, p_i^* \rangle x_j^* - \langle x_j^*, p_j^* \rangle x_j^* - \langle x_i^*, x_j^* \rangle p_j^*\bigr) - \langle u_i^*, x_i^* \rangle p_i^* - \langle x_i^*, p_i^* \rangle u_i^* + \frac{2}{N}(x_i^* - \bar{x}^* \langle x_i^*, \bar{x}^* \rangle).$$
- **Discrepancies**:
  1. **Coupling index**: The final term inside the sum writes $-\langle x_i^*, x_j^* \rangle p_j^*$ in place of $-\langle x_i^*, x_j^* \rangle p_i^*$.
  2. **Running-cost gradient**: The final term writes $+\frac{2}{N}(x_i^* - \bar{x}^* \langle x_i^*, \bar{x}^* \rangle)$ in place of $+\frac{2}{N}(x_i^* - \bar{x}^*)$.
- **Mathematical reason & adjusted formulation**: Linearizing $\frac{\kappa}{N}\sum_{k=1}^N (x_k - \langle x_i, x_k \rangle x_i)$ in Eq. (2.10) with respect to $x$ yields the term $-\frac{\kappa}{N}\sum_{k=1}^N \langle x_i, x_k \rangle y_i$, whose $L^2$-adjoint pairs $(p_i, -\langle x_i, x_k \rangle y_i) = (-\langle x_i, x_k \rangle p_i, y_i)$ with index $p_i^*$ rather than $p_j^*$. Likewise, differentiating the running cost $\frac{1}{N}\sum_{j=1}^N \|x_j - \bar{x}\|^2$ in $\mathbb{R}^{dN}$ produces the Euclidean spatial gradient $\frac{2}{N}(x_i^* - \bar{x}^*)$ with no inner-product projection $\langle x_i^*, \bar{x}^* \rangle$.
- **Lean declarations**:
  - Compiled expression: `Papers.arxiv_2208_05281.paperFirstOrderAdjointNegRHSErroneous`
  - Counterexample on $\mathbb{S}^1$ ($N = 2, d = 2$) isolating the running-cost term: `Papers.arxiv_2208_05281.erratum_adjeqfirst_running_cost_counterexample`
  - Counterexample on $\mathbb{S}^1$ ($N = 2, d = 2$) isolating the coupling index (`p_j` vs `p_i`): `Papers.arxiv_2208_05281.erratum_adjeqfirst_coupling_index_counterexample`
  - Corrected expression used in `IsFirstOrderAdjointSol`, `firstOrder_adjoint_existsUnique`, and `firstOrderCost_hasDerivAt_perturbation`: `Papers.arxiv_2208_05281.firstOrderAdjointNegRHS`

---

### 3. Running-cost discrepancy in the second-order adjoint equation (Eq. (2.8))

- **Compiled source**: `optimal_consensus_HuPa.tex:276–282` (`arXiv:2208.05281`), Eq. (2.8), line 278:
  $$-\frac{\mathrm{d}p_i^*}{\mathrm{d}t} = \dots - \frac{2}{N}(\langle \bar{x}^*, \bar{x}_i^* \rangle \bar{x}^* - x_i^*).$$
- **Note**: In addition to the notation $\bar{x}_i^*$ for $x_i^*$, the running-cost term includes the factor $\langle \bar{x}^*, x_i^* \rangle \bar{x}^* - x_i^*$ instead of $\bar{x}^* - x_i^*$.
- **Mathematical reason & adjusted formulation**: Differentiating $\frac{1}{N}\sum_{j=1}^N \|x_j - \bar{x}\|^2$ in Eq. (2.2) with respect to $x_i$ in $\mathbb{R}^d$ yields $\frac{2}{N}(x_i^* - \bar{x}^*) = -\frac{2}{N}(\bar{x}^* - x_i^*)$ without an inner-product factor $\langle \bar{x}^*, x_i^* \rangle$.
- **Lean declarations**:
  - Compiled expression: `Papers.arxiv_2208_05281.paperSecondOrderAdjointNegPosRHSErroneous`
  - Counterexample on $T\mathbb{S}^1$ ($N = 2, d = 2$): `Papers.arxiv_2208_05281.erratum_secondadj_running_cost_counterexample`
  - Corrected expression used in `IsSecondOrderAdjointSol`, `secondOrder_adjoint_existsUnique`, and `secondOrderCost_hasDerivAt_perturbation`: `Papers.arxiv_2208_05281.secondOrderAdjointNegPosRHS`

---

### 4. Pointwise $L^\infty$ bound for $L^2$ controls in the proof of Theorem 2.2

- **Compiled source**: `optimal_consensus_HuPa.tex:234` (`arXiv:2208.05281`), proof of Theorem 2.2.
- **Note**: Line 234 bounds $\max_{i=1,\dots,N}\|\dot{v}_i^k(t)\| \le C_V^2 + \frac{C_V \gamma}{m} + \frac{2\kappa}{m} + 2M$ via $2\max_{i=1,\dots,N}\|u_i^k(t)\| \le 2M$, where $M = \max_{i\in [N]} \|u_i\|_2$ (line 152) is an $L^2([0, T]; \mathbb{R}^d)$ norm rather than a pointwise $L^\infty$ bound.
- **Mathematical reason & adjusted formulation**: An admissible control in $L^2([0, T]; \mathbb{R}^d)$ need not be essentially bounded on $[0, T]$. However, Theorem 2.2 itself remains completely true as stated: integrating the velocity ODE over $[s, t] \subset [0, T]$ and applying Cauchy–Schwarz gives $\int_s^t \|u_i^k(\tau)\|\,\mathrm{d}\tau \le |t - s|^{1/2} \|u_i^k\|_{L^2}$, yielding uniform $1/2$-Hölder equicontinuity of $\{v_i^k\}$ for the Arzelà–Ascoli compactness step without assuming an $L^\infty$ bound on $u^k$.
- **Lean declarations**:
  - Counterexample on $[0, 1]$ ($N = 1, d = 1$) with $u_0(t) = t^{-1/4} e_0 \in L^2([0, 1]; \mathbb{R}^1)$: `Papers.arxiv_2208_05281.erratum_thmcon_L2_not_pointwise_bounded`
  - Unconditionally repaired proof of Theorem 2.2: `Papers.arxiv_2208_05281.secondOrder_exists_optimal_control`

## Source & Attribution

- **Title**: *Optimal consensus control models on the sphere*
- **Author(s)**: Hui Huang, Hansol Park
- **Copyright**: Copyright © 2022 Hui Huang, Hansol Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.05281 (`arXiv:2208.05281v1`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Notes

- **Verified scope**: All active mathematical models, existence and uniqueness theorems, optimal control existence theorems, Pontryagin Minimum Principle first-order necessary conditions, and Algorithm 1 properties from `optimal_consensus_HuPa.tex` (`arXiv:2208.05281`) are formalized under standard Lean axioms.
- **Documented source repairs (`## Formalization Notes` & `Errata.lean`)**: Four repairable discrepancies in the compiled source equations (Eqs. (2.8), (2.12), (2.13)) and in a proof step of Theorem 2.2 (`optimal_consensus_HuPa.tex:234`) are documented in [Formalization Notes](#formalization-notes), accompanied by explicit standard-Lean-axioms counterexamples in [`Errata.lean`](Papers/arxiv_2208_05281/Errata.lean) and exact repairs used throughout the formalization.
- **Second-order global well-posedness**: In addition to Theorem 2.1 (`secondOrder_existence_uniqueness_and_bounds`), which proves the smallness-regime Bernoulli–Grönwall speed bound Eq. (2.4), [`SecondOrder.lean`](Papers/arxiv_2208_05281/SecondOrder.lean) establishes unconditional global Carathéodory well-posedness and tangent-bundle invariance on `[0, T]` (`secondOrder_existsUnique_global`) for `0 < m`, `0 ≤ γ`, and `0 < T`.
- **Empirical simulations and commented source blocks**: Section 3 numeric simulations (`Figures 1–2`, fourth-order Runge–Kutta experiments with parameters Eq. (3.1)) are empirical visualizations rather than mathematical theorems. The second-order algorithm block (`SecondAlg`, `optimal_consensus_HuPa.tex:396–416`) is `%`-commented out in the source and therefore excluded from active compiled scope.

## Module Map

Root export: [`Papers/arxiv_2208_05281.lean`](Papers/arxiv_2208_05281/) (exports all 13 modules inside `namespace Papers.arxiv_2208_05281`).

| Module | Paper correspondence | Main declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2208_05281/Defs.lean) | Eqs. `(1.1)`–`(1.2)`, `(2.1)`–`(2.2)`, `(2.4)`, `(2.8)`–`(2.13)`, Algorithm 1 | `IsOnSphereConfig`, `IsTangentConfig`, `IsAdmissibleControl`, `uncontrolledFirstOrderRHS`, `uncontrolledSecondOrderVelRHS`, `secondOrderVelRHS`, `IsSecondOrderSol`, `secondOrderCost`, `smallnessLHS`, `velocityBoundConst`, `firstOrderRHS`, `IsFirstOrderSol`, `firstOrderCost`, `firstOrderAdjointNegRHS`, `firstOrderGrad`, `secondOrderAdjointNegPosRHS`, `secondOrderAdjointNegVelRHS`, `secondOrderGrad`, `barzilaiBorweinStep`, `firstOrderBBUpdate` |
| [`WeakL2Compactness.lean`](Papers/arxiv_2208_05281/WeakL2Compactness.lean) | Banach–Alaoglu & Arzelà–Ascoli tools (Section 2) | `exists_subseq_weak_tendsto_L2`, `exists_subseq_tendstoUniformlyOn_of_equicontinuous`, `tendsto_intervalIntegral_sphereProj_of_weak_tendsto`, `tendsto_integral_consensus_cost_of_tendstoUniformlyOn` |
| [`Errata.lean`](Papers/arxiv_2208_05281/Errata.lean) | Compiled Eqs. `(2.8)`, `(2.12)`, `(2.13)`, Theorem 2.2 L234 | `erratum_gradfirst_sign_counterexample`, `erratum_adjeqfirst_running_cost_counterexample`, `erratum_adjeqfirst_coupling_index_counterexample`, `erratum_secondadj_running_cost_counterexample`, `erratum_thmcon_L2_not_pointwise_bounded` |
| [`VariationalTools.lean`](Papers/arxiv_2208_05281/VariationalTools.lean) | Shared Hilbert bridges & Grönwall lemma | `StateVec`, `StateHilbert`, `toHilbert`, `gronwall_of_ac_deriv_bound`, `hasDerivAt_zero_of_ball_sub_le_sq` |
| [`FirstOrder.lean`](Papers/arxiv_2208_05281/FirstOrder.lean) | Theorems 2.3 & 2.4 (Section 2.2) | `firstOrder_existsUnique_global`, `firstOrder_exists_optimal_control` |
| [`SecondOrder.lean`](Papers/arxiv_2208_05281/SecondOrder.lean) | Eqs. `(2.1)`, `(2.3)`, `(2.5)` (Section 2.1) | `secondOrder_existsUnique_global` |
| [`SecondOrderOptimal.lean`](Papers/arxiv_2208_05281/SecondOrderOptimal.lean) | Theorems 2.1 & 2.2, Eqs. `(2.3)`–`(2.4)` | `secondOrder_existence_uniqueness_and_bounds`, `secondOrder_exists_optimal_control`, `secondOrder_nonvacuity_witness` |
| [`FirstOrderAdjoint.lean`](Papers/arxiv_2208_05281/FirstOrderAdjoint.lean) | Corrected Eq. `(2.12)` | `firstOrderLinMap`, `firstOrderLinCLM`, `adjoint_firstOrderLinCLM_apply`, `IsFirstOrderAdjointSol`, `firstOrder_adjoint_existsUnique` |
| [`SecondOrderAdjoint.lean`](Papers/arxiv_2208_05281/SecondOrderAdjoint.lean) | Corrected Eq. `(2.8)` | `PhaseHilbert`, `toPhase`, `secondOrderLinVelMap`, `secondOrderLinCLM`, `adjoint_secondOrderLinCLM_apply`, `IsSecondOrderAdjointSol`, `secondOrder_adjoint_existsUnique` |
| [`FirstOrderVariation.lean`](Papers/arxiv_2208_05281/FirstOrderVariation.lean) | Directional derivative & corrected Eq. `(2.13)` | `isAdmissibleControl_pert`, `firstOrderCost_hasDerivAt_perturbation` |
| [`SecondOrderVariation.lean`](Papers/arxiv_2208_05281/SecondOrderVariation.lean) | Directional derivative & Eq. `(2.9)` | `secondOrderCost_hasDerivAt_perturbation` |
| [`FirstOrderPMP.lean`](Papers/arxiv_2208_05281/FirstOrderPMP.lean) | First-order PMP (L326–330) & Algorithm 1 | `firstOrder_pmp_grad_eq_zero`, `firstOrder_pmp_hamiltonian_min`, `firstOrderGradOp`, `firstOrderBBRun`, `firstOrderBBRun_steps_le`, `firstOrderBBRun_termination`, `barzilaiBorwein_secant_orth` |
| [`SecondOrderPMP.lean`](Papers/arxiv_2208_05281/SecondOrderPMP.lean) | Second-order PMP (L284–286) & witness | `secondOrder_pmp_grad_eq_zero`, `secondOrder_pmp_hamiltonian_min`, `secondOrder_pmp_nonvacuity_witness` |

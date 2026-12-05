# DWIFOB: A Dynamically Weighted Inertial Forward–Backward Algorithm for Monotone Inclusions

Lean 4 formalization of Hamed Sadeghi, Sebastian Banert, and Pontus Giselsson, *DWIFOB: A Dynamically Weighted Inertial Forward–Backward Algorithm for Monotone Inclusions* (`arXiv:2203.00028v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two statement discrepancies in Hamed Sadeghi, Sebastian Banert, and Pontus Giselsson, *DWIFOB: A Dynamically Weighted Inertial Forward–Backward Algorithm for Monotone Inclusions* (`ms.tex`, `arXiv:2203.00028v1`), together with their sharp amended statements and formal counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2203_00028/ErrataCounterexamples.lean).

### 1. Matrix Order in the Inverse Multi-Secant Identity (Remark 1, `ms.tex:337`)

- **Compiled source statement (, `ms.tex:334-337`)**: For unregularized Anderson acceleration ($\xi = 0$), the paper defines the quasi-Newton inverse Jacobian approximation
  $$G_n = I + (\Delta \mathscr{Y}_n - \Delta \mathscr{R}_n)(\Delta \mathscr{R}_n^T \Delta \mathscr{R}_n)^{-1} \Delta \mathscr{R}_n^T$$
  and writes that $G_n$ satisfies the inverse multi-secant condition $G_n \Delta \mathscr{Y}_n = \Delta \mathscr{R}_n$.
- **Note**: Because $G_n$ approximates the inverse Jacobian of $r(y) = y - T(y)$, it maps residual differences $\Delta \mathscr{R}_n$ to iterate differences $\Delta \mathscr{Y}_n$, not vice versa. Right-multiplying $G_n$ by $\Delta \mathscr{R}_n$ gives
  $$G_n \Delta \mathscr{R}_n = \Delta \mathscr{R}_n + (\Delta \mathscr{Y}_n - \Delta \mathscr{R}_n)(\Delta \mathscr{R}_n^T \Delta \mathscr{R}_n)^{-1}(\Delta \mathscr{R}_n^T \Delta \mathscr{R}_n) = \Delta \mathscr{Y}_n,$$
  whereas $G_n \Delta \mathscr{Y}_n = \Delta \mathscr{R}_n$ fails whenever $\Delta \mathscr{Y}_n \ne \Delta \mathscr{R}_n$.
- **Formal counterexample & repair**:
  - Counterexample (`exists_counterexample_rem_QN_AA_multisecant` in [`ErrataCounterexamples.lean`](Papers/arxiv_2203_00028/ErrataCounterexamples.lean)): On $\mathbb{R}^1$ with the nonexpansive contraction $T(y) = \tfrac{1}{2} y$ and iterates $y_0 = 0, y_1 = 2$, we have $r_0 = 0, r_1 = 1$, $\Delta \mathscr{Y}_0 = [2]$, $\Delta \mathscr{R}_0 = [1]$, $\det(\Delta \mathscr{R}_0^T \Delta \mathscr{R}_0) = 1$, and $G_0 = [2]$, so $G_0 \Delta \mathscr{Y}_0 = [4] \ne [1] = \Delta \mathscr{R}_0$.
  - Amended statement (`anderson_multisecant_identity` in [`DWIFOBAndAnderson.lean`](Papers/arxiv_2203_00028/DWIFOBAndAnderson.lean)): Whenever $\Delta \mathscr{R}_n^T \Delta \mathscr{R}_n$ is invertible, $G_n \Delta \mathscr{R}_n = \Delta \mathscr{Y}_n$.

### 2. Metric Cocoercivity Modulus of $\mathcal{C}$ in the Primal–Dual Translation (Section 4, `ms.tex:430`, and Corollary 2, `ms.tex:476`)

- **Compiled source statement (`ms.tex:430` and , `ms.tex:475-477`)**: Under Assumption 3, where $C : \mathcal{H} \to \mathcal{H}$ is $(1/\beta)$-cocoercive with respect to $\|\cdot\|$ and $\tau, \sigma > 0$ satisfy $\sigma \tau \|L\|^2 < 1$, Section 4 states that $\mathcal{C}(x, \mu) = (Cx, 0)$ is $(1/\beta)$-cocoercive with respect to $\|\cdot\|_M$ for
  $$M = \begin{bmatrix} I & -\tau L^* \\ -\tau L & \tau\sigma^{-1} I \end{bmatrix},$$
  and Corollary 2 applies Algorithm 4 using the same parameter $\beta$ in $\ell_n^2$ and Assumption 2.
- **Note**: For $z_i = (x_i, \mu_i)$ and $d = C x_1 - C x_2$, solving $M(w_x, w_\mu) = (d, 0)$ yields $w_\mu = \sigma L w_x$ and $(I - \sigma \tau L^* L) w_x = d$, so
  $$\|\mathcal{C} z_1 - \mathcal{C} z_2\|_{M^{-1}}^2 = \langle d, w_x \rangle = \|w_x\|^2 - \sigma\tau\|L w_x\|^2 \le \frac{1}{1 - \sigma\tau\|L\|^2} \|d\|^2,$$
  with equality whenever $L w_x = \|L\| w_x$ (for instance $L = \mathrm{id}$). Thus $\mathcal{C}$ is guaranteed to be $(1 - \sigma\tau\|L\|^2)/\beta$-cocoercive with respect to $\|\cdot\|_M$ (inverse modulus $\tilde{\beta} = \beta / (1 - \sigma\tau\|L\|^2)$), which is strictly smaller than $1/\beta$ whenever $L \ne 0$.
- **Formal counterexample & repair**:
  - Counterexample (`exists_counterexample_pdOperatorC_cocoercivity` in [`ErrataCounterexamples.lean`](Papers/arxiv_2203_00028/ErrataCounterexamples.lean)): On $\mathcal{H} = \mathcal{K} = \mathbb{R}$ with $A = B = 0$, $L = C = \mathrm{id}_{\mathbb{R}}$, $\beta = 1$, and $\tau = \sigma = \tfrac{1}{2}$ ($\sigma\tau\|L\|^2 = \tfrac{1}{4} < 1$), all standing assumptions of Assumption 3 hold, yet at $z_1 = (1, 0)$ and $z_2 = (0, 0)$ we have $\langle \mathcal{C}z_1 - \mathcal{C}z_2, z_1 - z_2 \rangle = 1 < \tfrac{4}{3} = \tfrac{1}{\beta}\|\mathcal{C}z_1 - \mathcal{C}z_2\|_{M^{-1}}^2$.
  - Amended statement (`isMetricCocoercive_pdOperatorC`, `pd_monotoneInclusionAssumptions`, `existsUnique_mem_zeroSet_pd_and_tendsto_toWeakSpace_of_isPDDWIFOBSeq`, and `exists_mem_zeroSet_primal_and_tendsto_toWeakSpace_of_isPDDWIFOBSeq` in [`PrimalDualDWIFOB.lean`](Papers/arxiv_2203_00028/PrimalDualDWIFOB.lean)): Replacing $\beta$ with $\tilde{\beta} = \beta / (1 - \sigma\tau\|L\|^2)$ restores exact $(1/\tilde{\beta})$-cocoercivity of $\mathcal{C}$ with respect to $\|\cdot\|_M$ and weak convergence of `PD-DWIFOB`.

## Source & Attribution

- **Title**: *DWIFOB: A Dynamically Weighted Inertial Forward–Backward Algorithm for Monotone Inclusions*
- **Author(s)**: Hamed Sadeghi, Sebastian Banert, Pontus Giselsson
- **Copyright**: Copyright © 2022 Hamed Sadeghi, Sebastian Banert, Pontus Giselsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00028 (`arXiv:2203.00028v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, algorithms, assumptions, remarks, theoretical convergence theorems, recursive evaluation identities, and convex optimality characterizations in Sections 2–5 of `arXiv:2203.00028v1` on general real Hilbert spaces under standard Lean axioms:

- **Section 2 (Problem Statement and Preliminaries)**: $M$- and $M^{-1}$-induced inner products and norms, $(1/\beta)$-cocoercivity with respect to $\|\cdot\|_M$, maximal monotonicity of $A + C$ (Bauschke–Combettes Corollary 25.5), preconditioned forward–backward splitting with deviations (`PFOB`, Algorithm 1), parameter conditions (Assumption 2), Lyapunov energy descent, asymptotic regularity, weak convergence to a unique solution in $\mathrm{zer}(A + C)$ (Theorem 1), strong convergence in finite dimensions, Regularized Anderson Acceleration (`RAA`, Algorithm 2), unconstrained cumulative-sum least-squares reformulation, and the quasi-Newton / inverse multi-secant identities (Remark 1).
- **Section 3 (Dynamically Weighted Inertial Forward–Backward Scheme)**: Safeguarding radius $\ell_n^2 \ge 0$, deviation scaling, existence of regularized simplex minimizers and `DWIFOB` trajectories (Algorithm 3), reduction of `DWIFOB` to `PFOB`, and weak/strong convergence of `DWIFOB` (Corollary 1).
- **Section 4 (Primal–Dual Variant of `DWIFOB`)**: Equivalence between $0 \in Ax + L^* B(Lx) + Cx$ and $0 \in \mathcal{A}z + \mathcal{C}z$, maximal monotonicity of $\mathcal{A}$, strong positivity of the Condat–Vũ metric $M$, sharp repaired $(1 - \sigma\tau\|L\|^2)/\beta$-cocoercivity of $\mathcal{C}$ with respect to $\|\cdot\|_M$, sequential resolvent decomposition and weak convergence of `PD-DWIFOB` (Algorithm 4 and Corollary 2), specialization to the Chambolle–Pock iteration (Remark 2), and correctness of the recursive evaluation of $L$ and $\|\cdot\|_M^2$ (Section 4.1).
- **Section 5 (Convex Optimality Equivalence and Lyapunov Monotonicity)**: Fermat/Fenchel–Rockafellar characterization $x^\star \in \arg\min_x (f(Lx) + g(x)) \iff 0 \in L^* \partial f(L x^\star) + \partial g(x^\star)$ for the composite model in Section 5, and monotonicity of the $\beta = 0$ Lyapunov quantity $V_n$ monitored in the numerical experiments. Empirical LIBSVM benchmark plots (Figures 1–6) are outside the formal scope.

Two minor statement discrepancies in `arXiv:2203.00028v1` (the matrix order in the inverse multi-secant equation of Remark 1 and the $(1 - \sigma\tau\|L\|^2)$ factor in the metric cocoercivity modulus of $\mathcal{C}$ in Section 4) are documented with formal counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2203_00028.lean`](Papers/arxiv_2203_00028/): Root umbrella importing and re-exporting all modules below.
- [`Papers/arxiv_2203_00028/Defs.lean`](Papers/arxiv_2203_00028/Defs.lean): Metric inverse inner products, cocoercivity, standing assumptions, trajectory predicates (`IsPFOBSeq`, `IsRegularizedAndersonSeq`, `IsDWIFOBSeq`), and Lyapunov functionals (`pfobLyapunov`, `chambollePockLyapunov`).
- [`Papers/arxiv_2203_00028/PrimalDualDefs.lean`](Papers/arxiv_2203_00028/PrimalDualDefs.lean): Primal-dual standing assumptions, Condat–Vũ saddle operators (`pdOperatorA`, `pdOperatorC`, `pdMetricOp`), `IsPDDWIFOBSeq`, and recursive evaluation operators.
- [`Papers/arxiv_2203_00028/PFOBConvergence.lean`](Papers/arxiv_2203_00028/PFOBConvergence.lean): Maximal monotonicity of $A + C$, stepwise Lyapunov descent, asymptotic regularity, weak and strong convergence of `PFOB` (Theorem 1), monotonicity of $V_n$, and non-vacuity witnesses.
- [`Papers/arxiv_2203_00028/DWIFOBAndAnderson.lean`](Papers/arxiv_2203_00028/DWIFOBAndAnderson.lean): `DWIFOB` safeguarding bound and reduction to `PFOB`, weak and strong convergence of `DWIFOB` (Corollary 1), existence of simplex minimizers and `DWIFOB` trajectories, cumulative-sum bijection, unconstrained Anderson acceleration reformulation, and quasi-Newton / multi-secant identities (Remark 1).
- [`Papers/arxiv_2203_00028/PrimalDualDWIFOB.lean`](Papers/arxiv_2203_00028/PrimalDualDWIFOB.lean): Primal-dual zero-set equivalence, maximal monotonicity of $\mathcal{A}$, repaired cocoercivity of $\mathcal{C}$, resolvent decomposition and weak convergence of `PD-DWIFOB` (Corollary 2), Chambolle–Pock specialization (Remark 2), recursive evaluation correctness, and composite convex KKT optimality equivalence.
- [`Papers/arxiv_2203_00028/ErrataCounterexamples.lean`](Papers/arxiv_2203_00028/ErrataCounterexamples.lean): Formal Hilbert-space counterexamples verifying the discrepancies documented in `## Formalization Notes`.

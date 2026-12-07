# Theories with Higher-Order Time Derivatives and the Ostrogradsky Ghost

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Eleonora Svanberg**, *"Theories with higher-order time derivatives and the Ostrogradsky ghost"* (`arXiv:2211.14319v1`).

## Formalization Notes

During the formalization of Eleonora Svanberg, *"Theories with higher-order time derivatives and the Ostrogradsky ghost"* (`arXiv:2211.14319v1`), six sign and omission adjustments were identified relative to the compiled paper. Each is documented below together with its mathematical repair and corresponding declarations in `Papers.arxiv_2211_14319`.

### 1. Sign of the Lagrangian Residual Vector in Example `(E1)` (Section 3.1, Eq. `(E1.2b)`)

- **Location**: Section 3.1, Eq. `(E1.2b)`.
- **Source statement**: For $L(q, \dot{q}) = \frac{1}{2}(\dot{q}^1 - \dot{q}^2)^2 - V(q^1, q^2)$, the source writes
  $$M_i = \frac{\partial L}{\partial q^i} - \frac{\partial^2 L}{\partial \dot{q}^i \partial q^j}\dot{q}^j = \begin{pmatrix} \partial V / \partial q^1 \\ \partial V / \partial q^2 \end{pmatrix}.$$
- **Note**: Because $L$ contains $-V(q^1, q^2)$ with a minus sign and $\partial^2 L / \partial \dot{q}^i \partial q^j = 0$, the partial derivative $\partial L / \partial q^i$ equals $-\partial V / \partial q^i$ rather than $+\partial V / \partial q^i$. The overall sign cancels when $Y^{\top} M$ is equated to zero in Eq. `(E1.3)` ($\partial V / \partial q^1 + \partial V / \partial q^2 = 0$), so the resulting constraint is unaffected, though `(E1.2b)` itself has the opposite sign.
- **Adjusted formulation and counterexample**:
  - `Papers.arxiv_2211_14319.erratum_E1_lagrangianResidual_repair` proves $M_i = -\partial_{q^i} V(q)$ identically.
  - `Papers.arxiv_2211_14319.erratum_E1_lagrangianResidual_sign` evaluates $V(q^1, q^2) = \frac{1}{2}((q^1)^2 + (q^2)^2)$, obtaining $M_i = -q^i \neq q^i = \partial_{q^i} V(q)$ whenever $q^i \neq 0$.

### 2. Sign of the Multiplier-Derivative Term in Hamilton's Equations (Section 3.2, Eq. `(39a)`)

- **Location**: Section 3.2, Eq. `(39a)` (first equation of the subequations display following Eq. `(36)`).
- **Source statement**: Expanding $\dot{q}^i = \frac{\partial H}{\partial p_i} + \mu^s \frac{\partial \psi_s}{\partial p_i}$, the source writes
  $$\dot{q}^i = \frac{\partial H}{\partial p_i} + \mu^s \frac{\partial \psi_s}{\partial p_i} = \frac{\partial(H + \mu^s \psi_s)}{\partial p_i} + \frac{\partial \mu^s}{\partial p_i} \psi_s.$$
- **Note**: By the product rule,
  $$\frac{\partial(H + \mu^s \psi_s)}{\partial p_i} = \frac{\partial H}{\partial p_i} + \frac{\partial \mu^s}{\partial p_i}\psi_s + \mu^s \frac{\partial \psi_s}{\partial p_i},$$
  so isolating $\frac{\partial H}{\partial p_i} + \mu^s \frac{\partial \psi_s}{\partial p_i}$ requires subtracting $\frac{\partial \mu^s}{\partial p_i}\psi_s$ (just as in the companion momentum equation `(39b)`). On the primary constraint surface $\psi_s = 0$, the extra term vanishes, so the weak Hamilton equations remain valid.
- **Adjusted formulation and counterexample**:
  - `Papers.arxiv_2211_14319.erratum_primary_totalHamiltonian_productRule_repair` proves $\partial_{p_i} H + \sum_s \mu^s \partial_{p_i}\psi_s = \partial_{p_i}(H + \sum_s \mu^s \psi_s) - \sum_s (\partial_{p_i}\mu^s)\psi_s$.
  - `Papers.arxiv_2211_14319.erratum_primary_totalHamiltonian_productRule_sign` evaluates $H = 0$, $\mu(q, p) = p_0$, $\psi(q, p) = p_0$ at $(q, p) = (0, 1)$, obtaining $1 \neq 3$.

### 3. Second-Order Euler–Lagrange Bracket Sign and Omitted $-L$ Term in $H_T$ (Section 4.1, Eqs. `(45)` and `(49b)`)

- **Location**: Section 4.1, Eq. `(45)` and Eq. `(49b)` (second subequation of Eq. `(49)`).
- **Source statements**:
  1. Eq. `(45)` writes
     $$\frac{\partial L}{\partial \phi} - \frac{\mathrm{d}}{\mathrm{d}t}\left\{\left(\frac{\partial L}{\partial \dot{\phi}}\right) + \frac{\mathrm{d}}{\mathrm{d}t}\left(\frac{\partial L}{\partial \ddot{\phi}}\right)\right\} = 0.$$
  2. Eq. `(49b)` writes
     $$H_T = P_\phi q + p\dot{q} + (\dot{\lambda} + \mu)\Lambda + (\dot{\phi} - q + \nu)\psi.$$
- **Mathematical notes**:
  1. Distributing $-\frac{\mathrm{d}}{\mathrm{d}t}$ across the curly brackets in Eq. `(45)` requires a minus sign before $\frac{\mathrm{d}}{\mathrm{d}t}(\partial L / \partial \ddot{\phi})$, matching both Eq. `(3)` of Section 2 and the physical Ostrogradsky momentum $P_0 = \partial_{\dot{\phi}} L - \frac{\mathrm{d}}{\mathrm{d}t}\partial_{\ddot{\phi}} L$ in Eq. `(13)`.
  2. Simplifying Eq. `(49a)` ($P_\phi\dot{\phi} + p\dot{q} + P_\lambda\dot{\lambda} - L(\dot{q}, q, \phi) - \lambda(\dot{\phi} - q) + \mu\Lambda + \nu\psi$ with $\Lambda = P_\lambda$ and $\psi = P_\phi - \lambda$) preserves the Lagrangian term $-L(\dot{q}, q, \phi)$, which was inadvertently dropped in Eq. `(49b)` (compare the coupled analogue Eq. `(57b)` in Section 4.3, where $-L$ is retained).
- **Adjusted formulations and counterexamples**:
  - `Papers.arxiv_2211_14319.erratum_sec4_1_secondOrderEL_repair` and `Papers.arxiv_2211_14319.erratum_sec4_1_secondOrderEL_sign` (also `secondOrderEL_plus_sign_counterexample` in `SecondOrderAnalysis.lean`) prove the minus-sign form equals $\mathcal{E}_2(L)(\phi)(t)$ while the plus-sign form evaluates to $-24 \neq 24$ for $L = \frac{1}{2}\ddot{\phi}^2$ and $\phi(t) = t^4$ at $t = 0$.
  - `Papers.arxiv_2211_14319.erratum_sec4_1_H2_repair` and `Papers.arxiv_2211_14319.erratum_sec4_1_H2_omitted_L` (also `singleTotalHamiltonian_omitted_L_counterexample` in `SecondOrderAnalysis.lean`) prove the algebraic identity with $-L(\dot{q}, q, \phi)$ restored and show that omitting $-L$ yields $0 \neq -\frac{1}{2}$ for $L = \frac{1}{2}(\dot{q}^2 + \phi^2)$ at $\phi = 1$, $\dot{q} = 0$.

### 4. Sign of the Lagrange-Multiplier Term in the $n$-th Order Total Hamiltonian (Section 5, Eq. `(85)`)

- **Location**: Section 5, Eq. `(85)`.
- **Source statement**: For $\widetilde{L} = L + \sum_{k=0}^{n-2} \lambda^k(\dot{x}_k - x_{k+1})$, Eq. `(85)` writes
  $$H_T = \sum_{k=0}^{n-1} p_k \dot{x}_k + P_{\lambda^k}\dot{\lambda}^k - L(\dot{x}_{n-1}, \dots, x_0) + \sum_{k=0}^{n-2} \bigl[\lambda^k(\dot{x}_k - x_{k+1}) + \mu^k \psi_k + \nu^k \pi_k\bigr].$$
- **Note**: Because the Legendre transformation subtracts $\widetilde{L}$, the multiplier term enters $H_T$ as $-\sum_{k=0}^{n-2} \lambda^k(\dot{x}_k - x_{k+1})$. With the minus sign, on the primary constraint surface $\psi_k = p_k - \lambda^k = 0$ and $\pi_k = p_{\lambda^k} = 0$, the terms $p_k \dot{x}_k$ and $-\lambda^k \dot{x}_k$ cancel for $0 \le k \le n - 2$, reducing $H_T$ to the Ostrogradsky Hamiltonian $H_{\mathrm{Ostro}} = \sum_{k=0}^{n-2} p_k x_{k+1} + p_{n-1}\dot{x}_{n-1} - L$. With $+\lambda^k(\dot{x}_k - x_{k+1})$, the non-dynamical velocities $\dot{x}_0, \dots, \dot{x}_{n-2}$ fail to cancel on the constraint surface.
- **Adjusted formulation and counterexample**:
  - `Papers.arxiv_2211_14319.erratum_sec5_totalHamiltonian_multiplier_repair` proves that `genTotalHamiltonian` (with $-\lambda^k(\dot{x}_k - x_{k+1})$) equals `scalarOstrogradskyHamiltonian` on the primary constraint surface identically in all velocities $\dot{x}_0, \dots, \dot{x}_{n-2}$ and $\dot{\lambda}^0, \dots, \dot{\lambda}^{n-2}$.
  - `Papers.arxiv_2211_14319.erratum_sec5_totalHamiltonian_multiplier_sign` evaluates $n = 2$, $L = \frac{1}{2}\dot{x}_1^2$ at $p_0 = \lambda_0 = 1$, $\dot{x}_0 = 1$, $x_1 = 0$ (on the primary constraint surface), where Eq. `(85)` gives $2 \neq 0 = H_{\mathrm{Ostro}}$.

### 5. Omitted $-q\,\partial_\phi \mathcal{P}$ Term in Case 2 (and Case 3) Secondary Constraints (Section 4.4, Eqs. `(77a)`–`(78)`)

- **Location**: Section 4.4, Eqs. `(77a)`–`(78)`.
- **Source statement**: Computing $\dot{\chi}_p = \{p - \mathcal{P}(p_x; q, x, \phi), H + P_\phi q\} + \{\chi_p, \sigma\}\chi_p$, the source writes $-P_\phi + \theta + \{\chi_p, \sigma\}\chi_p$ with $\theta := \{p - \mathcal{P}, H\}$, omitting the term $-q\,\{\mathcal{P}, P_\phi\} = -q\,\partial_\phi \mathcal{P}$ coming from $\{-\mathcal{P}, P_\phi q\}$ whenever $\partial_\phi \mathcal{P} \neq 0$ and $q \neq 0$ (and symmetrically $-q\,\partial_\phi \mathcal{X}$ in Case 3).
- **Adjusted formulation**:
  - `Papers.arxiv_2211_14319.case2Theta` and `Papers.arxiv_2211_14319.case2_dirac_consistency_chain` (in `DegenerateCoupledCases23.lean`), as well as `case3Theta`, `case3SecondaryConstraint`, and `case3_dirac_consistency_chain` (in `DegenerateCoupledCase3.lean`), retain this exact $-q\,\partial_\phi \mathcal{P}$ (respectively $-q\,\partial_\phi \mathcal{X}$) contribution.

### 6. Overall Sign of the Auxiliary-Variable Euler–Lagrange Equation for $\psi$ (Section 2.1, Eq. `(8b)`)

- **Location**: Section 2.1, Eq. `(8b)`.
- **Source statement**: For $\tilde{L}(\dot{\phi}, \phi, \dot{\psi}, \psi) = -\dot{\phi}\dot{\psi} - \frac{1}{2}\psi^2$, the second subequation displays $\frac{\partial \tilde{L}}{\partial \psi} - \frac{\mathrm{d}}{\mathrm{d}t}\left(\frac{\partial \tilde{L}}{\partial \dot{\psi}}\right) = \psi - \ddot{\phi} = 0$.
- **Note**: The direct Euler–Lagrange expression $\frac{\partial \tilde{L}}{\partial \psi} - \frac{\mathrm{d}}{\mathrm{d}t}\left(\frac{\partial \tilde{L}}{\partial \dot{\psi}}\right)$ has the opposite overall sign, $-\psi + \ddot{\phi} = \ddot{\phi} - \psi$, which is equivalent to $\psi - \ddot{\phi} = 0$ when equated to zero.
- **Formalization**: `Papers.arxiv_2211_14319.auxiliaryLagrangian_eulerLagrange_one_eq` proves the exact identity $\ddot{\phi}(t) - \psi(t)$, and `Papers.arxiv_2211_14319.auxiliaryLagrangian_eulerLagrange_iff` proves equivalence with $\psi = \ddot{\phi}$ and $\phi^{(4)} = 0$.

## Source & Attribution

- **Title**: *Theories with higher-order time derivatives and the Ostrogradsky ghost*
- **Author(s)**: Eleonora Svanberg
- **Copyright**: Copyright © 2022 Eleonora Svanberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.14319 (`arXiv:2211.14319v1`); http://urn.kb.se/resolve?urn=urn:nbn:se:su:diva-205591, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

Lagrangian theories containing time derivatives of finite order $n \ge 2$ differ fundamentally from standard first-order mechanical systems. By Ostrogradsky's 1850 theorem, whenever the highest-order velocity map $v \mapsto \partial L / \partial q^{(n)}$ is locally invertible (non-degeneracy), the canonical Ostrogradsky Hamiltonian depends affine-linearly on the lower conjugate momenta $P_0, \dots, P_{n-2}$ and is therefore unbounded from below whenever any velocity is non-zero—a phenomenon known as the *Ostrogradsky ghost*. Conversely, when the kinetic Hessian matrix is degenerate ($\det K = 0$), primary and secondary Dirac--Bergmann Hamiltonian constraints restrict the physical phase space and can eliminate the ghost instability.

All compiled mathematical definitions, variational derivations, theorems, examples, geometric constructions (including Figure 1), and proofs from Sections 2–5 and Appendix A of `arXiv:2211.14319v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on general reusable higher-order Euler–Lagrange, Ostrogradsky Hamiltonian, degenerate Lagrangian, and Dirac–Bergmann constraint modules in `PaperLib.Dynamics.Hamiltonian.*`. Six sign and omission adjustments relative to the compiled LaTeX source are documented with mathematical repairs in `## Formalization Notes`. Commented-out LaTeX draft sections in the source are excluded from the compiled document.

## Section-to-Module Mapping

| Paper Section / Appendix | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 2 | `Papers.arxiv_2211_14319.Existence` | Prototype Lagrangian $L(\ddot{\phi}, \dot{\phi}, \phi) = \frac{1}{2}\ddot{\phi}^2$ (Eq. `(2)`), Euler–Lagrange equation $\phi^{(4)} = 0$ (Eq. `(4)`), auxiliary-variable reduction $\tilde{L} = -\dot{\phi}\dot{\psi} - \frac{1}{2}\psi^2$ and orthogonal diagonalization to $H = \frac{1}{2}P_\Phi^2 - \frac{1}{2}P_\Psi^2 + \frac{1}{4}(\Phi - \Psi)^2$ (Section 2.1), physical momentum $P_0 = \partial_{\dot{\phi}} L - \frac{\mathrm{d}}{\mathrm{d}t}\partial_{\ddot{\phi}} L$ (Eq. `(13)`), first-order Lagrange-multiplier equivalence (Eqs. `(15b)`, `(15c)`), and linear Hamiltonian $H = P_\phi q + \frac{1}{2}p^2$ (Eq. `(19)`, Section 2.2). |
| Appendix A and Section 3 | `Papers.arxiv_2211_14319.HamiltonianFormalism` | Variational derivation of second-order and $n$-th order Euler–Lagrange equations (Eq. `(A.7)`), Ostrogradsky Theorem, kinetic matrix $K_{ij}$ and Lagrangian residual $M_i$ (Eq. `(24a)`), degeneracy condition $\det K = 0$ (Eq. `(26)`), Lagrangian constraints (Eq. `(27)`), Examples `(E1)`–`(E4)`, Figure 1, Dirac normal-space multiplier theorem (Eqs. `(35)`, `(36)`), total Hamiltonian $H_T = H + \mu^s\psi_s$ (Eq. `(40)`), primary constraint evolution (Eq. `(42)`), and Dirac termination trichotomy. |
| Sections 4.1–4.2 | `Papers.arxiv_2211_14319.SecondOrderAnalysis` | Single-variable second-order systems: non-degenerate Lagrange-multiplier formulation, invertible $2 \times 2$ Dirac bracket matrix for $(\Lambda, \psi)$, local $C^1$ velocity inversion (Eq. `(48)`), repaired total Hamiltonian (Eq. `(49b)`), multiplier determination without restricting $P_\phi$, and unboundedness from below (Section 4.1); degenerate affine decomposition $L = \ddot{\phi} L_0(\dot{\phi}, \phi) + L_2(\dot{\phi}, \phi)$, integration-by-parts reduction to first order, Dirac consistency with secondary constraint $\Theta$ restricting $P_\phi$, and concrete ghost-free benchmark witness (Section 4.2). |
| Section 4.3 | `Papers.arxiv_2211_14319.CoupledSecondOrderAnalysis` | Non-degenerate second-order coordinate $\phi$ coupled to a regular coordinate $x$: $2 \times 2$ kinetic Hessian $\mathbf{K}$, local velocity inversion $(\dot{q}, \dot{x})(p, p_x)$ under $\det \mathbf{K} \neq 0$, coupled total Hamiltonian (Eq. `(57a)`), Dirac consistency fixing $(\mu, \nu)$ while leaving $P_\phi$ unconstrained, and unboundedness from below. |
| Section 4.4 (Classification & Cases 0–1) | `Papers.arxiv_2211_14319.DegenerateCoupledAnalysis` | Degenerate coupled second-order systems: Case 0 (impossibility of simultaneous velocity inversion when $\det \mathbf{K} = 0$) and Case 1 ($\mathbf{K} = 0$, two primary constraints Eqs. `(67a)`–`(67b)`, affine decomposition and integration-by-parts reduction to first order). |
| Section 4.4 (Case 2) | `Papers.arxiv_2211_14319.DegenerateCoupledCases23` | Case 2 ($\partial_{\dot{x}} p_x \neq 0$, $\det \mathbf{K} = 0$): local velocity inversion $\dot{x}(p_x, \dot{q})$, Schur-complement constancy $\partial_{\dot{q}}\mathcal{P} = 0$, primary constraint $\chi_p = p - \mathcal{P}$ (Eq. `(74a)`), secondary constraint $\Theta = P_\phi - \theta$ (Eq. `(78)`), Dirac consistency chain, and $4 \times 4$ Dirac bracket determinant $\{\chi_p, \Theta\}^2$. |
| Section 4.4 (Case 3) | `Papers.arxiv_2211_14319.DegenerateCoupledCase3` | Case 3 ($\partial_{\dot{q}} p \neq 0$, $\det \mathbf{K} = 0$): local velocity inversion $\dot{q}(p, \dot{x})$, Schur-complement constancy $\partial_{\dot{x}}\mathcal{X} = 0$, primary constraint $\chi_x = p_x - \mathcal{X}$, secondary constraint $\Theta_x = (\partial_p \mathcal{X}) P_\phi + \theta_x$, symmetric Dirac consistency chain, and $4 \times 4$ Dirac bracket determinant $\{\chi_x, \Theta_x\}^2$. |
| Section 4.4 (Benchmark) | `Papers.arxiv_2211_14319.DegenerateCoupledBenchmark` | Concrete ghost-free coupled witness $L_{\mathrm{bench}} = \frac{1}{2}(\dot{q} + \dot{x})^2 + \frac{1}{2}q^2$, verifying $\det \mathbf{K} = 0$, $\chi_p = p - p_x$, $\Theta = P_\phi - q$, $\det D_4 = 1$, joint constraint surface inhabitation, and $H_{\mathrm{base}} = \frac{1}{2}p_x^2 + \frac{1}{2}q^2 \ge 0$. |
| Section 5 | `Papers.arxiv_2211_14319.GeneralisedAnalysis` | General $n$-th order state reduction $x_k = q^{(k)}$ ($0 \le k \le n - 1$) with $n - 1$ Lagrange multipliers $\lambda^0, \dots, \lambda^{n-2}$, equivalence with $\mathcal{E}_n(L)(\phi) = 0$, $2(n - 1)$ primary constraints (Eq. `(84a)`), repaired $n$-th order total Hamiltonian, block-symplectic Dirac bracket matrix with determinant $1$, unique multiplier determination and Ostrogradsky instability in the non-degenerate regime, and residual higher-order ghost theorem for $n \ge 3$ when a single secondary constraint leaves lower momenta unconstrained. |
| Formalization notes | `Papers.arxiv_2211_14319.SourceErrata` | Compiling counterexamples and sharp algebraic/analytical repairs for discrepancies in Sections 3.1, 3.2, 4.1, and 5. |

## Main Declarations

| Source Item | Lean Declaration(s) | Description |
|:--- |:--- |:--- |
| Section 2, Eqs. `(2)` and `(4)` | `Papers.arxiv_2211_14319.exampleLagrangian`, `Papers.arxiv_2211_14319.exampleLagrangian_eulerLagrange_eq_zero_iff` | Prototype second-order Lagrangian $\frac{1}{2}\ddot{\phi}^2$ and equivalence of its Euler–Lagrange equation with $\phi^{(4)} = 0$. |
| Section 2.1 (Negative kinetic energy) | `Papers.arxiv_2211_14319.auxiliaryLagrangian`, `Papers.arxiv_2211_14319.diagLagrangian`, `Papers.arxiv_2211_14319.diagHamiltonian`, `Papers.arxiv_2211_14319.diagHamiltonian_const_along_el`, `Papers.arxiv_2211_14319.diagHamiltonian_not_bddBelow` | Auxiliary-variable reduction, orthogonal rotation to positive/negative kinetic modes, energy conservation, and unboundedness from below. |
| Section 2.2 (Eqs. `(13)`, `(19)`) | `Papers.arxiv_2211_14319.secondOrderPhysicalMomentum_eq`, `Papers.arxiv_2211_14319.secondOrder_lagrangeMultiplier_el_iff`, `Papers.arxiv_2211_14319.exampleLinearHamiltonian`, `Papers.arxiv_2211_14319.exampleLinearHamiltonian_not_bddBelow` | Physical Ostrogradsky momentum, first-order Lagrange-multiplier equivalence, and linear-in-$P_\phi$ Hamiltonian unboundedness. |
| Appendix A, Eq. `(A.7)` | `Papers.arxiv_2211_14319.secondOrder_eulerLagrange_variational`, `Papers.arxiv_2211_14319.nthOrder_eulerLagrange_variational` | Variational derivation of the second-order and $n$-th order Euler–Lagrange equations from stationarity under compactly supported variations. |
| Section 3, Ostrogradsky Theorem | `Papers.arxiv_2211_14319.ostrogradskyTheorem_multiDOF`, `Papers.arxiv_2211_14319.ostrogradskyTheorem_scalar` | Local $C^1$ Ostrogradsky Hamiltonian construction and unboundedness from below for non-degenerate finite higher-order Lagrangians. |
| Section 3.1 (Eqs. `(24a)`, `(26)`, `(27)`, Example `(E1)`) | `Papers.arxiv_2211_14319.firstOrder_el_iff_kineticMatrix`, `Papers.arxiv_2211_14319.degeneracy_det_eq_zero_iff`, `Papers.arxiv_2211_14319.lagrangianConstraint_of_el`, `Papers.arxiv_2211_14319.exampleE1_el_implies_potential_sum_zero` | Kinetic-matrix formulation, degeneracy equivalence, Lagrangian constraints, and Example `(E1)` potential constraint $\partial_1 V + \partial_2 V = 0$. |
| Section 3.2 (Figure 1, Examples `(E2)`–`(E3)`) | `Papers.arxiv_2211_14319.figure1_image_subset_constraint`, `Papers.arxiv_2211_14319.figure1_fiber_collapse`, `Papers.arxiv_2211_14319.figure1_normal_orthogonal_tangent`, `Papers.arxiv_2211_14319.exists_multipliers_diracNormalDelta_eq`, `Papers.arxiv_2211_14319.exampleE3TotalHamiltonian_legendre_eq` | Legendre-map geometry of Figure 1, normal-space multiplier existence, and Example `(E2)`/`(E3)` primary constraint and total Hamiltonian. |
| Section 3.3 (Eq. `(42)`, Example `(E4)`) | `Papers.arxiv_2211_14319.dirac_consistency_trichotomy`, `Papers.arxiv_2211_14319.exampleE4_primary_evolution_weak`, `Papers.arxiv_2211_14319.exampleE4_fixes_multiplier_of_ne_zero` | Dirac algorithm 3-case termination trichotomy and Example `(E4)` secondary constraint and multiplier determination. |
| Sections 4.1–4.2 | `Papers.arxiv_2211_14319.singleTotalHamiltonian_dirac_consistency`, `Papers.arxiv_2211_14319.singleTotalHamiltonian_not_bddBelow_on_constraintSurface`, `Papers.arxiv_2211_14319.degenerateSingle_action_reduction`, `Papers.arxiv_2211_14319.degenerateSingle_dirac_consistency`, `Papers.arxiv_2211_14319.degenerateSingleBenchmark_properties` | Non-degenerate single-variable Ostrogradsky instability and degenerate single-variable reduction and ghost elimination. |
| Section 4.3 (Eq. `(57a)`) | `Papers.arxiv_2211_14319.exists_local_coupled_velocity_inverse`, `Papers.arxiv_2211_14319.coupledTotalHamiltonian_dirac_consistency`, `Papers.arxiv_2211_14319.coupledTotalHamiltonian_not_bddBelow_on_constraintSurface` | Non-degenerate coupled second-order system: local velocity inversion, Dirac consistency, and persistence of the Ostrogradsky ghost. |
| Section 4.4 (Cases 0–3) | `Papers.arxiv_2211_14319.coupledKineticMatrix_det_zero_cases`, `Papers.arxiv_2211_14319.case1_action_reduction`, `Papers.arxiv_2211_14319.case2_schur_constancy`, `Papers.arxiv_2211_14319.case2_dirac_consistency_chain`, `Papers.arxiv_2211_14319.case3_schur_constancy`, `Papers.arxiv_2211_14319.case3_dirac_consistency_chain`, `Papers.arxiv_2211_14319.degenerateCoupledBenchmark_properties` | Degenerate coupled second-order classification, Case 1 reduction, Cases 2 & 3 Schur-complement primary and secondary constraints, and ghost-free coupled witness. |
| Section 5 | `Papers.arxiv_2211_14319.genHigherEulerLagrange_eq_zero_iff`, `Papers.arxiv_2211_14319.isUnit_diracBracketMatrix_gen`, `Papers.arxiv_2211_14319.genTotalHamiltonian_not_bddBelow_on_constraintSurface`, `Papers.arxiv_2211_14319.degenerate_higherOrder_residual_ghost_on_surface` | General $n$-th order Lagrange-multiplier reduction, non-degenerate Dirac consistency and instability, and residual ghost theorem for $n \ge 3$. |

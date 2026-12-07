# Null Lagrangians and Gauge Functions in Dynamical Systems: Forces and Nonlinearities (`arXiv:2210.08144v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of L. C. Vestal and Z. E. Musielak, *Null Lagrangians and Gauge Functions in Dynamical Systems: Forces and Nonlinearities* (`arXiv:2210.08144v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for L. C. Vestal and Z. E. Musielak, *Null Lagrangians and Gauge Functions in Dynamical Systems: Forces and Nonlinearities*, `JPA_vm.tex` (`arXiv:2210.08144v1`).

### 1. Necessity of Space-Independence for $E_n = -\partial_t \Phi$ to Be a Null Lagrangian (Section 2.2, )

- **Source location**: `JPA_vm.tex`, Section 2.2, lines 263–271 ( in `arXiv:2210.08144v1`).
- **Note**: The source states that $E_n(x, t) = -\partial_t \Phi(x, t)$ becomes a null Lagrangian if, and only if, $\Phi \neq \Phi(x)$ and $\Phi = \Phi(t)$, meaning $\partial_t \Phi = \mathrm{d}\Phi/\mathrm{d}t$. Space-independence $\Phi(x, t) = \chi(t)$ is indeed sufficient (`eq_and_null_of_spaceIndep` in `Papers/arxiv_2210_08144/Foundations.lean`), because $\partial_x \Phi = 0$ implies $\partial_t \Phi = D_t \Phi$ and $\mathrm{EL}(E_n) = \partial_x \partial_t \Phi = 0$. However, necessity fails whenever $\Phi$ is additively separable as $\Phi(x, t) = A(x) + B(t)$: on any open convex rectangle $I \times J \subseteq \mathbb{R}^2$, for a $C^2$ gauge function $\Phi$, $E_n = -\partial_t \Phi$ has identically vanishing Euler–Lagrange expression along all $C^2$ curves if and only if $\partial_x \partial_t \Phi = 0$ on $I \times J$, which holds if and only if $\Phi(x, t) = A(x) + B(t)$ for $C^2$ functions $A : I \to \mathbb{R}$ and $B : J \to \mathbb{R}$.
- **Counterexample in Lean**: `addSepCounterexPhi (x, t) = x ^ 2 + t ^ 2` (`erratum_eq5_counterexample` in `Papers/arxiv_2210_08144/Foundations.lean`) is $C^\infty$, satisfies $\partial_x \Phi(1, 1) = 2 \neq 0$, $E_n(0, 1, 1) = -2 \neq 0$, and $\partial_t \Phi(1, 1) = 2 \neq 4 = D_t \Phi(1, 1)$ along $x(t) = t$, yet satisfies $\mathrm{EL}(E_n)[x](t) = 0$ along every $C^2$ curve $x$.
- **Formalized statement**: `forall_eulerLagrange1D_energyGaugeTerm_eq_zero_iff` in `Papers/arxiv_2210_08144/Foundations.lean`.

### 2. Additive Constant Freedom in $F_{g2} = F_1 = c_1$ (Section 2.3, Lines 408–410)

- **Source location**: `JPA_vm.tex`, Section 2.3, lines 408–410 (`arXiv:2210.08144v1`).
- **Note**: For $\Phi_{g2}(x, t) = \sum_{m=1} c_m x^m f_m(t)$ and $F_{g2}(x, t) = \sum_{m=1} m \dot f_m(t) c_m x^{m-1}$, the text states that $F_{g2}$ reduces to $F_1 = c_1 = \mathrm{const}$ if, and only if, $m = 1$ and $f_1(t) = t$. For the single-mode gauge $\Phi_{g2,1}(x, t) = c_1 x f_1(t)$ with $c_1 \neq 0$ and differentiable $f_1 : \mathbb{R} \to \mathbb{R}$, the induced force is $F_{g2,1}(x, t) = c_1 \dot f_1(t)$, which equals $c_1$ identically for all $t \in \mathbb{R}$ if and only if $\dot f_1(t) = 1$ everywhere, i.e., $f_1(t) = t + b$ for an arbitrary additive constant $b \in \mathbb{R}$ (not solely $b = 0$).
- **Counterexample in Lean**: With $f_1(t) = t + 1$ (`erratum_f1_shift_counterexample` in `Papers/arxiv_2210_08144/GeneralGaugeFamilies.lean`), `polyTimeForceTerm c₁ 1 (fun t ↦ t + 1) x t = c₁` holds for all $x, t \in \mathbb{R}$, while $f_1 \neq \mathrm{id}$ and for $c_1 \neq 0$, $v \neq 0$ the null Lagrangian `polyTimeNullLagTerm c₁ 1 (fun t ↦ t + 1) v x t = c₁ * (v * (t + 1) + x)` differs from $c_1 (v t + x)$.
- **Formalized statement**: `forall_polyTimeForceTerm_one_eq_iff` in `Papers/arxiv_2210_08144/GeneralGaugeFamilies.lean`.

### 3. Typographical Omissions Formalized in Intended Form

- **Equation (line 436)**: The printed display omits the inner summation symbol $\sum_{n=1}$ in $F_{g3}(x, t) = \sum_{m=1} c_{m,n} \dot f_m(t) g_n'(x)$; it is formalized as the double sum $\sum_{m=1} \sum_{n=1} c_{m,n} \dot f_m(t) g_n'(x)$ matching – and the surrounding text (`finiteForceG3`, `seriesForceG3` in `Papers/arxiv_2210_08144/GeneralGaugeFamilies.lean`).
- **Line 554**: The two-term decomposition of $\Phi(x, t) = \frac{1}{2} x t F_0 + \frac{1}{4} x F_0 \sin 2t$ for $F(t) = F_0 \cos^2 t$ prints $\Phi_{g1}$ in place of $\Phi_{g3}$; it is formalized as an instance of $\Phi_{g3}$ in `cosSqForceGauge_general_identifications` (`Papers/arxiv_2210_08144/DynamicalApplications.lean`).

## Source & Attribution

- **Title**: *Null Lagrangians and Gauge Functions in Dynamical Systems: Forces and Nonlinearities*
- **Author(s)**: L. C. Vestal, Z. E. Musielak
- **Copyright**: Copyright © 2022 L. C. Vestal, Z. E. Musielak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.08144 (`arXiv:2210.08144v1`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

- **Scope**: Formalizes the complete analytical development of `JPA_vm.tex` (`arXiv:2210.08144v1`), covering:
  - **Section 2.1 (–)**: Total Lagrangians $L_{\mathrm{tot}} = L_s + L_n$, gauge-induced null Lagrangians $L_n = D_t \Phi = \partial_t \Phi + \dot x\,\partial_x \Phi$, pointwise Euler–Lagrange annihilation $\mathrm{EL}(L_n) = 0$, stationary-action invariance, and Euler–Lagrange invariance $\mathrm{EL}(L_s + L_n) = \mathrm{EL}(L_s)$.
  - **Section 2.2 (–)**: The energy function $E_L = \dot x\,\partial_{\dot x} L - L$, equivalence with the Legendre Hamiltonian, energy splitting $E_{\mathrm{tot}} = E_s - \partial_t \Phi$, the energy-rate identity $\mathrm{d}E/\mathrm{d}t = \dot x\,\mathrm{EL}(L) - \partial_t L$, exact characterization of null energy gauge terms $E_n = -\partial_t \Phi$ on open convex rectangles via $\partial_x \partial_t \Phi = 0$ ($\Phi(x, t) = A(x) + B(t)$), modified Lagrangians $L_s \pm E_n$ inducing forcing $\mathrm{EL}(L_s) = \pm \partial_x E_n$, and the constant-force gauge $\Phi_1(x, t) = c_1 x t$.
  - **Section 2.3 (–)**: The three separated gauge families $\Phi_{g1}$, $\Phi_{g2}$, $\Phi_{g3}$, their partial and summed null Lagrangians $L_{ng1}$, $L_{ng2}$, $L_{ng3}$, and their induced forces $F_{g1}$, $F_{g2}$, $F_{g3}$ (both as arbitrary finite sums and as locally dominated infinite series), together with the reduction hierarchy $\Phi_1 \subset \Phi_{g1} \subset \Phi_{g2} \subset \Phi_{g3}$.
  - **Section 3.1 (, Table 1)**: The altered simple harmonic oscillator $F(x) = -\varepsilon F_0 x$, all six driven oscillator and RLC systems in Table 1 (including complex 1D variational calculus for $F(t) = F_0 e^{it}$ and real/imaginary projections), explicit particular and resonant solutions, and identifications with $\Phi_{g1}$, $\Phi_{g2}$, $\Phi_{g3}$.
  - **Section 3.2 (, Table 2)**: General power nonlinearity gauges $\Phi(x, t) = -\frac{\varepsilon}{k+1} x^{k+1} t$ for $H(x) = -\varepsilon x^k$, all six nonlinear oscillator rows of Table 2 (quadratic, Duffing, quadratic+cubic, quartic, quintic, and higher-order $x^{2n+1}$), and combined forced-nonlinear oscillators such as the forced Duffing equation.
  - **Section 3.3**: Inverse null Lagrangians $1 / L_n$ as non-standard Lagrangians, proving $\mathrm{EL}(1/L_n) = 0 \iff \mathrm{d}L_n/\mathrm{d}t = 0$ (when $\partial_x \Phi \neq 0$ and $L_n \neq 0$) and deriving the explicit second-order ODE.
- **Axiom footprint**: Every declaration is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module & Section Map

| Source Section / Labels | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 (–) | `Papers/arxiv_2210_08144/Foundations.lean` | `totalLagrangian`, `nullLagrangianOfGauge`, `eulerLagrange1D_nullLagrangianOfGauge_eq_zero`, `isActionStationary_nullLagrangianOfGauge`, `eulerLagrange1D_totalLagrangian_gauge` |
| Section 2.2 (–) | `Papers/arxiv_2210_08144/Foundations.lean` | `energyFunction`, `energyFunction_eq_legendreHamiltonian`, `hasDerivAt_energyFunction`, `energyGaugeTerm`, `forall_eulerLagrange1D_energyGaugeTerm_eq_zero_iff`, `erratum_eq5_counterexample`, `modifiedLagrangian`, `eulerLagrange1D_modifiedLagrangian_eq_zero_iff`, `constForceGauge` |
| Section 2.3 (–) | `Papers/arxiv_2210_08144/GeneralGaugeFamilies.lean` | `monomialGaugeTerm`, `finiteGaugeG1`, `seriesGaugeG1`, `polyTimeGaugeTerm`, `finiteGaugeG2`, `seriesGaugeG2`, `forall_polyTimeForceTerm_one_eq_iff`, `erratum_f1_shift_counterexample`, `sepGaugeTerm`, `finiteGaugeG3`, `seriesGaugeG3` |
| Section 3.1, Table 1 Row 4 (`F(t) = F_0 e^{it}`) | `Papers/arxiv_2210_08144/ComplexVariational.lean` | `eulerLagrange1DC`, `totalTimeDerivC`, `eulerLagrange1DC_totalTimeDerivC_eq_zero`, `expForceGaugeC`, `expForceResonantSolC`, `eulerLagrange1DC_modified_expForceC`, `eulerLagrange1D_re_expForce_eq_zero`, `eulerLagrange1D_im_expForce_eq_zero` |
| Sections 3.1–3.3 (, , Tables 1 & 2, NSLs) | `Papers/arxiv_2210_08144/DynamicalApplications.lean` | `alteredSHOGauge`, `cosForceGauge`, `cosSqForceGauge`, `cosCubeForceGauge`, `trigCombForceGauge`, `rlcForceGauge`, `powerNonlinGauge`, `duffingOscGauge`, `eulerLagrange1D_modified_forcedDuffing_iff`, `invNullLagrangian`, `eulerLagrange1D_invNullLagrangian_eq_zero_iff` |
| Top-level export | `Papers/arxiv_2210_08144.lean` | Re-exports all four modules in `namespace Papers.arxiv_2210_08144` |

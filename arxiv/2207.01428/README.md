# Formalization of *A hierarchy of heat conduction laws* (`arXiv:2207.01428v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Filippo Dell'Oro, Vittorino Pata
- **Title**: *A hierarchy of heat conduction laws*
- **Preprint**: [`arXiv:2207.01428v1`](https://arxiv.org/abs/2207.01428) (submitted 2022-07-04, `math.AP`)
- **Primary Source**: `main.tex` (Sections 1–7)
- **Lean Namespace**: `Papers.arxiv_2207_01428.HeatConduction`

## Scope & Verification

Every original constitutive law, recursive coefficient definition and remark, inductive
derivation step, and evolution equation across Sections 1–7 of `arXiv:2207.01428v1` is
formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry` placeholders and zero custom axioms, accompanied by non-degenerate Fourier-mode
witnesses verifying joint satisfiability.

Scope disclosures:
- **Source typographical repairs (`## Formalization Notes`)**: `GurtinPipkinColemanGurtinLawOn` (`\eqref{GPCG}`,
  `main.tex:290`), `HeatLawOrderZeroMemOn` (`\eqref{0mem}`, `main.tex:430`),
  `betaCoeff_eq_zero_of_alphaCoeff_eq_zero` (`main.tex:637`), and
  `MGTMemTypeIRegularizedDiffEqOn` (`main.tex:765`) incorporate typographical corrections documented
  with compiling counterexamples in `## Formalization Notes`.
- **Cited background prose not formalized**: Section 1's heuristic infinite Taylor expansions from
  Quintanilla–Racke `[QUR]` (`main.tex:153-176`) and Section 3's cited linear solution semigroup,
  exponential stability, and blowup results on $H_0^1(\Omega) \times H_0^1(\Omega) \times L^2(\Omega)$
  from Kaltenbacher–Lasiecka–Marchand and Marchand–McDevitt–Triggiani `[KLM, MMT]`
  (`main.tex:507-526`) are literature context rather than original results derived in the paper
  and are left out of scope.

## Module Map

- [`Papers/arxiv_2207_01428.lean`](Papers/arxiv_2207_01428/): Root umbrella module re-exporting all
  eight formalization leaves.
- [`Papers/arxiv_2207_01428/Foundations.lean`](Papers/arxiv_2207_01428/Foundations.lean): Energy balance equation
  (`\eqref{BASE}`), spatial divergence and Laplacian linearity on `EuclideanSpace ℝ (Fin N)`,
  space-time Schwarz commutations (`\partial_t^k` with `\nabla`, `\mathrm{div}`, `\Delta`),
  bounded convex summable memory kernels, thermal chains `u_n` (`\partial_t u_n = u_{n-1}`), and
  Fourier-mode witnesses.
- [`Papers/arxiv_2207_01428/HierarchyCoeffs.lean`](Papers/arxiv_2207_01428/HierarchyCoeffs.lean): Recursive coefficient
  families `\alpha_n^i` (`\eqref{alfa}`) and `\beta_n^i` (`\eqref{beta}`), generating polynomial
  factorization, elementary symmetric sum representations, and vanishing/positivity criteria
  (Remarks 4.1 and 4.2).
- [`Papers/arxiv_2207_01428/Relaxations.lean`](Papers/arxiv_2207_01428/Relaxations.lean): Dual-phase-lag (`\eqref{UNO}`) and
  three-phase-lag (`\eqref{DUE}`) laws, classical Fourier law and heat equation, Maxwell–Cattaneo
  law and weakly damped wave equation, Gurtin–Pipkin and Coleman–Gurtin laws (`\eqref{GPCG}`
  counterexample and Volterra reduction, Remark 2.1), exponential-kernel relaxation (`\eqref{MC2}`,
  `\eqref{WSDWE}`, Remark 2.2), and Green–Naghdi type III law and strongly damped wave equation.
- [`Papers/arxiv_2207_01428/OrderOneMGT.lean`](Papers/arxiv_2207_01428/OrderOneMGT.lean): Heat law of order `0` with memory
  (`\eqref{0mem}`, counterexample, and differentiated-kernel viscoelasticity form), heat law of
  order `1` (`\eqref{order1}`), general and canonical Moore–Gibson–Thompson (MGT) equations
  (`\eqref{MGT}`, `\eqref{MGTr}`), stability number `\varkappa = b - c / a`, and joint
  Fourier-mode witnesses.
- [`Papers/arxiv_2207_01428/OrderNHierarchy.lean`](Papers/arxiv_2207_01428/OrderNHierarchy.lean): Indexed order-`1` law
  (`\eqref{order1new}`), heat conduction laws of arbitrary order `n` (`\eqref{ordern}`), evolution
  equations `\eqref{nmeno}` (`\kappa_n = 0`), fourth-order hyperbolic MGT equation (`n = 2`,
  `\beta_2^4 = 0`), and evolution equations `\eqref{npiu}` (`\kappa_n \ne 0`).
- [`Papers/arxiv_2207_01428/MemoryHierarchy.lean`](Papers/arxiv_2207_01428/MemoryHierarchy.lean): Memory-relaxed heat laws
  of order `n` (`\eqref{ordernmem}`), evolution equations `\eqref{aaa}` (`\kappa_{n+1} = 0`) and
  `\eqref{bbb}` (`\kappa_{n+1} \ne 0`), MGT equations with memory of type II (`\eqref{tipoII}`)
  and type I (Remark 5.1, `\omega_2 > 1`), integrated-kernel equivalence (`G(s)`), and
  differentiated-kernel regularized MGT equivalence (`\mu(s)`, `\varrho`).
- [`Papers/arxiv_2207_01428/InductiveProcedure.lean`](Papers/arxiv_2207_01428/InductiveProcedure.lean): Inductive derivation
  of the heat law of order `n + 1` from the memory-relaxed law of order `n` via exponential
  memory kernels `g_{n+1}(s) = \varepsilon_{n+1}^{-1} e^{-s/\varepsilon_{n+1}}` and Dirac limits
  `\varepsilon_{n+1} = 0`, full induction `heatLawOrderOn_of_memChain`, and joint Fourier-mode
  witnesses for orders `1` and `2`.
- [`Papers/arxiv_2207_01428/TenEquations.lean`](Papers/arxiv_2207_01428/TenEquations.lean): The ten notable evolution
  equations `(i)`–`(x)` of Section 7, their derivations from the hierarchy, and a joint
  non-degenerate Fourier-mode witness satisfying all ten equations.

## Formalization Notes

The notes below record typographical discrepancies observed in `main.tex`
(`arXiv:2207.01428v1`, 2022-07-04) together with their formal counterexamples (where the printed
formula fails under the paper's standing assumptions) and amended Lean formulations in
`Papers.arxiv_2207_01428.HeatConduction`.

### 1. Spurious trailing `= 0` in `\eqref{GPCG}` (Section 2.3, `main.tex:290`)

- **Source location**: `main.tex`, lines 288–291
  ( in Section 2.3 of `arXiv:2207.01428v1`), which prints:
  $$\boldsymbol{q} = -\omega\kappa\nabla u - (1-\omega)\kappa \int_0^\infty g(s)\nabla u(t-s)\,ds = 0.$$
- **Note**: Reading the trailing `= 0` literally forces both
  $\boldsymbol{q} \equiv \mathbf{0}$ and the right-hand side to vanish identically, which under the
  energy balance equation `\eqref{BASE}` (`\partial_t u + \mathrm{div}\,\boldsymbol{q} = 0`) forces
  $\partial_t u \equiv 0$, contradicting non-stationary solutions of `\eqref{GPCGE}` and `\eqref{MC2}`
  under the paper's standing assumptions ($\omega \in [0, 1)$, $\kappa > 0$, and normalized bounded
  convex summable memory kernel $g$).
- **Compiling counterexample**:
  `Papers.arxiv_2207_01428.HeatConduction.erratum_gpcg_counterexample` in
  `Papers/arxiv_2207_01428/Relaxations.lean` exhibits for every $N > 0$ the global smooth solution
  $u(\boldsymbol{x}, t) = e^{-t} \cos(x_0)$, $\boldsymbol{q} = -\nabla u$, with $\omega = 1/2$,
  $\kappa = 2/3$, and normalized exponential kernel $g(s) = 2 e^{-2s}$, proving energy balance
  (`EnergyBalanceOn`), `IsMemoryKernel g`, and `GurtinPipkinColemanGurtinLawOn`, while at
  $\boldsymbol{x}_0 = (\pi/2, 0, \dots, 0)$ and $t = 0$ we have $\boldsymbol{q}(\boldsymbol{x}_0, 0) \neq \mathbf{0}$
  and the literal `= 0` equation is false.
- **Repair in Lean**: `GurtinPipkinColemanGurtinLawOn` omits the stray `= 0`, preserving the
  intended constitutive equality used to derive `\eqref{GPCGE}` (`GurtinPipkinColemanGurtinEqOn`)
  and `\eqref{MC2}` (`ExponentialRelaxedFourierLawOn`).

### 2. Spurious trailing `= 0.` in `\eqref{0mem}` (Section 3, `main.tex:428-430`)

- **Source location**: `main.tex`, lines 427–431
  ( in Section 3 of `arXiv:2207.01428v1`), which prints:
  $$\boldsymbol{q} = -\omega\kappa\nabla u - (1-\omega)\kappa \int_0^\infty g(s)\nabla u(t-s)\,ds - \kappa_1\nabla u_1 = 0.$$
- **Note**: As in `\eqref{GPCG}`, the trailing `= 0.` literally sets
  $\boldsymbol{q} \equiv \mathbf{0}$, contradicting energy balance `\eqref{BASE}` for
  non-stationary solutions of `\eqref{0memE}` and `\eqref{order1}` under the standing assumptions
  ($\omega \in [0, 1)$, $\kappa, \kappa_1 > 0$, $\partial_t u_1 = u$, `IsMemoryKernel g`).
- **Compiling counterexample**:
  `Papers.arxiv_2207_01428.HeatConduction.erratum_orderZeroMem_counterexample` in
  `Papers/arxiv_2207_01428/OrderOneMGT.lean` constructs for every $N > 0$ the global smooth
  thermal chain $u_k(\boldsymbol{x}, t) = (-1)^k e^{-t} \cos(x_0)$ and $\boldsymbol{q} = -\nabla u_0$
  with $\omega = 1/2$, $\kappa = 1$, $\kappa_1 = 1/2$, and $g(s) = 2 e^{-2s}$, proving
  `IsMemoryKernel g`, `IsThermalChainOn`, `EnergyBalanceOn`, and `HeatLawOrderZeroMemOn`, while
  showing $\boldsymbol{q}(\boldsymbol{x}_0, 0) \neq \mathbf{0}$ at $\boldsymbol{x}_0 = (\pi/2, 0, \dots, 0)$
  and giving a counterexample to the literal `= 0.` display.
- **Repair in Lean**: `HeatLawOrderZeroMemOn` omits the stray `= 0.`, matching the intended
  constitutive law used in `\eqref{0memE}` (`OrderZeroMemEqOn`) and `\eqref{order1}`
  (`HeatLawOrderOneOn`).

### 3. Minor displayed-formula typography notes (`main.tex:637`, `main.tex:765`)

- **Remark 4.2(iii) (`main.tex:637`)**: The displayed chain of equalities omits the second equals
  sign (`\beta_n^{2n}=\ldots\beta_n^{2n-k}=0.`);
  `Papers.arxiv_2207_01428.HeatConduction.betaCoeff_eq_zero_of_alphaCoeff_eq_zero` proves the
  intended vanishing `betaCoeff ε ω κ n j = 0` for all $2n - k \le j \le 2n$.
- **Section 5, differentiated regularized MGT equation of type I (`main.tex:765`)**: The displayed
  PDE ends with `+\int_0^\infty \mu(s)\Delta u_2(t-s)\,ds,` omitting `= 0` before the comma;
  `Papers.arxiv_2207_01428.HeatConduction.MGTMemTypeIRegularizedDiffEqOn` supplies the trailing
  `= 0` consistent with all other evolution equations in Section 5.

## Source & Attribution

- **Title**: *A hierarchy of heat conduction laws*
- **Authors / Creators**: Filippo Dell'Oro, Vittorino Pata
- **Source Preprint**: [`arXiv:2207.01428v1`](https://arxiv.org/abs/2207.01428) (2022-07-04)
- **Copyright Notice**: Copyright © 2022 Filippo Dell'Oro and Vittorino Pata.
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legalcode:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: Provided without warranties as stated in CC BY 4.0 Section 5.
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4
  formalization and accompanying documentation adapted from the source LaTeX preprint
  (`main.tex`).
- **Non-Endorsement Notice**: No endorsement by the original authors or licensor is implied.

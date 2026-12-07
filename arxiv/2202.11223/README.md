# Formalization of `arXiv:2202.11223v1` (`MomentClosure.tex`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Correlation function of a random scalar field evolving with a rapidly fluctuating Gaussian process*
- **Author(s)**: Jared C. Bronski, Lingyun Ding, Richard M. McLaughlin
- **Copyright**: Copyright © 2022 Jared C. Bronski, Lingyun Ding, Richard M. McLaughlin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.11223 (`arXiv:2202.11223v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This project formalizes the mathematical definitions, constructions, calculations, and theorems in the compiled body of `MomentClosure.tex` (`arXiv:2202.11223v1`, lines 1–1187 up to `\end{document}`, excluding `%`-comments and the `\begin{comment}` block in lines 407–447).

- **Standard Lean axioms**: All results in Sections 2, 3, 4, 5, 6.1, and 6.2 — including the deterministic/Feynman–Kac/Black–Scholes PDE and pathwise kernel parts of Section 6.2 (`RandomStrainFlow.lean`), Lemma 6.1 (`strain_neg_moment_recurrence` in `PaperLib.Probability.BrownianMotion.ExponentialFunctional.Recurrence`), Lemma 6.2 (Dufresne's complex-moment formula via `PaperLib.Probability.BrownianMotion.ExponentialFunctional.DufresneMoments`), Lemma 6.3 (the $\coth$ integral formula for $\mathbb{E}[A_t^{-1}]$), Bougerol's $t^{-1/2}$ identity, the $\mathcal{O}(t^{-7/2})$ variance expansion, the general negative-moment asymptotics driving `tendsto_normalizedCentralMoment_strainOriginScalar_atTop` in `RandomStrainMoments.lean`, and the Section 3, Section 6.1, and Section 6.2 errata counterexamples (`printed_eq7_drift_discrepancy_strainFlow`, `printed_eq47_offDiag_discrepancy_unsteadyShear`, `printed_pos_moment_asymptotic_false_at_two`) — are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Errata & benign typographical notes**: Three mathematical statement discrepancies in `arXiv:2202.11223v1` (Section 3 Eq. (7), Section 6.1 Eq. (47), and Section 6.2 Eq. (62)) are documented with compiling Lean counterexamples and repaired formulations in [Formalization Notes](#formalization-notes). Several minor typographical slips that do not alter the paper's intended results are aligned cleanly in the Lean definitions and noted in module docstrings:
  - Eq. (9) (line 226) prints $y\partial_{x_j}$ without the coordinate subscript $j$ written in prose line 223 ($y_j \partial_{x_j}$).
  - Eq. (36) (line 498) omits the normalizing volume prefactor $(L_t L_x^d)^{-1}$ used in Eqs. (37) and (43).
  - Nondimensionalization in lines 473–489 sets $\mathrm{Pe} = L^2 g^2 / \kappa$ while Eq. (34) drops the $1/2$ factor from Eq. (8); `solvesSpatialEvolution_nondimensionalize` uses the consistent scaling $\mathrm{Pe}^2 = g^2 V_0^2 / (2\kappa)$, and `homogCellOp` / `SolvesCellProblem` use $\mathrm{Pe}^2$ from line 519 rather than the misprinted $\mathrm{Pe}$ in Eq. (43) (line 546) and Eq. (45) (lines 564, 566).
  - Eq. (51) (line 618) prints $-rV$ in place of $-rf$ in the Black–Scholes equation for $f$.
  - Line 709 prints $\mathrm{var}(E_t)^{n/2}$ in place of $\mathrm{Var}[X_t]^{n/2}$ in the denominator of the normalized central moment.

## Module Map

Module directory: [`Papers/arxiv_2202_11223/`](Papers/arxiv_2202_11223/) (`Papers.arxiv_2202_11223.*`).

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| [`PreliminariesFeynmanKac.lean`](Papers/arxiv_2202_11223/PreliminariesFeynmanKac.lean) | Sections 2–3 | $N$-point observables, enlarged-space evolution, Stratonovich/Itô generators, Eq. (7) counterexample & repair, Majda shear Eq. (9) |
| [`MajdaStochastic.lean`](Papers/arxiv_2202_11223/MajdaStochastic.lean) | Section 3 | Explicit backward SDEs on `MultiWienerSpace` and Eq. (8)–(9) verification for $T_I(x, y) = x^2$ and $T_I(x, y) = x$ |
| [`OrnsteinUhlenbeckLimit.lean`](Papers/arxiv_2202_11223/OrnsteinUhlenbeckLimit.lean) | Section 4 | Stationary OU covariance, white-noise approximate identity, Resnick augmented PDE, multi-OU generalization, Gaussian projection |
| [`OrnsteinUhlenbeckPerturbation.lean`](Papers/arxiv_2202_11223/OrnsteinUhlenbeckPerturbation.lean) | Section 4 | Gaussian Dirichlet form, `ouHermiteOp` kernel characterization, $\gamma^{-1/2}$ asymptotic hierarchy & white-noise PDE limit |
| [`OrnsteinUhlenbeckShear.lean`](Papers/arxiv_2202_11223/OrnsteinUhlenbeckShear.lean) | Section 4 | Closed-form Resnick linear-shear solution, multi-OU $N$-point lift, $O(\gamma^{-1})$ convergence to white-noise Feynman–Kac |
| [`SimplexPropagator.lean`](Papers/arxiv_2202_11223/SimplexPropagator.lean) | Section 5 | General operator $C + \xi V$, linearized Kuramoto–Sivashinsky, Gaussian propagator moment, $n$-simplex $\Omega_n(t)$, delta contraction |
| [`ClusterContraction.lean`](Papers/arxiv_2202_11223/ClusterContraction.lean) | Section 5 | Algebraic operator-product expansion and centered-Gaussian Wick cluster expectation at orders $1$–$4$ |
| [`WhiteNoiseLimit.lean`](Papers/arxiv_2202_11223/WhiteNoiseLimit.lean) | Section 5 | Multi-pair Wick contraction on $\Omega_n(t)$, fourth-order cluster expansion, Gaussian Picard–Dyson Bochner interchange |
| [`PicardDysonLimit.lean`](Papers/arxiv_2202_11223/PicardDysonLimit.lean) | Section 5 | Adjacent-contraction bijection, all-order Picard–Dyson white-noise limit, finite-correlation matrix counterexample |
| [`PeriodicHomogenization.lean`](Papers/arxiv_2202_11223/PeriodicHomogenization.lean) | Section 6.1 | Fast-scale rescaling, nondimensionalization, periodic cell averages, integration-by-parts identities |
| [`HomogenizationHierarchy.lean`](Papers/arxiv_2202_11223/HomogenizationHierarchy.lean) | Section 6.1 | Two-scale chain rules, cell-operator rigidity, cell problem, $O(\epsilon^0)$ effective diffusivity tensor $\Lambda_d$ |
| [`PeriodicHomogenizationNPoint.lean`](Papers/arxiv_2202_11223/PeriodicHomogenizationNPoint.lean) | Section 6.1 | Enhanced diffusivity coercivity, $O(\epsilon)$ residual, $N$-point tensor blocks, Eq. (47) unsteady shear counterexample & repair |
| [`RandomStrainFlow.lean`](Papers/arxiv_2202_11223/RandomStrainFlow.lean) | Section 6.2 | 2D strain moment PDE, Black–Scholes duality at $\kappa = 0$, `arsinh` transformation, closed-form mean & pathwise kernels |
| [`RandomStrainMoments.lean`](Papers/arxiv_2202_11223/RandomStrainMoments.lean) | Section 6.2 | Exponential Brownian functional recurrences/moments, $\mathrm{Var}[X_t]$ expansion, Eq. (62) counterexample & repair, intermittency divergence |

### Reusable `PaperLib` Modules Added

- `PaperLib/Probability/BrownianMotion/ExponentialFunctional/{Basic,Kernel,DufresneMoments,Recurrence,NegativeMoments,Asymptotics}.lean`: Yor's exponential functional $A_t^{(\mu)}$, Laplace-method three-term asymptotics for $\mathbb{E}[A_t^{-1}]$, Dufresne's complex moment theorem (`DufresneMoments`), Matsumoto–Yor differential recurrence (`Recurrence`), positive-moment $L^2$ growth and negative-moment Mellin/Laplace asymptotics (`NegativeMoments`, `Asymptotics`).

## Formalization Notes

This section records mathematical statement discrepancies identified while formalizing the compiled LaTeX source `MomentClosure.tex` of `arXiv:2202.11223v1` (Jared C. Bronski, Lingyun Ding, and Richard M. McLaughlin, *"Correlation function of a random scalar field evolving with a rapidly fluctuating Gaussian process"*). Purely typographical index or prefactor misprints that do not change the paper's intended equations (such as Eq. (9), Eq. (36), Eq. (43)/(45), Eq. (51), and line 709) are summarized in the [Scope](#scope) section above.

### 1. Section 3, Eq. (7): Stratonovich-to-Itô Drift Factor $1/2$

- **Compiled location**: `MomentClosure.tex`, Section 3, lines 212–216, Eq. (7) of `arXiv:2202.11223v1`.
- **Printed claim**: Converting the backward Stratonovich SDE of Eq. (6),
  $$\mathrm{d}\mathbf{X}(s) = -g\mathbf{v}(\mathbf{X}(s), t - s) \circ \mathrm{d}\tilde{B}(s) + \sqrt{2\kappa}\,\mathrm{d}\mathbf{B}(s),$$
  into Itô form is printed as
  $$\mathrm{d}\mathbf{X}(s) = g^2 (\nabla \mathbf{v}(\mathbf{X}(s), t - s)) \mathbf{v}(\mathbf{X}(s), t - s)\,\mathrm{d}t - g\mathbf{v}(\mathbf{X}(s), t - s)\,\mathrm{d}\tilde{B}(s) + \sqrt{2\kappa}\,\mathrm{d}\mathbf{B}(s).$$
- **Mathematical discrepancy**: The drift term omits the Stratonovich-to-Itô factor $\frac{1}{2}$ (and prints $\mathrm{d}t$ instead of $\mathrm{d}s$). Because the noise vector field is $-g\mathbf{v}$ driven by a scalar Brownian motion $\tilde{B}$, the Stratonovich-to-Itô drift correction is $\frac{1}{2} (-g\nabla\mathbf{v})(-g\mathbf{v}) = \frac{1}{2} g^2 (D\mathbf{v})\mathbf{v}$. Using the unhalved drift `printedEq7DriftVec` adds a spurious term $\frac{1}{2} g^2 \langle (D\mathbf{v}(\mathbf{x}))\mathbf{v}(\mathbf{x}), \nabla\Psi(\mathbf{x})\rangle$ to the infinitesimal generator (`itoGenerator_printedEq7_eq_whiteNoiseMomentOp_add` in `Papers/arxiv_2202_11223/PreliminariesFeynmanKac.lean`), so it fails to match Eq. (8).
- **Lean counterexample**: [`printed_eq7_drift_discrepancy_strainFlow`](Papers/arxiv_2202_11223/PreliminariesFeynmanKac.lean) evaluates the operators on the paper's smooth divergence-free 2D hyperbolic strain flow `strainFlow2D` ($\mathbf{v}(x, y) = (x, -y)$) with $\kappa = 1$, $g = 1$, and $\Psi(x, y) = x^2$ at $\mathbf{z}_0 = (1, 0)$: `whiteNoiseMomentOp` (Eq. (8)) and the repaired Itô generator both yield $4$, whereas `backwardSDEItoGenerator` with `printedEq7DriftVec` yields $5 \neq 4$.
- **Repaired formalization**: `repairedItoDriftVec g v x = (g ^ 2 / 2) • fderiv ℝ v x (v x)` restores exact equality between the Itô generator (`itoGenerator_repaired_eq_whiteNoiseMomentOp`), the Stratonovich generator of Eq. (6) (`stratonovichDiffusionOp_eq_whiteNoiseMomentOp`), and the white-noise moment-closure operator in Eq. (8).

### 2. Section 6.1, Eq. (47): Off-Diagonal Diffusivity Blocks for Time-Periodic Flows

- **Compiled location**: `MomentClosure.tex`, Section 6.1, lines 578–585, Eq. (47) of `arXiv:2202.11223v1`.
- **Printed claim**: For distinct spatial configuration slots $i \neq j$, the $2 \times 2$ off-diagonal block entries of $\Lambda_{2N}$ are written with completely factored space-time cell averages, e.g.,
  $$(\Lambda_{2N})_{2i-1, 2j-1} = \mathrm{Pe}^2 \left( \langle u \rangle_{\mathbf{y},\tau}^2 + \langle u \rangle_{\mathbf{y},\tau} \langle (u\partial_x + v\partial_y)\theta_1 \rangle_{\mathbf{y},\tau} \right),$$
  and similarly with separate $\langle \cdot \rangle_{\mathbf{y},\tau}$ averages for $(\Lambda_{2N})_{2i-1, 2j}$, $(\Lambda_{2N})_{2i, 2j-1}$, and $(\Lambda_{2N})_{2i, 2j}$.
- **Mathematical discrepancy**: In the $N$-point periodic cell problem (lines 554–568), the $N$ configuration slots carry independent spatial fast coordinates $\mathbf{y}_1, \dots, \mathbf{y}_N \in [0, L_y]^2$ but share the **single** fast time variable $\tau = t/\epsilon^2$. Fubini factorization therefore applies over $\mathbf{y}_i$ and $\mathbf{y}_j$ *inside* the $\tau$-average, leaving a single outer temporal average over $[0, L_\tau]$ rather than the product of separate temporal averages. While Eq. (47) agrees with the exact tensor whenever the velocity and cell correctors are steady (`effectiveDiffusivityMatrix_nPoint_offDiag_eq_printedEq47_of_steady` in `Papers/arxiv_2202_11223/PeriodicHomogenizationNPoint.lean`), it fails for time-periodic flows (and also conflicts with line 596 of the same section for unsteady shear $\mathbf{w} = (u(y, \tau), 0)$).
- **Lean counterexample**: [`printed_eq47_offDiag_discrepancy_unsteadyShear`](Papers/arxiv_2202_11223/PeriodicHomogenizationNPoint.lean) instantiates the smooth $1$-spatially periodic, $1$-temporally periodic, divergence-free unsteady 2D shear flow `unsteadyCosShear2D` ($\mathbf{w}(\mathbf{y}, \tau) = (\cos(2\pi\tau), 0)$) with $N = 2$ and any $\mathrm{Pe} \neq 0$: $\boldsymbol{\theta} = \mathbf{0}$ is the unique zero-mean periodic cell solution (`solvesCellProblem_zero_periodicShear2D`, `eq_zero_of_solvesCellProblem_periodicShear2D`), `printedEq47OffDiagEntry` evaluates to $0$, and the true $(0, 0)$-entry of the $(0, 1)$ off-diagonal block of $\Lambda_4$ equals $\mathrm{Pe}^2 \int_0^1 \cos^2(2\pi\tau)\,\mathrm{d}\tau = \mathrm{Pe}^2 / 2 \neq 0$ (matching line 596).
- **Repaired formalization**: [`effectiveDiffusivityMatrix_nPoint_offDiag`](Papers/arxiv_2202_11223/PeriodicHomogenizationNPoint.lean) proves the exact $N$-point off-diagonal formula for general periodic time-dependent flows:
  $$(\Lambda_{Nd})_{(i,a),(j,b)} = \mathrm{Pe}^2 L_\tau^{-1} \int_0^{L_\tau} \langle w_a(\cdot, \tau) \rangle_{\mathbf{y}} \langle w_b(\cdot, \tau) + (\mathbf{w}(\cdot,\tau) \cdot \nabla_{\mathbf{y}}) \theta_b(\cdot, \tau) \rangle_{\mathbf{y}}\,\mathrm{d}\tau \qquad (i \neq j).$$

### 3. Section 6.2, Eq. (62): Positive vs. Negative Moment Exponent of $A_t$

- **Compiled location**: `MomentClosure.tex`, Section 6.2, lines 698–703, Eq. (62) of `arXiv:2202.11223v1`.
- **Printed claim**: Invoking Lemma 6.1 (the negative-moment recurrence relation, Eq. (55)), Eq. (62) writes
  $$\mathbb{E}[A_t^n] = \frac{\Gamma(n)}{\sqrt{\pi}\,2^{\frac{1}{2} - n}} t^{-\frac{1}{2}} + \mathcal{O}(t^{-1}), \qquad \frac{n}{2} \in \mathbb{Z}^+,$$
  with prose line 703 adding that the relation also holds for positive real $n$.
- **Mathematical discrepancy**: The left-hand side omits the minus sign in the exponent of the exponential Brownian functional $A_t = \int_0^t e^{2 B_s}\,\mathrm{d}s$. Both Lemma 6.1 (Eq. (55)) and the subsequent application to $X_t^n = g^n (4\pi)^{-n/2} A_{g^2 t}^{-n/2}$ (Eq. (63), lines 704–707) require the negative moment $\mathbb{E}[A_t^{-n}]$. In contrast, every positive moment $\mathbb{E}[A_t^n]$ ($n > 0$) grows exponentially as $t \to \infty$ rather than decaying as $\mathcal{O}(t^{-1/2})$.
- **Lean counterexample**: [`printed_pos_moment_asymptotic_false_at_two`](Papers/arxiv_2202_11223/RandomStrainMoments.lean) proves under standard Lean axioms alone on canonical Wiener space `(gluedWienerProcess, stdWienerInfinitePi)` at $n = 2$ (satisfying $n/2 = 1 \in \mathbb{Z}^+$) that the printed $\mathcal{O}(t^{-1})$ relation is false, because $\mathbb{E}[A_t^2] = (e^{8t} - 4e^{2t} + 3)/24$ satisfies $\sqrt{t}\,\mathbb{E}[A_t^2] \to +\infty$ as $t \to \infty$ (`tendsto_sqrt_mul_integral_sq_expBrownianFunctional_atTop` in `PaperLib/Probability/BrownianMotion/ExponentialFunctional/Basic.lean`).
- **Repaired formalization**: [`repaired_neg_moment_asymptotic_rpow`](Papers/arxiv_2202_11223/RandomStrainMoments.lean) and [`repaired_neg_moment_asymptotic_inv`](Papers/arxiv_2202_11223/RandomStrainMoments.lean) prove the repaired asymptotic expansion for all real $n > 0$:
  $$\mathbb{E}[A_t^{-n}] - \frac{\Gamma(n)}{\sqrt{\pi}\,2^{\frac{1}{2} - n}} t^{-\frac{1}{2}} = \mathcal{O}(t^{-3/2}) \quad (\text{hence } \mathcal{O}(t^{-1})),$$
  from which Eq. (63) (`rpow_strainOriginScalar_asymptotic_rpow`, `rpow_strainOriginScalar_asymptotic_inv`) follows directly.

# On Robust Regulation of PDEs: from Abstract Methods to PDE Controllers

Formalization in Lean 4 of Lassi Paunonen and Jukka-Pekka Humaloja, *On Robust Regulation of PDEs: from Abstract Methods to PDE Controllers*, `arXiv:2203.09871v1`.

## Source & Attribution

- **Title**: *On Robust Regulation of PDEs: from Abstract Methods to PDE Controllers*
- **Author(s)**: Lassi Paunonen, Jukka-Pekka Humaloja
- **Copyright**: Copyright © 2022 Lassi Paunonen, Jukka-Pekka Humaloja (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.09871 (`arXiv:2203.09871v1`); DOI: https://doi.org/10.1109/CDC51059.2022.9993119; IEEE Conference on Decision and Control (CDC), pages 7352–7357, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

This development formalizes the mathematical definitions, assumptions, lemmas, theorems, remarks, and the constructive 1D Neumann heat equation example from `arXiv:2203.09871v1` (`PauHumCDC22-arXiv-ver2.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Problem & Plant Formulation (Section 2)**: Sinusoidal reference and disturbance signals over ordered exosystem frequencies $0 = \omega_0 < \omega_1 < \dots < \omega_q$, locally square-integrable and exponentially weighted $L^2$ trajectory spaces, regular linear systems $(A, [B, B_d], C, [D, D_d])$ on complex Hilbert spaces via `TauCeti.Semigroups.StronglyContinuousSemigroup` and `LinearPMap`, admissible input channels (`AdmissibleControlOperator`), weak solutions against $D(A^*)$, stabilizability by bounded state feedback $K_0 \in \mathcal{L}(X, U)$ and bounded output injection $L \in \mathcal{L}(Y, X)$ (`Assumption 2.1`, `Remark 2.2`), absence of imaginary transmission zeros (`Assumption 2.3`), and the Robust Output Regulation Problem.
- **Observer-Based Robust Controller Design (Section 3)**: Construction of the internal model state space $Z_0 = \mathbb{C}^{p(2q+1)}$, block-diagonal skew-adjoint oscillator dynamics $G_1$, error input $G_2$, frequency-response operators $B_1$ and $H_K$, and feedback gains $K_1 = -B_1^*$ and $K_2 = K_0 + K_1 H_K$ (`Definition 3.1`), together with unconditional proofs of Hautus controllability of $(G_1, B_1)$, Hurwitz stability of $G_1 + B_1 K_1$, Weiss closed-loop $\Lambda$-extension regularity (`Lemma 3.3`), concrete construction of the observer-based PDE–ODE error feedback controller `observerController` and closed loop `observerClosedLoop` solving the Robust Output Regulation Problem (`Theorem 3.2`), and controller parameter dependency (`Remark 3.4`).
- **Controller Parameter Computation (Section 4)**: Augmented state-feedback transfer function $[P_K(\lambda), P_{KI}(\lambda)]$, harmonic steady-state and weak Laplace characterizations (`Subsection 4.1`), abstract Boundary Control System boundary value problem (`Remark 4.1`), the Sylvester equation $G_1 H_K = H_K (A + B K_0) + G_2 (C_\Lambda + D K_0)$ on $D(A + B K_0)$ (`Remark 4.2`), open-loop resolvent perturbation formulas (`Subsection 4.2`), closed-loop gain perturbation bounds, and finite-rank orthonormal-basis truncation $H_K^N \to H_K$ (`Subsection 4.3`).
- **Neumann-Controlled Heat Equations (Section 5)**: General 1D and 2D Neumann heat equation model (`NeumannHeatSystemModel`), instability from the zero eigenvalue $\lambda_0 = 0$, coupled PDE–ODE error-feedback controller formulation, and elliptic Robin/Neumann boundary value problem characterizations, together with a complete constructive spectral realization on $\Omega = (a, b)$ (`a < b`) proving boundary admissibility, Weiss regularity, instability of the open-loop semigroup, explicit rank-one distributed state-feedback and output-injection stabilization (`Assumption 2.1`), absence of imaginary transmission zeros (`Assumption 2.3`), and unconditional end-to-end robust output regulation (`heatObserverBasedController1D_main`, `heatObserverBasedController1D_symmetric_main`). Numerical MATLAB simulations (Fig. 2) and external 2D LQR existence (`[BanIto97]`) are outside the formalized scope.

## Module Map

- `Papers/arxiv_2203_09871.lean` — Root module importing all components of the formalization.
- `Papers/arxiv_2203_09871/RegularSystem.lean` — Section 2: exosystem signals, regular linear systems, admissible channels, weak trajectories, stabilizability, transmission zeros, and the Robust Output Regulation Problem.
- `Papers/arxiv_2203_09871/AdmissiblePerturbation.lean` — Duhamel fixed-point perturbations, mild/weak trajectories, and closed-loop output feedback on regular linear systems.
- `Papers/arxiv_2203_09871/ParameterComputation.lean` — Section 4: harmonic steady states, weak Laplace equations, Boundary Control System BVP (`Remark 4.1`), Sylvester equation (`Remark 4.2`), perturbation formulas (`Subsection 4.2`), and finite-rank approximations (`Subsection 4.3`).
- `Papers/arxiv_2203_09871/ClosedLoopWellPosed.lean` — Canonical closed-loop semigroup and mild/weak trajectory existence and uniqueness (`canonicalClosedLoop`).
- `Papers/arxiv_2203_09871/AdmissibleOutput.lean` — Operator-theoretic admissible controller outputs (`AdmissibleControllerOutput`) and unforced/forced $L^2_{\mathrm{loc}}$ trajectory regularity.
- `Papers/arxiv_2203_09871/WeissRegularity.lean` — Weiss (1994) Theorem 5.5 closed-loop $\Lambda$-extension domain inclusion and output identity (`Lemma 3.3` foundation).
- `Papers/arxiv_2203_09871/ObserverDynamics.lean` — Construction of the observer-based controller semigroup on $Z_0 \oplus_2 X$ via contraction fixed points.
- `Papers/arxiv_2203_09871/ObserverGenerator.lean` — Generator domain, weak PDE observer integral identity, and admissibility of $Q$ (`[TucWei14, Thm. 5.17]`) for `generalObserverController`.
- `Papers/arxiv_2203_09871/ObserverStability.lean` — Block-triangular similarity transform and exponential stability of the observer-based closed-loop semigroup.
- `Papers/arxiv_2203_09871/ObserverRORP.lean` — Closed-loop Sylvester regulator equations and unconditional proof of `SolvesRORP` (`[Pau16a, Thm. 15]` specialized to the observer controller).
- `Papers/arxiv_2203_09871/ControllerDesign.lean` — Section 3: internal model operators, Hautus controllability, Hurwitz stabilization, closed-loop structure (`Lemma 3.3`), concrete observer-based controller (`Theorem 3.2`), and `Remark 3.4`.
- `Papers/arxiv_2203_09871/DiagonalSemigroup.lean` — Spectral diagonal $C_0$-semigroups and rank-one similarity conjugations on $\ell^2(\mathbb{N}; \mathbb{C})$.
- `Papers/arxiv_2203_09871/HeatInputChannel1D.lean` — 1D Sobolev embedding, scalar boundary input map `lpInputMap`, Tonelli $\ell^1$/$L^2$ bounds, and real-ray Weiss limits.
- `Papers/arxiv_2203_09871/HeatRegularity1D.lean` — Scalar boundary `AdmissibleControlOperator`, unforced/state-input observation $L^2$-regularity, and integrated output identity.
- `Papers/arxiv_2203_09871/HeatEquation1D.lean` — Constructive 1D Neumann heat equation on $(a, b)$ as a `RegularLinearSystem` and multi-channel `PlantWithDisturbance`.
- `Papers/arxiv_2203_09871/HeatOutputInjection1D.lean` — Shifted heat multipliers, similarity isomorphisms, and Weiss regularity of the output-injection stabilized 1D heat system.
- `Papers/arxiv_2203_09871/HeatStabilization1D.lean` — Complete `FeedbackStabilizable` instantiation (`Assumption 2.1`) and imaginary-axis non-vanishing (`Assumption 2.3`) for the 1D Neumann heat equation.
- `Papers/arxiv_2203_09871/HeatEquation.lean` — Section 5: general 1D/2D Neumann heat model, PDE–ODE controller, elliptic BVP, and unconditional end-to-end 1D heat equation robust regulation theorems.

# High-order implicit time integration scheme with controllable numerical dissipation based on mixed-order Padé expansions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalized source: `HighOrderTimeIntgNumDamping.tex` (`arXiv:2206.04183`, dated `2022-10-05`; *Computers & Structures* Vol. 285 (2023), 107071).

None.

## Source & Attribution

- **Title**: *High-order implicit time integration scheme with controllable numerical dissipation based on mixed-order Padé expansions*
- **Author(s)**: Chongmin Song, Xiaoran Zhang, Sascha Eisenträger, Ankit Ankit
- **Copyright**: Copyright © 2022 Chongmin Song, Xiaoran Zhang, Sascha Eisenträger, Ankit Ankit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.04183 (`arXiv:2206.04183v2`, preprint dated `2022-10-05`); DOI: https://doi.org/10.1016/j.compstruc.2023.107071; *Computers & Structures* (2023), Vol. 285, Elsevier BV, p. 107071
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems live inside `namespace Papers.arxiv_2206_04183` and are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

- **Formalized mathematical core (Sections 2–5 of `HighOrderTimeIntgNumDamping.tex`)**:
  - Dimensionless time, forced second-order structural dynamics ODEs, state-space block matrix $\mathbf{A}$, and two-way equivalence with the first-order Duhamel variation-of-constants solution and midpoint polynomial forcing recurrences $\mathbf{B}_k$.
  - Matrix mixed-order Padé operators $\mathbf{P}(\mathbf{A})$ and $\mathbf{Q}(\mathbf{A})$, commutation, $O(\|\mathbf{A}\|^{L+M+1})$ vs. diagonal $O(\|\mathbf{A}\|^{2M+1})$ error bounds with sharpness of the order drop for $L < M$ and $\alpha \neq 1$, and unconditional invertibility of the quadratic dynamic pencils and $\mathbf{Q}(\mathbf{A})$ for $\mathbf{M} \succ 0$, $\mathbf{C}, \mathbf{K} \succeq 0$, $\Delta t \ge 0$, $1 \le M$, $M - 2 \le L \le M$, and $\alpha \in [0, 1]$.
  - Recursive Padé forcing matrices $\mathbf{C}_k$, $O(\|\mathbf{A}\|^{L+M-k})$ forcing consistency, step-consistency defect identity, real linear and complex-conjugate-pair denominator factorizations, successive $M$-stage linear solves, and real/complex $n \oplus n$ Newmark-type block reductions.
  - Undamped generalized-eigenbasis modal decoupling, polar amplification quantities ($\rho$, $\bar{\Omega}$, $\bar{\omega}$, $\bar{T}$, $\bar{\zeta}$, amplitude ratio), diagonal unimodularity ($\rho = 1$), exact imaginary-axis energy identity ($1 - \rho^2 = (1 - \alpha^2)(2\pi x)^{2M}/\|Q(2\pi x \mathrm{i})\|^2$), high-frequency spectral radius limit $\rho_\infty = \alpha$, low-frequency asymptotics (phase error $O(x^{L+M+1})$, relative period error $O(x^{L+M})$ vs. $O(x^{2M})$, damping ratio $\bar{\zeta} = O(x^{2M-1}) \to 0$), and the HHT-$\alpha$ high-frequency characteristic cubic limit bounding $|t| \le (1 + \alpha)/(1 - \alpha)$ on $[-1/3, 0]$.
- **Unformalized empirical/numerical sections (Section 6)**:
  - Section 6 finite-element and scaled-boundary finite-element case studies (3-DOF benchmark, 1D rods, 2D square scalar wave benchmark, 2D Lamb problem, 3D X-ray CT octree sandwich panel) and numerical/Mathematica plots are engineering simulation benchmarks outside the scope of this formalization.

## Module Structure & Source Mapping

| Module / Supporting Library | Mathematical Content & Source Mapping |
|:--- |:--- |
| `Papers/arxiv_2206_04183.lean` | Entry module re-exporting all paper modules. |
| `Papers/arxiv_2206_04183/Defs.lean` | Section 2–3 core definitions (`dimensionlessTime`, `IsSecondOrderForcedODE`, `stateSpaceMatrix`, `undampedStateSpaceMatrix`, `stateSpaceForce`, `stateSpaceVector`, `matrixMixedPadeNum`, `matrixMixedPadeDenom`) and non-commuting `Fin 2` witnesses. |
| `Papers/arxiv_2206_04183/MixedPadeMatrix.lean` | Section 3–4 matrix Padé degrees, commutation, Banach/operator-norm truncation bounds and sharpness, and unconditional invertibility of dynamic quadratic pencils and $\mathbf{Q}(\mathbf{A})$. |
| `Papers/arxiv_2206_04183/StateSpaceODE.lean` | Section 2 dimensionless-time chain rule, second-order to first-order ODE equivalence, `stateSpaceDuhamel`, and midpoint forcing matrices `expForcingMatrix` ($\mathbf{B}_k$). |
| `Papers/arxiv_2206_04183/TimeStepping.lean` | Section 4 recursive forcing matrices `padeForcingMatrix` ($\mathbf{C}_k$), step-consistency defects, root factorizations, $M$-stage decoupling, and real/complex block solves. |
| `Papers/arxiv_2206_04183/ModalAnalysis.lean` | Section 5.1–5.2 undamped generalized-eigenbasis modal decoupling, polar quantities, diagonal preservation ($\rho = 1$), mixed-order dissipation, and high-frequency spectral radius limits. |
| `Papers/arxiv_2206_04183/DispersionAndHHT.lean` | Section 5.1–5.5 low-frequency amplification, phase, period-error, damping-ratio, and amplitude-ratio asymptotics, plus the HHT-$\alpha$ characteristic cubic limit. |
| `PaperLib/NumericalAnalysis/Approximation/PadeGauss.lean` | Supporting Padé coprimality/uniqueness, Gauss–Legendre collocation stability, and diagonal Padé $A$-stability. |
| `PaperLib/NumericalAnalysis/Approximation/PadeStability.lean` | Supporting scaled and mixed-order Padé polynomials, order characterization, imaginary-axis energy identity, Ehle's $A$-stability theorem, and $(0, 3)$ sharpness witnesses. |

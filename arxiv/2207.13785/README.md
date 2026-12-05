# Analytical Prediction of Specific Spatiotemporal Patterns in Nonlinear Oscillator Networks with Distance-Dependent Time Delays

Lean 4 formalization of Roberto C. Budzinski, Tung T. Nguyen, Gabriel B. Benigno, Jacqueline Đoàn, Ján Mináč, Terrence J. Sejnowski, and Lyle E. Muller, *Analytical prediction of specific spatiotemporal patterns in nonlinear oscillator networks with distance-dependent time delays* (`arXiv:2207.13785v1`, DOI `10.1103/PhysRevResearch.5.013159`).

## Scope & Verification

Every mathematical definition, proposition, algebraic derivation, spectral formula, and order-parameter identity in `manuscript.tex` (Sections II–III and Appendices A–C) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Numerical Euler-integration plots and empirical neuroimaging figures (Figs. 1–5) are outside the scope of deductive theorem proving, while the underlying analytical equations and spectral mode-selection mechanisms are fully proved.

## Module Map

- [`Papers/arxiv_2207_13785.lean`](Papers/arxiv_2207_13785/): Top-level umbrella importing and re-exporting all modules in `Papers.arxiv_2207_13785`.
- [`Papers/arxiv_2207_13785/DelayOperator.lean`](Papers/arxiv_2207_13785/DelayOperator.lean): Non-delayed, time-delayed, and phase-lagged Kuramoto systems (Eqs. (1)–(2), (8)), exact phase-lag reduction $\eta = \omega_0 \tau$ on uniformly rotating trajectories and quantitative Lipschitz error bound, complex delay-operator matrix $W = \epsilon e^{-\mathrm{i}\eta} \circ A$ (Eqs. (4), (11)), and exponential change of variables $x(t) = e^{\mathrm{i}\psi(t)}$ (Eqs. (9)–(14)).
- [`Papers/arxiv_2207_13785/LinearizationAndProjection.lean`](Papers/arxiv_2207_13785/LinearizationAndProjection.lean): Matrix-exponential flow $x(t) = e^{\mathrm{i}\omega_0 t} e^{t W} x_0$ (Eqs. (3), (15)), Cauchy-problem existence and uniqueness, modulus-ratio angular velocity law, elementwise unit-modulus projection $\Lambda$ and discrete iterative step (Eq. (5)), and a non-degenerate two-node benchmark witness.
- [`Papers/arxiv_2207_13785/RingNetworkAndSpectrum.lean`](Papers/arxiv_2207_13785/RingNetworkAndSpectrum.lean): Periodic ring graph $\mathfrak{G}_{RG}$ with $k$-nearest-neighbor coupling and distance-dependent time delays $\tau_{ij} = d_{ij} / \nu$, entrywise matrix exponential $e^{\circ c A}$, Hadamard and entrywise-exponential circulant closure of $W$ (Appendix B, Proposition 1), simultaneous unitary discrete Fourier diagonalization (Appendix C, reusing `PaperLib.LinearAlgebra.Matrix.CirculantDFT`), real and imaginary cosine eigenvalue formulas, opposite-mode spectral degeneracy $\lambda_{-k}(W) = \lambda_k(W)$, non-delayed synchronous dominance, and delay-induced traveling-wave mode selection.
- [`Papers/arxiv_2207_13785/ModalDynamicsAndOrderParameters.lean`](Papers/arxiv_2207_13785/ModalDynamicsAndOrderParameters.lean): Kuramoto synchronization order parameter $R(t)$ and time average $\langle R \rangle$ (Eq. (6), reusing `Dynamics.kuramotoOrderParam` from `PaperLib.Dynamics.PhaseReduction.PeriodicAverage`), directional eigenvector alignment order parameter $\rho^{(k)}(t)$ (Eq. (7)), DFT modal expansion of continuous and discrete iterative flows, exponential growth of eigenmode contributions $\mu_k(t) = \langle x(t), v_k \rangle$, exact all-time nonlinear phase evolution along pure DFT eigenmodes, opposite-chirality phase conjugation, and zero-delay synchronous eigenvectors.
- `## Formalization Notes`: Formalization notes log (`None.`).

## Source & Attribution

- **Title**: *Analytical prediction of specific spatiotemporal patterns in nonlinear oscillator networks with distance-dependent time delays*
- **Author(s)**: Roberto C. Budzinski, Tung T. Nguyen, Gabriel B. Benigno, Jacqueline Đoàn, Ján Mináč, Terrence J. Sejnowski, Lyle E. Muller
- **Copyright**: Copyright © 2022 Roberto C. Budzinski, Tung T. Nguyen, Gabriel B. Benigno, Jacqueline Đoàn, Ján Mináč, Terrence J. Sejnowski, Lyle E. Muller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.13785 (`arXiv:2207.13785v1`); DOI: https://doi.org/10.1103/PhysRevResearch.5.013159; Published (math.DS, DOI 10.1103/PhysRevResearch.5.013159)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

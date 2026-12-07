# H$_2$ Optimal Model Order Reduction over a Finite Time Interval

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Kasturi Das, Srinivasan Krishnaswamy, and Somanath Majhi, *"H$_2$ Optimal Model Order Reduction over a Finite Time Interval"*, `arXiv:2201.00662v1`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified between the compiled LaTeX source of `arXiv:2201.00662v1` (`Second_Paper.tex`: Kasturi Das, Srinivasan Krishnaswamy, Somanath Majhi, *"H$_2$ Optimal Model Order Reduction over a Finite Time Interval"*) and the formal verification in `Papers.arxiv_2201_00662`.

### 1. Sign Discrepancy in Appendix Theorem 2

- **Source location**: Appendix, Theorem 2, equation `\ref{OverParametrizationError}` (line 512 of `Second_Paper.tex`), together with the intermediate derivation step in `\ref{Expression1}` (lines 586–591).
- **Published Statement in `arXiv:2201.00662v1`**:
  For distinct eigenvalues $\lambda_i \neq \lambda_j$ of $A_r$ with left eigenvector $w_i$ ($w_i^H A_r = \lambda_i w_i^H$, $b_i = w_i^H B_r$) and right eigenvector $v_j$ ($A_r v_j = \lambda_j v_j$, $c_j = C_r v_j$), equation `\ref{OverParametrizationError}` states:
  $$\frac{1}{2} w_i^T (\nabla_{A_r} J)^T v_j = \frac{1}{2(\lambda_i - \lambda_j)} \left[ b_i (\nabla_{B_r} J)^T v_j - w_i^T (\nabla_{C_r} J)^T c_j \right].$$
- **Note**:
  The right-hand side carries the opposite overall sign. In the Appendix proof, substituting $x_i = -(A + \lambda_i^* I_n)^{-1} B b_i^T$ (`\ref{xi}`) and $y_{j,\tau} = (A^T + \lambda_j I_n)^{-1}(I_n - e^{\lambda_j \tau} e^{A^T \tau}) C^T c_j$ (`\ref{yitau}`) into $x_i^T y_{j,\tau}$ using
  $$(A^T + \lambda_i I_n)^{-1} (A^T + \lambda_j I_n)^{-1} = \frac{1}{\lambda_i - \lambda_j} \left[ (A^T + \lambda_j I_n)^{-1} - (A^T + \lambda_i I_n)^{-1} \right]$$
  introduces a single minus sign, whereas `\ref{Expression1}` writes $-\frac{-1}{\lambda_i - \lambda_j}$ (contrast `\ref{Expression2}`, which has $+\frac{-1}{\lambda_i - \lambda_j}$). Summing `\ref{Expression1}`, `\ref{Expression2}`, and `\ref{Expression3}` with the corrected sign gives
  $$\frac{1}{2} w_i^H (\nabla_{A_r} J)^T v_j = -\frac{1}{2(\lambda_i - \lambda_j)} \left[ b_i (\nabla_{B_r} J)^T v_j - w_i^H (\nabla_{C_r} J)^T c_j \right].$$
  Independently, by $\mathrm{GL}_r(\mathbb{R})$ state-space similarity invariance of $J(A_r, B_r, C_r)$ (Remark 2, `gradCost_commutator_gauge`),
  $$A_r (\nabla_{A_r} J)^T - (\nabla_{A_r} J)^T A_r + B_r (\nabla_{B_r} J)^T - (\nabla_{C_r} J)^T C_r = 0.$$
  Pairing on the left with $w_i^H$ and on the right with $v_j$ yields
  $$(\lambda_i - \lambda_j) w_i^H (\nabla_{A_r} J)^T v_j + b_i (\nabla_{B_r} J)^T v_j - w_i^H (\nabla_{C_r} J)^T c_j = 0,$$
  which immediately confirms the negative sign $-\frac{1}{2(\lambda_i - \lambda_j)}$. Note that at any stationary point where $\nabla_{B_r} J = 0$ and $\nabla_{C_r} J = 0$, both signs imply $w_i^H (\nabla_{A_r} J)^T v_j = 0$, so the stationarity equivalence in the final paragraph of the Appendix (`gradCost_eq_zero_iff_tangentialInterpolation`) remains valid.
- **Lean Counterexample**:
  `Papers.arxiv_2201_00662.overParametrizationError_counterexample` in [Witnesses.lean](Papers/arxiv_2201_00662/Witnesses.lean) constructs Hurwitz-stable realizations `errataFullSys = (-1, 1, 1)` ($n = 1$) and `errataRedSys = (\mathrm{diag}(-1, -2), [1; 1], [1, 1])` ($r = 2$, distinct poles $\lambda_0 = -1$, $\lambda_1 = -2$, eigenvectors $v_0 = w_0 = e_0$, $v_1 = w_1 = e_1$) over $[0, 1]$ and proves under standard Lean axioms that
  $$\frac{1}{2} w_0^H (\nabla_{A_r} J)^T v_1 \neq \frac{1}{2(\lambda_0 - \lambda_1)} \left[ b_0 (\nabla_{B_r} J)^T v_1 - w_0^H (\nabla_{C_r} J)^T c_1 \right],$$
  evaluating the left-hand side to $-\left(\frac{1 - e^{-4}}{4} - \frac{1 - e^{-3}}{3}\right) > 0$ and the published right-hand side to $+\left(\frac{1 - e^{-4}}{4} - \frac{1 - e^{-3}}{3}\right) < 0$.
- **Amended Statement in Lean**:
  `Papers.arxiv_2201_00662.overParametrizationError` and `Papers.arxiv_2201_00662.overParametrizationError_of_isHurwitzStable` in [TangentialOptimality.lean](Papers/arxiv_2201_00662/TangentialOptimality.lean) state and prove the amended identity with the factor $-\frac{1}{2(\lambda_i - \lambda_j)}$ under standard Lean axioms.

## Source & Attribution

- **Title**: *H$_2$ Optimal Model Order Reduction over a Finite Time Interval*
- **Author(s)**: Kasturi Das, Srinivasan Krishnaswamy, Somanath Majhi
- **Copyright**: Copyright © 2022 Kasturi Das, Srinivasan Krishnaswamy, Somanath Majhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.00662 (`arXiv:2201.00662v1`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source Version**: `arXiv:2201.00662v1` (`Second_Paper.tex`).
- **Scope**: Formalizes all mathematical definitions, differential Lyapunov and Sylvester equations, norm-Gramian trace identities, finite-horizon $L_\infty^\tau$ output error bounds, Fréchet gradient formulas (Theorem 1), stationarity conditions without diagonalizability (Remark 1), $\mathrm{GL}_r(\mathbb{R})$ state-space similarity invariance and the commutator gauge identity (Remark 2), transfer-function partial fraction expansions, time-limited transfer-function differentiation, tangential and repaired overparametrization error identities (Appendix Theorem 2), and the equivalence between gradient stationarity and tangential interpolation optimality. Numerical MATLAB BFGS experiments (the clamped beam and ISS benchmarks in Sections 3.2 and 4) are empirical simulations and are not executed in Lean, though the relative improvement metric $\Delta\mathrm{Err}(\%)$ is defined in `Defs.lean`.
- **Canonical Carriers**: Reuses `Matrix.IsHurwitzStable`, `Matrix.continuousControllabilityGramian`, `Matrix.infiniteControllabilityGramian`, `Matrix.matrixFrobNorm`, `TauCeti.expFDeriv`, `TauCeti.hasFDerivAt_exp`, `TauCeti.expFDeriv_apply_eq_integral`, block matrix exponentials, and `EuclideanSpace ℝ m`.

## Section-to-Module Mapping

| Paper Section | Content Formalized | Lean Module |
|:--- |:--- |:--- |
| Notations & Section 2 | Strictly proper LTI systems, impulse responses, state/output trajectories, $H_{2,\tau}$ / $L_2^\tau$ / $L_\infty^\tau$ norms, time-limited Gramians $P_\tau, Q_\tau$, complex transfer functions $H_\tau(s)$ and $H_\tau'(s)$, $\Delta\mathrm{Err}(\%)$ | [Defs.lean](Papers/arxiv_2201_00662/Defs.lean) |
| Section 2 & Section 3 | State-space ODE verification, Gramian symmetry/PSD, differential Lyapunov equations, trace identities $\Vert G \Vert_{H_{2,\tau}}^2 = \mathrm{Tr}(C P_\tau C^T) = \mathrm{Tr}(B^T Q_\tau B)$, $L_\infty^\tau$ output bound | [Preliminaries.lean](Papers/arxiv_2201_00662/Preliminaries.lean) |
| Section 3 | Block error realization $(A_e, B_e, C_e)$, $\exp(\tau A_e)$ and Gramian partitions $P_{e,\tau}, Q_{e,\tau}$, 6 coupled Lyapunov/Sylvester equations, trace expansions of $J$ | [ErrorRealization.lean](Papers/arxiv_2201_00662/ErrorRealization.lean) |
| Section 3.1, Remarks 1–2 | Matrix exponential Fréchet derivative $L(X,Y)$, Sylvester trace duality (Lemma 1), exact Fréchet derivatives $\nabla_{A_r} J, \nabla_{B_r} J, \nabla_{C_r} J$ (Theorem 1), stationarity without diagonalizability (Remark 1), $\mathrm{GL}_r(\mathbb{R})$ invariance and commutator gauge (Remark 2) | [Gradients.lean](Papers/arxiv_2201_00662/Gradients.lean) |
| Appendix (setup) | Transfer function partial fraction expansion, complex derivative of $H_\tau(s)$, Hurwitz resolvent invertibility, eigenvector-projected Gramians and Fréchet derivatives | [Interpolation.lean](Papers/arxiv_2201_00662/Interpolation.lean) |
| Appendix (Theorem 2 & equiv.) | Conjugate-transpose transfer functions, right/left/bi-tangential error identities, repaired overparametrization error identity, stationarity-interpolation equivalence | [TangentialOptimality.lean](Papers/arxiv_2201_00662/TangentialOptimality.lean) |
| Section 2, Remark 2 & Appendix | Non-Hurwitz finite-horizon witness, coupled Hurwitz MIMO witness, Hurwitz counterexample to Appendix eq. (26d) | [Witnesses.lean](Papers/arxiv_2201_00662/Witnesses.lean) |
| Umbrella Export | Public module root re-exporting all `Papers.arxiv_2201_00662` leaves | [../arxiv-2201.00662.lean](Papers/arxiv_2201_00662/) |

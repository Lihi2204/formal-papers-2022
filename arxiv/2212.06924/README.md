# An Adaptive Spectral Method for Oscillatory Second-Order Linear ODEs with Frequency-Independent Cost (`arXiv:2212.06924`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Adaptive Spectral Method for Oscillatory Second-Order Linear ODEs with Frequency-Independent Cost*
- **Author(s)**: Fruzsina J. Agocs, Alex H. Barnett
- **Copyright**: Copyright © 2024 Fruzsina J. Agocs, Alex H. Barnett (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.06924 (`arXiv:2212.06924v1`); DOI: https://doi.org/10.1137/23m1546609; SIAM Journal on Numerical Analysis (Rank #49)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), exported through the umbrella module [`Papers/arxiv_2212_06924.lean`](Papers/arxiv_2212_06924/)
from the staged source `main-expanded.tex`
(the local staging metadata records `arXiv:2212.06924` and the 2024-01-29 SIAM publication metadata
without a pinned `vN` version tag).

**What is formalized (exact real and complex arithmetic):**
- The second-order linear ODE $u'' + 2\gamma u' + \omega^2 u = 0$, the Riccati phase equation
  $x' + x^2 + 2\gamma x + \omega^2 = 0$, logarithmic-derivative equivalence for $u = e^z$ ($z' = x$),
  WKB rescaling and recurrence cancellation, and the Kummer-to-Riccati phase bridge.
- The Riccati defect-correction iteration (`riccatiIter`), early undamped iterates ($x_0, x_1, x_2$
  and $R[x_0], R[x_1], R[x_2]$), the residual update identity (Proposition ), the
  telescoping formula for $x_j + \gamma$, the relative ODE residual equality for phase integrals
  (Proposition ), and the $2 \times 2$ Cauchy-data interval matching system.
- Chebyshev–Lobatto nodes scaled to $[t_i, t_i + h]$, Trefethen's differentiation matrix
  $\tilde{D}_n$ and rescaled $D_n = (2/h)\tilde{D}_n$ (proved equal to derivatives of Lagrange basis
  polynomials and exact on polynomials of degree $\le n$), discrete Riccati defect correction with
  exact zero residual/stationarity for constant $\omega$ and $\gamma = 0$, rescaled Clenshaw–Curtis
  definite quadrature exactness on polynomials, direct spectral collocation $F_n$ and the
  $(n + 3) \times (n + 1)$ stacked IVP system, adaptive initial stepsize proposals and refinement
  operators, the step-type selection characterization (Proposition ), and
  oscillatory condition number $\kappa(t)$ with its linear-phase verification.
- The full complex-analytic error analysis on nested concentric balls: modified constants
  $\tilde{\eta}_1, \tilde{\eta}_2, \tilde{\eta}_3$ and $\alpha, r(k)$, Remark 
  bounds, the Cauchy derivative estimate `\eqref{derbnd}`, Theorem  (temporary geometric
  residual decay $|R_j(t)| \le \tilde{\eta}_3 r^j$ for $j \le k$), real-axis restriction bounds, and
  Corollary  (superasymptotic bound $|R_k(t)| \le e\tilde{\eta}_3 e^{-1/(5\alpha)}$).
- Concrete analytical instantiations of the four test problems from Sections 2.3 and 4: the
  oscillatory burst ODE (`\eqref{bursteq}`), the Airy IVP (`\eqref{airy}`–`\eqref{airyic}`) via
  exact Airy solutions $\mathrm{Ai}(-t) + i\,\mathrm{Bi}(-t)$, Bremer's test ODE
  (`\eqref{bremer237eq}`–`\eqref{bremer237ic}`), and Legendre's ODE (`\eqref{legendreode}`)
  exhibiting both polynomial solutions on $(-1, 1)$ and a genuinely nonzero-damping
  ($\gamma(1/4) = -4/15 \ne 0$) witness for Theorem  and Corollary .

**What is outside the formal scope:**
- IEEE-754 floating-point roundoff modeling and empirical solver performance benchmarks
  (Tables `bremer237tab` and `legendre-results`, runtime/CPU timings, evaluation counts $n_f$, and
  diagnostic plots in Figures 1 and 3–5).
- Algorithmic runtime implementation of an iterative time-stepping loop, SVD linear-least-squares
  solve, or dense-output cosine-transform integration matrix $Q_n = T_n B_n T_n^{-1}$.

## Section-to-Module Mapping

| Paper section / labels | Module | Key declarations |
|:--- |:--- |:--- |
| §1–§2.1, §2.4, §3.1 (`\eqref{ode}`, `\eqref{wkbrecur}`, `\eqref{kummer}`, `\eqref{ricc}`, `\eqref{init}`–`\eqref{x1R1}`, , `\eqref{upm}`, ) | [`Basic.lean`](Papers/arxiv_2212_06924/Basic.lean) | `odeResidual`, `odeResidualReal`, `IsSecondOrderODESolOn`, `riccatiResidual`, `riccatiResidualReal`, `odeResidual_cexp_eq`, `kummer_to_riccati`, `riccatiIter`, `riccatiIter_one_undamped`, `riccatiIter_two_undamped`, `riccatiResidual_riccatiIter_two_undamped`, `wkbTerm_recurrence_cancel`, `riccatiResidual_riccatiIter_succ_on`, `riccatiResidualReal_step_contDiffOn`, `riccatiIter_add_eq`, `uFrom`, `odeResidualReal_uFrom_zero_div_eq`, `matchedSolution_on_Icc` |
| §2.2–§2.3, §2.5–§2.6, §4 (`\eqref{scaledt}`, `\eqref{discreteode}`–`\eqref{discreteodeic}`, `\eqref{hoscini}`, `\eqref{hsloini}`, , ) | [`SpectralMethod.lean`](Papers/arxiv_2212_06924/SpectralMethod.lean) | `scaledChebNode`, `chebDiffMatrix`, `scaledChebDiffMatrix`, `chebDiffMatrix_eq_eval_derivative_basis`, `scaledChebDiffMatrix_mulVec_eval`, `discreteRiccatiResidual`, `discreteRiccatiIter`, `discreteRiccatiResidual_const_iter_zero`, `scaledClenshawCurtisQuadrature_eval`, `spectralCollocationMatrix_mulVec_eval`, `stackedCollocationMatrix_mulVec_eval`, `hOscIni`, `hSloIni`, `halfChebNode`, `halfNodeInterpError`, `refineOscStep`, `refineSloStep`, `chooseStepType_eq_oscillatory_iff`, `conditionNumber_linearPhase_one` |
| §3 (`\eqref{eta1}`–`\eqref{eta3}`, , `\eqref{derbnd}`, , ) | [`AnalyticBounds.lean`](Papers/arxiv_2212_06924/AnalyticBounds.lean) | `etaTilde₁`, `etaTilde₂`, `etaTilde₃`, `riccatiAlpha`, `riccatiRate`, `etaTilde₃_div_sq_le_fourteen_hundredths`, `nestedBall`, `norm_deriv_le_nestedBall`, `riccatiIter_nestedBall_invariant`, `riccatiResidual_riccatiIter_bound`, `riccatiResidualReal_riccatiIter_bound`, `riccatiResidual_superasymptotic`, `riccatiResidualReal_superasymptotic` |
| §2.3, §4.1–§4.3 (`\eqref{bursteq}`, `\eqref{airy}`–`\eqref{airyic}`, `\eqref{bremer237eq}`–`\eqref{bremer237ic}`, `\eqref{legendreode}`) | [`Examples.lean`](Papers/arxiv_2212_06924/Examples.lean) | `burstOmega`, `burstOmega_riccatiResidual_bound`, `burstOmega_superasymptotic`, `burstOmega_100_witness`, `airySol`, `isSecondOrderODESolOn_airySol`, `hOscIni_sqrt`, `chooseStepType_sqrt_one`, `chooseStepType_sqrt_of_five_le`, `conditionNumber_airyLeadingPhase`, `bremer237FreqSq`, `bremer237Omega`, `bremer237IVP`, `bremer237_factor_bounds`, `chooseStepType_bremer237Omega_one`, `legendrePolyReal`, `isSecondOrderODESolOn_legendrePolyReal`, `legendre_riccatiResidual_bound`, `legendre_superasymptotic`, `legendre_100_witness` |

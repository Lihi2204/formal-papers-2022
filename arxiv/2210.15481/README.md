# A Mathematical Model with Nonlinear Relapse: Conditions for a Forward–Backward Bifurcation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the deterministic and stochastic Susceptible–Addicted–Reformed compartmental model with nonlinear relapse from `arXiv:2210.15481`.

## Formalization Notes

All notes below pertain strictly to compiled material in `JBD.tex` (`arXiv:2210.15481`, publication date `2022-10-17`). Commented draft text (such as `%`-commented lines 133–150, 316–326, and 390–416) is excluded. Every formal counterexample in [`Errata.lean`](Papers/arxiv_2210_15481/Errata.lean) satisfies all standing hypotheses of the preprint (`Papers.arxiv_2210_15481.RelapseParams.IsNonneg` and `R_0 < R_\phi`).

---

### 1. Section 3.2.1 (`\nu = 0`, `JBD.tex`, line 244): Missing Condition `1 < R_\phi (1 - R_\mu)`

- **Compiled source claim (`JBD.tex`, line 244)**: *"It is clear that there is no positive endemic equilibria if $R_0 < R_c$, and it can be shown that there are two positive endemic equilibria when $R_c < R_0 < 1$."*
- **Note**:
  1. The claim for $R_c < R_0 < 1$ omits the condition $R_\phi (1 - R_\mu) > 1$ (equivalently $\phi\gamma > (\mu+\gamma)^2$), which is not implied by the standing assumption $R_\phi > 1$ (`JBD.tex`, line 215). Whenever $R_\phi (1 - R_\mu) \le 1$ and $R_0 \le 1$, all coefficients $x_2, x_1, x_0$ of the equilibrium quadratic are nonnegative and not all zero, so zero positive equilibria exist even though $R_c < 1$ (`Papers.arxiv_2210_15481.no_pos_equilibria_of_Rphi_mul_one_sub_Rmu_le_one` in `QuadraticCase.lean`).
  2. For $0 \le R_0 \le R_c^-$, the quadratic discriminant is positive and the quadratic has two nonpositive real roots (one negative root at $R_0 = 0$) rather than no real roots; nonetheless, zero *positive* equilibria exist whenever $R_0 < R_c$.
- **Lean counterexample**: `Papers.arxiv_2210_15481.erratum_sec321_nu_zero_counterexample` (`Papers/arxiv_2210_15481/Errata.lean`, wrapping `Papers.arxiv_2210_15481.counterexample_line244_no_pos_equilibria`), using $(\beta, \mu, \gamma, \phi, \kappa, \nu) = (1, 1/2, 1/2, 9/8, 19/20, 0)$, where $R_\phi = 9/8 > 1$, $R_0 = 19/20 < R_\phi$, and $R_c = 9/10 < R_0 < 1$, yet zero positive endemic equilibria exist.
- **Formalized statement**: `Papers.arxiv_2210_15481.two_pos_equilibria_nu_zero_iff` (`QuadraticCase.lean`) proves that for $R_0 < 1$, two distinct positive endemic equilibria exist if and only if $1 < R_\phi (1 - R_\mu)$ and $R_c < R_0$ (with unconditional nonexistence for $R_0 < R_c$ in `Papers.arxiv_2210_15481.no_pos_equilibria_of_R0_lt_RcQuad`).

---

### 2. Theorem `\ref{prop3}` (`\nu > 0`, `JBD.tex`, lines 332–337): Strict `R_0 < 1` Necessity Fails at `R_0 = 1` and at Positive Folds

- **Compiled source claim (`JBD.tex`, lines 332–334)**: *"If $\nu > 0$, a necessary condition for two positive equilibria is $0 < R_c < R_0 < 1$ and $R_\phi > 1$."*
- **Note**: Under all standing assumptions (`IsNonneg`, $\nu > 0$, $R_0 < R_\phi$), two distinct positive endemic equilibria also occur:
  1. at the boundary $R_0 = 1$ whenever $R_c < 1 < R_0^*$, where $f(a) = a (x_3 a^2 + x_2 a + x_1)$ has $a = 0$ plus two distinct positive roots (this persists even when counting roots with multiplicity); and
  2. at the upper positive saddle-node fold $1 < R_0 = R_0^* < R_\phi$ (and symmetrically at $R_0 = R_c > 1$ when $1 < R_c$), where $f$ has one simple positive root and one double positive root.
- **Lean counterexamples**: `Papers.arxiv_2210_15481.erratum_prop3_R0_eq_one_and_fold_counterexample` (`Papers/arxiv_2210_15481/Errata.lean`), exhibiting two distinct positive endemic equilibria in `ODE.massSimplex (Fin 3) 1` both at $R_0 = 1$ (`paperFig2Params (19 / 60)`, $R_\phi = 88/57 > 1$) and at the upper fold $R_0 = R_0^* \in (963/950, 20/19)$ along the Figure 2 parameter ray.
- **Formalized statement**: `Papers.arxiv_2210_15481.one_lt_Rphi_of_two_pos_roots` and `Papers.arxiv_2210_15481.two_pos_roots_iff_thresholds` (`BifurcationRegions.lean`) characterize two distinct positive roots in the 2-fold regime as $1 < R_\phi$ together with $(R_c < R_0 < 1) \lor (R_0 = 1 \land R_c < 1 < R_0^*) \lor (1 < R_0 \land R_0 \in \{R_c, R_0^*\})$.

---

### 3. Threshold Existence and Proof of Theorem `\ref{prop5}` (`JBD.tex`, lines 298, 354–359)

- **Compiled source claims (`JBD.tex`, lines 298, 354–359)**: Line 298 introduces $R_c < R_0^*$ as the two double-root thresholds of `\eqref{eq:polynomial}`, and the proof of Theorem `\ref{prop5}` (line 358) asserts that above the double root the cubic $f$ has a single real root $a_+$.
- **Note**:
  1. For $\nu > 0$ and $R_\phi > 1$ satisfying all standing hypotheses, the bifurcation curve $R_0^{\mathrm{curve}}$ need not possess two positive-branch double roots $R_c < R_0^*$: it can have zero positive critical points (monotone forward bifurcation) or only one positive-branch minimum $R_c < 1$ (pure backward bifurcation, with the remaining critical points on the negative axis $a < 0$).
  2. When no upper positive fold $R_0^* > 1$ exists, a parameter choice with $1 < R_0 < R_\phi$ can still yield three distinct real roots of $f$ (two negative and one positive), contradicting the single-real-root step of line 358.
- **Lean counterexamples**: `Papers.arxiv_2210_15481.erratum_prop5_no_pos_folds_and_three_real_roots` (`Papers/arxiv_2210_15481/Errata.lean`), giving (a) $p_1 = (4, 1, 1, 21/10, 1/2, 4/5)$ where $\nu > 0$, $R_\phi = 21/20 > 1$, $R_0 = 1 < R_\phi$, and `wronskianPoly p₁ < 0` on all of $[0, \infty)$ (zero positive critical points), and (b) $p_2 = (0.009, 0.00015, 0.0027, 0.0044, 11/30, 1/20)$ where $1 < R_0 = 22/19 < R_\phi = 88/57$, no 2-fold thresholds $(R_c, R_0^*)$ exist (`0 < wronskianPoly p₂ 0`), yet `cubicPoly p₂` has three distinct real roots ($r_1 < r_2 < 0 < r_3$).
- **Amended statements**: `Papers.arxiv_2210_15481.unique_pos_root_of_forall_wronskian_lt` and `Papers.arxiv_2210_15481.unique_pos_root_of_thresholds_lt` (`BifurcationRegions.lean`).

---

### 4. Theorem 3.1 (`JBD.tex`, lines 168–170, 200): Nonlinear Simplex Stability at `R_0 = 1`

- **Compiled source claim (`JBD.tex`, lines 168–170)**: *"The addiction-free equilibrium is stable if and only if $R_0 < 1$."*
- **Note**: The eigenvalues of $J(1, 0, 0)$ are $-\mu, -\mu, \beta\kappa - (\mu + \gamma)$, so Hurwitz spectral stability holds if and only if $R_0 < 1$ (`Papers.arxiv_2210_15481.isHurwitzStable_jacobianAFE_iff` in `AddictionFree.lean`), nonlinear exponential stability holds for $R_0 < 1$ (`Papers.arxiv_2210_15481.exists_ball_localExpDecay_relapseFlow_afe_of_R0_lt_one`), and simplex Lyapunov instability holds for $R_0 > 1$ (`Papers.arxiv_2210_15481.not_lyapunovStable_afe_of_one_lt_R0`). At the non-hyperbolic boundary $R_0 = 1$, however, the nonlinear `"only if"` direction does not hold unconditionally on the invariant simplex $\Delta = \{(s, a, \tilde{s}) \ge 0 : s + a + \tilde{s} = 1\}$ in the forward-bifurcation regime.
- **Lean counterexample**: `Papers.arxiv_2210_15481.erratum_thm31_R0_eq_one_simplex_stable` (`Papers/arxiv_2210_15481/Errata.lean`), using $(\beta, \mu, \gamma, \phi, \kappa, \nu) = (2, 1, 1, 11/5, 1, 4/5)$, where $R_0 = 1 < R_\phi = 11/10$, yet `afe = (1, 0, 0)` is both Lyapunov stable and locally asymptotically attractive along `relapseFlow` on `ODE.massSimplex (Fin 3) 1`.
- **Formalized statement**: `Papers.arxiv_2210_15481.isHurwitzStable_jacobianAFE_iff` (`AddictionFree.lean`) for exact linearized Hurwitz equivalence, paired with the `R_0 < 1` decay and `1 < R_0` instability theorems.

---

### Minor Typographical Notes

- Line 274: prints `f(x) = x_3 a^3 + x_2 a^2 + x_1 a + x_0` (`f(x)` for `f(a)`).
- Lines 336, 347, 358: print `f(0) = \mu^2 (1 - R_0)`, omitting the scaling factor `(\mu + \gamma)^{-2}` present in `x_0 = R_\mu^2 (1 - R_0)` (`R_\mu = \mu / (\mu + \gamma)`). Line 358 also prints `f(0) < 1` instead of `f(0) < 0`.
- Line 427 (, Relapse row): prints `\tilde{S} \leftarrow S-1` instead of `\tilde{S} \leftarrow \tilde{S}-1` (the intended transition matching `\eqref{eqODEs}`, formalized in `StochasticModel.lean` as `Papers.arxiv_2210_15481.eventDelta 1 = ![0, 1, -1]`).
- Lines 447, 461, 475, 486 (captions of Figures 5–8): print `I(t)/N(t)` and `I(0)/N(0)` in place of `A(t)/N(t)` and `A(0)/N(0)`.

## Source & Attribution

- **Title**: *A mathematical model with nonlinear relapse: conditions for a forward-backward bifurcation*
- **Authors**: Fabio Sanchez, Jorge Arroyo-Esquivel, and Juan Gabriel Calvo (listed as Juan G. Calvo in `JBD.tex`)
- **Copyright**: Copyright © 2022 Fabio Sanchez, Jorge Arroyo-Esquivel, and Juan Gabriel Calvo (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2210.15481> (`arXiv:2210.15481v1`, publication date `2022-10-17`; compiled LaTeX source `JBD.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this derived formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2210_15481.lean`, the modules under `Papers/arxiv_2210_15481/`, and `README.md`) is an AI-generated adaptation translating and formalizing the mathematical definitions, theorems, and proofs of `JBD.tex` into Lean 4, including sharp repairs and counterexamples documented in [Formalization Notes](#formalization-notes). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

- **Compiled-source scope**: Formalizes strictly the active compiled text before `\end{document}` in `JBD.tex` (excluding `%`-commented draft material such as lines 133–150, `%`-commented  on lines 316–326, and lines 390–416).
  - **Deterministic model and local/bifurcation analysis (Sections 2–3)**: All compartments, ODEs, rescaling equivalences, simplex forward invariance, next-generation thresholds, Jacobian/spectral/nonlinear stability of the addiction-free equilibrium, complete `ν = 0` equilibrium classification, `ν > 0` cubic equilibrium analysis, parameter-shift monotonicity (`φ`, `ν`), and numerical parameter benchmarks (Figures 1–4) are formalized in full inside `namespace Papers.arxiv_2210_15481`.
  - **Stochastic model (Section 4)**: Constructs the exact discrete-time 7-event Poisson Markov transition kernel and path law from Table 1, proving exact agreement of the one-step expected drift with `Papers.arxiv_2210_15481.unscaledRHS`, constant expected total population at `Λ = μ N`, and almost-sure invariance of the addiction-free subspace `A = 0`. Empirical Monte-Carlo sample-path ensemble plots (Figures 5–8) and the narrative discussion (Section 5) are numerical/contextual illustrations rather than sampled simulations.
  - **Statement discrepancies**: Four compiled-source mathematical discrepancies are documented with formal counterexamples (satisfying all standing assumptions of the preprint) and amended theorems in [Formalization Notes](#formalization-notes) and `Papers/arxiv_2210_15481/Errata.lean`.

## Module Architecture

| Module | Topic & Sections Covered |
|:--- |:--- |
| [`Model.lean`](Papers/arxiv_2210_15481/Model.lean) | Section 2 & threshold setup: `RelapseParams`, reducing factors `g`, `nextGenF`/`nextGenV`, `R0`/`Rphi`/`Rmu`, `unscaledRHS`/`rescaledRHS` on `EuclideanSpace ℝ (Fin 3)`, scaling equivalence, global flow `relapseFlow`, simplex forward invariance, benchmark parameters |
| [`AddictionFree.lean`](Papers/arxiv_2210_15481/AddictionFree.lean) | Section 3.1: `afe = (1, 0, 0)`, full Jacobian `jacobianMatrix` and Fréchet derivative `hasFDerivAt_rescaledRHS`, factored characteristic polynomial at `afe`, Hurwitz stability equivalence (`R0 < 1`), local exponential decay (`R0 < 1`), and simplex Lyapunov instability (`1 < R0`) |
| [`QuadraticCase.lean`](Papers/arxiv_2210_15481/QuadraticCase.lean) | Section 3.2.1 (`ν = 0`): equilibrium formulas `s1Star`/`sTilde1Star`, `quadPoly`, threshold `RcQuad`, discriminant factorization, sharp classification of `0`, `1`, and `2` positive equilibria, Figure 1 witness |
| [`CubicBifurcation.lean`](Papers/arxiv_2210_15481/CubicBifurcation.lean) | Section 3.2.2 setup (`ν > 0`): `s2Star`/`sTilde2Star`, `cubicPoly`, Remark items 1–2, Descartes bound for `R_φ ≤ 1`, bifurcation curve `R0Curve`, quartic Wronskian negative-root bound, `IsForwardBackwardThresholds`, Figure 2 fold localization |
| [`BifurcationRegions.lean`](Papers/arxiv_2210_15481/BifurcationRegions.lean) | Sections 3.2.2–3.2.3: sharp repaired `\ref{prop3}`, `\ref{prop4}`, and `\ref{prop5}` (at both root and simplex-equilibrium levels), strict curve monotonicity in `ν` and antitonicity in `φ`, sub-threshold extinction on Figure 3(b), and Figure 2 region witnesses |
| [`StochasticModel.lean`](Papers/arxiv_2210_15481/StochasticModel.lean) | Section 4 (Table 1): 7-event Poisson transition kernel `stepKernel` on `Fin 3 → ℤ`, path law `relapseChainLaw`, exact expected one-step drift matching `unscaledRHS`, mean population invariance at `Λ = μ N`, `A = 0` invariance |
| [`Errata.lean`](Papers/arxiv_2210_15481/Errata.lean) | Formal counterexamples on genuine carriers satisfying all standing paper assumptions for all four compiled-source discrepancies |
| [`../arxiv-2210.15481.lean`](Papers/arxiv_2210_15481/) | Root umbrella module re-exporting all submodules |

## Paper-to-Lean Correspondence

| Compiled Source (`JBD.tex`) | Lean Declaration(s) (`Papers.arxiv_2210_15481`) |
|:--- |:--- |
| Eq.  (lines 107–109),  (129–131) | `reducingFactor`, `rescaledReducingFactor`, `rescaledReducingFactor_mem_Icc`, `strictAntiOn_rescaledReducingFactor` |
| Eq.  (lines 115–119) | `unscaledRHS`, `unscaledRHS_eq_smul_rescaledRHS`, `hasDerivAt_unscaled_iff_rescaled` |
| Eq. ,  (lines 121–127) | `rescaledRHS`, `sum_rescaledRHS`, `sum_sub_one_eq_mul_exp`, `relapseFlow`, `relapseFlow_mem_massSimplex` |
| Next-generation operator & ratios (lines 157–165, 209, 239) | `nextGenF`, `nextGenV`, `R0`, `Rphi`, `Rmu` |
| Section 3.1 Jacobian, eigenvalues & Theorem 3.1 (lines 168–204) | `afe`, `jacobianMatrix`, `jacobianAFE`, `hasFDerivAt_rescaledRHS`, `charpoly_jacobianAFE`, `isHurwitzStable_jacobianAFE_iff`, `exists_ball_localExpDecay_relapseFlow_afe_of_R0_lt_one`, `not_lyapunovStable_afe_of_one_lt_R0` (see `Errata.lean` for `R0 = 1`) |
| Section 3.2.1 (`ν = 0`) & Eq. , Figure  (lines 219–253) | `s1Star`, `sTilde1Star`, `quadPoly`, `RcQuad`, `endemic_nu_zero_iff`, `no_pos_equilibria_of_R0_lt_RcQuad`, `two_pos_equilibria_nu_zero_iff`, `exists_unique_pos_equilibrium_of_one_lt_R0`, `paperFig1_bifurcation_witnesses` |
| Section 3.2.2 Eq.  & Remark items 1–2 (lines 255–304) | `s2Star`, `sTilde2Star`, `cubicPoly`, `endemic_nu_pos_iff`, `cubicPoly_eval_one`, `exists_pos_equilibrium_of_one_lt_R0`, `no_pos_equilibrium_of_R0_lt_one_of_Rphi_lt_one`, `atMostOne_pos_root_of_Rphi_le_one` |
| Theorem  (lines 332–337) & Figure  (line 310) | `one_lt_Rphi_of_two_pos_roots`, `two_pos_roots_iff_thresholds`, `two_pos_equilibria_of_Rc_lt_R0_lt_one`, `paperFig2_thresholds` |
| Theorem  (lines 343–348) | `three_pos_roots_implies_thresholds`, `three_pos_roots_of_thresholds`, `three_pos_equilibria_implies_thresholds`, `three_pos_equilibria_of_thresholds` |
| Theorem  (lines 354–359) | `unique_pos_root_of_forall_wronskian_lt`, `unique_pos_root_of_thresholds_lt`, `unique_pos_equilibrium_of_thresholds_lt` |
| Section 3.2.3 (`φ`, `ν` shifts), Figures ,  (lines 362–387) | `R0Curve_strictMono_nu`, `R0Curve_strictAnti_phi`, `no_pos_equilibria_lt_one_of_cubicCoeff_nonneg`, `paperFig3b_no_pos_equilibria_lt_one`, `paperFig2_region1_witness`..`paperFig2_region4_witness` |
| Section 4, Table  (lines 419–435) | `eventDelta`, `rawEventRate`, `eventRate`, `stepKernel`, `relapseChainLaw`, `integral_stepKernel_coord_sub`, `integral_stepKernel_totalPop_sub`, `ae_relapseChainLaw_addiction_free` |

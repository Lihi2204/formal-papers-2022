# Formalization of *Modelling Ethnogenesis* (`arXiv:2201.12873v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Alexey Piunovskiy and Bakhti Vasiev,
*"Modelling Ethnogenesis"* (`arXiv:2201.12873v1`, compiled source
`Gumilev9.tex`).

## Scope

- **Coverage**: All compiled mathematical definitions, coordinate transformations, equilibrium
  and linear-stability analyses (including instability of all `x ≠ 0` steady states for the
  Figure 4 parameter set), invariant log-prism constructions, global ODE well-posedness
  results (Sections 2–3 and Appendix Remarks 7.1, 7.2, Condition 7.1), two-sided Brownian
  supremum/infimum Gaussian tail bounds (Appendix Lemma 7.1), and global strong existence,
  pathwise uniqueness, adaptedness, positivity, and multiplicative Itô SDE derivations for both
  the three-variable stochastic ethnogenesis model (Section 4, equations `(10)`–`(11)`, Lemma 4.1)
  and the six-variable time-lagged coupled interacting ethnoses model (Section 5, equation `(12)`)
  are formalized in `namespace Papers.arxiv_2201_12873`.
- **Numerical simulations and discussion**: Numerical MATLAB phase-portrait/trajectory plots
  (Figures 1–11) and qualitative historical commentary (Sections 1 and 6) are non-theorem
  empirical/expository content; all exact benchmark parameter sets from Figures 2–8 and their
  analytical equilibrium and Jacobian stability properties are formalized.
- **Formalization notes**: Seven repairable discrepancies and typographical misprints in compiled
  `Gumilev9.tex` (`arXiv:2201.12873v1`) — with formally verified counterexample witnesses and exact
  repaired theorems under standard Lean axioms — are documented under `## Formalization Notes`
  below.

## Module Map

Modules in `Papers/arxiv_2201_12873/` (import concrete leaves directly, e.g. `import Papers.arxiv_2201_12873.StochasticThreeVar`):

| Module | Paper Section / Items | Summary |
| --- | --- | --- |
| `Defs.lean` | Sections 2–4, eqs. `(1)`–`(9)`, Figs. 2–6 | Forward ODE predicate `IsForwardSolution`, two- and three-variable parameter bundles and vector fields, `expVec`/`logVec`, `ThreeVarParams.IsStandard`, benchmark parameter sets. |
| `TwoVarModels.lean` | Section 2, eqs. `(1)`–`(6)` | Kolmogorov/Lotka–Volterra/cubic/excitable embeddings, nondimensional rescalings, equilibrium classifications (including competitive Lotka–Volterra positivity `iff` and counterexample witness, `fig2Params`, `fig3Params`), local uniqueness, and global forward well-posedness (`existsUnique_global_excitableTwoField`). |
| `ThreeVarEquilibria.lean` | Section 3 & 4, eqs. `(7)`–`(9)` | Smoothness and Picard–Lindelöf local well-posedness of `(7)` and `(9)`, full `x = 0` equilibrium classification, benchmark equilibria for `fig4Params`/`fig5Params`/`fig6Params` (including exact exhaustiveness of all 10 real steady states — 8 non-negative and 2 with a negative coordinate — for Figure 4), and exact forward-solution equivalence via `expVec`/`logVec`. |
| `LinearStability.lean` | Sections 2–3 (lines 136–137, 204–205, 220, 227) & notes (lines 137, 280–282, 323–332) | Exact Fréchet derivatives, `2×2` and `3×3` Jacobians, characteristic polynomial factorizations, stability classifications for `fig2Params`–`fig6Params` (including instability of all `x ≠ 0` equilibria of `fig4Params`), plus `excitableTwoJacobian_origin_unstableNode_counterexample`, `fig5Params_erratum_witness`, and `fig7_itoDrift_discrepancy`. |
| `PrismGlobalODE.lean` | Appendix (lines 370–485), Remarks 7.1, 7.2, Condition 7.1 | Closed log-prisms `logPrism`, inward-pointing boundary drift for both `(7)` and `(9)`–`(10)` (Remark 7.1 without spurious `v₂` upper bounds), radial prism projection `radialPrismProj` and bounded Lipschitz truncated field, expanding prism sequence `IsPrismSequence`, and global ODE well-posedness on `[0, ∞)` (`existsUnique_global_threeVarField`). |
| `BrownianTail.lean` | Appendix Lemma 7.1 (lines 637–685) | Running minimum `processRunningMin`, reflection duality, two-sided Brownian running supremum/infimum Gaussian tail bound (`brownian_twoSided_sup_inf_tail_le`), and Step 2 oscillation tail `< 1 / 3`. |
| `VectorAdditiveSDE.lean` | Appendix SDE machinery (lines 488–498) | Finite-dimensional pathwise additive-noise SDE well-posedness (`existsUnique_solvesPathwiseVecAdditiveSDE`, `adapted_vecPathwiseAdditiveSDESolution`) via Bielecki–Picard iteration and Grönwall uniqueness (with `IntervalIntegrable` guard), plus general-space Itô SDE exponential and stopped-log uniqueness bridges (`SolvesVecItoSDE`, `solvesVecItoSDE_exp_of_additive`, `eq_indist_exp_of_solvesVecItoSDE`). |
| `StochasticThreeVar.lean` | Section 4 & Appendix, eqs. `(10)`–`(11)`, Lemma 4.1 | Truncated SDE `(15)`, pathwise prism-barrier lemma, Step 2 exit probability `< 1`, global strong existence/uniqueness/adaptedness of `(10)` (`existsUnique_logThreeVarSDE`), positivity (`expLogThreeVarSDE_pos_and_adapted`), and existence plus direct indistinguishability uniqueness for Itô SDE `(11)` on both `MultiWienerSpace (Fin 3)` and general filtered probability spaces (`expLogThreeVarSDE_isMultiLocalItoProcess`, `expLogThreeVarSDE_unique_isMultiLocalItoProcess`, `exists_indist_unique_threeVarItoSDE`). |
| `CoupledEthnosDrift.lean` | Section 5, eq. `(12)`, Fig. 8 | Six-variable parameter bundle `CoupledEthnosParams`, state projections `ethnosOne`/`ethnosTwo`/`pairEthnos`, time-dependent log drift `coupledLogDrift`, lagged noise path `coupledNoisePath`, freezing on `[0, T₁]`, radial truncation, and dissipative outer-slab sign. |
| `CoupledEthnosSDE.lean` | Section 5, eq. `(12)` | Global strong existence, pathwise uniqueness, adaptedness (`existsUnique_coupledEthnosLogSDE`), strict positivity and freezing (`coupledEthnosExp_pos_and_adapted`), and existence plus direct indistinguishability uniqueness for the six-dimensional multiplicative Itô SDE `(12)` on both `MultiWienerSpace (Fin 6)` and general filtered probability spaces (`coupledEthnosExp_isMultiLocalItoProcess`, `coupledEthnosExp_unique_isMultiLocalItoProcess`, `exists_indist_unique_coupledEthnosItoSDE`). |

## Formalization Notes

The following compiled mathematical and typographical discrepancies in
`Gumilev9.tex` (`arXiv:2201.12873v1`) are repairable; each
counterexample witness and exact repaired statement is formally verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). *(Equation numbers follow the compiled equation
sequence of `Gumilev9.tex`: `(3)`, `(5)`, `(6)`, `(7)`, `(8)`, `(9)`, `(10)`, `(11)`, and `(12)`.)*

1. **Coexistence equilibrium sign in the competitive Lotka–Volterra model**
   (`Gumilev9.tex:110`, `arXiv:2201.12873v1`, Section 2): For equation `(3)`,
   the text states that when $\beta_1 < 0, \beta_2 < 0$ all four equilibria are non-negative. In
   fact, the fourth equilibrium $((1 + \beta_1)/(1 - \beta_1 \beta_2), (1 + \beta_2)/(1 - \beta_1
   \beta_2))$ ($1 - \beta_1 \beta_2 \neq 0$) has strictly positive coordinates if and only if both
   $1 + \beta_1, 1 + \beta_2$ are positive or both are negative; in the mixed regime
   $\beta_1 = -1/2, \beta_2 = -3$, the unique coexistence equilibrium is $(-1, 4)$ with $x_* < 0$.
   - Counterexample witness: `Papers.arxiv_2201_12873.nondimLVField_competitive_erratum_witness`
     (`TwoVarModels.lean`).
   - Sharp repair: `Papers.arxiv_2201_12873.nondimLVField_competitive_coexistence_pos_iff` and
     `Papers.arxiv_2201_12873.nondimLVField_competitive_equilibria_pos` (`TwoVarModels.lean`).

2. **Saddle vs. unstable node at `(0, 0)` in equation `(6)`**
   (`Gumilev9.tex:136-137`, `arXiv:2201.12873v1`, Section 2, Eq. `(6)`): With
   $\alpha, y_0, \gamma > 0$, the Jacobian at $(0, 0)$ is
   $\mathrm{diag}(-\alpha - \beta_1 y_0,\, \gamma y_0)$. Because $\gamma y_0 > 0$, the origin is
   always linearly unstable, but it is a saddle if and only if $\alpha + \beta_1 y_0 > 0$. For
   $\alpha = 0.02, y_0 = 0.1, \beta_1 = -1/3, \beta_2 = 2.5, \gamma = 0.1$ (satisfying positivity
   and no coexistence equilibria), both eigenvalues $1/75, 1/100$ are strictly positive (unstable
   node).
   - Counterexample witness:
     `Papers.arxiv_2201_12873.excitableTwoJacobian_origin_unstableNode_counterexample`
     (`LinearStability.lean`).
   - Sharp repair: `Papers.arxiv_2201_12873.excitableTwoJacobian_origin_unstable`,
     `Papers.arxiv_2201_12873.excitableTwoJacobian_origin_saddle_iff`, and
     `Papers.arxiv_2201_12873.excitableTwoJacobian_origin_saddle` (`LinearStability.lean`,
     verified for `fig2Params` and `fig3Params`).

3. **Real and non-negative steady-state count for Figure 4**
   (`Gumilev9.tex:204`, `arXiv:2201.12873v1`, Section 3): The text states that `fig4Params` has
   eight real steady states with seven non-negative. In addition to the six non-negative equilibria
   on $x = 0$ and the two real equilibria on $y = 0, z = 0$, there are two further real equilibria
   on $y = 0, z \neq 0$ with $x = 2(z - 0.22)(z - 0.11)$ — one non-negative ($z_+ \in (1, 2)$,
   $x_+ > 0$) and one with $z_- \in (-1, -0.3]$, $x_- > 0$ — giving exactly 10 distinct real steady
   states, of which 8 are non-negative and 2 have a negative coordinate. The accompanying claim that
   every steady state with $x \neq 0$ is unstable holds without modification.
   - Exact classification witness: `Papers.arxiv_2201_12873.fig4Params_ten_real_eight_nonneg_equilibria`
     (`ThreeVarEquilibria.lean`).
   - Accompanying stability theorem:
     `Papers.arxiv_2201_12873.fig4Params_x_ne_zero_equilibria_unstable` (`LinearStability.lean`).

4. **Equilibria and stability for the Figure 5 special case (`z₀ = 0`)**
   (`Gumilev9.tex:220`, `arXiv:2201.12873v1`, Section 3): For `fig5Params` ($z_0 = 0$), the text
   states that $(0, 0.075, 0)$ is the unique stable steady state and that the three equilibria
   $(x_{2,3,4}, y_{2,3,4}, z_{2,3,4})$ coincide. On $x = 0$ with $\beta_{32} = 0$, the factor
   $-z(z - 0.11)$ has two distinct roots $z = 0$ and $z = 0.11$, so $(0, 0.086, 0.11)$ remains a
   distinct equilibrium with Jacobian eigenvalues $(-0.03, -0.0602, -0.00242)$ (linearly
   asymptotically stable), whereas at $(0, 0.075, 0)$ we have $\dot{z} = 0.2 z^2 (0.11 - z) > 0$
   for all $z \in (0, 0.11)$ (nonlinearly unstable to small positive $z$-perturbations). No
   downstream ODE or SDE results depend on this remark.
   - Witnesses and repaired classification: `Papers.arxiv_2201_12873.fig5Params_equilibria`
     (`ThreeVarEquilibria.lean`) and `Papers.arxiv_2201_12873.fig5Params_erratum_witness`
     (`LinearStability.lean`).

5. **Placement of the Itô correction $\sigma_i^2 / 2$ in equations `(11)` and `(12)`**
   (`Gumilev9.tex:280-282, 323-332`, `arXiv:2201.12873v1`, Sections 4–5, Eqs. `(11)` and `(12)`):
   Starting from the logarithmic SDE `(10)`,
   $dV_i = \gamma_i B_i(e^{V_1}, e^{V_2}, e^{V_3})\,dt + \sigma_i\,dW_i$, Itô's formula for
   $X_i = e^{V_i}$ yields drift $X_i(\gamma_i B_i + \sigma_i^2/2)$ rather than the printed
   $\gamma_i X_i(B_i + \sigma_i^2/2)$. The discrepancy $(1 - \gamma_i) X_i \sigma_i^2 / 2$ is
   nonzero whenever $\gamma_i \neq 1$, $X_i \neq 0$, and $\sigma_i \neq 0$ (in particular for
   Figures 4 and 7 where $\gamma_2 = 0.7$, $\gamma_3 = 0.2$).
   - Discrepancy witnesses: `Papers.arxiv_2201_12873.trueItoDrift_sub_printedItoDrift`,
     `Papers.arxiv_2201_12873.trueItoDrift_ne_printedItoDrift_iff`,
     `Papers.arxiv_2201_12873.fig4Params_itoDrift_discrepancy`, and
     `Papers.arxiv_2201_12873.fig7_itoDrift_discrepancy` (`LinearStability.lean`).
   - Exact Itô SDE existence and direct uniqueness theorems:
     `Papers.arxiv_2201_12873.expLogThreeVarSDE_isMultiLocalItoProcess`,
     `Papers.arxiv_2201_12873.expLogThreeVarSDE_unique_isMultiLocalItoProcess`, and
     `Papers.arxiv_2201_12873.exists_indist_unique_threeVarItoSDE` (`StochasticThreeVar.lean`), and
     `Papers.arxiv_2201_12873.coupledEthnosExp_isMultiLocalItoProcess`,
     `Papers.arxiv_2201_12873.coupledEthnosExp_unique_isMultiLocalItoProcess`, and
     `Papers.arxiv_2201_12873.exists_indist_unique_coupledEthnosItoSDE` (`CoupledEthnosSDE.lean`).

6. **Diffusion misprint in the $dZ_2$ component of equation `(12)`**
   (`Gumilev9.tex:332`, `arXiv:2201.12873v1`, Section 5, Eq. `(12)`): The sixth component prints
   `+\sigma_3 W_6` instead of `+\sigma_3 Z_2 dW_6`. Matching the symmetry statement on lines 316
   and 338 (and `dZ_1`, `dX_2`, `dY_2` on lines 326, 330–331),
   `Papers.arxiv_2201_12873.coupledEthnosExp_isMultiLocalItoProcess`,
   `Papers.arxiv_2201_12873.coupledEthnosExp_unique_isMultiLocalItoProcess`, and
   `Papers.arxiv_2201_12873.exists_indist_unique_coupledEthnosItoSDE` (`CoupledEthnosSDE.lean`)
   formalize the intended multiplicative diffusion $\mathbb{I}\{t \ge T_1\}\,\sigma_3 Z_2\,dW_6$.

7. **Initial condition misprint in equation `(9)`**
   (`Gumilev9.tex:261`, `arXiv:2201.12873v1`, Section 4, Eq. `(9)`): Line 261 prints
   $v_3(0) = z(0)$ rather than $v_3(0) = \ln z(0)$ (compare lines 249, 275, 283). All logarithmic
   ODE and SDE theorems use `logVec u₀ = ![Real.log (u₀ 0), Real.log (u₀ 1), Real.log (u₀ 2)]`.

*(Minor typesetting slips in the Appendix — stray `dt` tokens in the pointwise definitions of
$f_2, f_3$ on lines 413–414, `V^i_1(s,\omega) \le a_{i-1}` in place of `\ln a_{i-1}` on line 613,
and `P(E_1\mid\vec u) = \delta` in place of `\le \delta` on line 644 — do not affect any
mathematical statement and are handled transparently in the proofs.)*

## Source & Attribution

- **Title**: *Modelling Ethnogenesis*
- **Author(s)**: Alexey Piunovskiy, Bakhti Vasiev
- **Copyright**: Copyright © 2022 Alexey Piunovskiy, Bakhti Vasiev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.12873 (`arXiv:2201.12873v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

# Formalization of `arXiv:2208.01980v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the deterministic within-host mathematical model, stability and
bifurcation analysis, sensitivity analysis, optimal multi-drug and corticosteroid control theory,
and comparative drug-effectiveness study for Lepra Type-I reaction.

## Source & Attribution

- **Title**: *A Comprehensive and Detailed Within-Host Modeling Study involving crucial Bio markers and Optimal Drug regimen for Lepra Type-I Reaction : A Deterministic Approach*
- **Author(s)**: Dinesh Nayak, Bishal Chhetri, D. K. K. Vamsi, Swapna Muthusamy, Vijay M. Bhagat
- **Copyright**: Copyright © 2022 Dinesh Nayak, Bishal Chhetri, D. K. K. Vamsi, Swapna Muthusamy, Vijay M. Bhagat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.01980 (`arXiv:2208.01980v1`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Mathematical coverage**: All definitions, equations, and analytical claims in the compiled
  source `main.tex` (`arXiv:2208.01980v1`) — Theorems 1–5, local
  and global stability analyses of $E_0$ and $E^*$ (Sections 3.4–3.5), forward transcritical
  bifurcation (Section 3.6), Table 1–3 numerical parameter verification (Section 4), analytic
  derivatives and normalized elasticities of $\mathcal{R}_0$ (Section 6), optimal control existence
  and Pontryagin Maximum Principle characterization for both MDT and delayed MDT plus
  corticosteroids (Sections 7.1–7.3 and 7.5), and the comparative drug-effectiveness formulas and
  Table 7 rankings (Section 8) — are formalized inside `namespace Papers.arxiv_2208_01980`.
- **Empirical and numerical-plot sections**: Sections 4–5 (ODE trajectory and 2D heat plots),
  Sections 6.1–6.3 (Latin Hypercube Sampling scatter plots, SRCC/PRCC, and Monte Carlo Sobol
  indices), Sections 7.4 and 7.5.1 (numerical forward-backward sweep simulations), and Section 9
  (clinical discussion and conclusions) report numerical simulations and clinical interpretation
  rather than formal theorems; the underlying parameter checks (Tables 1–3), analytic sensitivity
  formulas for $\mathcal{R}_0$, and exact Table 7 effectiveness comparisons are formalized.
- **Formalization notes**: Several minor typographical and proof-step discrepancies in `main.tex`
  (`arXiv:2208.01980v1`) are documented in [Formalization Notes](#formalization-notes), each paired with a concrete
  machine-checked counterexample theorem and the corresponding repaired result.

## Module Map

| File | Paper Sections | Key Declarations (`Papers.arxiv_2208_01980.*`) |
| --- | --- | --- |
| `Papers/arxiv-2208.01980.lean` | Root export | Re-exports all nine modules below |
| `Defs.lean` | Sec. 2, 3.3–3.5, 8 | `lepraField`, `basicReproductionNumber`, `nextGenMatrix`, `diseaseFreeEquilibrium`, `endemicEquilibrium`, `lepraJacobian`, `dfeJacobian`, `endemicJacobian`, `dfeLyapunov`, `endemicLyapunov`, `modifiedReproductionNumber`, `reproductionReductionPct` |
| `WellPosedness.lean` | Sec. 3.1–3.3 (Thms. 1–3) | `nonnegOrthant_invariant_on_Icc`, `positivity_on_Icc`, `boundedness_on_Icc`, `limsup_susceptible_add_infected_le`, `limsup_bacterial_le`, `existsUnique_global_lepraSol`, `spectralRadius_nextGenMatrix_eq`, `lepraField_eq_zero_iff` |
| `Stability.lean` | Sec. 3.4–3.5 | `dfeJacobian_charpoly`, `dfeJacobian_isHurwitzStable_iff`, `dfe_locallyAsymptoticallyStable`, `dfe_not_isLyapunovStableIn_nonnegOrthant`, `dfe_globallyAsymptoticallyStableIn`, `endemicJacobian_charpoly`, `endemic_locallyAsymptoticallyStable`, `endemic_globallyAsymptoticallyStableIn` |
| `Bifurcation.lean` | Sec. 3.6 (Thm. 4), 4, 6, 8 | `theorem4_buonomo_A1_to_A5_and_H1_to_H3`, `isCrandallRabinowitzAt_shiftedLepraField`, `theorem4_forward_transcritical_bifurcation`, `table2_reproduction_bounds`, `table3_reproduction_and_endemic_bounds`, `basicReproductionNumber_normalizedSensitivity`, `reproductionReductionPct_mdt_gt_twoDrug`, `table7_formula_discrepancy`, `table7_ranking_invariance` |
| `DrugRegimen.lean` | Sec. 7.1, 7.3, 7.5 | `IsAdmissibleMDTControl`, `mdtControlledField`, `IsMDTStateSolution`, `mdtCost`, `mdtCubicCost`, `mdtHamiltonian`, `mdtCubicHamiltonian`, `mdtAdjointField`, `mdtOptimalControlD1`, `mdtCubicOptimalControlD2`, `mdtQuadOptimalControlD2`, `mdtOptimalControlD3`, `IsAdmissibleSteroidMDTControl`, `steroidControlledField`, `steroidCost`, `steroidHamiltonian`, `steroidAdjointField`, `steroidOptimalControlC` |
| `OptimalControlExistence.lean` | Sec. 7.1, 7.5 | `mdtStateBoxBound`, `mdtStateSolution_mem_nonnegOrthant`, `mdtStateSolution_mem_positiveOrthant`, `mdtStateSolution_uniform_bound`, `existsUnique_mdtStateSolution`, `steroidStateSolution_mem_nonnegOrthant`, `existsUnique_steroidStateSolution`, `exists_mdtStateSolution_exit_nonnegOrthant_of_burst_violated` |
| `OptimalControlOptimality.lean` | Sec. 7.2 (Thm. 5), 7.5 | `mdtLagrangian_nonneg`, `mdtCubicLagrangian_nonneg`, `steroidLagrangian_nonneg`, `exists_optimal_mdtControl`, `exists_optimal_mdtCubicControl`, `exists_optimal_steroidMDTControl`, `boyarsky_l869_g1_counterexample`, `boyarsky_l878_g1_not_injective_and_negative`, `boyarsky_l888_f3_dropped_D13_counterexample`, `boyarsky_l904_c3_min_I0_B0_counterexample`, `boyarsky_l907_convex_not_mono_and_norm_counterexample` |
| `OptimalControlAdjoint.lean` | Sec. 7.3, 7.5 | `isMinOn_mdtHamiltonian`, `eq_mdtOptimalControl_of_isMinOn_mdtHamiltonian`, `isMinOn_mdtCubicHamiltonian`, `eq_mdtCubicOptimalControl_of_isMinOn`, `isMinOn_steroidHamiltonian`, `eq_steroidOptimalControl_of_isMinOn`, `existsUnique_mdtAdjointSolution`, `existsUnique_steroidAdjointSolution` |
| `OptimalControlCharacterization.lean` | Sec. 7.3, 7.5 | `pontryagin_mdtOptimalControl`, `pontryagin_mdtCubicOptimalControl`, `pontryagin_steroidOptimalControl`, `printedControlD13_ne_mdtOptimalControlD1_two`, `printedControlD23_ne_mdtCubicOptimalControlD2_two`, `printedControlD33_ne_mdtOptimalControlD3_one`, `printedSteroidControlC_ne_steroidOptimalControlC`, `printedSteroidAdjoint0_ne_steroidAdjointField_zero` |

## Reused Library Infrastructure

- State space and ODE foundations: `EuclideanSpace ℝ (Fin 3)`, `ODE.nonnegOrthant`,
  `ODE.IsLocalForwardODESol`, `ODE.IsGlobalForwardODESol`,
  `ODE.existsUnique_globalForwardODESol_of_compact_trap`, `ODE.IsLyapunovStable`,
  `ODE.IsLocallyAsymptoticallyStable`, `ODE.IsGloballyAsymptoticallyStableIn`,
  `Matrix.IsHurwitzStable`, `Matrix.isHurwitzStable_fin_three_of_routhHurwitz`,
  `ODE.exists_localExpDecay_of_hasFDerivAt_isHurwitzStable`,
  `ODE.tendsto_of_lasalle_of_isBounded`, `ODE.not_isLyapunovStableIn_of_chetaev`.
- Bifurcation theory: `Bifurcation.IsCrandallRabinowitzAt`, `Bifurcation.IsBifurcationPoint`,
  `Bifurcation.crandallRabinowitzParam`, `Bifurcation.deriv_crandallRabinowitzParam_zero`.
- Optimal control: `ODE.IsCaratheodoryLipschitzOn`, `ODE.existsUnique_backwardAdjointSol`,
  `ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral`,
  `Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine`,
  `Dynamics.IsRegularControlField`, `Dynamics.EkelandControl`, `Dynamics.controlTraj`,
  `Dynamics.ae_forall_tendsto_inner_needle_variation`.

## Formalization Notes

This note records mathematical and typographical discrepancies observed in the compiled LaTeX
source `main.tex` (`arXiv:2208.01980v1`) of Dinesh Nayak, Bishal
Chhetri, D. K. K. Vamsi, Swapna Muthusamy, and Vijay M. Bhagat, *A Comprehensive and Detailed
Within-Host Modeling Study involving crucial Bio markers and Optimal Drug regimen for Lepra Type-I
Reaction : A Deterministic Approach*. Every main mathematical conclusion of the paper (Theorems
1–5, local and global stability of $E_0$ and $E^*$, forward transcritical bifurcation, $\mathcal{R}_0$
sensitivity, optimal control existence and Pontryagin characterization, and comparative drug
ranking) holds under the repaired statements below; each discrepancy is accompanied by a
machine-checked counterexample theorem under standard Lean axioms.

### 1. Theorem 1 (Positivity) proof sign typo (`main.tex:224`)

- **Printed statement**: In the proof of Theorem 1 (`main.tex:223–224`), the susceptible equation
  $\frac{dS}{dt} = \omega - \beta S B - \gamma S - \mu_1 S$ is bounded below by
  $-(\beta B - \gamma - \mu_1)S$, which flips the signs of $\gamma S$ and $\mu_1 S$.
- **Counterexamples**: `Papers.arxiv_2208_01980.susceptible_drop_lt_printed`,
  `Papers.arxiv_2208_01980.lepraField_zero_lt_printed_ineq`, and
  `Papers.arxiv_2208_01980.clinical_printed_positivity_ineq_false` (using Table 1 parameters at
  $x = (1, 1, 1)$).
- **Repair**: The correct lower bound is $-(\beta B + \gamma + \mu_1)S$, which yields strict
  positivity in `Papers.arxiv_2208_01980.positivity_on_Icc`.

### 2. Disease-free equilibrium denominator (`main.tex:301`)

- **Printed statement**: Section 3.3 (`main.tex:301`) prints the disease-free equilibrium as
  $E_0 = (\omega/\mu_1, 0, 0)$, omitting $\gamma$ in the denominator (whereas Sections 3.4, 3.6,
  and 4.1 use $E_0 = (\omega/(\gamma+\mu_1), 0, 0)$).
- **Counterexamples**: `Papers.arxiv_2208_01980.printedDiseaseFreePoint_not_equilibrium` and
  `Papers.arxiv_2208_01980.clinical_printedDiseaseFreePoint_not_equilibrium` show that
  $(\omega/\mu_1, 0, 0)$ is not an equilibrium whenever $\omega, \gamma, \mu_1 \neq 0$.
- **Repair**: The unique disease-free equilibrium is
  `diseaseFreeEquilibrium ω γ μ₁ = (ω/(γ + μ₁), 0, 0)` (`lepraField_eq_zero_iff`).

### 3. Characteristic polynomial and Sub-case (a) roots at $E_0$ (`main.tex:330,336,353`)

- **Printed statements**:
  1. Equations at `main.tex:330` and `main.tex:336` print $(\gamma + \mu_1)$ in place of
     $(\delta + \mu_1)$ inside the quadratic factor of the characteristic polynomial of $J(E_0)$.
  2. In Sub-case (a) (`main.tex:353`), the roots are printed as
     $\lambda_{2,3} = A \pm \sqrt{A^2 + 4(\mathcal{R}_0 - 1)D}$ (dropping the leading minus sign
     and factor $1/2$ from `main.tex:339`) and claimed to be negative.
- **Counterexamples**: `Papers.arxiv_2208_01980.dfeJacobian_charpoly_ne_printed` and
  `Papers.arxiv_2208_01980.table2_dfe_charpoly_ne_printed` witness the polynomial mismatch;
  `Papers.arxiv_2208_01980.printed_subcase_a_roots_pos` and
  `Papers.arxiv_2208_01980.table2_printed_subcase_a_roots_pos` show that both printed Sub-case
  (a) expressions are strictly positive when $A > 0$, $D > 0$, $\mathcal{R}_0 < 1$, and
  $A^2 + 4(\mathcal{R}_0 - 1)D > 0$.
- **Repair**: `dfeJacobian_charpoly` establishes the exact characteristic polynomial with
  $(\delta + \mu_1)$, and `dfeJacobian_isHurwitzStable_iff`, `dfe_locallyAsymptoticallyStable`,
  and `dfe_not_isLyapunovStableIn_nonnegOrthant` establish local stability for $\mathcal{R}_0 < 1$
  and instability for $\mathcal{R}_0 > 1$.

### 4. Strict Lyapunov derivative inequality at $E_0$ (`main.tex:374`)

- **Printed statement**: Section 3.4 (`main.tex:374`) asserts the strict inequalities
  $2 - S/S_0 - S_0/S < 0$ and $\frac{dU}{dt} < 0$ for $\mathcal{R}_0 < 1$.
- **Counterexample**: `Papers.arxiv_2208_01980.dfeLyapunov_deriv_eq_zero_at_S0_B0` shows that
  $\frac{dU}{dt} = 0$ at every point $(S_0, I, 0)$ including points with $I > 0$ (not just $E_0$).
- **Repair**: $\frac{dU}{dt} \le 0$ holds throughout, and the largest invariant subset of
  $\{\frac{dU}{dt} = 0\}$ is $\{E_0\}$, yielding global asymptotic stability via LaSalle's
  invariance principle in `dfe_globallyAsymptoticallyStableIn`.

### 5. Endemic characteristic polynomial and Descartes' rule (`main.tex:394–398`)

- **Printed statements**:
  1. Section 3.5 (`main.tex:394–395`) writes the characteristic equation of $J(E^*)$ with
     $p = q = (\gamma + \mu_1)(y + \mu_2)$ (instead of $p = (\delta + \mu_1) + (y + \mu_2)$ and
     $q = (\delta + \mu_1)(y + \mu_2)$), and `main.tex:398` drops $\gamma$ in $q\mu_1(\mathcal{R}_0 - 1)$.
  2. `main.tex:398` concludes from positive coefficients via Descartes' rule of signs alone that all
     roots have negative real part; Descartes' rule excludes positive real roots but does not
     exclude complex conjugate roots with positive real part.
- **Counterexamples**: `Papers.arxiv_2208_01980.endemicJacobian_charpoly_ne_printed` and
  `Papers.arxiv_2208_01980.table3_endemic_charpoly_ne_printed` witness the polynomial mismatch;
  `Papers.arxiv_2208_01980.descartes_cubic_positive_coeffs_not_hurwitz` exhibits a monic cubic
  with positive coefficients ($\lambda^3 + \lambda^2 + \lambda + 1$) that fails the Hurwitz
  criterion.
- **Repair**: `endemicJacobian_charpoly` proves the exact characteristic polynomial and
  `endemicJacobian_isHurwitzStable_of_reproduction_gt_one` verifies the full Routh–Hurwitz
  condition $a_1 a_2 > a_3$, yielding `endemic_locallyAsymptoticallyStable`.

### 6. Theorem 4 Buonomo decomposition and Jacobian entries (`main.tex:449–450,470`)

- **Printed statements**: In the proof of Theorem 4 (`main.tex:449–450`), $\mathcal{F}_2 = \alpha x_2$
  (instead of $0$) and $\mathcal{V}_2^+ = 0, \mathcal{V}_3^+ = 0$ (omitting $\alpha x_1$ and
  $\omega$). At `main.tex:470`, entry $(3, 2)$ of $\mathcal{D}_{f(x)}$ is printed as $+\beta x_3$,
  contradicting $-\beta x_3$ and `main.tex:475` ($-\beta\omega/(\gamma+\mu_1)$).
- **Counterexample**: `Papers.arxiv_2208_01980.theorem4_printed_l449_l450_l470_discrepancies`.
- **Repair**: Using the exact Buonomo decomposition `buonomoF`, `buonomoVPlus`, `buonomoVMinus`,
  `theorem4_buonomo_A1_to_A5_and_H1_to_H3` verifies conditions A1–A5 and H1–H3, and
  `theorem4_forward_transcritical_bifurcation` proves the forward transcritical bifurcation at
  $\mathcal{R}_0 = 1$ via Crandall–Rabinowitz theory.

### 7. Table 4 min/max column swap for $y$ (`main.tex:678`)

- **Printed statement**: Table 4 (`main.tex:678`) prints `Max Value = 0.0001` and
  `Min Value = 0.0005` for $y$, reversing the column order relative to the other parameters.
- **Witness**: `Papers.arxiv_2208_01980.table4_y_minmax_swapped`.

### 8. Controlled state positivity without a burst-inhibition upper bound (`main.tex:829,1142`)

- **Printed statement**: In the controlled bacterial equations (`main.tex:829` and `main.tex:1142`),
  the production coefficient is $(\alpha - D_{23}^2 - D_{33})I$. No upper bound relating
  $D_{23,\max}^2 + D_{33,\max}$ to $\alpha$ is stated in the admissible control sets
  (`main.tex:813,1126`).
- **Counterexample**:
  `Papers.arxiv_2208_01980.exists_mdtStateSolution_exit_nonnegOrthant_of_burst_violated` shows
  that when $D_{23,\max}^2 + D_{33,\max} > \alpha$, an admissible control drives $B(t)$ strictly
  negative from a positive initial state.
- **Repair**: Under the sharp biological condition $D_{23,\max}^2 + D_{33,\max} \le \alpha$,
  `mdtStateSolution_mem_nonnegOrthant`, `mdtStateSolution_mem_positiveOrthant`,
  `existsUnique_mdtStateSolution`, and `existsUnique_steroidStateSolution` prove global existence,
  uniqueness, and orthant invariance.

### 9. Theorem 5 Boyarsky-proof steps (`main.tex:869–907`)

- **Printed statements**:
  1. In step **F2** (`main.tex:869–878`), $g_1(D) = -D_{11} - D_{12} + D_{31}$ is claimed to be
     invertible with nonnegative inverse on $U$ and to satisfy a quotient/product bound with
     $\eta S$ for $f^1$ (which also involves $-D_{21} S$ rather than $-D_{12} S$).
  2. In step **F2** for $f^3$ (`main.tex:888–891`), the left-hand side misprints $f^2/g_2$ and
     drops the term $-(D_{13}^{(1)\,2} - D_{13}^{(2)\,2})B$ assuming the denominator
     $g_3(D^{(1)}) - g_3(D^{(2)})$ is positive, which fails when $g_3(D^{(1)}) < g_3(D^{(2)})$.
  3. In step **C3** (`main.tex:904–905`), the running cost is claimed to satisfy
     $C(t, x, D) \ge \min\{I(0), B(0)\}$ along all trajectories.
  4. In step **C5** (`main.tex:907`), convexity is invoked to conclude monotonicity in the control.
- **Counterexamples**: `Papers.arxiv_2208_01980.boyarsky_l869_g1_counterexample`,
  `Papers.arxiv_2208_01980.boyarsky_l878_g1_not_injective_and_negative`,
  `Papers.arxiv_2208_01980.boyarsky_l888_f3_dropped_D13_counterexample`,
  `Papers.arxiv_2208_01980.boyarsky_l904_c3_min_I0_B0_counterexample`, and
  `Papers.arxiv_2208_01980.boyarsky_l907_convex_not_mono_and_norm_counterexample`.
- **Repair**: Existence of optimal controls is proved directly via 4D epigraph control-affine
  compactness (for both the quadratic-$D_{23}$ cost printed at `main.tex:820,836,921` and the
  cubic-$D_{23}^3$ cost printed at `main.tex:899,1133,1149`) in `exists_optimal_mdtControl`,
  `exists_optimal_mdtCubicControl`, and `exists_optimal_steroidMDTControl`.

### 10. Pontryagin optimal control formulas and delayed adjoint typo (`main.tex:946–951,1177,1190–1196`)

- **Printed statements**:
  1. `main.tex:946` and `main.tex:1190` print $D_{13}^* = \min\{\max\{2 I \lambda_3 / (3P), 0\}, D_{13,\max}\}$
     with $I$ in place of $B$.
  2. `main.tex:949` and `main.tex:1193` print $D_{23}^* = \min\{\max\{2 B \lambda_3 / (3Q), 0\}, D_{23,\max}\}$
     with $B$ in place of $I$ (moreover, the $3Q$-denominator interior expression arises from the
     cubic $Q D_{23}^3$ penalty in `main.tex:899,1133,1149`, whereas under the quadratic
     $Q\|D_2\|^2$ penalty printed in `main.tex:820,836,921` the $D_{23}$ Hamiltonian term is
     $(Q - I\lambda_3) D_{23}^2$, yielding the bang-bang minimizer `mdtQuadOptimalControlD2`).
  3. `main.tex:951` and `main.tex:1195` print $D_{33}^* = \min\{\max\{I \lambda_2 / (2R), 0\}, D_{33,\max}\}$
     with $\lambda_2$ in place of $\lambda_3$.
  4. `main.tex:1177` prints $D_{31}(1 - \tau)$ instead of $D_{31}(t - \tau)$ in the first delayed
     adjoint equation `(21)`.
  5. `main.tex:1196` prints $C^*(t) = \min\{\max\{+S\lambda_1/(2T), 0\}, D_{33,\max}\}$ with the
     wrong sign on $S\lambda_1$ and upper bound $D_{33,\max}$ instead of $C_{\max}$ (and reusing
     the horizon symbol $T$ as the corticosteroid cost weight $W_C$).
- **Counterexamples**: `Papers.arxiv_2208_01980.printedControlD13_ne_mdtOptimalControlD1_two`,
  `Papers.arxiv_2208_01980.printedControlD23_ne_mdtCubicOptimalControlD2_two`,
  `Papers.arxiv_2208_01980.printedControlD33_ne_mdtOptimalControlD3_one`,
  `Papers.arxiv_2208_01980.printedSteroidControlC_ne_steroidOptimalControlC`, and
  `Papers.arxiv_2208_01980.printedSteroidAdjoint0_ne_steroidAdjointField_zero`.
- **Repair**: The exact Pontryagin feedback characterizations for both quadratic-$D_{23}$ and
  cubic-$D_{23}^3$ MDT costs and for delayed MDT plus corticosteroids are proved in
  `pontryagin_mdtOptimalControl`, `pontryagin_mdtCubicOptimalControl`, and
  `pontryagin_steroidOptimalControl`.

### 11. Section 8 / Table 7 Clofazimine denominator mismatch (`main.tex:1249,1283–1295`)

- **Printed statements**: `main.tex:1249` defines the drug-modified reproduction number with
  denominator $(\gamma/(1-c) + \mu_1)(\delta + \mu_1)(y + \mu_2)$, whereas the numerical
  percentages in Table 7 (`main.tex:1283,1289,1292,1295`) for all regimens involving Clofazimine
  match the swapped denominator $(\gamma + \mu_1/(1-c))(\delta + \mu_1)(y + \mu_2)$.
- **Witness**: `Papers.arxiv_2208_01980.table7_formula_discrepancy` proves the strict numerical
  discrepancy under Table 1 parameters.
- **Repair**: `Papers.arxiv_2208_01980.table7_ranking_invariance` proves that the 1-to-7
  effectiveness ranking across all seven regimens at Low, Medium, and High efficacy holds identically
  under both formulas.

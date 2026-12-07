# Structural Conditions for Saddle-Node Bifurcations in Chemical Reaction Networks (`arXiv:2209.14705`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nicola Vassena, *"Structural conditions for saddle-node bifurcations in chemical reaction networks"*, `arXiv:2209.14705` (*SIAM Journal on Applied Dynamical Systems*, 22(3), 1639–1672, 2023), based on `VassenSN_revised.tex` and `ecoli.png`.

All modules, definitions, theorems, and examples are isolated strictly inside `namespace Papers.arxiv_2209_14705` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

Paper: Nicola Vassena, *"Structural conditions for saddle-node bifurcations in chemical reaction networks"*, `arXiv:2209.14705` (SIAM Journal on Applied Dynamical Systems, 22(3), 1639–1672, 2023; DOI: `10.1137/22M1527933`).

All counterexamples and amended statements below are formalized and verified under standard Lean axioms in [`Papers/arxiv_2209_14705/Errata.lean`](Papers/arxiv_2209_14705/Errata.lean) and [`Papers/arxiv_2209_14705/Unfolding.lean`](Papers/arxiv_2209_14705/Unfolding.lean).

---

### 1. Lemma 7.2 (`VassenSN_revised.tex` lines 430–434; proof lines 931–957)

- **Source statement** (`arXiv:2209.14705`, `VassenSN_revised.tex` L430–434): For *any* positive root $\bar{\mathbf{r}}' > 0$ of the simple-zero system Eq. (6.1) ($P(\bar{\mathbf{r}}') = \det G(\bar{\mathbf{r}}') = 0$ and $A(\bar{\mathbf{r}}') = \mathrm{tr}\,\mathrm{Adj}\,G(\bar{\mathbf{r}}') \neq 0$) with left and right kernel vectors $w$ and $v$ of $G(\bar{\mathbf{r}}')$, the quadratic tangency expression $w^T \partial_x^2 g(\bar{x}, \lambda^*)[v, v]$ is not identically zero as a function of the second derivatives $\mathbf{r}'' = f''(\bar{x})$.
- **Note**: In the proof (`VassenSN_revised.tex` L946–956), Eq. (11.5) selects a reaction $\eta$ and species $m^*$ for which the denominator $\sum_{\eta \in \mathbf{J}} \alpha_{\mathbf{J}} \bar{\mathbf{r}}'[\mathbf{J} \setminus \eta]$ is nonzero, which guarantees $v_{m^*} \neq 0$ (since $r'_{\eta m^*}$ enters only column $m^*$ of $G$). However, varying $r''_{\eta m^* m^*}$ changes $w^T \partial_x^2 g(\bar{x}, \lambda^*)[v, v]$ by $(w^T S^\eta)\, v_{m^*}^2\, \Delta r''_{\eta m^* m^*}$, which also requires $w^T S^\eta \neq 0$. For an arbitrary positive root $\bar{\mathbf{r}}'$ of Eq. (6.1), it can happen simultaneously that $w^T S^j = 0$ for every reaction $j$ having a reactant $m$ with $v_m \neq 0$, while $v_m = 0$ for every reactant $m$ of every reaction $j$ with $w^T S^j \neq 0$. Note that for the *specific* positive roots constructed from an SN-pair in Lemma 7.1, both $w^T S^\eta \neq 0$ and $v_{m^*} \neq 0$ hold simultaneously, so Theorem 4.3 and Theorem 8.3 remain unaffected.
- **Lean counterexample on genuine CRN carriers**: `Papers.arxiv_2209_14705.sn3CounterexampleNetwork` (`Errata.lean`) defines the two-species, four-reaction network ($A \to B$, $A + B \to 2A$, $B \to 2B$, $B \to \emptyset$), which satisfies all standing assumptions of the paper:
  - Positive equilibrium rate vector $\bar{\mathbf{r}} = (1, 1, 1, 1) > 0$ with $S\bar{\mathbf{r}} = 0$ (`sn3Counterexample_isPosEquilibriumRate`).
  - SN-pair of nonzero Child Selections $\mathbf{J}_1 = (0, 2)$ ($\alpha_{\mathbf{J}_1} = -1$) and $\mathbf{J}_2 = (0, 3)$ ($\alpha_{\mathbf{J}_2} = +1$) at distance $1$ (`sn3Counterexample_hasSNPair`, `sn3Counterexample_exists_nonzeroCS`).
  - At the strictly positive derivative matrix $\bar{r}'_{jm} = 1$ for all $(j, m)$, $G(\bar{\mathbf{r}}') = \begin{pmatrix} 0 & 1 \\ 0 & -1 \end{pmatrix}$ satisfies $P(\bar{\mathbf{r}}') = 0$ and $A(\bar{\mathbf{r}}') = -1 \neq 0$ (`sn3Counterexample_simpleZero`), with right kernel vector $v = (1, 0)^T$ and left kernel vector $w = (1, 1)^T$ (`sn3Counterexample_nullvectors`).
  - Nevertheless, $w^T \partial_x^2 g(\bar{x})[v, v] = 0$ identically for every choice of reactant-supported second derivatives $\mathbf{r}''$ (`sn3Counterexample_quadForm_eq_zero`), every smooth chemical rate family (`sn3Counterexample_crnDrift_secondDeriv_eq_zero`), and an explicit monotone Michaelis–Menten realization at $\bar{x} = (1, 1)$ (`sn3CounterexampleMMRates_realizes_equilibrium_with_zero_sn3`).
- **Sharp amended statement**: `Papers.arxiv_2209_14705.sn3_quadForm_not_identically_zero_iff` (`Unfolding.lean`) and `sn3_unrestricted_claim_false_and_repaired` (`Errata.lean`) prove that $w^T \partial_x^2 g(\bar{x}, \lambda^*)[v, v]$ is not identically zero over symmetric reactant-supported second derivatives $\mathbf{r}''$ if and only if there exist a species $m^*$ and a reaction $\eta$ such that $m^*$ is a reactant of $\eta$ and $(w^T S^\eta)\, v_{m^*} \neq 0$.

---

### 2. Boundary Inequality in Eq. (8.3) vs Positivity in Eq. (8.4) (`VassenSN_revised.tex` lines 476 & 481)

- **Source statement** (`arXiv:2209.14705`, `VassenSN_revised.tex` L445, L476, L481): Hill and Michaelis–Menten parameters $b^j_m$ are required to be strictly positive ($b^j_m > 0$, L445 & L481), while Eq. (8.3) (L476) writes the weak inequality $\frac{\bar{r}_j}{\bar{r}'_{jm}} \ge \frac{\bar{x}_m}{s^j_m}$.
- **Note**: When equality $\frac{\bar{r}_j}{\bar{r}'_{jm}} = \frac{\bar{x}_m}{s^j_m}$ holds, Eq. (8.4) evaluates to $\mathpzc{b}^j_m = 0$, which does not satisfy $0 < \mathpzc{b}^j_m$.
- **Lean counterexample & sharp amended statement**: `Papers.arxiv_2209_14705.paperHillParamB_eq_zero_of_boundary_eq`, `paperHillParamB_pos_iff`, and `repairedHillParamB_pos_iff` (`Errata.lean`) verify that equality yields $\mathpzc{b}^j_m = 0$, and that $0 < \mathpzc{b}^j_m$ holds if and only if the strict inequality $\frac{\bar{x}_m}{s^j_m} < \frac{\bar{r}_j}{\bar{r}'_{jm}}$ holds (for Michaelis–Menten $c^j_m = 1$, and $\frac{\bar{x}_m}{c^j_m s^j_m} < \frac{\bar{r}_j}{\bar{r}'_{jm}}$ for general Hill exponent $c^j_m > 0$).

---

### 3. Hill Parameter Calibration Eq. (8.4) and Diagonal Second Derivative (`VassenSN_revised.tex` lines 480–496 & 1053)

- **Source statement** (`arXiv:2209.14705`, `VassenSN_revised.tex` L480–496 & L1053): Lines 480–496 state that Eq. (8.4), $\mathpzc{b}^j_m := \big(\frac{\bar{r}_j}{\bar{r}'_{jm}}\frac{s^j_m}{\bar{x}_m} - 1\big)\frac{1}{\bar{x}_m}$, together with Eq. (8.5) satisfies $f_j(\bar{x}) = \bar{r}_j$ and $f'_{jm}(\bar{x}) = \bar{r}'_{jm}$ for general Hill exponents $\mathbf{c}$ without modification, and line 1053 writes the calibrated diagonal second derivative as $f''_{jmm}(\mathbf{c}) = -\frac{2 c^j_m r'_{jm}}{x_m} + \frac{(r'_{jm})^2}{r_j}\big(1 + \frac{c^j_m x^{c^j_m - 1}}{s^j_m}\big)$.
- **Note**: Differentiating $f_j(x) = a_j \prod_m \big(\frac{x_m^{c^j_m}}{1 + b^j_m x_m^{c^j_m}}\big)^{s^j_m}$ gives $\frac{\partial f_j}{\partial x_m}(\bar{x}) = f_j(\bar{x}) \frac{s^j_m c^j_m}{\bar{x}_m (1 + b^j_m \bar{x}_m^{c^j_m})}$. Solving $\frac{\partial f_j}{\partial x_m}(\bar{x}) = \bar{r}'_{jm}$ for $b^j_m$ when $c^j_m \neq 1$ requires both the factor $c^j_m$ in the numerator and the power $\bar{x}_m^{c^j_m}$ in the denominator:
  $$\mathpzc{b}^j_m(\mathbf{c}) = \bigg(c^j_m \frac{\bar{r}_j}{\bar{r}'_{jm}}\frac{s^j_m}{\bar{x}_m} - 1\bigg)\frac{1}{\bar{x}_m^{c^j_m}}.$$
  With this calibrated choice of $(\mathpzc{a}(\mathbf{c}), \mathpzc{b}(\mathbf{c}))$, the second partial derivative at $\bar{x}$ is
  $$f''_{jmm}(\mathbf{c}) = -\frac{(c^j_m + 1)\,\bar{r}'_{jm}}{\bar{x}_m} + \frac{(\bar{r}'_{jm})^2}{\bar{r}_j}\bigg(1 + \frac{1}{s^j_m}\bigg).$$
  Because $\frac{\partial f''_{jmm}}{\partial c^j_m} = -\frac{\bar{r}'_{jm}}{\bar{x}_m} \neq 0$ still depends non-trivially on $c^j_m$ alone and all mixed second derivatives remain $f''_{jmn} = \frac{\bar{r}'_{jm}\bar{r}'_{jn}}{\bar{r}_j}$ independent of $\mathbf{c}$, the proof strategy and conclusion of Theorem 8.3 hold intact using the amended formulas.
- **Lean counterexample & sharp amended statement**: At $(\bar{x}, c, s, \bar{r}, \bar{r}') = (2, 2, 1, 8, 2)$, `Papers.arxiv_2209_14705.paperHillCalibration_counterexample_c_eq_two` (`Errata.lean`) proves that Eq. (8.4) gives $b = 1/2$, $a = 6$, and $f'(2) = 8/3 \neq 2 = \bar{r}'$. Conversely, `repairedHill1D_calibration_and_secondDeriv` and `repairedHillCalibration_and_secondDeriv_c_eq_two` (`Errata.lean`) prove the general repaired calibration and second-derivative identities for all $c, s > 0$, and verify at $(2, 2, 1, 8, 2)$ that $b_{\mathrm{rep}} = 3/4, a_{\mathrm{rep}} = 8$ gives $f(2) = 8$, $f'(2) = 2$, and $f''(2) = -2$ (whereas the unadjusted L1053 expression evaluates to $-3/2 \neq -2$).

---

### 4. Minor Sign Flip in Example I Second-Derivative Difference (`VassenSN_revised.tex` line 554)

- **Source statement** (`arXiv:2209.14705`, `VassenSN_revised.tex` L554): For $f_1(x_1) = \frac{16 x_1}{1 + 3 x_1}$ and $f_2(x_1) = 256\big(\frac{x_1}{1 + 7 x_1}\big)^2$ at $\bar{x}_1 = 1$, line 554 writes $f''_{1 m_1 m_1} - f''_{2 m_1 m_1} = -\frac{13}{8} + \frac{3}{2} = -\frac{1}{8} \neq 0$ (and line 508 contains display typos $x_m$ for $x_M$ and $+2r_2(x_1)$ for $+r_2(x_1)$, while the stoichiometric analysis in lines 513–547 uses the reaction network of line 502).
- **Note**: At $x_1 = 1$, $f_1''(1) = -\frac{3}{2}$ and $f_2''(1) = -\frac{13}{8}$, so $f''_{1 m_1 m_1}(1) - f''_{2 m_1 m_1}(1) = -\frac{3}{2} - \big(-\frac{13}{8}\big) = +\frac{1}{8} \neq 0$ (opposite sign, still nonzero so `(SN3)` holds).
- **Lean verification**: `Papers.arxiv_2209_14705.exampleI_secondDeriv_diff_one` (`Errata.lean`) verifies $f_1''(1) = -3/2$, $f_2''(1) = -13/8$, and $f_1''(1) - f_2''(1) = 1/8 \neq 0$.

## Source & Attribution

- **Title**: *Structural conditions for saddle-node bifurcations in chemical reaction networks*
- **Author(s)**: Nicola Vassena
- **Copyright**: Copyright © 2022 Nicola Vassena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.14705v2 (`arXiv:2209.14705v2`); DOI: https://doi.org/10.1137/22M1527933; SIAM Journal on Applied Dynamical Systems, volume 22, number 3, pp. 1639–1672 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and examples in the compiled paper (`VassenSN_revised.tex`):

- **Dynamical bifurcation foundations (Theorem 1.1)**: Lyapunov–Schmidt fold construction, exact equilibrium counts across the turning point, hyperbolic stable manifold dimensions (`κ` and `κ + 1` via Lyapunov–Perron), and openness and local $C^\infty$ density of `(SN1)`–`(SN3)` among equilibria with a zero eigenvalue.
- **CRN & Child Selection formalism (Sections 2–4)**: Stoichiometric networks `ChemicalNetwork`, monotone chemical rate laws (`chemfeas`), behavior coefficients `behaviorCoeff`, Hamming and minimal distance (`mindisteq`), Partial Child Selections (`AdG`), SN-pairs (`snpairs`), and subnetwork inheritance (`mindist1`).
- **Structural saddle-node analysis (Sections 5–8)**: Zero-determinant characterization (`det0`), simple-zero algebraic multiplicity (`simple0`), `(SN2)` and `(SN3)` unfolding, and concrete kinetic realizations for Michaelis–Menten (`S0MM`, `SNMM`), Hill (`SNH`), and monotone chemical functions (`SNmy`).
- **Metabolic & mass-action examples (Section 9)**:
  - *Example I* (`ex1`): Reversible feedback cycles of arbitrary length ($M = 1$ and $M = n + 2 \ge 2$), complete Child Selection classification, and explicit Michaelis–Menten unfolding for every reaction using Gershgorin spectral localization.
  - *Example II* (`ex2`): 9-species, 13-reaction *E. coli* TCA and glyoxylate network (`ecoli.png`), equilibrium parameterization (`eqcyc`), distance-1 SN-pair on *Isocitrate*, monotone chemical bifurcation, and Michaelis–Menten bifurcation whenever $\bar{r}_4 \neq \bar{r}_8$.
  - *Example III* (`ex3`): 3-species mass-action network modeled both on `ChemicalNetwork` and on canonical `ODE.MassActionNetwork`, exact Jacobian/characteristic polynomial verification, local `HasSaddleNodeBifurcation` (`κ = 2`, turning parameter $k_2^* = 1$), and global multistationarity for $0 < k_2 < 1$.
  - *Example IV* (`ex5`): Degenerate Michaelis–Menten network proving impossibility of `(SN3)` at any singular positive equilibrium, together with its inflow-repaired extension satisfying `SNMM`.
- **Formalization notes**: Four minor discrepancies in the source text are documented with formal counterexamples and amended statements in `## Formalization Notes` (`Errata.lean` and `Unfolding.lean`).

## Module Map

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2209_14705.lean`](Papers/arxiv_2209_14705/) | All | Public umbrella re-exporting all 13 modules |
| [`Setting.lean`](Papers/arxiv_2209_14705/Setting.lean) | §§1–4, 9 | `posOrthant`, `ChemicalNetwork`, `ChildSelection`, `IsMinimalDistance`, `PartialChildSelection`, `IsSNPair`, `IsSubnetwork`, `isBadCS_oneSpecies_iff_positivelyAutocatalytic` |
| [`PureMatrixHyperbolicity.lean`](Papers/arxiv_2209_14705/PureMatrixHyperbolicity.lean) | §§6–8 | `charpoly_rootMultiplicity_zero_eq_one_iff`, `exists_diagonal_mul_hyperbolic_of_simple_zero` |
| [`StableManifold.lean`](Papers/arxiv_2209_14705/StableManifold.lean) | §1 (Theorem 1.1) | `localStableSet`, `HasHyperbolicStableDim`, `exists_localStableManifold_dim` |
| [`SpectralContinuity.lean`](Papers/arxiv_2209_14705/SpectralContinuity.lean) | §§1, 6 | `IsSN1`, `IsSN2`, `IsSN3`, `rootMultiplicity_charpoly_zero_eq_one_iff`, `exists_critical_eigenvalue_crossing` |
| [`BifurcationTheorem.lean`](Papers/arxiv_2209_14705/BifurcationTheorem.lean) | §1 (Theorem 1.1) | `saddleNodeBifurcation` |
| [`BifurcationGenericity.lean`](Papers/arxiv_2209_14705/BifurcationGenericity.lean) | §1 (Theorem 1.1) | `HasEquilibriumZeroEig`, `IsSaddleNodeFamily`, `isOpen_saddleNode_C2_jet`, `isOpen_saddleNode_C2_uniform`, `exists_saddleNode_perturbation_arbitrarily_close` |
| [`ZeroEigenvalueAndMultiplicity.lean`](Papers/arxiv_2209_14705/ZeroEigenvalueAndMultiplicity.lean) | §§4–6, 10 | `cs_exists_diff_of_isMinimalDistance`, `behaviorPoly_epsRescale`, `exists_opposite_cs_iff_isMinimalDistance`, `exists_pos_root_behaviorPoly_iff`, `exists_pos_root_snsyst_of_isSNPair` |
| [`Unfolding.lean`](Papers/arxiv_2209_14705/Unfolding.lean) | §§7, 10 | `exists_pos_root_hyperbolic_SN1_SN2`, `sn3_quadForm_not_identically_zero_iff`, `exists_pos_root_hyperbolic_SN1_SN2_SN3`, `isSN2_crnDrift_single_iff`, `isSN3_crnDrift_iff` |
| [`Errata.lean`](Papers/arxiv_2209_14705/Errata.lean) | §§7–9 | `sn3CounterexampleNetwork`, `sn3_unrestricted_claim_false_and_repaired`, `paperHillParamB_pos_iff`, `paperHillCalibration_counterexample_c_eq_two`, `repairedHill1D_calibration_and_secondDeriv`, `exampleI_secondDeriv_diff_one` |
| [`HillKinetics.lean`](Papers/arxiv_2209_14705/HillKinetics.lean) | §§8, 10 | `hillRate`, `michaelisMentenRate`, `hillDrift`, `HasSaddleNodeBifurcation`, `hasSaddleNodeBifurcation_of_SN`, `hillRate_isMonotoneChemical`, `fderiv_fderiv_hillDrift_calibrated` |
| [`Kinetics.lean`](Papers/arxiv_2209_14705/Kinetics.lean) | §§4, 8, 10 | `michaelisMenten_SN1_SN2_of_isSNPair`, `michaelisMenten_saddleNode_of_dist_one`, `hill_saddleNode_of_isSNPair`, `crn_saddleNode_of_isSNPair`, `crn_saddleNode_of_isSubnetwork` |
| [`ExamplesI_II.lean`](Papers/arxiv_2209_14705/ExamplesI_II.lean) | §9.1–9.2 | `feedbackCycleOneNetwork`, `feedbackCycleNetwork`, `feedbackCycle_isSNPair`, `feedbackCycle_saddleNode`, `feedbackCycle_michaelisMenten_bifurcation`, `ecoliNetwork`, `ecoli_isSNPair`, `ecoli_saddleNode_monotone`, `ecoli_saddleNode_michaelisMenten` |
| [`ExamplesIII_IV.lean`](Papers/arxiv_2209_14705/ExamplesIII_IV.lean) | §9.3–9.4 | `massActionEx`, `massActionEx_bifurcation`, `massActionEx_multistationarity_of_lt_one`, `ex4Network`, `ex4_saddleNode_monotone`, `ex4_michaelisMenten_degenerate`, `ex4InflowNetwork`, `ex4Inflow_saddleNode_michaelisMenten` |

## Verification

Build and inspect axioms from the repository root:

```bash
lake build
lake exe axioms --module Papers.arxiv_2209_14705
```

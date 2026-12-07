# A family of non-Volterra quadratic operators corresponding to permutations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of U. U. Jamilov, *A family of non-Volterra quadratic operators corresponding to permutations*, *Communications in Mathematics* 31 (2023), Issue 1, pp. 31–44 (`arXiv:2210.05107v2`, DOI: https://doi.org/10.46298/cm.10135).

## Scope

- All definitions, propositions, theorems, and corollaries of Sections 2 and 3 of `CiM-647-Jamilov.tex` are formalized in `namespace Papers.arxiv_2210_05107` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Canonical shared carriers are used throughout: `Dynamics.simplex`, `Dynamics.QuadraticStochasticOperator`, `Dynamics.IsVolterraCubic`, `Dynamics.IsSpectralRepellingFixedPt`, `Dynamics.IsSpectralAttractingFixedPt`, `TauCeti.stdSimplexBoundary`, `omegaLimit`, `Function.IsFixedPt`, `Function.IsPeriodicPt`, `Function.minimalPeriod`, and `Equiv.Perm.cycleFactorsFinset`.
- Two repairable boundary/domain discrepancies in Proposition 3.3 and Corollary 3.4 are formalized with explicit counterexamples on genuine interior simplex points together with their adjusted formulations, and implicit domain hypotheses in Section 2 ($m \ge 2$ for the non-Volterra property) and Theorems 3.1(iii) and 3.5(iii) ($\mathbf{x}^{(0)} \in S^{m-1} \setminus \Gamma$) are made explicit with formal sharpness witnesses (see `## Formalization Notes`). All remaining downstream results — including Theorem 3.5(i)–(ii),(iv) and the ergodicity corollary — hold without further domain restriction and are proved in full.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2210_05107/Defs.lean` | Section 2 dynamical definitions (`IsRegularQSO`, `IsErgodicQSO`, `omegaLimitSet`, `IsLyapunovOn`, `IsLyapunov`, `simplexBoundary`, `simplexInterior`), the one-dimensional map `fMap`, the non-Volterra QSOs `permQSO` ($V_\pi$) and `convexPermQSO` ($V_\alpha$), non-Volterra verification (`not_isVolterraCubic_convexPermQSO`, `not_isVolterraCubic_permQSO`) and $m = 1$ sharpness (`isVolterraCubic_convexPermQSO_zero`), invariant sets (`gammaSet`, `upperSimplex`, `invariantZeroFace`, `invariantCycleLevel`, `invariantCycleRatio`, `fixedManifold`), coordinate functionals (`cycleSum`, `fixedCoord`), and explicit limit points (`idLimitPt`, `permLimitPt`, `convexLimitPt`). |
| `Papers/arxiv_2210_05107/BasicDynamics.lean` | Proposition 3.2 (`prop_f_i`–`prop_f_iv`, including Devaney spectral repelling/attracting classification), Proposition 3.3 (`prop_proper_i_*`, `prop_proper_ii`, `prop_proper_ii_alpha_one`, `prop_proper_iii_upperSimplex`, `prop_proper_iv_upperSimplex`), Corollary 3.4 (`cor_lyapunov_fixedComb_upperSimplex`, `cor_lyapunov_cycleComb_upperSimplex`), and the formal counterexamples for Proposition 3.3(ii)–(iv) and Corollary 3.4. |
| `Papers/arxiv_2210_05107/LimitBehavior.lean` | Exact normalized-coordinate recursion (`normCoord_succ`), cycle-minimum monotonicity (`cycleMin_le_cycleMin_convexPermQSO`, `cycleMin_iterate_mono`), periodic-orbit structure (`permQSO_apply_permLimitPt`, `permLimitPt_isPeriodicPt`), Theorem 3.1 (`thm_pertr_i`–`thm_pertr_iii`), Theorem 3.5 (`thm_pertrcc_i`–`thm_pertrcc_iv`), the $\Gamma$-exclusion counterexample (`thm_pertr_iii_counterexample_gammaSet`), Corollary 3.6 (`cor_convexPermQSO_ergodic`), regularity contrast (`isRegularQSO_convexPermQSO_of_pos`, `not_isRegularQSO_permQSO_of_ne_one`), and intended-domain non-vacuity witness (`nonvacuity_witness_thm_pertrcc`). |

## Source Correspondence

| Paper item (`CiM-647-Jamilov.tex`) | Lean declaration(s) in `Papers.arxiv_2210_05107` |
|:--- |:--- |
| Section 2 definitions (QSO, Volterra, periodic/fixed, hyperbolic, regular, ergodic, $\omega$-limit set, Lyapunov, $k$-cycle, $\partial S^{m-1}$, $\mathrm{int}\,S^{m-1}$) | `Dynamics.QuadraticStochasticOperator`, `Dynamics.IsVolterraCubic`, `not_isVolterraCubic_convexPermQSO`, `not_isVolterraCubic_permQSO`, `isVolterraCubic_convexPermQSO_zero`, `IsRegularQSO`, `IsErgodicQSO`, `IsRegularQSO.isErgodicQSO`, `mem_simplex_and_isFixedPt_of_tendsto_iterate`, `omegaLimitSet`, `IsLyapunovOn`, `IsLyapunov`, `simplexBoundary`, `simplexInterior` |
| Theorem 3.1 (CiM-647-Jamilov.tex:230–237) | `lcm_cycleFactorsFinset_orderOf`, `permQSO_apply_permLimitPt`, `permLimitPt_isPeriodicPt`, `thm_pertr_i`, `thm_pertr_ii`, `thm_pertr_iii`, `thm_pertr_iii_counterexample_gammaSet` |
| Proposition 3.2 (CiM-647-Jamilov.tex:279–286) | `fMap_iterate`, `prop_f_i`, `prop_f_i_Icc`, `prop_f_ii`, `prop_f_ii_spectral_repelling`, `prop_f_ii_spectral_attracting`, `prop_f_iii`, `prop_f_iii_minimalPeriod`, `prop_f_iv` |
| Proposition 3.3 (CiM-647-Jamilov.tex:294–314) | `prop_proper_i_gammaBeta`, `prop_proper_i_M_mu`, `prop_proper_i_M_nu`, `prop_proper_ii`, `prop_proper_ii_alpha_one`, `prop_proper_ii_counterexample_alpha_one`, `prop_proper_iii_upperSimplex`, `prop_proper_iv_upperSimplex`, `prop_proper_iii_counterexample_fullSimplex`, `prop_proper_iv_counterexample_fullSimplex` |
| Corollary 3.4 (CiM-647-Jamilov.tex:388–395) | `cor_lyapunov_fixedComb_upperSimplex`, `cor_lyapunov_cycleComb_upperSimplex`, `cor_lyapunov_combinations_counterexample_fullSimplex` |
| Theorem 3.5 (CiM-647-Jamilov.tex:400–408) | `tendsto_convexPermQSO_iterate_convexLimitPt`, `convexLimitPt_mem_fixedManifold`, `cycleMin_le_cycleMin_convexPermQSO`, `cycleMin_iterate_mono`, `thm_pertrcc_i`, `thm_pertrcc_ii`, `thm_pertrcc_iii`, `thm_pertrcc_iv`, `thm_pertr_iii_counterexample_gammaSet`, `nonvacuity_witness_thm_pertrcc` |
| Corollary 3.6 (CiM-647-Jamilov.tex:471–473) | `isRegularQSO_convexPermQSO_of_pos`, `cor_convexPermQSO_ergodic`, `not_isRegularQSO_permQSO_of_ne_one` |

## Formalization Notes

Source reference: U. U. Jamilov, *A family of non-Volterra quadratic operators corresponding to permutations*, *Communications in Mathematics* 31 (2023), Issue 1, pp. 31–44, `arXiv:2210.05107v2` (`CiM-647-Jamilov.tex`).

Two minor boundary/domain omissions were encountered in Proposition 3.3 and Corollary 3.4, together with three implicit domain conventions in Section 2 and Theorems 3.1(iii) and 3.5(iii). Each is cleanly resolved and verified with formal counterexamples or sharpness lemmas, while all remaining results (including Theorem 3.5(i)–(ii),(iv) and the ergodicity corollary) hold without additional domain restriction.

### 1. Proposition 3.3(ii): missing exclusion $\alpha \neq 1$ (`CiM-647-Jamilov.tex:306-309`, `arXiv:2210.05107v2`)

- **Compiled statement**: For $V_\alpha = \alpha V_1 + (1 - \alpha) V_2$ with $\alpha \in [0, 1]$ and $\pi \neq \mathrm{Id}$, Proposition 3.3(ii) states that $\mathrm{Fix}(V_\alpha) = X \cup \{\mathbf{e}_m\}$, where
  $$X = \left\{\mathbf{x} \in S^{m-1} : x_k = x_l \ \forall k, l \in \mathrm{supp}(\tau_i),\ i = 1, \dots, q,\ x_m = 1/2\right\}.$$
- **Note**: At the boundary value $\alpha = 1$, $V_1 = V_{\mathrm{Id}}$ satisfies $(V_1 \mathbf{x})_k = 2 x_m x_k$ for all $1 \le k \le m - 1$, so the fixed-point equation at $x_m = 1/2$ places no constraint on $x_1, \dots, x_{m-1}$. Consequently, whenever $\pi \neq \mathrm{Id}$, the fixed-point set $\{ \mathbf{x} \in S^{m-1} : x_m = 1/2 \} \cup \{\mathbf{e}_m\}$ strictly contains $X \cup \{\mathbf{e}_m\}$.
- **Formal counterexample** (proved under standard Lean axioms): `Papers.arxiv_2210_05107.prop_proper_ii_counterexample_alpha_one` in `Papers/arxiv_2210_05107/BasicDynamics.lean`, exhibiting $m = 3$ ($n = 2$), $\pi = (0\ 1) \neq 1$, $\alpha = 1$, and the interior simplex point $\mathbf{x} = (1/3, 1/6, 1/2) \in \mathrm{int}\,S^2$, which is fixed by $V_1$ yet lies outside $X \cup \{\mathbf{e}_3\}$.
- **Formalization**:
  - `Papers.arxiv_2210_05107.prop_proper_ii` establishes $\mathrm{Fix}(V_\alpha) = X \cup \{\mathbf{e}_m\}$ for all $\alpha \in [0, 1)$.
  - `Papers.arxiv_2210_05107.prop_proper_ii_alpha_one` establishes $\mathrm{Fix}(V_1) = \{\mathbf{x} \in S^{m-1} : x_m = 1/2\} \cup \{\mathbf{e}_m\}$ at $\alpha = 1$.

### 2. Proposition 3.3(iii)–(iv) and Corollary 3.4: Lyapunov monotonicity requires $x_m \ge 1/2$ (`CiM-647-Jamilov.tex:310-312`, `388-395`, `arXiv:2210.05107v2`)

- **Compiled statements**: Proposition 3.3(iii)–(iv) state that $\varphi_i(\mathbf{x}) = \sum_{k \in \mathrm{supp}(\tau_i)} x_k$ and $\phi_k(\mathbf{x}) = x_k$ ($k \notin \mathrm{supp}(\pi)$) are Lyapunov functions for $V_\alpha$, and Corollary 3.4 extends this to all nonnegative linear combinations $\phi = \sum \gamma_r \phi_r$ and $\varphi = \sum \beta_i \varphi_i$. In Section 2 (`CiM-647-Jamilov.tex:173-177`), a Lyapunov function for $V$ is defined globally on $S^{m-1}$ by requiring either $\varphi(V(\mathbf{x})) \ge \varphi(\mathbf{x})$ for all $\mathbf{x} \in S^{m-1}$ or $\varphi(V(\mathbf{x})) \le \varphi(\mathbf{x})$ for all $\mathbf{x} \in S^{m-1}$.
- **Note**: For every $\mathbf{x} \in S^{m-1}$, one has $\varphi_i(V_\alpha(\mathbf{x})) = 2 x_m \varphi_i(\mathbf{x})$ and $\phi_k(V_\alpha(\mathbf{x})) = 2 x_m \phi_k(\mathbf{x})$. Thus each functional strictly decreases whenever $x_m < 1/2$ (and the functional is positive) and strictly increases whenever $x_m > 1/2$. As a result, none of $\varphi_i$, $\phi_k$, or their positively weighted combinations is a Lyapunov function on all of $S^{m-1}$, nor even on $\mathrm{int}\,S^{m-1}$. In the proof (`CiM-647-Jamilov.tex:368-369`), the author passes to $x_m \ge 1/2$ because $f(x_m) \ge 1/2$ after one iteration.
- **Formal counterexamples** (proved under standard Lean axioms):
  - `Papers.arxiv_2210_05107.prop_proper_iii_counterexample_fullSimplex`
  - `Papers.arxiv_2210_05107.prop_proper_iv_counterexample_fullSimplex`
  - `Papers.arxiv_2210_05107.cor_lyapunov_combinations_counterexample_fullSimplex`
  in `Papers/arxiv_2210_05107/BasicDynamics.lean`, on $S^3$ (`Fin 4`) with $\pi = (0\ 1) \neq 1$, fixed index $2 \notin \mathrm{supp}(\pi)$, and arbitrary $\alpha \in [0, 1]$, using the interior simplex points $\mathbf{x}_1 = (1/4, 1/4, 1/4, 1/4)$ and $\mathbf{x}_2 = (1/12, 1/12, 1/12, 3/4)$.
- **Formalization**: All four functionals are Lyapunov functions (monotone nondecreasing) on the forward-invariant upper half-simplex $S^{m-1}_{\ge 1/2} = \{\mathbf{x} \in S^{m-1} : x_m \ge 1/2\} \supseteq V_\alpha(S^{m-1})$, and therefore nondecreasing along every trajectory starting from step $t \ge 1$:
  - `Papers.arxiv_2210_05107.prop_proper_iii_upperSimplex`
  - `Papers.arxiv_2210_05107.prop_proper_iv_upperSimplex`
  - `Papers.arxiv_2210_05107.cor_lyapunov_fixedComb_upperSimplex`
  - `Papers.arxiv_2210_05107.cor_lyapunov_cycleComb_upperSimplex`

### 3. Section 2 and Theorems 3.1(iii), 3.5(iii): implicit domain hypotheses (`CiM-647-Jamilov.tex:79, 98-103, 214-237, 400-408`, `arXiv:2210.05107v2`)

- **Non-Volterra dimension guard ($m \ge 2$, i.e., `NeZero n`)**: The paper writes $E_{m-1} = \{1, \dots, m - 1\}$ (`CiM-647-Jamilov.tex:198, 219`), implicitly assuming $m \ge 2$ (`n ≥ 1` in `Fin (n + 1)`). When $m = 1$ ($n = 0$), every cubic tensor on `Fin 1` is vacuously Volterra (`IsVolterraCubic`). Accordingly, `Papers.arxiv_2210_05107.not_isVolterraCubic_convexPermQSO` and `Papers.arxiv_2210_05107.not_isVolterraCubic_permQSO` carry `[NeZero n]`, and `Papers.arxiv_2210_05107.isVolterraCubic_convexPermQSO_zero` proves that at $n = 0$ `IsVolterraCubic` indeed holds.
- **Exclusion of $\Gamma$ in Theorems 3.1(iii) and 3.5(iii) (`CiM-647-Jamilov.tex:235, 405`)**: While parts (i) of Theorems 3.1 and 3.5 establish $\omega_{V_\pi}(\mathbf{x}^{(0)}) = \omega_{V_0}(\mathbf{x}^{(0)}) = \{\mathbf{e}_m\}$ for $\mathbf{x}^{(0)} \in \Gamma$ and parts (ii) and (iv) explicitly assume $\mathbf{x}^{(0)} \in S^{m-1} \setminus \Gamma$, the literal statements of Theorems 3.1(iii) and 3.5(iii) omit $\mathbf{x}^{(0)} \in S^{m-1} \setminus \Gamma$ even though $(\mathbf{x}_\xi^r)_m = 1/2 \neq 1 = (\mathbf{e}_m)_m$. Both `Papers.arxiv_2210_05107.thm_pertr_iii` and `Papers.arxiv_2210_05107.thm_pertrcc_iii` therefore include `x ∈ simplex (Fin (n + 1)) \ gammaSet n`, and `Papers.arxiv_2210_05107.thm_pertr_iii_counterexample_gammaSet` confirms the necessity of excluding $\Gamma$ on $S^2$ (`Fin 3`) at $\mathbf{x} = (1, 0, 0) \in \Gamma$.
- **Closed vs. open simplex notation (`CiM-647-Jamilov.tex:79, 205-208, 232`)**: Section 2 displays $S^{m-1}$ with $x_i > 0$ (`CiM-647-Jamilov.tex:79`) before defining $\partial S^{m-1} = \{\mathbf{x} \in S^{m-1} : x_i = 0\text{ for some } i\}$, $\mathrm{int}\,S^{m-1} = \{\mathbf{x} \in S^{m-1} : x_1 \cdots x_m > 0\}$, $\Gamma = \{\mathbf{x} \in S^{m-1} : x_m = 0\} \cup \{\mathbf{e}_m\}$, and $\mathbf{e}_m = (0, \dots, 0, 1)$. Following standard QSO conventions, `Dynamics.simplex` ($x_i \ge 0$) models $S^{m-1}$ and `simplexInterior` ($x_i > 0$) models $\mathrm{int}\,S^{m-1}$; all Proposition 3.3 and Corollary 3.4 counterexamples lie in `simplexInterior`.

## Source & Attribution

- **Title**: *A family of non-Volterra quadratic operators corresponding to permutations*
- **Author(s)**: U. U. Jamilov
- **Copyright**: Copyright © 2022 U. U. Jamilov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.05107 (`arXiv:2210.05107v2`); DOI: https://doi.org/10.46298/cm.10135; Communications in Mathematics, Volume 31 (2023), Issue 1 (October 18, 2022) cm:10135
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

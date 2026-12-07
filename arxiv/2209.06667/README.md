# Formalization of `arXiv:2209.06667v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Elias, Klemens Fellner, Peter Hofer, Monika Oberer, Renate Schreiber, and Rudolf Zechner, *"The potential roles of transacylation in intracellular lipolysis and related QSSA approximations"* (`arXiv:2209.06667v1`, `math.DS`, 2022).

## Formalization Notes

The notes below record minor statement and typographical discrepancies identified while formalizing the compiled LaTeX source of Jan Elias, Klemens Fellner, Peter Hofer, Monika Oberer, Renate Schreiber, and Rudolf Zechner, *"The potential roles of transacylation in intracellular lipolysis and related QSSA approximations"* (`arXiv:2209.06667v1`, `ArXiv.tex`). Each item below cites the exact location in `arXiv:2209.06667v1`, provides a Lean counterexample on the canonical ODE/algebraic carriers satisfying all standing parameter hypotheses, and identifies the amended theorem proved under standard Lean axioms.

---

### 1. Quadratic QSSA Root Approximation Formula and `10%` Threshold in Lemma 4.1

- **Location in `arXiv:2209.06667v1`**: Section 4, Lemma 4.1, Eq. (4.4), and Eq. (4.5) (lines 892–906; proof lines 910–953).
- **Source statement**: Under $V \ge \frac{4}{1 + 2\kappa}$ (Eq. (4.4)), Eq. (4.5) states that for all $s \le 1$ and $K > 0$, $\tilde{q}$ can be approximated within $10\%$ by
  $$\tilde{q} \sim \frac{1}{V}\frac{2}{\sqrt{1 + 4(2\kappa - 1)/V} + 1}.$$
- **Note**:
  1. Comparing Eq. (4.5) with the proof's derivation $\tilde{q}_0 = \frac{2I}{\sqrt{1 + 4I(2\kappa - 1)} + 1}$ where $I := m_1(s)/V$ (lines 911 and 926–927), Eq. (4.5) replaces $I = m_1(s)/V$ by $1/V$, omitting the substrate factor $m_1(s)$. At $(K, V, \kappa, s) = (1, 4, 0, 1)$, $V = 4 \ge \frac{4}{1 + 2\kappa}$ holds, $\tilde{q} = \frac{1}{7}$, and the $s$-independent formula evaluates to $\frac{1}{2}$ (`> 10%` error).
  2. Even with $I = m_1(s)/V$ restored in `qssaQuadApprox`, the threshold $V \ge \frac{4}{1 + 2\kappa}$ allows the discriminant $1 + 4I(2\kappa - 1)$ to approach $0$ as $K \to 0^+$ when $\kappa = 0$ and $V = 4$. At $(K, V, \kappa, s) = (\frac{1}{99}, 4, 0, 1)$, $V = 4 \ge \frac{4}{1 + 2\kappa}$ holds, $\tilde{q} = \frac{99}{301} \approx 0.3289$, and $\tilde{q}_0 = \frac{9}{20} = 0.45$, so both the relative error $(\tilde{q}_0 - \tilde{q})/\tilde{q} = \frac{81}{220} \approx 36.8\%$ (or $(\tilde{q}_0 - \tilde{q})/\tilde{q}_0 \approx 26.9\%$) and the absolute error $\tilde{q}_0 - \tilde{q} = \frac{729}{6020} \approx 0.121$ exceed $\frac{1}{10}$.
- **Lean counterexamples & amended theorem** (`Papers/arxiv_2209_06667/QssaApproximation.lean`):
  - Counterexamples: `Papers.arxiv_2209_06667.errata_lemma_4_1_missing_m1` and `Papers.arxiv_2209_06667.errata_lemma_4_1_ten_percent_counterexample`.
  - Amended statements: `Papers.arxiv_2209_06667.radicand_pos_of_vKappaCond` (radicand positivity and upper-bound property $\tilde{q} \le \tilde{q}_0 \le \frac{1}{2}$ under $V \ge \frac{4}{1 + 2\kappa}$) and `Papers.arxiv_2209_06667.qssaQuadApprox_rel_error_le_tenth` (uniform $10\%$ relative accuracy $|\tilde{q}_0 - \tilde{q}| \le \frac{1}{10}\tilde{q}$ for all $K > 0$, $V > 0$, $\kappa \ge 0$, $s \ge 0$ under the slightly stronger condition $V \ge \frac{6}{1 + 2\kappa}$).

---

### 2. Extra Factor of $V$ Inside $d'(V\tilde{q}_m)$ in Eq. (4.14)

- **Location in `arXiv:2209.06667v1`**: Section 4.2, Eq. (4.14) (lines 1123–1125; cf. the $\dot{\pi}|_{t=t_m}$ display on line 1073).
- **Source statement**: Eq. (4.14) writes
  $$T_3 = \frac{2}{m_1'(s(t_m))} \frac{\tilde{q}_m V d'(V\tilde{q}_m)}{m_1 - V\kappa\tilde{q}_m^2} = \frac{2(K + s(t_m))^2}{K}\frac{\theta}{\psi}.$$
- **Note**: From the peak-time perturbation derivative $\dot{\pi}|_{t=t_m} = \frac{m_1'(s(t_m))}{V d'(\tilde{q}_m)}(m_1(s(t_m)) - V\kappa\tilde{q}_m^2)$ (line 1073) and the identity $V\tilde{q}_m d'(\tilde{q}_m) = \theta(\tilde{q}_m) m_1(s(t_m))$ (line 1110), the derivative $d'$ in the middle fraction is evaluated at $\tilde{q}_m$, not at $V\tilde{q}_m$ (as confirmed by the right-hand side of Eq. (4.14)). Along the canonical pure-TG trajectory at $(K, L, V, \kappa) = (1, 1, 2, 0)$, $d'(2\tilde{q}_m) = (1 + 2\tilde{q}_m)^{-2} < (1 + \tilde{q}_m)^{-2} = d'(\tilde{q}_m)$, so the middle expression with $d'(V\tilde{q}_m)$ strictly underestimates both $\frac{2(K + s(t_m))^2}{K}\frac{\theta}{\psi}$ and the harmonic sum $T = (T_1^{-1} + T_2^{-1} + T_3^{-1})^{-1}$.
- **Lean counterexample & amended theorem** (`Papers/arxiv_2209_06667/QssaTimescale.lean`):
  - Counterexample: `Papers.arxiv_2209_06667.errata_timescale_T3_extra_V`.
  - Amended definition & theorem: `Papers.arxiv_2209_06667.qssaTimescaleT3` and `Papers.arxiv_2209_06667.qssaInitialLayerTimescale_eq_harmonic`.

---

### 3. Omitted Factor $V\kappa$ in the First-Order Large-$L$ Substrate Equation

- **Location in `arXiv:2209.06667v1`**: Section 5.1, unnumbered display on line 1334, Eq. (5.9) (line 1338), and the first equation of Eq. (5.12) (line 1356).
- **Source statement**: Inserting $q = \tilde{q} + \varepsilon q_1 + O(\varepsilon^2)$ with $q_1 = -\frac{m_1'(s)\dot{s}}{(V d'(\tilde{q}))^2} + O(\varepsilon)$ (Section 5.1, line 1323) into $\dot{s} = -m_1(s) + V\kappa q^2$, the text writes
  $$\dot{s} = \left(1 - 2\varepsilon\tilde{q}\frac{m_1'(s)}{(V d'(\tilde{q}))^2}\right)(-m_1(s) + V\kappa\tilde{q}^2) + O(\varepsilon^2).$$
- **Note**: Expanding $V\kappa(\tilde{q} + \varepsilon q_1)^2 = V\kappa\tilde{q}^2 + 2\varepsilon V\kappa\tilde{q} q_1 + O(\varepsilon^2)$ retains the factor $V\kappa$ in the $O(\varepsilon)$ correction:
  $$\dot{s} = \left(1 - 2\varepsilon V\kappa\tilde{q}\frac{m_1'(s)}{(V d'(\tilde{q}))^2}\right)(-m_1(s) + V\kappa\tilde{q}^2) + O(\varepsilon^2).$$
  At $\kappa = 0$ (e.g. $(K, V, \kappa, s) = (1, 2, 0, 1)$), the exact substrate velocity $-m_1(s)$ is independent of $q$ and $\varepsilon$, whereas the printed formula varies non-constantly with $\varepsilon$; for $\kappa > 0$ with $V\kappa \ne 1$ (e.g. $(K, V, \kappa, s) = (1, 2, 1, 1)$), the $\varepsilon$-derivative at $\varepsilon = 0$ of the printed expression differs strictly from that of $-m_1(s) + V\kappa(\tilde{q} + \varepsilon q_1)^2$.
- **Lean counterexample & amended theorem** (`Papers/arxiv_2209_06667/ZeroAndLargeL.lean`):
  - Counterexample: `Papers.arxiv_2209_06667.errata_largeL_s_first_order_missing_V_kappa`.
  - Amended definitions & theorems: `Papers.arxiv_2209_06667.firstOrderLargeLSVel`, `Papers.arxiv_2209_06667.IsFirstOrderLargeLQSSASubstrateSolution`, `Papers.arxiv_2209_06667.IsFirstOrderLargeLQSSASolution`, and `Papers.arxiv_2209_06667.largeL_s_vel_taylor_rem`.

---

### 4. $m_2(Q)$ vs. $M_2(Q)$ in the Rescaled Large-$V$ Monoacylglycerol Equation (Eq. (5.14))

- **Location in `arXiv:2209.06667v1`**: Section 5.2, Eq. (5.14) (line 1403; cf. lines 1417 and 1480).
- **Source statement**: Under $q = \varepsilon Q$ with $\varepsilon = 1/V$ and $M_2(Q) := \frac{Q}{1 + \varepsilon Q}$ (line 1417), the third equation of Eq. (5.14) prints
  $$\dot{p} = m_2(Q) + \varepsilon\kappa Q^2.$$
- **Note**: Substituting $q = \varepsilon Q$ into $\dot{p} = V(m_2(q) + \kappa q^2) = V\frac{\varepsilon Q}{1 + \varepsilon Q} + V\kappa\varepsilon^2 Q^2$ with $V = 1/\varepsilon$ yields $\dot{p} = M_2(Q) + \varepsilon\kappa Q^2$, not $m_2(Q) + \varepsilon\kappa Q^2$ (where $m_2(Q) = \frac{Q}{1 + Q}$). Indeed, the subsequent first-order expansion on line 1480 expands $M_2(Q) = Q - \varepsilon Q^2 + O(\varepsilon^2)$, confirming that $M_2(Q)$ was intended in Eq. (5.14). Along the canonical pure-TG trajectory at $(K, L, V, \kappa) = (1, 1, 2, 1)$ at $t = 1$, $Q(1) > 0$ and $\varepsilon = \frac{1}{2} \ne 1$, so $\dot{p}(1) = M_2(Q(1)) + \frac{1}{2}Q(1)^2 > m_2(Q(1)) + \frac{1}{2}Q(1)^2$.
- **Lean counterexample & amended theorem** (`Papers/arxiv_2209_06667/LargeVQssa.lean`):
  - Counterexample: `Papers.arxiv_2209_06667.errata_rescaled_largeV_p_eq`.
  - Amended definition & equivalence: `Papers.arxiv_2209_06667.IsRescaledLargeVSolution` and `Papers.arxiv_2209_06667.isLipolysisSolution_iff_rescaledLargeV`.

---

### 5. Sign of the $\frac{m_1'(s)}{16LV}$ Term in Eq. (5.19)

- **Location in `arXiv:2209.06667v1`**: Section 5.3, Eq. (5.19) (lines 1572–1573; cf. the subsequent first-order expansion on lines 1580–1581 and the large-$\kappa$ expansion for $q$ on line 1613).
- **Source statement**: Eq. (5.19) writes
  $$Q_1 = -\frac{1}{4} - \frac{1}{8LV}\frac{m_1'(s)}{m_1(s)}\dot{s} = -\frac{1}{4} - \frac{m_1'(s)}{16LV} + O(\varepsilon).$$
- **Note**: Because $\dot{s} = -\frac{m_1(s)}{2} + O(\varepsilon)$ in the rescaled large-$\kappa$ system (since $2\kappa q^2 = 2Q_0^2 + O(\varepsilon) = \frac{m_1(s)}{V} + O(\varepsilon)$, giving $\dot{s} = -m_1(s) + V Q_0^2 + O(\varepsilon) = -\frac{m_1(s)}{2} + O(\varepsilon)$), substituting $\dot{s}$ into $-\frac{1}{8LV}\frac{m_1'(s)}{m_1(s)}\dot{s}$ flips the minus sign to a plus sign:
  $$Q_1 = -\frac{1}{4} + \frac{m_1'(s)}{16LV} + O(\varepsilon).$$
  Both the subsequent first-order expansion (lines 1580–1581) and the large-$\kappa$ expansion for $q$ (line 1613, which writes $q_2 = \frac{1}{\kappa}\bigl(\frac{m_1'(s)}{16LV} - \frac{1}{4}\bigr)$) use the positive sign $+\frac{m_1'(s)}{16LV}$, confirming a typographical sign slip on line 1573. Since $m_1'(s) = \frac{K}{(K+s)^2} > 0$ for all $K > 0$ and $s \ge 0$, the two expressions differ strictly by $\frac{m_1'(s)}{8LV} > 0$.
- **Lean counterexample & amended theorems** (`Papers/arxiv_2209_06667/LargeKappaQssa.lean`):
  - Counterexample: `Papers.arxiv_2209_06667.errata_largeKappa_Q1_sign`.
  - Amended definitions & theorems: `Papers.arxiv_2209_06667.largeKappaQ1`, `Papers.arxiv_2209_06667.largeKappaQ1_from_slowManifold_match`, `Papers.arxiv_2209_06667.largeKappa_firstOrder_taylor_expansions`, and `Papers.arxiv_2209_06667.qssaRoot_largeKappa_approx`.

---

### 6. Missing Numerator Factor $K$ in the Underbrace Bound for $m_1'(\tilde{s})$ in Section 6

- **Location in `arXiv:2209.06667v1`**: Section 6, unnumbered display following Eq. (6.2) (line 1714).
- **Source statement**: For $\tilde{s} \in [0, 1]$, the first underbrace on line 1714 annotates $m_1'(\tilde{s}) \in [1/(K+1)^2, 1/K^2]$.
- **Note**: Differentiating $m_1(s) = \frac{s}{K + s}$ gives $m_1'(s) = \frac{K}{(K + s)^2}$, so for $\tilde{s} \in [0, 1]$ the sharp range is $[K/(K + 1)^2, 1/K]$ rather than $[1/(K + 1)^2, 1/K^2]$ (which agrees only when $K = 1$). Along the canonical QSSA trajectory $\tilde{s}(t) = \text{zeroOrderQssaSolS}(2, 1, 1)(t)$ ($K = 2$), $\tilde{s}(t) \to 0$ as $t \to \infty$, so $m_1'(\tilde{s}(t)) \to \frac{1}{2} > \frac{1}{4} = 1/K^2$; conversely, at $t = 0$ for $(K, V, \kappa) = (\frac{1}{2}, 1, 1)$, $\tilde{s}(0) = 1$ gives $m_1'(\tilde{s}(0)) = \frac{2}{9} < \frac{4}{9} = 1/(K + 1)^2$. Note that the qualitative sign and decay conclusions of Section 6 ($d\tilde{s}/d\kappa > 0$, $d\tilde{p}/d\kappa < 0$, and decay to $0$) remain completely valid using the true positive interval $[K/(K+1)^2, 1/K]$.
- **Lean counterexample & amended theorems** (`Papers/arxiv_2209_06667/QssaSensitivity.lean`):
  - Counterexample & sharp range: `Papers.arxiv_2209_06667.errata_qssa_sensitivity_m1Deriv_bounds`.
  - Downstream sign and decay theorems: `Papers.arxiv_2209_06667.qssaSensS_pos_and_qssaSensP_neg` and `Papers.arxiv_2209_06667.tendsto_qssaSens_zero`.

---

### Formalization Note: Standing QSSA Root Existence Condition at $\kappa = 0$

When $\kappa > 0$, $\lim_{q \to \infty} d(q) = \infty$, so the algebraic QSSA equation $V d(\tilde{q}) = m_1(s)$ (Section 4, Eq. (4.3)) admits a unique root $\tilde{q}(s) \ge 0$ for every $s \ge 0$. When $\kappa = 0$, $\sup_{q \ge 0} d(q) = \lim_{q \to \infty} \frac{q}{1+q} = 1$, so a nonnegative root exists if and only if $m_1(s) < V$, as noted explicitly by the authors when introducing Eq. (4.3) (`arXiv:2209.06667v1`, lines 873–874; formalized as `not_exists_dgLoss_eq_of_kappa_eq_zero` and `existsUnique_dgLoss_eq` in `ScalingAndKinetics.lean`).

Accordingly, downstream results that evaluate $\tilde{q}(s_{\max})$ or $\tilde{q}(1)$—including the $L$-independent upper bound $q(t) \le \tilde{q}(s_{\max})$ in Section 2, Lemma 2.1 (`q_le_qssaRoot_sMax`), the harmonic decomposition in Section 4.2 (`qssaInitialLayerTimescale_eq_harmonic`), and the zero-order QSSA flow in Section 5 (`existsUnique_zeroOrderQSSASolution`)—carry the sharp admissibility hypothesis `0 < κ ∨ m1 K sMax < V` (respectively `0 < κ ∨ m1 K 1 < V`).

## Source & Attribution

- **Title**: *The potential roles of transacylation in intracellular lipolysis and related QSSA approximations*
- **Author(s)**: Jan Elias, Klemens Fellner, Peter Hofer, Monika Oberer, Renate Schreiber, Rudolf Zechner
- **Copyright**: Copyright © 2022 Jan Elias, Klemens Fellner, Peter Hofer, Monika Oberer, Renate Schreiber, Rudolf Zechner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.06667 (`arXiv:2209.06667v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, conservation law, lemma, proposition, asymptotic expansion, and sensitivity result in the compiled text of `arXiv:2209.06667v1` (Sections 1–6) is formalized in `namespace Papers.arxiv_2209_06667` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional megatheorem axioms and zero unproved conjecture hypotheses. All ODE systems, trajectories, hitting times, asymptotic remainders, and parameter derivatives are stated directly on canonical real-analytic carriers (`ℝ`, `ℝ → ℝ`, `HasDerivWithinAt`, `HasDerivAt`, `derivWithin`, `deriv`, `intervalIntegral`, `Filter.Tendsto`).

## Module Structure

| Module | Sections in `arXiv:2209.06667v1` | Key Contents |
|:--- |:--- |:--- |
| `ScalingAndKinetics.lean` | Sections 1, 2, and 4 (opening) | Dimensional and nondimensional lipolysis ODE systems (`IsDimLipolysisSolution`, `IsLipolysisSolution`, `IsSQSubsystemSolution`), bidirectional scaling equivalence (`isDimLipolysisSolution_iff_nondim`), moiety conservation laws, and existence, uniqueness, and implicit derivative of the algebraic QSSA root `qssaRoot`. |
| `ScalingAndGlobalBounds.lean` | Sections 1 and 2 (Lemma 2.1) | Automatic positivity, global existence and uniqueness on `[0, ∞)` (`existsUnique_lipolysisSolution`, `lipolysisSolS`/`Q`/`P`/`F`), explicit a priori bounds and Lyapunov exponential decay (`global_bounds_and_exp_decay`), `L`-uniform upper-solution bounds (`q_le_qssaRoot_sMax`), convergence to equilibrium (`tendsto_equilibrium`), and strict decay of `s(t)` (`strictAntiOn_s`). |
| `TransacylationRole.lean` | Section 3 | Strict monotonicity of MG and FA concentrations, fractional processing/production hitting times (`tgProcessTime`, `mgProdTime`, `faProdTime`) and strict precedence ordering (`tgProcessTime_lt_mgProdTime`, `tgProcessTime_lt_faProdTime`), exact `κ = 0` substrate trajectory (`tgProcessTime_kappa_zero`), strict TG processing slowdown for `κ > 0` (`relTimeChange_tgProcessTime_pos`), and relative DG transacylation share (`dgTransacylationShare`, `mgYield_div_dgLoss_eq`). |
| `QssaApproximation.lean` | Section 4 (Lemma 4.1) & Section 4.1 | `1 / 2` and asymptotic bounds on `qssaRoot`, quadratic approximation `qssaQuadApprox` and uniform `10%` relative accuracy (`qssaQuadApprox_rel_error_le_tenth`), perturbation dynamics `qssaPerturb`, unconditional existence and uniqueness of the DG peak time `dgPeakTime`, initial-layer substrate decay bounds, and linear stability eigenvalue `qssaLinearEigenvalue`. |
| `QssaTimescale.lean` | Section 4.2 (Proposition 4.2, Remarks 4.1–4.3) | Classical fast timescale, perturbation velocities at `t = 0`, `dgPeakTime`, and halfway crossings, initial-layer timescale `qssaInitialLayerTimescale` and harmonic `T₁`–`T₃` decomposition, reference `3/4`-rate Michaelis–Menten substrate decay (`refSubstrateTime90Exact`, `refSubstrateTime90Approx`), QSSA suitability criteria (`prop_qssa_suitability`), `T₁`-indispensability (`not_timescale_bound_without_T1`), and numerical benchmark table (`numerical_qssa_suitability_examples`). |
| `ZeroAndLargeL.lean` | Section 5 & Section 5.1 | Zero-order QSSA ODE system (`IsZeroOrderQSSASolution`), global well-posedness (`zeroOrderQssaSolS`/`P`/`F`), equilibrium convergence, initial-layer comparison with the full model, and first-order large-`L` expansion (`ε = 1 / L`) with global `[0, ∞)` solution existence (`exists_firstOrderLargeLQSSASolution`, `exists_firstOrderLargeLQSSASolution_of_large_L`) and `O(ε²)` Taylor remainders (`IsFirstOrderLargeLQSSASolution`, `largeL_s_vel_taylor_rem`). |
| `LargeVQssa.lean` | Section 5.2 | Rescaled large-`V` (`ε = 1 / V`) system, first-order QSSA approximation with global `[0, ∞)` existence (`exists_firstOrderLargeVQSSASolution`) and `O(ε²)` Taylor remainders, strict `O(ε)` conservation-law drift (`firstOrderLargeV_conservation_strictly_broken`, `exists_firstOrderLargeVQSSASolution_conservation_broken`), and third-order slow-manifold and `O(1 / V⁴)` root expansion (`qssaRoot_largeV_thirdOrder_approx`). |
| `LargeKappaQssa.lean` | Section 5.3 | Rescaled large-`κ` (`ε = 1 / √κ`) system, first-order slow-manifold matching (`largeKappaQ1_from_slowManifold_match`), global positive `[0, ∞)` existence (`exists_firstOrderLargeKappaQSSASolution`, `exists_firstOrderLargeKappaQSSASolution_of_large_kappa`), `O(ε²)` Taylor residuals, and `O(1 / (κ √κ))` large-`κ` root expansion (`qssaRoot_largeKappa_approx`). |
| `QssaSensitivity.lean` | Section 6 (QSSA part) | Implicit `κ`-derivatives of `qssaRoot` (`hasDerivWithinAt_qssaRoot_comp_kappa`), zero-order QSSA `κ`-sensitivity ODE (`IsQssaKappaSensitivitySolution`, `qssa_sensitivity_conservation`, `qssaSensS`, `qssaSensP`), genuine `κ`-differentiability of `zeroOrderQssaSol*` (`hasDerivWithinAt_zeroOrderQssaSol_kappa`), global sign laws (`qssaSensS_pos_and_qssaSensP_neg`), and decay to `0` (`tendsto_qssaSens_zero`). |
| `SensitivityAnalysis.lean` | Section 6 (full system & comparison) | Full four-species `κ`-sensitivity ODE (`IsFullKappaSensitivitySolution`, `fullSensS`/`Q`/`P`/`F`), conservation laws (`full_sensitivity_conservation`), genuine `κ`-differentiability of `lipolysisSol*` (`hasDerivWithinAt_lipolysisSol_kappa`), and the opposite-sign MG `κ`-sensitivity disagreement theorem (`opposite_sign_mg_kappa_sensitivity`) with benchmark instantiation at `L = K = 1, κ = 16, V ∈ {1/10, 1, 2, 10}` (`opposite_sign_mg_kappa_sensitivity_benchmark`). |

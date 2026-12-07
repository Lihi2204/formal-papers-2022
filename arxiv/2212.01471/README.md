# Conditions for Estimation of Sensitivities of Voltage Magnitudes to Complex Power Injections

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory, observability guarantees, and sensitivity-matrix
estimation formulations of `arXiv:2212.01471v2`.

## Formalization Notes

The items below record mathematical discrepancies identified in the compiled LaTeX source
`main_final.tex` of `arXiv:2212.01471v2` (*Conditions for Estimation
of Sensitivities of Voltage Magnitudes to Complex Power Injections* by Samuel Talkington, Daniel
Turizo, Santiago Grijalva, Jorge Fernandez, and Daniel K. Molzahn). Each discrepancy is accompanied
by a compiling counterexample on a passive resistive-inductive AC power network satisfying the
standing operating-point assumptions of the paper, together with the amended statement proved under
standard Lean axioms.

---

### 1. Lemma 2 — Individual Nonzero Inner Products Do Not Imply Distinct Magnitude Sensitivities

- **Source location (`arXiv:2212.01471v2`)**: `main_final.tex`, Section III.B, Lemma 2
  (lines 447–461, Eqs. (15)–(16)) and Appendix A.2 (lines 1691–1712, Eqs. (57)–(60)).
- **Statement in source**: Writing the reactive and active phasor sensitivities at bus $i$ to an
  injection at bus $l$ as $\partial \bar{v}_i / \partial q_l = a + j b$ and
  $\partial \bar{v}_i / \partial p_l = c + j d$, Lemma 2 states that if
  $\operatorname{Re}(\bar{v}_i) a + \operatorname{Im}(\bar{v}_i) b \neq 0$ (Eq. (15)) and
  $\operatorname{Re}(\bar{v}_i) c + \operatorname{Im}(\bar{v}_i) d \neq 0$ (Eq. (16)), then
  $\partial v_i / \partial q_l \neq \partial v_i / \partial p_l$. In Appendix A.2 (lines 1705–1711),
  from distinctness of the complex phasors $a + j b \neq c + j d$ (Remark 1) and individual
  non-orthogonality of $(a, b)$ and $(c, d)$ to $(\operatorname{Re}(\bar{v}_i), \operatorname{Im}(\bar{v}_i))$,
  the proof concludes that their projections onto $(\operatorname{Re}(\bar{v}_i), \operatorname{Im}(\bar{v}_i))$
  are unequal.
- **Note**: In $\mathbb{R}^2$, two distinct vectors $(a, b) \neq (c, d)$ can
  each have nonzero inner product with $(\operatorname{Re}(\bar{v}_i), \operatorname{Im}(\bar{v}_i))$
  while their difference $(a - c, b - d)$ is orthogonal to $(\operatorname{Re}(\bar{v}_i), \operatorname{Im}(\bar{v}_i))$,
  yielding equal voltage-magnitude sensitivities
  $\frac{1}{v_i}(\operatorname{Re}(\bar{v}_i) a + \operatorname{Im}(\bar{v}_i) b) =
  \frac{1}{v_i}(\operatorname{Re}(\bar{v}_i) c + \operatorname{Im}(\bar{v}_i) d)$.
- **Passive AC network counterexample**: `Papers.arxiv_2212_01471.lemma2_ac_network_counterexample`
  (`Papers/arxiv_2212_01471/PhasorSensitivity.lean`) constructs a 1-PQ-bus, 1-slack-bus radial AC
  network with passive series line admittance $y = 2 - 2j$ ($Y_{11} = 2 - 2j$, $Y_{10} = -2 + 2j$),
  slack voltage $\bar{v}_0 = 3/4$, and PQ bus operating point $\bar{v}_1 = 1$ ($v_1 = 1 > 0$,
  $\theta_1 = 0$). At this operating point, $p_1 = 1/2 > 0$, $q_1 = 1/2 > 0$,
  $\alpha_1 = 1/\sqrt{2} \in (0, 1)$, the polar Jacobian
  $J = \begin{bmatrix} 3/2 & 5/2 \\ -3/2 & 5/2 \end{bmatrix}$ has $\det J = 15/2 > 0$ and
  $\partial p / \partial \theta = [3/2] \succ 0$, and the unique solutions to Eqs. (11a)–(11b) are
  $\partial \bar{v}_1 / \partial q_1 = \frac{1}{5} - \frac{1}{3}j$ and
  $\partial \bar{v}_1 / \partial p_1 = \frac{1}{5} + \frac{1}{3}j$. Both Eqs. (15) and (16) hold
  with value $1/5 \neq 0$ and $\partial \bar{v}_1 / \partial q_1 \neq \partial \bar{v}_1 / \partial p_1$,
  yet $\partial v_1 / \partial q_1 = 1/5 = \partial v_1 / \partial p_1$.
- **Formalized statement**: `Papers.arxiv_2212_01471.vmagSensFromPhasor_ne_iff` and
  `Papers.arxiv_2212_01471.vmagSensFromPhasor_ne_iff_re_sub_ne_zero` prove that for $v_i \neq 0$,
  $\partial v_i / \partial q_l \neq \partial v_i / \partial p_l$ holds if and only if
  $\operatorname{Re}(\bar{v}_i)(a - c) + \operatorname{Im}(\bar{v}_i)(b - d) \neq 0$
  (equivalently, $\operatorname{Re}(\bar{v}_i^* (\partial \bar{v}_i / \partial q_l - \partial \bar{v}_i / \partial p_l)) \neq 0$).

---

### 2. Theorem 1 — Nonsingularity of $\mathbf{M} = k_{\max} \frac{\partial \boldsymbol{p}}{\partial \boldsymbol{\theta}} - \frac{\partial \boldsymbol{q}}{\partial \boldsymbol{\theta}}$ Requires an Explicit Hypothesis

- **Source location (`arXiv:2212.01471v2`)**: `main_final.tex`, Section IV.A, Assumption 1
  (lines 632–635), Assumption 2 (lines 686–693, Eq. (27)), and Theorem 1 (lines 700–759,
  specifically line 739 Eq. (34), line 740 Eq. (35), and lines 743–757 Eqs. (36)–(38)).
- **Statement in source**: Under Assumption 1 ($\mathbf{J}$ nonsingular and
  $\partial \boldsymbol{p} / \partial \boldsymbol{\theta} \succ 0$), Lemma 4's power-factor range
  $\alpha_i \in (0, 1]$ (invoked at line 707), and Assumption 2's spread bound on
  $\Delta k = k_{\max} - k_{\min}$, the proof of Theorem 1 defines
  $\mathbf{M} \triangleq k_{\max} \frac{\partial \boldsymbol{p}}{\partial \boldsymbol{\theta}} -
  \frac{\partial \boldsymbol{q}}{\partial \boldsymbol{\theta}}$ at Eq. (34) (line 739), states
  $\mathbf{M} \succ 0$ without an additional assumption on
  $\partial \boldsymbol{q} / \partial \boldsymbol{\theta}$, and multiplies by $\mathbf{M}^{-1}$ in
  Eq. (35) (line 740) and Eqs. (36)–(38).
- **Note**: Nonsingularity of $\mathbf{J}$ and positive definiteness of
  $\partial \boldsymbol{p} / \partial \boldsymbol{\theta}$ do not prevent
  $\partial \boldsymbol{q} / \partial \boldsymbol{\theta}$ from equaling
  $k_{\max} \frac{\partial \boldsymbol{p}}{\partial \boldsymbol{\theta}}$ at a passive AC operating
  point, in which case $\mathbf{M} = \mathbf{0}$ is singular and $\tilde{\mathbf{S}}_\dagger = \mathbf{0}$.
  (In Lean, where matrix inversion is totalized with $\mathbf{0}^{-1} = \mathbf{0}$, omitting
  `IsUnit M` would otherwise allow $\|\mathbf{M}^{-1} \Delta \mathbf{K} \frac{\partial \boldsymbol{p}}{\partial \boldsymbol{\theta}}\|_2 < 1$
  to evaluate to $0 < 1$ when $\mathbf{M} = \mathbf{0}$.)
- **Passive AC network counterexample**: `Papers.arxiv_2212_01471.thm1_singular_M_ac_counterexample`
  (`Papers/arxiv_2212_01471/PowerFactorCondition.lean`) constructs a 1-PQ-bus, 1-slack-bus radial
  AC network with passive series line admittance $y = 1 - 2j$ ($Y_{11} = 1 - 2j$,
  $Y_{10} = -1 + 2j$), slack voltage $\bar{v}_0 = \frac{9}{25} - \frac{12}{25}j$, and PQ bus
  operating point $\bar{v}_1 = 1$ ($v_1 = 1 > 0$, $\theta_1 = 0$). Here $p_1 = 8/5 > 0$,
  $q_1 = 4/5 > 0$, $\alpha_1 = 2/\sqrt{5} \in (0, 1)$, $k_1 = k_{\max} = 1/2$, $\Delta k = 0$, and
  $J = \begin{bmatrix} 6/5 & 13/5 \\ 3/5 & 14/5 \end{bmatrix}$ satisfies $\det J = 9/5 > 0$ and
  $\partial p / \partial \theta = [6/5] \succ 0$ (Assumption 1 and Lemma 4's range $\alpha_1 \in (0, 1]$
  hold with $\Delta k = 0$), yet $\mathbf{M} = \frac{1}{2}[6/5] - [3/5] = [0]$ and
  $\tilde{\mathbf{S}}_\dagger = [0]$, so no power-factor-consistent perturbation
  $\Delta \boldsymbol{x}$ ($\Delta \boldsymbol{q} = \mathbf{K} \Delta \boldsymbol{p}$) solves
  $\tilde{\mathbf{S}} \Delta \boldsymbol{x} = \Delta \boldsymbol{v}$ for $\Delta v_1 = 1$.
- **Formalized statement**: `Papers.arxiv_2212_01471.thm1_neumann_opNorm`,
  `Papers.arxiv_2212_01471.thm1_neumann_norm_mul`, and
  `Papers.arxiv_2212_01471.thm1_neumann_spread` include the explicit nonsingularity hypothesis
  `IsUnit (neumannRefMatrix J_pθ J_qθ (diagMax k))` and prove both `IsUnit (encodedSensitivityP ...)`
  and unique recovery of $\Delta \boldsymbol{x}$ on the power-factor-consistent subspace
  $\Delta \boldsymbol{q} = \mathbf{K} \Delta \boldsymbol{p}$ of Lemma 4 (invoked at line 707), while
  `Papers.arxiv_2212_01471.isQuadPosDef_neumannRefMatrix_of_nonpos` and
  `Papers.arxiv_2212_01471.isQuadPosDef_neumannRefMatrix_of_neg_quadPosDef` establish sufficient
  conditions on $\partial \boldsymbol{q} / \partial \boldsymbol{\theta}$ ensuring $\mathbf{M} \succ 0$
  and hence `IsUnit M`.

---

### 3. Theorem 2 — Quadratic Positive Definiteness $\tilde{\mathbf{S}}_\dagger(\boldsymbol{\alpha}) \succ 0$ Is Sufficient but Not Necessary for Unique Recovery

- **Source location (`arXiv:2212.01471v2`)**: `main_final.tex`, Section IV.C, Theorem 2
  (lines 912–952, Eq. (43)).
- **Statement in source**: For bus power factors $\boldsymbol{\alpha} \in (0, 1)^n$, Theorem 2
  states that there exist unique power-factor-consistent complex power perturbations
  $\Delta \boldsymbol{x} = [\Delta \boldsymbol{p}^T, \Delta \boldsymbol{q}^T]^T \in \mathbb{R}^{2n}$
  satisfying $\Delta \boldsymbol{v} = \tilde{\mathbf{S}} \Delta \boldsymbol{x}$ *if and only if*
  $\tilde{\mathbf{S}}_\dagger(\boldsymbol{\alpha}) \succ 0$ (Eq. (43)). The compiled proof (lines
  946–951) establishes only the sufficiency direction ($\tilde{\mathbf{S}}_\dagger \succ 0$ or
  $\tilde{\mathbf{S}}_\ddagger \succ 0$ implies trivial nullspace and invertibility).
- **Note**: Unique solvability of the linear system
  $\Delta \boldsymbol{v} = \tilde{\mathbf{S}}_\dagger(\boldsymbol{\alpha}) \Delta \boldsymbol{p}$
  with $\Delta \boldsymbol{q} = \mathbf{K}(\boldsymbol{\alpha}) \Delta \boldsymbol{p}$ is
  equivalent to nonsingularity ($\det \tilde{\mathbf{S}}_\dagger(\boldsymbol{\alpha}) \neq 0$),
  whereas $\tilde{\mathbf{S}}_\dagger(\boldsymbol{\alpha}) \succ 0$ fails whenever
  $\tilde{\mathbf{S}}_\dagger(\boldsymbol{\alpha})$ is nonsingular with an indefinite or negative
  definite symmetric part.
- **Passive AC network counterexample**: `Papers.arxiv_2212_01471.thm2_only_if_ac_counterexample`
  (`Papers/arxiv_2212_01471/PhaselessObservability.lean`) constructs a 1-PQ-bus, 1-slack-bus radial
  AC network with passive series line admittance $y = 1 - 2j$, slack voltage
  $\bar{v}_0 = \frac{2}{5} - \frac{3}{5}j$, and PQ bus operating point $\bar{v}_1 = 1$ ($v_1 = 1 > 0$,
  $\theta_1 = 0$). At this operating point, $p_1 = 9/5 > 0$, $q_1 = 3/5 > 0$,
  $\alpha_1 = 3/\sqrt{10} \in (0, 1)$, $k_1 = 1/3$,
  $J = \begin{bmatrix} 7/5 & 14/5 \\ 4/5 & 13/5 \end{bmatrix}$ has $\det J = 7/5 > 0$ and
  $\partial p / \partial \theta = [7/5] \succ 0$, $\mathbf{M} = [-1/3]$ is invertible, and even
  Theorem 1's Neumann spread inequality $\Delta k = 0 < \|\mathbf{M}^{-1}\|_2^{-1} \|\partial p / \partial \theta\|_2^{-1}$
  holds. Consequently, $\tilde{\mathbf{S}}_\dagger(\boldsymbol{\alpha}) = [-5/21]$ is invertible and
  unique complex power perturbation recovery holds for every $\Delta v_1 \in \mathbb{R}$, while
  $\tilde{\mathbf{S}}_\dagger(\boldsymbol{\alpha}) \succ 0$ and
  $\tilde{\mathbf{S}}_\ddagger(\boldsymbol{\alpha}) \succ 0$ both fail.
- **Formalized statement**: `Papers.arxiv_2212_01471.thm2_quadPosDef_encodedSensitivityP` and
  `Papers.arxiv_2212_01471.thm2_quadPosDef_encodedSensitivityQ` prove the sufficiency of
  $\tilde{\mathbf{S}}_\dagger \succ 0$ and $\tilde{\mathbf{S}}_\ddagger \succ 0$ (matching the
  compiled proof and yielding the closed-form estimator of Eq. (52)), and
  `Papers.arxiv_2212_01471.thm2_phaseless_observability_tfae` /
  `Papers.arxiv_2212_01471.thm2_posPowerFactor_observability_tfae` prove the exact necessary and
  sufficient equivalence between unique power-factor-consistent recovery for all
  $\Delta \boldsymbol{v}$, `IsUnit (encodedSensitivityP S_vp S_vq K)`,
  `IsUnit (encodedSensitivityQ S_vp S_vq K)`, and triviality of their nullspaces.

---

### 4. Remark 2 and Eq. (18) — Entrywise Distinct Sensitivities Do Not Guarantee Linearly Independent Columns of $\mathbf{S}_\perp$

- **Source location (`arXiv:2212.01471v2`)**: `main_final.tex`, Section III.B, Remark 2 (lines
  493–508) and Eqs. (17)–(18).
- **Statement in source**: Forming the $n \times 2$ single-bus sensitivity matrix
  $\mathbf{S}_\perp = [\mathbf{S}^v_p(:, l)\ \mathbf{S}^v_q(:, l)]$ for a single varying PQ bus
  $l \in \mathcal{N}$ on a radial distribution network, Remark 2 appeals to Lemma 2
  ($\partial v_i / \partial q_l \neq \partial v_i / \partial p_l$) to assert that
  $\mathbf{S}_\perp \Delta \boldsymbol{x} = \mathbf{0} \iff \Delta \boldsymbol{x} = \mathbf{0}$
  (Eq. (17)) and that the normal-equation least-squares estimate
  $\Delta \boldsymbol{x} = (\mathbf{S}_\perp^T \mathbf{S}_\perp)^{-1} \mathbf{S}_\perp^T \Delta \boldsymbol{v}$
  (Eq. (18)) exists uniquely.
- **Note**: Two nonzero vectors in $\mathbb{R}^n$ ($n \ge 2$) with entrywise
  distinct coordinates ($S^v_q(i, l) \neq S^v_p(i, l)$ for every $i$) can still be scalar multiples
  of one another. In particular, on any 2-PQ-bus radial series feeder (`slack — bus 0 — bus 1`)
  without shunt admittances at downstream bus $1$, invariance of angle differences along the
  downstream branch implies $(\frac{\partial \boldsymbol{p}}{\partial \boldsymbol{\theta}} \mathbf{1})_1 =
  (\frac{\partial \boldsymbol{q}}{\partial \boldsymbol{\theta}} \mathbf{1})_1 = 0$, forcing
  $\mathbf{S}^v_p(:, 0)$ to be collinear with $\mathbf{S}^v_q(:, 0)$ so
  $\mathbf{S}_\perp^T \mathbf{S}_\perp$ is singular.
- **Passive AC network counterexample**:
  `Papers.arxiv_2212_01471.remark2_collinear_cols_ac_counterexample`
  (`Papers/arxiv_2212_01471/PhaselessObservability.lean`) constructs a 2-PQ-bus, 1-slack-bus passive
  RL radial series feeder (`slack — bus 0 — bus 1`) with series line admittances $y_{s0} = 2 - 4j$
  and $y_{01} = 1 - 2j$, slack voltage $\bar{v}_{\mathrm{slack}} = \frac{1}{2} - \frac{1}{2}j$, and
  operating point $\boldsymbol{\theta} = [0, 0]^T$, $\boldsymbol{v} = [1, 6/5]^T$. At this operating
  point, $p_0 = 14/5 > 0$, $p_1 = 6/25 > 0$, $q_0 = 3/5 > 0$, $q_1 = 12/25 > 0$,
  $\alpha_i \in (0, 1)$ for all $i$, Assumption 1 holds ($\det \mathbf{J} > 0$ and
  $\partial \boldsymbol{p} / \partial \boldsymbol{\theta} \succ 0$), Eqs. (15)–(16) hold at every
  bus $i$, and $\partial v_i / \partial q_0 \neq \partial v_i / \partial p_0$ for all $i \in \{0, 1\}$
  ($\mathbf{S}^v_p(:, 0) = [-7/68, -3/34]^T$ and $\mathbf{S}^v_q(:, 0) = [21/68, 9/34]^T$), yet
  $\mathbf{S}^v_p(:, 0) = -\frac{1}{3} \mathbf{S}^v_q(:, 0)$, so
  $\mathbf{S}_\perp [3, 1]^T = \mathbf{0}$ and $\mathbf{S}_\perp^T \mathbf{S}_\perp$ is singular.
- **Formalized statement**: `Papers.arxiv_2212_01471.busSensitivityCols_fullRank_tfae` proves the
  equivalence between trivial kernel (Eq. (17)), column linear independence
  `LinearIndependent ℝ ![fun i ↦ S_vp i l, fun i ↦ S_vq i l]`, positive definiteness of
  $\mathbf{S}_\perp^T \mathbf{S}_\perp$, and `IsUnit (S_⊥ᵀ * S_⊥)`, and
  `Papers.arxiv_2212_01471.isLeastSquaresSol_busSensitivityCols_iff`,
  `Papers.arxiv_2212_01471.busLeastSquares_min_iff`,
  `Papers.arxiv_2212_01471.existsUnique_busSensitivityCols_leastSquares`, and
  `Papers.arxiv_2212_01471.busLeastSquares_mulVec_self` prove unique least-squares recovery
  (Eq. (18)) under explicit column linear independence (instantiated at bus $1$ on the 2-PQ-bus
  cascade network in `twoBus_cascade_joint_witness`).

## Source & Attribution

- **Title**: *Conditions for Estimation of Sensitivities of Voltage Magnitudes to Complex Power Injections*
- **Author(s)**: Samuel Talkington, Daniel Turizo, Santiago Grijalva, Jorge Fernandez, Daniel K. Molzahn
- **Copyright**: Copyright © 2022 Samuel Talkington, Daniel Turizo, Santiago Grijalva, Jorge Fernandez, Daniel K. Molzahn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01471 (`arXiv:2212.01471v2`); DOI: https://doi.org/10.1109/TPWRS.2023.3237505; arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2212.01471v2` (`main_final.tex`),
  which is the latest arXiv version.
- **Analytical vs. empirical scope**: All mathematical definitions, remarks, lemmas, theorems,
  convex/rank-constrained optimization programs, and appendix derivations in Sections I–V,
  Section VI.C.2 (Eq. (52)), and Appendix A are formalized. Numerical simulation experiments and
  tables in Section VI and Appendix B (`PowerModels.jl`, `MATPOWER`, and `OpenDSS` test-feeder
  evaluations, together with empirical commentary in Remark 3) are empirical benchmarks outside
  deductive formalization; instead, concrete passive resistive-inductive AC networks with exact
  rational power-flow operating points are constructed in Lean to witness joint satisfiability on a
  multi-bus non-symmetric AC network (`twoBus_cascade_joint_witness`) and to accompany the four
  formalization notes documented in `## Formalization Notes`.

## Mathematical Overview & Modeling Notes

1. **AC Power Flow & Newton-Raphson Jacobian (`PowerFlow.lean`)**:
   Complex nodal power balance $\bar{v}_i \bar{\ell}_i^* = p_i + j q_i$, polar trigonometric power
   balance equations, bus power factors $\alpha_i = p_i / \sqrt{p_i^2 + q_i^2} = \cos(\theta_i - \phi_i)$,
   and real partial-derivative Jacobian blocks $\partial \boldsymbol{p}/\partial \boldsymbol{\theta}$,
   $\partial \boldsymbol{p}/\partial \boldsymbol{v}$, $\partial \boldsymbol{q}/\partial \boldsymbol{\theta}$,
   and $\partial \boldsymbol{q}/\partial \boldsymbol{v}$ defined via `deriv` along `Function.update`
   coordinates together with closed analytic diagonal and off-diagonal entry formulas.
2. **Wide Sensitivity Operator & Quadratic Positive Definiteness (`SensitivityModel.lean`)**:
   Inverse Jacobian sensitivity blocks $\mathbf{S}^\theta_p, \mathbf{S}^\theta_q, \mathbf{S}^v_p,
   \mathbf{S}^v_q$, the wide $n \times 2n$ voltage-magnitude sensitivity operator
   $\tilde{\mathbf{S}} = [\mathbf{S}^v_p\ \mathbf{S}^v_q]$, rank-nullity ($\operatorname{rank}(\tilde{\mathbf{S}}) +
   \operatorname{nullity}(\tilde{\mathbf{S}}) = 2n \implies \operatorname{nullity}(\tilde{\mathbf{S}}) \ge n > 0$)
   and infinite affine solution fibers. Because AC Jacobian and projected sensitivity matrices with
   resistive lines ($G \neq 0$) are generally non-symmetric, positive definiteness $A \succ 0$ is
   formulated on general square matrices via `IsQuadPosDef A` ($\forall x \neq 0,\ x^T A x > 0$),
   proved equivalent to `Matrix.PosDef` of the symmetric part $\frac{1}{2}(A + A^T)$.
3. **Phasor Sensitivities & Single-Bus Least Squares (`PhasorSensitivity.lean`)**:
   Differentiation of conjugate power balance yielding the complex linear systems (11a)–(11b),
   existence, uniqueness, and distinctness of active vs. reactive phasor sensitivities
   (`existsUnique_phasorSens_active`, `existsUnique_phasorSens_reactive`, Remark 1),
   the polar-phasor voltage-magnitude sensitivity formula (Lemma 1 / Appendix A.1), the sharp
   difference-projection condition for distinct magnitude sensitivities (amended Lemma 2 /
   Appendix A.2 + passive AC counterexample), and the single-bus two-column normal-equation
   estimator under explicit column linear independence (repaired Remark 2, Eqs. (17)–(18)).
4. **Power-Factor Spread Bound & Neumann Hierarchy (`PowerFactorCondition.lean`)**:
   Power-factor encoding matrices $\mathbf{K}(\boldsymbol{\sigma}, \boldsymbol{\alpha})$ and their
   explicit diagonal inverses on $(0, 1)^n$ (Lemmas 3 and 4), block Schur-complement expressions for
   $\mathbf{S}^v_q$ and $\mathbf{S}^v_p$, spectral-norm Neumann-series invertibility of
   $\tilde{\mathbf{S}}_\dagger = \mathbf{S}^v_p + \mathbf{S}^v_q \mathbf{K}$ across Eqs. (36)–(38)
   (amended Theorem 1 + passive AC counterexample when $\mathbf{M}$ is singular), inverse
   power-factor ratio $k^{-1}(y) = \sqrt{1/(y^2 + 1)}$ (Lemma 5 / Appendix A.3), and the minimum
   power-factor threshold (Eqs. (40a)–(40b)).
5. **Phaseless Observability & Multi-Bus AC Network Witnesses (`PhaselessObservability.lean`)**:
   Dual active/reactive projected sensitivity identities $\tilde{\mathbf{S}}_\dagger =
   \tilde{\mathbf{S}}_\ddagger \mathbf{K}$, sufficiency of $\tilde{\mathbf{S}}_\dagger \succ 0$ or
   $\tilde{\mathbf{S}}_\ddagger \succ 0$ with closed-form recovery (Eq. (52)), the exact
   nonsingularity `List.TFAE` characterization of phaseless observability (amended Theorem 2 +
   passive AC counterexample to the converse), a 2-PQ-bus passive RL series feeder counterexample to
   Remark 2's unconditional column-rank claim (`remark2_collinear_cols_ac_counterexample`), and a
   2-PQ-bus passive RL cascade AC network (`twoBus_cascade_joint_witness`) simultaneously satisfying
   Assumption 1, non-symmetry of $\partial \boldsymbol{p} / \partial \boldsymbol{\theta}$ and
   $\tilde{\mathbf{S}}_\dagger$, distinct bus power factors ($\Delta k = 76/1155 > 0$),
   $\mathbf{M} \succ 0$, Theorem 1's strict spread inequality
   $\Delta k < \|\mathbf{M}^{-1}\|_2^{-1} \|\partial \boldsymbol{p}/\partial \boldsymbol{\theta}\|_2^{-1}$,
   Theorem 2's condition $\tilde{\mathbf{S}}_\dagger \succ 0$, amended Lemma 2, and Remark 2 at
   bus $1$.
6. **Sensitivity Matrix Estimation & Completion (`SensitivityRecovery.lean`)**:
   Finite-difference data matrices $\Delta \mathbf{V} \in \mathbb{R}^{m' \times n}$ and
   $\Delta \mathbf{X} \in \mathbb{R}^{m' \times 2n}$, global uniqueness of the Tikhonov
   least-squares estimator $(\tilde{\mathbf{S}}^{\#})^T = (\Delta \mathbf{X}^T \Delta \mathbf{X} +
   \lambda \mathbf{I})^{-1} \Delta \mathbf{X}^T \Delta \mathbf{V}$ ($\lambda > 0$) and full-column-rank
   ordinary least squares ($\lambda = 0$, $m' \ge 2n$), Mirsky–Eckart–Young optimality of truncated
   SVD for the rank-constrained and rank-penalized recovery problems (Eqs. (46)–(48)), and
   convexity, compactness, attainment, and strict-convexity uniqueness for the nuclear-norm
   completion, partial-information regression (written in dimensionally consistent form
   $\|\mathbf{S} \Delta \mathbf{X}^T - \Delta \mathbf{V}^T\|_F^2$ matching $\Delta \mathbf{V}^T \approx
   \tilde{\mathbf{S}}^{\#} \Delta \mathbf{X}^T$), and online exponentially smoothed update programs
   (Eqs. (49)–(51)).

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2212.01471v2`) | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Sec. I, II.B, III.A — Complex/polar AC power flow, power factor, Jacobian | `PowerFlow.lean` | `polarPhasor`, `complexPower`, `apparentPower`, `powerFactor`, `busComplexPower`, `activePowerBalance`, `reactivePowerBalance`, `acPowerFlowJacobian`, `jacobian{PTheta,QTheta,PV,QV}_apply_{diag,offDiag}` |
| Sec. II.B–II.C, III.C — Inverse Jacobian blocks, wide $\tilde{\mathbf{S}}$ nullspace, $\mathbf{K}(\boldsymbol{\alpha})$ | `SensitivityModel.lean` | `wideSensitivity`, `rank_add_nullity_wideSensitivity`, `nullity_wideSensitivity_pos`, `infinite_solutions_wideSensitivity`, `sensThetaP`..`sensVQ`, `powerFlowJacobian_mulVec_iff_inv`, `IsQuadPosDef`, `powerFactorMatrix`, `encodedSensitivityP`, `encodedSensitivityQ` |
| Sec. III.A–III.B, App. A.1–A.2 — Eqs. (11a)–(11b), Remark 1, Lemmas 1–2, Remark 2 | `PhasorSensitivity.lean` | `phasorSensRhs`, `hasDerivAt_phasorSens_active`, `hasDerivAt_phasorSens_reactive`, `existsUnique_phasorSens_active`, `existsUnique_phasorSens_reactive`, `phasorSens_active_ne_reactive`, `phasorSensRhs_ker_zero_of_isUnit_jacobian`, `vmag_deriv_eq_vmagSensFromPhasor`, `sensVP_eq_vmagSensFromPhasor`, `vmagSensFromPhasor_ne_iff`, `lemma2_ac_network_counterexample`, `existsUnique_busSensitivityCols_leastSquares` |
| Sec. III.C, IV.A–IV.B, App. A.3 — Lemmas 3–4, Theorem 1, Lemma 5, Eqs. (40a)–(40b) | `PowerFactorCondition.lean` | `powerFactorMatrix_isUnit_iff_mem_Ioo`, `wideSensitivity_eq_encodedSensitivityP_mulVec`, `sensVQ_eq_schur_inv`, `sensVP_eq_neg_sensVQ_mul`, `thm1_neumann_opNorm`, `thm1_neumann_norm_mul`, `thm1_neumann_spread`, `thm1_singular_M_ac_counterexample`, `powerFactorRatioInv_comp_powerFactorRatio`, `alpha_min_gt_threshold_iff_spread_lt`, `thm1_neumann_alpha_min_bound` |
| Sec. III.B, IV.C, VI.C.2 — Theorem 2, Eq. (52), Remark 2 counterexample, multi-bus AC witness | `PhaselessObservability.lean` | `thm2_quadPosDef_encodedSensitivityP`, `thm2_quadPosDef_encodedSensitivityQ`, `thm2_phaseless_observability_tfae`, `thm2_posPowerFactor_observability_tfae`, `thm2_only_if_ac_counterexample`, `remark2_collinear_cols_ac_counterexample`, `twoBus_cascade_joint_witness` |
| Sec. II.A, V.A–V.C — Tikhonov/OLS, truncated SVD, nuclear-norm & online recovery | `SensitivityRecovery.lean` | `finiteDiffMatrix`, `tikhonovSensitivityEst`, `existsUnique_min_tikhonovSensitivityObj`, `olsSensitivityEst_exact_recovery`, `frobenius_sub_truncatedSVD_sq_le_of_rank_le`, `exists_truncatedSVD_min_rankPenalizedObj`, `existsUnique_min_nuclearCompletionObj`, `exists_min_partialInfoNuclearObj`, `existsUnique_min_onlineSmoothedNuclearObj` |

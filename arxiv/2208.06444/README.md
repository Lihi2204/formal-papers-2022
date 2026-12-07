# A Successive Linear Relaxation Method for MINLPs with Multivariate Lipschitz Continuous Nonlinearities

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`Papers.arxiv_2208_06444`) of `arXiv:2208.06444v2` by Julia Grübel,
Richard Krug, Martin Schmidt, and Winnifried Wollner.

## Source & Attribution

- **Title**: *A Successive Linear Relaxation Method for MINLPs with Multivariate Lipschitz Continuous Nonlinearities*
- **Author(s)**: Julia Grübel, Richard Krug, Martin Schmidt, Winnifried Wollner
- **Copyright**: Copyright © 2022 Julia Grübel, Richard Krug, Martin Schmidt, Winnifried Wollner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06444 (`arXiv:2208.06444v2`, submitted 2022-08-12); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Deductive coverage**: Covers Sections 2, 3.1–3.3, 4.1–4.2, 5.1–5.3, and Appendix A of
  `arXiv:2208.06444v2`, including the general multivariate Lipschitz MINLP framework, the master
  problem and Big-$M$ MILP equivalence, $\lambda$-shrunk subproblem separability, Algorithm 1
  finite-time convergence and worst-case iteration bounds, optimistic quadratic-quadratic bilevel
  optimization with Hoffman error bounds and midpoint ($\lambda = 1 / 2$) subproblem collapse,
  stationary isothermal real-gas pipe thermodynamics and implicit-function sensitivity calculus up
  to second order, weighted $\ell_1$ Lipschitz constants, box-infeasibility filters, gas-pipe
  Big-$M$ master bounds, and the five-component gas transport network MINLP specialization.
- **Empirical computational tables**: Solver runtime benchmarks on external BASBLib and GasLib
  test-suite files in Sections 4.3 and 5.3 (Tables 1–4 and iteration residual plots) are empirical
  numerical experiments outside deductive scope. Every mathematical reduction, box-filtering rule,
  tighter Lipschitz bound, and Big-$M$ formula introduced in Sections 4.2 and 5.3 is formalized,
  together with concrete non-vacuous benchmark instances (`benchmarkMINLP`,
  `indefiniteBilevelWitness`, and `cyclicGasNetwork`).
- **Source discrepancies**: Four statement and notation discrepancies in `arXiv:2208.06444v2`
  (coordinatewise norm monotonicity in Proposition 3.1 and Theorem 3.6, relaxed lower-bound
  optimality vs. global optimality of the $\varepsilon$-relaxed problem in Theorem 3.6, the
  composite total derivative vs. literal slot-3 second partial derivative in Lemma A.6, and the
  asymmetric bidirectional flow regime $0 < \overline{q} < |\underline{q}|$ in the Section 5.3
  gas-pipe Big-$M$ constant) are documented with compiling counterexamples and sharp repaired
  theorems in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section (`arXiv:2208.06444v2`) | Lean 4 Module | Key Formalized Contents |
| :--- | :--- | :--- |
| Section 2 (`problem-definition.tex`) & Section 3.1 (`algorithm.tex`) | `Papers/arxiv_2208_06444/ProblemAndMaster.lean` | `MINLPData`, mixed-integer feasibility, `IsMonotoneSeminorm`, Lipschitz box relaxations $\Omega_i^k$, Proposition 3.1 (`graph_subset_omegaRegion`), master problem `(M(k))`, Lemma 3.2 Big-$M$ MILP equivalence (`isMasterOptimal_iff_exists_isMasterMIPOptimal`), Erratum 1 counterexamples, `benchmarkMINLP` |
| Section 3.2 & Section 3.3 (`algorithm.tex`, Lemma 3.3, Prop. 3.4, Lemma 3.5, Remark 3.8) | `Papers/arxiv_2208_06444/SubproblemAndAlgorithm.lean` | $\lambda$-shrunk boxes, `HasDisjointNonlinearIndices`, subproblem `(S(k))` and separated subproblems `(S_i(k))` (`isSubproblemOptimal_glueSepSolutions`), $2^{l_i}$-ary box splitting (`splitBoxSet`), Proposition 3.4, Lemma 3.5 (`exists_isSubproblemOptimal`), $(1 - \lambda)$-contraction, midpoint collapse (`isSepSubproblemFeasible_half_iff`) |
| Section 3.3 (`algorithm.tex`, Algorithm 1, Theorem 3.6, Theorem 3.7, Remark 3.8) | `Papers/arxiv_2208_06444/Algorithm.lean` | `AlgState`, `IsValidAlgStep`, `IsAlgTerminal`, trace convergence and worst-case iteration bound `worstCaseIterBound` (`validAlgTrace_convergence_and_bound`, `worstCaseIterBound_half_le`), constructive runner `algRun` and `algRun_spec`, `IsRelaxedLowerOptimal.objective_sandwich`, Erratum 2 counterexample (`erratum2_counterexample_not_isApproxGlobalOptimal`) |
| Section 4, Section 4.1 & Section 4.2 (`case-study-bilevel.tex`, Assumption 1, Lemma 4.1, Theorem 4.2, §§4.2.1–4.2.5) | `Papers/arxiv_2208_06444/Bilevel.lean` | `BilevelQP`, `HasNonemptyLLPolyhedra`, optimal-value reformulations, parameterized Hoffman bound (`hoffman_llFeasibleSet`), global Lipschitz continuity of $\varphi$ (`exists_lipschitz_llOptVal`), slow vs. fast gradient bounds, bilinear lower-level reformulation, box filtering (`bilevelBoxFilter_equiv`), tighter bound $L_F$ (`abs_bilinearLLVal_sub_le`), `bilevelBigM`, `indefiniteBilevelWitness` |
| Section 4 (`case-study-bilevel.tex`, MINLP embeddings & $\lambda = 1 / 2$ SLR specialization) | `Papers/arxiv_2208_06444/BilevelBridge.lean` | `bilevelLinearMINLP` and `bilevelGeneralMINLP` embeddings, global optimality equivalences, midpoint subproblem collapse (`bilevelGeneralMINLP_midpoint_subproblem_collapse`), finite-time SLR convergence (`bilevel_slr_midpoint_convergence`), `indefiniteBilevelWitness_slr_nonvacuous` |
| Section 5.2 (`case-study-gas.tex`, Lemma 5.1, Lemma 5.2) & Appendix A (`appendix.tex`, Lemma A.1) | `Papers/arxiv_2208_06444/GasPipeCalculus.lean` | `PipeParams`, `IsPhysicalPipe`, AGA compressibility factor, real-gas EOS bijection, `soundSpeedSq`, Lemma 5.1 (`machSq_eq`), Lemma 5.2 (`pipeAuxF`, `stationaryMomentumODE_iff`), implicit subsonic pressure `pipePressure`, joint strict Fréchet differentiability (`hasStrictFDerivAt_pipePressure_all`), Lemma A.1 first partial derivatives and signs |
| Appendix A (`appendix.tex`, Lemmas A.2–A.6) | `Papers/arxiv_2208_06444/GasPipeSecondOrder.lean` | Closed-form second partial derivatives of $p(x, p_u, \chi)$, exact sign laws (`pipePressureDerivPuPu_sign`, `pipePressureDerivPuFlux_pos`, `pipePressureDerivFluxFlux_neg_of_flux_pos`), flow-reversal inequality (`pipePressureDerivFlux_reverse_lt`), Lemma A.6 composite derivative (`reversedFluxDerivDeriv_pos_of_flux_neg`) and Erratum 3 counterexample (`example_slot3_vs_composite_deriv`) |
| Section 5.2 (`case-study-gas.tex`, Assumption 2, Lemma 5.3, Theorems 5.4 & 5.5) & Section 5.3 (box filter) | `Papers/arxiv_2208_06444/GasLipschitz.lean` | `pipeOutletPressure`, `SatisfiesGasPipeBounds`, weighted $\ell_1$ Lipschitz lemma (`isLipschitzOnBox_weightedL1Seminorm`), Theorems 5.4 and 5.5 derivative bounds, mass-flow Lipschitz theorem (`isLipschitzOnBox_pipeOutletPressure_flow`), box infeasibility filter (`pipeOutletPressure_notMem_Icc_of_filter`) |
| Section 5.3 (`case-study-gas.tex`, gas-pipe Big-$M$ & subsonic pipe witnesses) | `Papers/arxiv_2208_06444/GasPipeBigM.lean` | `gasPipeBigM`, `gasPipeBigM_valid_bounds`, `gasPipeBigMSharp`, `gasPipeBigMSharp_valid_bounds`, bidirectional witness `exampleBidirectionalPipeBounds`, and Erratum 4 counterexample (`erratum4_counterexample_gasPipeBigM`) |
| Section 5.1 (`case-study-gas.tex`, stationary gas transport network MINLP) | `Papers/arxiv_2208_06444/GasNetwork.lean` | Five-component directed gas network `GasNetworkData` (pipes, short pipes, valves, compressor stations, control valves), `GasNetworkData.toMINLPData` with auxiliary pipe pressure variables for cyclic graphs, `gasNetworkAlgRun_spec`, and 6-node cyclic mixed-integer witness `cyclicGasNetwork` (`cyclicGasNetwork_algRun_nonvacuous`) |
| Paper Umbrella | `Papers/arxiv_2208_06444.lean` | Re-exports all ten modules under `Papers.arxiv_2208_06444` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2208_06444
lake exe axioms --module Papers.arxiv_2208_06444
```

## Formalization Notes

This section records four statement and notation discrepancies identified while formalizing
**Julia Grübel, Richard Krug, Martin Schmidt, and Winnifried Wollner**, *"A Successive Linear
Relaxation Method for MINLPs with Multivariate Lipschitz Continuous Nonlinearities"*,
`arXiv:2208.06444v2` (submitted 2022-08-12, https://arxiv.org/abs/2208.06444). Each item cites the
exact compiled LaTeX location in `arXiv:2208.06444v2`, provides a compiling Lean 4 counterexample
satisfying the standing assumptions of the paper, and points to the repaired statement proved in
`Papers.arxiv_2208_06444`.

---

### 1. Coordinatewise Monotonicity of Norms in Box Relaxations and Child-Box Contraction

- **Compiled source location**: `arXiv:2208.06444v2`, Section 3.1 (`algorithm.tex`, lines 112–149,
  the vertical box-bound display, and lines 171–175, Proposition 3.1) and Section 3.3
  (`algorithm.tex`, lines 458–464, proof of Theorem 3.6).
- **Discrepancy**: Section 3.1 allows an arbitrary norm $\|\cdot\|$ on $\mathbb{R}^{l_i}$, notes
  that $x \mapsto \|x - m_i^k(j)\|$ attains its maximum over the box
  $B(\underline{v}_i^k(j), \overline{v}_i^k(j))$ at a vertex of the box, and replaces $x$ by the
  specific upper corner $\overline{v}_i^k(j)$ to obtain the vertical half-width
  $\frac{1}{2} L_i \|\overline{v}_i^k(j) - \underline{v}_i^k(j)\|$ in the Section 3.1 box-bound
  display and Proposition 3.1. Likewise, lines 458–464 in the proof of Theorem 3.6 bound the norm
  diagonal of every child box produced by splitting at $\tilde{x}_i^k$ inside the $\lambda$-shrunk
  box via $\|\overline{v}_i^{k+1}(j) - \underline{v}_i^{k+1}(j)\| \le (1 - \lambda)
  \|\overline{v}_i^k(j_i^k) - \underline{v}_i^k(j_i^k)\|$. While convexity of any norm guarantees
  that $\|x - m_i^k(j)\|$ attains its maximum at *some* vertex of the hyperrectangle, all $2^{l_i}$
  vertices have the same coordinatewise absolute offset
  $\frac{1}{2}(\overline{v}_i^k(j) - \underline{v}_i^k(j))$ from the center only up to coordinate
  signs. Replacing the maximizing vertex with $\overline{v}_i^k(j)$ and contracting
  $\|\overline{v} - \underline{v}\|$ under coordinatewise sub-box shrinking require the norm to be
  coordinatewise monotone (absolute/orthant-monotone: $|x_\ell| \le |y_\ell|$ for all $\ell$
  implies $\|x\| \le \|y\|$). Every specific norm used in the paper's applications ($\ell_\infty$,
  Euclidean $\ell_2$, and positive-weight $\ell_1$) is coordinatewise monotone, whereas general
  norms on $\mathbb{R}^{l_i}$ ($l_i \ge 2$) with rotated unit balls need not satisfy either
  inequality.
- **Lean 4 counterexamples**: On $\mathbb{R}^2$ (`Fin 2 → ℝ`),
  `Papers.arxiv_2208_06444.nonMonotoneNorm2D` (`ProblemAndMaster.lean`) defines the definite norm
  $\|(z_0, z_1)\| = |z_0 - z_1| + \frac{1}{10}|z_0 + z_1|$
  (`isDefiniteSeminorm_nonMonotoneNorm2D`):
  - `Papers.arxiv_2208_06444.erratum1_counterexample_graph_notMem_omegaBox` proves that
    $f(z) = \|z\|$ is $1$-Lipschitz with respect to $\|\cdot\|$ on $B((-1, -1), (1, 1))$, yet at
    the anti-diagonal vertex $x = (1, -1) \in B((-1, -1), (1, 1))$ one has $f(x) = 2$ while
    $f(m) + \frac{1}{2} L \|(1, 1) - (-1, -1)\| = 0 + \frac{1}{2} \cdot \frac{2}{5} = \frac{1}{5}
    < 2$, so $(x, f(x)) \notin \Omega_i^k(j)$.
  - `Papers.arxiv_2208_06444.erratum1_counterexample_child_box_expand` proves that for
    $\lambda = 1 / 4 \in (0, 1 / 2]$ on $B((0, 0), (1, 1))$ and interior split point
    $\tilde{x} = (3 / 4, 1 / 4)$ inside the $\lambda$-shrunk sub-box $[1 / 4, 3 / 4]^2$, the child
    box $B((0, 0), \tilde{x})$ satisfies $\|\tilde{x} - (0, 0)\| = \frac{3}{5} > \frac{1}{5} =
    \|(1, 1) - (0, 0)\| > (1 - \lambda)\|(1, 1) - (0, 0)\| = \frac{3}{20}$.
- **Repaired formalization**: `ProblemAndMaster.lean` proves general vertex attainment
  (`exists_boxVertex_isMaxOn_seminorm_sub_boxCenter`) for arbitrary seminorms, defines
  `IsMonotoneSeminorm`, verifies `IsMonotoneSeminorm` for `supSeminorm`, `euclideanSeminorm`, and
  `weightedL1Seminorm`, includes `IsMonotoneSeminorm` in `IsWellFormedMINLP`, and proves
  Proposition 3.1 (`graph_subset_omegaRegion`) and child-box $(1 - \lambda)$-width contraction
  (`boxRhsWidth_splitChild_le` in `SubproblemAndAlgorithm.lean`) under `IsMonotoneSeminorm`.

---

### 2. Relaxed Lower-Bound Optimality vs. Global Optimality of the $\varepsilon$-Relaxed Problem

- **Compiled source location**: `arXiv:2208.06444v2`, Section 2 (`problem-definition.tex`,
  lines 44–61, the $\varepsilon$-relaxed MINLP) and Section 3.3 (`algorithm.tex`, lines 412–419,
  Theorem 3.6).
- **Discrepancy**: Section 2 defines an *approximate global optimal solution* as a global minimizer
  of the $\varepsilon$-relaxed MINLP, i.e., an $\varepsilon$-feasible point $x^*$ satisfying
  $c^\top x^* \le c^\top y$ for every $\varepsilon$-feasible point $y$ (`IsApproxGlobalOptimal`).
  Theorem 3.6 asserts that when Algorithm 1 terminates with a solution $x^{k^*}$, that iterate is
  an approximate global optimal solution. However, the master problem `(M(k))` relaxes the *exact*
  equality constraints $f_i(x_{I_i}) = x_{r_i}$ of the original MINLP rather than the
  $\pm\varepsilon$-band $|f_i(x_{I_i}) - x_{r_i}| \le \varepsilon$ of the $\varepsilon$-relaxed
  MINLP. Whenever a box has vertical half-width
  $\frac{1}{2} L_i \|\overline{v}_i^k(j) - \underline{v}_i^k(j)\| < \varepsilon$, $\Omega_i^k(j)$
  is strictly narrower than the $\varepsilon$-band. Consequently, a terminal master minimizer
  $x^{k^*}$ is $\varepsilon$-feasible and satisfies $c^\top x^{k^*} \le c^\top y$ for every *exact*
  feasible point $y$ of the original MINLP (`IsRelaxedLowerOptimal`), so its objective value lies
  between the optimal value of the $\varepsilon$-relaxed MINLP and the optimal value of the
  original MINLP, but another $\varepsilon$-feasible point outside $\Omega_i^k$ can attain a
  strictly smaller objective value.
- **Lean 4 counterexample**: `Papers.arxiv_2208_06444.erratum2MINLP` and
  `Papers.arxiv_2208_06444.erratum2_counterexample_not_isApproxGlobalOptimal` (`Algorithm.lean`)
  instantiate a well-formed MINLP ($n = 2, m = 0, q = 0, p = 1$) with bounds
  $x_0 \in [0, 1]$, $x_1 \in [-1, 1]$, objective $\min x_1$, nonlinearity
  $f_0(x_0) = \frac{1}{100} x_0$ ($L_0 = \frac{1}{100}$ with respect to `supSeminorm`), and
  $\varepsilon = \frac{1}{10} > 0$, admitting the exact feasible point $(0, 0)$. At iteration
  $k = 0$, the initial master relaxation enforces $x_1 \in [0, \frac{1}{100}]$, so every
  master-feasible point already satisfies $|f_0(x_0) - x_1| \le \frac{1}{100} \le \varepsilon$.
  Algorithm 1 therefore terminates at $k^* = 0$ with master-optimal solution $x^0 = (0, 0)$ of
  objective $0$, whereas $y = (0, -\frac{1}{10})$ is $\varepsilon$-feasible with strictly lower
  objective $-\frac{1}{10} < 0$.
- **Repaired formalization**: `ProblemAndMaster.lean` defines both `IsApproxGlobalOptimal` and
  `IsRelaxedLowerOptimal`, and `Algorithm.lean` proves `isAlgTerminal_sound`,
  `validAlgTrace_convergence_and_bound`, `algRun_spec`, and the two-sided objective bound
  `IsRelaxedLowerOptimal.objective_sandwich`.

---

### 3. Total Composite Derivative vs. Slot-3 Second Partial Derivative in Reversed Pipe Flow

- **Compiled source location**: `arXiv:2208.06444v2`, Appendix A (`appendix.tex`, lines 438–477,
  Lemma A.6, invoked in the proof of Theorem 5.5 on lines 509–515; note also the unsubscripted $p$
  on line 448 standing for $p_u$).
- **Discrepancy**: Lines 438–440 announce that for
  $\frac{\partial p}{\partial \chi}(x, p(x, p_u, \chi), -\chi)$ the sign of its derivative with
  respect to $\chi$ will be determined for $\chi < 0$, and Lemma A.6 writes this statement using
  second-partial notation as $\frac{\partial^2 p}{\partial \chi^2}(x, p(x, p_u, \chi), -\chi) > 0$.
  As lines 459–476 of the proof and lines 509–515 of Theorem 5.5 show, the derivative actually
  computed and used is the total derivative with respect to $\chi$ (holding $p_u$ fixed) of the
  composite map $\chi \mapsto (\partial_3 p)(x, p(x, p_u, \chi), -\chi)$, which is strictly
  positive for $x \in (0, L]$ and $\chi < 0$. By contrast, evaluating the literal slot-3 second
  partial derivative $\partial_3^2 p$ of $p(x, \cdot, \cdot)$ at $(x, p(x, p_u, \chi), -\chi)$
  evaluates $\partial_3^2 p$ at positive third argument $-\chi > 0$, which is strictly negative by
  Lemma A.4.
- **Lean 4 counterexample**: `Papers.arxiv_2208_06444.slot3_pipePressureDerivFluxFlux_reverse_neg`
  and `Papers.arxiv_2208_06444.example_slot3_vs_composite_deriv` (`GasPipeSecondOrder.lean`)
  establish both generally and at the concrete subsonic state $(x, p_u, \chi) = (1, 2, -1 / 2)$ on
  `examplePhysicalPipe` that the literal slot-3 second partial derivative
  `pipePressureDerivFluxFlux P x (pipePressure P x p_u χ) (-χ)` is strictly negative ($< 0$) while
  the composite total derivative `reversedFluxDerivDeriv P x p_u χ` is strictly positive ($> 0$).
- **Repaired formalization**: `GasPipeSecondOrder.lean` proves `hasDerivAt_reversedFluxDeriv` and
  `reversedFluxDerivDeriv_pos_of_flux_neg` for the composite map
  $q \mapsto (\partial_3 p)(x, p(x, p_u, q), -q)$, which directly supports Theorem 5.5
  (`exists_isMinOn_pipePressureDerivFlux_nonpos` in `GasLipschitz.lean`).

---

### 4. Asymmetric Bidirectional Flow Regime in the Gas-Pipe Big-$M$ Constant

- **Compiled source location**: `arXiv:2208.06444v2`, Section 5.3 (`case-study-gas.tex`,
  lines 492–496, unlabelled display for the master-problem Big-$M$ constant of a pipe).
- **Discrepancy**: For the Big-$M$ master MILP constraints of a gas pipe with variable bounds
  $(p_u, q, p_v) \in [\underline{p}_u, \overline{p}_u] \times [\underline{q}, \overline{q}] \times
  [\underline{p}_v, \overline{p}_v]$, lines 494–496 define
  $$M := \max\Bigl\{\overline{p}_u - \underline{p}_u,\ \overline{q} - \underline{q},\
  \frac{1}{|\alpha|} - \underline{p}_v,\ \overline{p}_v -
  \frac{\max\{\overline{q}, |\underline{q}|\}}{A}\sqrt{R_{\mathrm{s}} T}\Bigr\}.$$
  The fourth term is intended to upper-bound $p_v - p_v(m_p, m_q / A)$ across all sub-box
  midpoints $(m_p, m_q)$. Whenever $|\underline{q}| \le \overline{q}$ (including symmetric
  bidirectional bounds $\underline{q} = -\overline{q}$ and unidirectional forward flow) or
  $\overline{q} \le 0$ (unidirectional reverse flow), the subsonic outlet bound implies
  $p_v(m_p, m_q / A) > \frac{\max\{\overline{q}, |\underline{q}|\}}{A}\sqrt{R_{\mathrm{s}} T}$,
  so $M$ is strictly valid (`gasPipeBigM_valid_bounds`). In the asymmetric bidirectional regime
  $0 < \overline{q} < |\underline{q}|$, however, the minimum outlet pressure occurs at the forward
  corner $(\underline{p}_u, \overline{q})$ where subsonicity only enforces
  $p_v(\underline{p}_u, \overline{q} / A) > (\overline{q} / A)\sqrt{R_{\mathrm{s}} T}$, which can
  lie strictly below $(|\underline{q}| / A)\sqrt{R_{\mathrm{s}} T}$. Subtracting
  $(|\underline{q}| / A)\sqrt{R_{\mathrm{s}} T}$ then underestimates $p_v - p_v(m_p, m_q / A)$ and
  can cut off an exact pipe-feasible solution via an inactive sub-box upper Big-$M$ constraint.
- **Lean 4 counterexample**: `Papers.arxiv_2208_06444.asymmetricFlowPipe`,
  `Papers.arxiv_2208_06444.asymmetricFlowPipeBounds`, and
  `Papers.arxiv_2208_06444.erratum4_counterexample_gasPipeBigM` (`GasPipeBigM.lean`) construct
  a physical pipe $(R_{\mathrm{s}}, T, \alpha, \lambda, D, L) = (1, 1, -1 / 100, 12, 1, 1)$ with
  bounds $p_u, p_v \in [5, 99]$ and $q \in [-4 A, A]$ satisfying `IsPhysicalPipe`,
  `SatisfiesGasPipeBounds`, and subsonic outlet bounds on $[5, 99]$, for which
  `gasPipeBigM = 95`, the exact feasible point $(p_u, q, p_v) = (99, 0, 99)$ satisfies
  $p_v(99, 0) = 99$, yet $p_v(5, 1) < 4$ gives $99 - p_v(5, 1) > 95 = M$ and a full-dimensional
  inactive sub-box near $(5, A)$ violates
  $p_v(m_p, m_q / A) + \frac{1}{2} \|u^+ - u^-\|_w + M \ge 99$.
- **Repaired formalization**: `GasPipeBigM.lean` proves `gasPipeBigM_valid_bounds` for the paper's
  exact formula under $|\underline{q}| \le \overline{q} \lor \overline{q} \le 0$, defines the
  sharp unconditional Big-$M$ constant `gasPipeBigMSharp` replacing
  $\max\{\overline{q}, |\underline{q}|\}$ with `if 0 < B.qUb then B.qUb else |B.qLb|`, proves
  `gasPipeBigMSharp_eq_gasPipeBigM` in the symmetric/one-sided regimes, and proves unconditional
  Big-$M$ validity in `gasPipeBigMSharp_valid_bounds`.

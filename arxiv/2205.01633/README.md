# A Zeroth-order Proximal Stochastic Gradient Method for Weakly Convex Stochastic Optimization (`arXiv:2205.01633v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Spyridon Pougkakiotis and Dionysios S. Kalogerias, *A Zeroth-order
Proximal Stochastic Gradient Method for Weakly Convex Stochastic Optimization* (`arXiv:2205.01633v3`,
DOI `10.1137/22m1494270`).

## Source & Attribution

- **Title**: *A Zeroth-Order Proximal Stochastic Gradient Method for Weakly Convex Stochastic Optimization*
- **Author(s)**: Spyridon Pougkakiotis, Dionysios S. Kalogerias
- **Copyright**: Copyright © 2023 Spyridon Pougkakiotis, Dionysios S. Kalogerias (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.01633 (`arXiv:2205.01633v3`); DOI: https://doi.org/10.1137/22m1494270; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- Every definition, assumption, lemma, proposition, theorem, algorithm, and proof argument in the
  compiled source (`Zeroth_order_proximal_stochastic_subgradient_for_weakly_convex_optimization.tex`)
  is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with
  zero `sorry`s and zero extra axioms.
- Six statement discrepancies identified in the compiled preprint are documented under
  `## Formalization Notes` below, accompanied by compiling Lean 4 counterexamples under all
  remaining paper hypotheses and sharp repaired theorems.
- Empirical benchmark plots and MATLAB runtime timings in Section 4 (`Figures 1–4`) are
  experimental figures rather than mathematical theorems; all algorithmic definitions, weak-convexity
  and subdifferential properties, continuous PDE optimal control models on $H^1_0(K) \times L^2(K)$,
  ADMM reformulations, closed-form proximal updates, training/out-of-sample grids, and end-to-end
  convergence guarantees for those application models are formalized.
- For the ball-constrained phase-retrieval application in Section 4.1, because the unclipped loss
  $|\langle a_i, x \rangle^2 - b_i|$ is not globally Lipschitz (`not_lipschitzWith_phaseRetrievalComp`),
  the end-to-end theorem `phaseRetrieval_zProxSG_endToEnd` uses the ball-exact Huber-quadratic
  extension `phaseRetrievalTruncComp`, which agrees identically with `phaseRetrievalComp` on
  `closedBall 0 R` while satisfying global Assumption 1 (C3) Lipschitzness.

## Formalization Notes

During formalization of `arXiv:2205.01633v3`
(`Zeroth_order_proximal_stochastic_subgradient_for_weakly_convex_optimization.tex`),
the following six statement discrepancies were identified and resolved with compiling Lean 4
counterexamples and sharp repaired theorems:

1. **Global vs. local lower boundedness of weakly convex functions on $\mathbb{R}^n$**
   (Proposition 1, `Zeroth_order_proximal_stochastic_subgradient_for_weakly_convex_optimization.tex:129`):
   Proposition 1 states that any $\rho$-weakly convex function $f \colon \mathbb{R}^n \to
   \mathbb{R}$ ($\rho > 0$) is globally bounded below, whereas both the linear functional $f(x) =
   x_0$ (`Papers.arxiv_2205_01633.isWeaklyConvex_and_not_bddBelow_coord`) and the concave
   quadratic $f(x) = -\frac{\rho}{2}\|x\|_2^2$
   (`Papers.arxiv_2205_01633.isWeaklyConvex_and_not_bddBelow_neg_quad`) are $\rho$-weakly convex
   on $\mathbb{R}^n$ ($n \ge 1$, $\rho > 0$) yet satisfy $\inf_{\mathbb{R}^n} f = -\infty$
   (matching Vial 1983, Proposition 4.4, which asserts boundedness on bounded subsets). The sharp
   repaired theorem `Papers.arxiv_2205_01633.IsWeaklyConvex.bddBelow_image_of_isBounded` proves
   boundedness below on every bounded subset $B \subseteq E$.
2. **Pathwise vs. expectation Lipschitz hypothesis in the second-moment bound of Lemma 2.1**
   (Assumption 1, Remark 1, and Lemma 2.1,
   `Zeroth_order_proximal_stochastic_subgradient_for_weakly_convex_optimization.tex:170,174,188`):
   Remark 1 (following Assumption 1) introduces $L_{f,0} > 0$ only as a Lipschitz constant of
   $f(x) = \mathbb{E}_\xi[F(x, \xi)]$, whereas Lemma 2.1 (line 188) bounds
   $\mathbb{E}_\xi[|F(x + \mu U, \xi) - F(x, \xi)|^2 \mid U] \le L_{f,0}^2 \mu^2 \|U\|_2^2$,
   which requires $\mathbb{E}_\xi[C(\xi)^2] \le L_{f,0}^2$ from Assumption 1 (C3). Taking
   $F(x, \xi) = \xi x_0$ with Rademacher $\xi \in \{\pm 1\}$ (`C ≡ 1`, $f \equiv 0$, $L_{f,0} =
   (n+1)^{-1}$) refutes the expectation-Lipschitz formulation in
   `Papers.arxiv_2205_01633.exists_rademacher_erratum_onePointEst_sq_gt`. The sharp repaired
   bounds under $\int C(\xi)^2\, dP \le L_{f,0}^2$ are proved in
   `Papers.arxiv_2205_01633.IsStochasticWeaklyConvex.integral_norm_onePointEst_sq_le` and
   `Papers.arxiv_2205_01633.lipschitzWith_expectedObj_of_sq_le`.
3. **Unhatted gradient typo in Lemma 3.1**
   (Lemma 3.1 and Appendix A.1,
   `Zeroth_order_proximal_stochastic_subgradient_for_weakly_convex_optimization.tex:257,584`):
   Lines 257 and 584 print $\hat{x}_t = \mathrm{prox}_{\alpha_t r}(\alpha_t \bar{\rho} x_t -
   \alpha_t \nabla f_\mu(x_t) + \delta_t \hat{x}_t)$ with unhatted $\nabla f_\mu(x_t)$, whereas
   Appendix A.1 line 583 and the proof of Lemma 3.2 (line 272) use
   $\nabla f_\mu(\hat{x}_t)$. For every $n \ge 1$ and $\mu > 0$,
   `Papers.arxiv_2205_01633.exists_xhat_prox_typo_counterexample` constructs a nonconvex
   `IsZProxSGProcess` instance (`F(z, _) = -√(⟪e₀, z⟫² + 1)`, `C ≡ 1`, `r ≡ 0`, `ρ = 1`, `barρ = 2`,
   `α_t ≡ 1/2`, `x₀ = e₀`) violating the unhatted display, while
   `Papers.arxiv_2205_01633.proximalMap_compositeObj_eq_proximalMap_r` and
   `Papers.arxiv_2205_01633.xhat_eq_proximalMap_r_gaussianSmoothed` prove the exact identity with
   $\nabla f_\mu(\hat{x}_t)$.
4. **$L^1$-to-$L^2$ expectation transfer in Theorem 3.5**
   (Theorem 3.5,
   `Zeroth_order_proximal_stochastic_subgradient_for_weakly_convex_optimization.tex:331-346`):
   While the deterministic transfer bound at a $\delta$-stationary point is valid, assuming only the
   first-moment bound $\mathbb{E}_{U,\xi}[\mathrm{dist}(0, \partial\phi_\mu(x_{t^*}))] \le \delta$
   does not yield $\mathbb{E}_{U,\xi}[\|\nabla \phi^{1/\bar{\rho}}(x_{t^*})\|_2^2] \le
   \frac{\bar{\rho}^2}{\bar{\rho}-\rho}(\frac{\delta^2}{\bar{\rho}-\rho} + 4\mu L_{f,0} n^{1/2})$,
   as certified both on a Bernoulli witness
   (`Papers.arxiv_2205_01633.exists_surrogate_expectation_L1_counterexample`) and on an actual
   randomized output `x_{t*}` of Algorithm `Z-ProxSG`
   (`Papers.arxiv_2205_01633.exists_zProxSGIterate_L1_counterexample`). The sharp repairs are
   proved in `Papers.arxiv_2205_01633.integral_norm_gradient_moreauEnvelope_sq_le_of_sq_infDist_le`
   ($L^2$-to-$L^2$), `Papers.arxiv_2205_01633.integral_norm_gradient_moreauEnvelope_le_of_infDist_le`
   ($L^1$-to-$L^1$), and unconditionally at $\hat{x}_{t^*} = \mathrm{prox}_{(2\rho)^{-1}\phi_\mu}(x_{t^*})$ in
   `Papers.arxiv_2205_01633.IsZProxSGProcess.integral_norm_grad_moreauEnvelope_orig_sq_of_constStep`.
5. **Sign reversal in Algorithm `UniZ-ProxSG`**
   (Algorithm `UniZ-ProxSG`,
   `Zeroth_order_proximal_stochastic_subgradient_for_weakly_convex_optimization.tex:390`):
   The printed finite difference $\frac{d}{\mu}(F(x_t, \xi_t) - F(x_t + \mu U_t, \xi_t)) U_t$
   reverses sign relative to the descent step $x_{t+1} = \mathrm{prox}_{\alpha_t r}(x_t - \alpha_t
   G(x_t, U_t, \xi_t))$ (`Papers.arxiv_2205_01633.uniZProxSGEst_paper_sign_reversed`).
   `Papers.arxiv_2205_01633.uniZProxSGEst` and `Papers.arxiv_2205_01633.uniZProxSGStep`
   formalize the forward difference $\frac{d}{\mu}(F(x_t + \mu U_t, \xi_t) - F(x_t, \xi_t)) U_t$.
6. **Missing vector factor and branch condition in phase-retrieval subdifferential**
   (Section 4.1, Phase retrieval,
   `Zeroth_order_proximal_stochastic_subgradient_for_weakly_convex_optimization.tex:429-433`):
   The displayed formula omits the measurement vector $a_i$ and branches on $\langle a_i, x \rangle
   \ne 0$ instead of $\langle a_i, x \rangle^2 \ne b_i$. On any nontrivial real inner product space,
   taking unit $a$, $b = 1$, $x = a$ gives $\langle a, x \rangle = 1 \ne 0$ yet $0, 2a, -2a \in
   \partial f_i(x)$ (`Papers.arxiv_2205_01633.exists_phaseRetrieval_subdiff_kink_counterexample`),
   while `Papers.arxiv_2205_01633.innerFrechetSubdiff_phaseRetrievalComp` and
   `Papers.arxiv_2205_01633.clarkeGradSet_phaseRetrievalComp_eq` prove the exact vector-valued
   three-branch formula.

## Module Map

- [`Papers/arxiv-2205.01633.lean`](Papers/arxiv_2205_01633/): Root umbrella importing all modules below.
- [`Papers/arxiv-2205.01633/Preliminaries.lean`](Papers/arxiv_2205_01633/Preliminaries.lean): Expected and composite
  objectives (`Optimization.expectedObjective`), weak convexity (`IsWeaklyConvex`), Fréchet
  subdifferentials, Clarke regularity, smooth sufficient conditions
  (`isWeaklyConvex_of_differentiable_of_lipschitzWith_gradient`), and local lower boundedness
  (`IsWeaklyConvex.bddBelow_image_of_isBounded`).
- [`Papers/arxiv-2205.01633/GaussianSmoothingBridge.lean`](Papers/arxiv_2205_01633/GaussianSmoothingBridge.lean): Stochastic
  weak convexity (`IsStochasticWeaklyConvex`), $L^1$/$L^2$ Lipschitz expectation bounds, Gaussian
  smoothing oracle properties (`IsStochasticWeaklyConvex.integral_norm_onePointEst_sq_le`),
  Rademacher separation counterexample (`TauCeti.Probability.rademacherMeasure`), and composite
  Moreau-envelope smoothness bridges.
- [`Papers/arxiv-2205.01633/Algorithm.lean`](Papers/arxiv_2205_01633/Algorithm.lean): Algorithm `Z-ProxSG` (`zProxSGEst`,
  `zProxSGStep`, `zProxSGIterate`), natural filtration (`zProxSGFiltration`), randomized return
  measure (`zProxSGIndexMeasure`), stochastic process assumptions (`IsZProxSGProcess`), step-to-filtration
  independence, and the repaired auxiliary proximal representation
  (`xhat_eq_proximalMap_r_gaussianSmoothed`).
- [`Papers/arxiv-2205.01633/SurrogateTransfer.lean`](Papers/arxiv_2205_01633/SurrogateTransfer.lean): Moreau-envelope
  near-stationarity (`moreauEnvelope_near_stationarity_compositeObj`), subdifferential closedness
  and $\delta$-stationarity equivalence, surrogate-to-original Moreau-envelope coupling, deterministic
  and repaired $L^2$-to-$L^2$ / $L^1$-to-$L^1$ expectation transfer bounds, and the $L^1$-to-$L^2$
  counterexample.
- [`Papers/arxiv-2205.01633/Convergence.lean`](Papers/arxiv_2205_01633/Convergence.lean): $L^2$ iterate integrability,
  conditional and total one-step descent inequalities, one-step expected Moreau-envelope descent,
  and the $\mathcal{O}(\sqrt{n} / \sqrt{T+1})$ surrogate stationarity rate
  (`IsZProxSGProcess.integral_norm_grad_moreauEnvelope_constStep_le`).
- [`Papers/arxiv-2205.01633/Applications.lean`](Papers/arxiv_2205_01633/Applications.lean): Comparison schemes (`DSZ-ProxSG`,
  `UniZ-ProxSG` with sign-reversal counterexample and repair, `SPSA`, `ProxSSG`), phase-retrieval
  weak convexity and exact subdifferentials (`innerFrechetSubdiff_phaseRetrievalComp`), discretized
  PDE quadratic program ADMM splitting (`isMinOn_discretizedPDE_iff_admmSplitting`), closed-form
  box-constrained soft-thresholding `pADMM` `w`-subproblem (`pADMM_w_subproblem_eq_proj_proximalMap`),
  and population/empirical automated hyper-parameter tuning (`automatedTuningObj`,
  `empiricalTuningObj`).
- [`Papers/arxiv-2205.01633/ProximalADMM.lean`](Papers/arxiv_2205_01633/ProximalADMM.lean): Off-diagonal extraction
  (`Optimization.diagCLM`, `offDiagOp`), memory-reduced proximal metric (`pADMMProxMetric`),
  normal-equation characterization of the proximal `x`-subproblem (`pADMM_x_subproblem_eq_update`),
  and full four-block `pADMM` iteration and subproblem optimality (`pADMMStep`, `pADMMIterate`,
  `pADMMStep_optimality`).
- [`Papers/arxiv-2205.01633/EndToEnd.lean`](Papers/arxiv_2205_01633/EndToEnd.lean): Unconditional $L^1$ and $L^2$
  original-problem convergence rates at the proximal projection of the randomized return point
  (`IsZProxSGProcess.integral_norm_grad_moreauEnvelope_surrogate_and_orig`) and an end-to-end
  `Z-ProxSG` output counterexample (`exists_zProxSGIterate_L1_counterexample`).
- [`Papers/arxiv-2205.01633/ApplicationConvergence.lean`](Papers/arxiv_2205_01633/ApplicationConvergence.lean): End-to-end
  `Z-ProxSG` convergence rates for ball-constrained nonconvex phase retrieval
  (`phaseRetrieval_zProxSG_endToEnd`, `exists_nonconvex_phaseRetrieval_zProxSG_endToEnd`) and
  empirical automated hyper-parameter tuning (`empiricalTuning_zProxSG_endToEnd`).
- [`Papers/arxiv-2205.01633/PDEOptimalControl.lean`](Papers/arxiv_2205_01633/PDEOptimalControl.lean): Continuous
  $\mathcal{L}_1/\mathcal{L}_2$-regularized PDE-constrained optimal control problem on
  $H^1_0(K) \times L^2(K)$ ($K = (0, 1)^2$), weak Dirichlet Poisson and convection-diffusion
  state equations (`IsPoissonStateEq`, `IsBenchmarkConvDiffStateEq`), objective and feasible-set
  convexity (`pdeOptimalControlObjSobolev_convexOn`, `pdeOptimalControlFeasible_convex`), and a
  non-degenerate Poisson feasibility witness (`exists_nontrivial_poissonOptimalControl_witness`).
- [`Papers/arxiv-2205.01633/TuningAndPDEModels.lean`](Papers/arxiv_2205_01633/TuningAndPDEModels.lean): Multi-step
  comparison iterate trajectories, `SPSA` Rademacher gradient unbiasedness
  (`integral_spsaEst_affine_rademacher`), `pADMM` residual reduction and `DiscretizedPDEInstance`
  tuning grids (`tuningTrainGrid`, `tuningOutGrid`, `exists_nontrivial_pADMMTuningIntegrand_witness`),
  and unconditional non-degenerate empirical tuning witness
  (`exists_nonconvex_empiricalTuning_zProxSG_endToEnd`).

# Formalization of *A PDE approach for regret bounds under partial monitoring*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Erhan Bayraktar, Ibrahim Ekren, and Xin Zhang**,
*A PDE approach for regret bounds under partial monitoring*
(`arXiv:2209.01256v1`, `arXiv:2209.01256`, 2022-09-02).

All definitions, propositions, theorems, lemmas, remarks, and examples from the paper are
formalized inside `namespace Papers.arxiv_2209_01256` and verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.
Four minor statement discrepancies in `arXiv:2209.01256v1` are witnessed by formal
counterexamples and repaired in full; see [Formalization Notes](#formalization-notes) and
[`Errata.lean`](Papers/arxiv_2209_01256/Errata.lean).

## Module Map

- [`Basic.lean`](Papers/arxiv_2209_01256/Basic.lean): Euclidean state space, action/signal spaces, pushforward shift
  and scaling on $\mathcal{P}(\mathbb{R}^K)$ and `TauCeti.WassersteinSpace 2`, Bayesian belief
  update (Proposition 2.1), dynamic game, and dynamic programming principle (Theorem 2.1).
- [`RescalingDPP.lean`](Papers/arxiv_2209_01256/RescalingDPP.lean): parabolic rescaling $u^T$, scaled belief update
  $A^{a, m}_{\pm i, \sqrt{T}}$, $W_2$ convergence as $T \to \infty$, rescaled DPP, and
  translation equivariance along $\mathbf{1}$.
- [`WassersteinExpansion.lean`](Papers/arxiv_2209_01256/WassersteinExpansion.lean): $\mathcal{C}^1$ and
  $\mathcal{C}^2$ Wasserstein differentiability (Definition 3.1) with non-vacuity witnesses,
  pushforward directional derivative and shift-equivariance simplex-sum identity, conditional
  mean shifts $\mathcal{V}_{a, \pm i}$, and first-order expansion (Proposition 3.1).
- [`WassersteinSecondOrder.lean`](Papers/arxiv_2209_01256/WassersteinSecondOrder.lean) &
  [`SecondOrderExpansion.lean`](Papers/arxiv_2209_01256/SecondOrderExpansion.lean): spatial and double-measure
  second-order limits along $A^{a, m}_{\pm i, \sqrt{T}}$ (Proposition 3.2).
- [`WassersteinPDE.lean`](Papers/arxiv_2209_01256/WassersteinPDE.lean): first-order minimax identity, balanced
  adversary strategies, PDE operators and Lipschitz continuity (Remark 3.3), and Remark 4.2
  PSD matrices $\Sigma, \tilde{\Sigma}$, Wasserstein Hessian $\mathcal{H} u$, and HJB trace
  identity (Eq. (4.11)).
- [`TaylorRemainder.lean`](Papers/arxiv_2209_01256/TaylorRemainder.lean): Euclidean spatial gradient and Hessian API,
  derivative blowup growth condition, one-step Taylor decomposition and remainder bound, and
  asymptotic vanishing of $\sum_{n=0}^{T-1} O(T, n)$.
- [`HeatKernelSpaceTime.lean`](Papers/arxiv_2209_01256/HeatKernelSpaceTime.lean) &
  [`GaussianHeatExtrema.lean`](Papers/arxiv_2209_01256/GaussianHeatExtrema.lean): joint space-time smoothness and
  weighted integral bounds for `TauCeti.heatKernel`, backward heat potential $\phi_\sigma$
  smoothing $\max_i x^i$, derivative blowup bounds, strict Hessian sign structure ($K \ge 2$),
  Jensen upper bound $\phi_1(0, 0) \le \sqrt{2 \log K}$, and Orabona–Pál lower bound
  $\phi_{1/4}(0, 0) \ge 0.065\sqrt{\log K} - 0.35$.
- [`UpperBoundLift.lean`](Papers/arxiv_2209_01256/UpperBoundLift.lean), [`UpperBound.lean`](Papers/arxiv_2209_01256/UpperBound.lean), &
  [`UpperBoundExample.lean`](Papers/arxiv_2209_01256/UpperBoundExample.lean): linear lift of smooth Euclidean
  supersolutions (Lemma 4.1), Remark 4.1 non-lifting witness, forecaster gradient strategy and
  asymptotic regret upper bound (Proposition 4.1), and the $\sqrt{2 T \log K}$ regret upper bound
  (Example 4.1).
- [`LowerBound.lean`](Papers/arxiv_2209_01256/LowerBound.lean) & [`LowerBoundExample.lean`](Papers/arxiv_2209_01256/LowerBoundExample.lean):
  linear lift of smooth balanced subsolutions (Lemma 5.1), open-loop balanced adversary lower
  bound (Proposition 5.1), uniform adversary exact second-moment matrix and trace identity, and
  Orabona–Pál lower bound (Example 5.1).
- [`Errata.lean`](Papers/arxiv_2209_01256/Errata.lean): explicit counterexamples on genuine carriers for the four
  repaired statement discrepancies documented in [Formalization Notes](#formalization-notes).

## Result Correspondence

| Source (`BEZ_verification_sep1.tex`) | Lean Declaration(s) (`Papers.arxiv_2209_01256.*`) |
| --- | --- |
| Sec. 1.1 (L241–253): Notations, pushforwards | `basisVec`, `subsetVec`, `onesVec`, `maxCoord`, `shiftMeasure`, `scaleMeasure`, `shiftWasserstein`, `scaleWasserstein` (`Basic.lean`) |
| Sec. 2 (L258–292): Game, histories, regret, value | `ForecasterDist`, `AdvDist`, `Signal`, `History`, `AdvStrategy`, `ForecasterStrategy`, `regret`, `valueFun`, `regretGame`, `valueGame` (`Basic.lean`) |
| Prop. 2.1 (L318–349): Bayesian belief update | `hatAdv`, `updateBelief`, `oneStepJointMeasure`, `cond_map_oneStepJointMeasure_eq`, `toMeasure_updateBelief_pos`, `toMeasure_updateBelief_neg` (`Basic.lean`) |
| Thm. 2.1 (L355–395): Dynamic programming principle | `regret_succ`, `valueFun_succ`, `valueGame_dpp` (`Basic.lean`) |
| Sec. 3 (L407–428, 550–558): Rescaling, DPP, shift | `rescaledValueFun`, `rescaledUpdate`, `rescaledUpdateW`, `rescaledValueFun_dpp`, `rescaledValueFun_shift` (`RescalingDPP.lean`); `sum_expectVec_Dmu_eq_one_of_shift` (`WassersteinExpansion.lean`) |
| Def. 3.1 (L447–453): Wasserstein $\mathcal{C}^1, \mathcal{C}^2$ | `IsWassersteinC1`, `IsWassersteinC2`, `isWassersteinC2_integral`, `isWassersteinC2_sq_integral`, `isWassersteinC2_sq_integral_sin` (`WassersteinExpansion.lean`) |
| Prop. 3.1 & Remark 3.1 (L464–491): First-order expansion | `advMeanShiftPos`, `advMeanShiftNeg`, `expectVec_id_updateBelief_pos`, `expectVec_id_updateBelief_neg`, `tendsto_firstOrder_pos`, `tendsto_firstOrder_neg`, `tendsto_firstOrder_weighted_pos`, `tendsto_firstOrder_weighted_neg` (`WassersteinExpansion.lean`) |
| Prop. 3.2 (L496–536): Second-order expansion | `tendsto_secondOrder_pos`, `tendsto_secondOrder_neg`, `tendsto_secondOrder_weighted_pos`, `tendsto_secondOrder_weighted_neg` (`SecondOrderExpansion.lean`) |
| Sec. 3 Eqs. (3.6)–(3.8) & Remark 3.3 (L559–591): Minimax, balanced strategies, PDE operators | `firstOrderForm_eq_minimax`, `IsBalancedAdv`, `balanced_firstOrder_vanishes`, `minimax_firstOrder_eq_zero`, `sup_firstOrderForm_pos_of_ne`, `pdeOperator`, `pdeUpperOperator`, `pdeOperator_le_pdeUpperOperator`, `lipschitz_pdeUpperOperator` (`WassersteinPDE.lean`) |
| Lemma 4.1 (L596–625): Linear lift of supersolutions | `IsSimplePDESupersolution`, `linearLiftFunctional`, `simple_supersolution_linear_lift` (`UpperBoundLift.lean`) |
| Remark 4.1 (L627–634): Non-lifting witness | `remark_nonlinear_pde_non_lift` (`UpperBoundLift.lean`) |
| Prop. 4.1 (L654–715): Asymptotic regret upper bound | `HasDerivativeGrowth`, `taylorErrorTerm`, `phi_step_taylor_decomp`, `abs_phi_step_taylor_sub_le`, `tendsto_sum_taylorErrorTerm_zero` (`TaylorRemainder.lean`); `supersolutionStrategy`, `supersolutionStrategy_regret_le`, `supersolutionStrategy_sup_regret_le`, `tendsto_supersolutionStrategy_upperBound`, `upperBound_of_simpleSupersolution`, `tendsto_upperBound_of_simpleSupersolution` (`UpperBound.lean`) |
| Example 4.1 (L719–743): $\sqrt{2 T \log K}$ upper bound | `heatMaxPotential`, `hasDerivAt_heatMaxPotential`, `heatMaxPotential_hessian_off_diag_neg`, `heatMaxPotential_hessian_diag_pos`, `heatMaxPotential_one_zero_zero_le_sqrt_two_log` (`GaussianHeatExtrema.lean`); `heatMaxPotential_isSimplePDESupersolution`, `example_upperBound_sqrt_two_log` (`UpperBoundExample.lean`) |
| Remark 4.2 (L745–769): Matrices $\Sigma, \tilde{\Sigma}$ & Wasserstein Hessian | `sigmaMat`, `sigmaTildeMat`, `sigmaMat_posSemidef`, `sigmaTildeMat_posSemidef`, `wassersteinHessian` (`WassersteinPDE.lean`) |
| Eq. (4.11) (in Remark 4.2, L757–764): HJB trace identity | `pdeGeneratorAt_eq_trace_wpde3` (`WassersteinPDE.lean`) |
| Lemma 5.1 (L773–784): Linear lift of balanced subsolutions | `IsSimplePDESubsolution`, `simple_subsolution_linear_lift` (`LowerBound.lean`) |
| Remark 5.1 (L787–789): Time-dependent open-loop balanced strategy | `subsolutionAdvStrategy` (`LowerBound.lean`) |
| Prop. 5.1 (L796–811): Asymptotic regret lower bound | `subsolutionAdvStrategy_regret_ge`, `subsolutionAdvStrategy_inf_regret_ge`, `tendsto_subsolutionAdvStrategy_lowerBound`, `lowerBound_of_simpleSubsolution`, `tendsto_lowerBound_of_simpleSubsolution` (`LowerBound.lean`) |
| Example 5.1 (L813–830): Orabona–Pál lower bound | `le_heatMaxPotential_quarter_zero_zero` (`GaussianHeatExtrema.lean`); `uniformAdv`, `uniformAdv_isBalanced`, `stepSecondMoment_uniformAdv`, `trace_mul_stepSecondMoment_uniformAdv`, `heatMaxPotential_quarter_isSimplePDESubsolution`, `example_lowerBound_orabona_pal` (`LowerBoundExample.lean`) |

## Formalization Notes

Four minor, repairable mathematical discrepancies identified in `BEZ_verification_sep1.tex`
(`arXiv:2209.01256v1`, 2022-09-02) during formalization, together with the explicit domain,
integrability, moment, and regularity hypotheses required by the formalization, are summarized
below. Each of the four discrepancies is witnessed by a compiling counterexample on genuine
carriers in [`Errata.lean`](Papers/arxiv_2209_01256/Errata.lean), proved under standard Lean
axioms, and repaired so that every downstream result in the paper is formalized in full:

1. Missing $0 < \hat{a}(\pm i)$ condition in Propositions 3.1 and 3.2
   (`erratum_zero_signal_prob_counterexample`).
2. Missing coordinate nonnegativity $\partial_{x^i}\phi \ge 0$ in Eq. (4.1) and Proposition 4.1
   (`erratum_upperbound_nonneg_grad_counterexample`).
3. Omitted signal-probability weights $\hat{a}(\pm i)$ in Remark 4.2 Eq. (4.10)
   (`erratum_remark42_missing_hatAdv_counterexample`), plus the outer-product notation typo in
   $\tilde{\Sigma}(i, a)$.
4. Extra row/column-$i$ entries in the uniform-adversary second-moment matrix formula of
   Example 5.1 (`erratum_example51_uniform_matrix_counterexample`); the trace identity
   $\mathrm{Tr}(H M(i, a^{\mathrm{unif}})) = \frac{1}{4}\mathrm{Tr}(H)$ and the resulting
   Orabona–Pál lower bound hold unchanged via the exact matrix
   $\frac{1}{4} e_{\{i\}^c} e_{\{i\}^c}^\top + \frac{1}{4}(I_K - e_i e_i^\top)$.
5. Explicit domain, integrability, moment, and regularity hypotheses across the DPP, linear
   lifting lemmas, derivative growth predicate, and asymptotic regret bounds.

### 1. Zero-probability signal conditioning in Propositions 3.1 and 3.2

- **Source location**: Propositions 3.1 and 3.2 (`BEZ_verification_sep1.tex:464–509`,
  `arXiv:2209.01256v1`).
- **Discrepancy**: Propositions 3.1 and 3.2 are stated for all $a \in \mathcal{P}(\{0, 1\}^K)$
  and $i \in [K]$ without assuming $\hat{a}(i) > 0$ (respectively $\hat{a}(-i) > 0$).
  Under the convention of Proposition 2.1 (`BEZ_verification_sep1.tex:323`) that
  $l(m, a, y) = \delta_{\mathbf{0}}$ whenever $\hat{a}(y) = 0$, the rescaled update
  $A^{a, m}_{y, \sqrt{T}}$ equals $\delta_{\mathbf{0}}$ for every $T$, so
  $\sqrt{T}(u(A^{a, m}_{y, \sqrt{T}}) - u(m))$ diverges to $\pm\infty$ whenever
  $u(\delta_{\mathbf{0}}) \neq u(m)$, whereas $\mathcal{V}_{a, y} = 0$.
- **Formalized counterexample**:
  `Papers.arxiv_2209_01256.erratum_zero_signal_prob_counterexample` (`Errata.lean`),
  with $K = 2$, $a = \delta_{\{0\}}$, $i = 0$, $u(\mu) = \int x^0\,d\mu(x)$, and
  $m_1 = \delta_{e_0}$: $\hat{a}(-0) = 0$ and $\mathcal{V}_{a, -0} = 0$, while
  $\sqrt{T}(u(A^{a, m_1}_{-0, \sqrt{T}}) - u(m_1)) = -\sqrt{T} \to -\infty$.
- **Repair**: The unscaled expansions are proved under the positivity hypothesis
  $0 < \hat{a}(i)$ or $0 < \hat{a}(-i)$ (`tendsto_firstOrder_pos`, `tendsto_firstOrder_neg`,
  `tendsto_secondOrder_pos`, `tendsto_secondOrder_neg`), and the unconditional
  $\hat{a}(\pm i)$-weighted expansions (`tendsto_firstOrder_weighted_pos`,
  `tendsto_firstOrder_weighted_neg`, `tendsto_secondOrder_weighted_pos`,
  `tendsto_secondOrder_weighted_neg`) are proved for all $a \in \mathcal{P}(\{0, 1\}^K)$,
  matching the exact weighted terms appearing in the DPP expansion (Eq. (3.5)).

### 2. Omission of coordinate nonnegativity $\partial_{x^i}\phi \ge 0$ in Eq. (4.1) and Proposition 4.1

- **Source location**: Eq. (4.1), Lemma 4.1, and Proposition 4.1
  (`BEZ_verification_sep1.tex:596–660`, `arXiv:2209.01256v1`).
- **Discrepancy**: The Euclidean supersolution system Eq. (4.1) imposes the PDE inequality,
  terminal condition $\phi(1, x) \ge \max_i x^i$, and shift equivariance
  $\phi(t, x + \lambda\mathbf{1}) = \phi(t, x) + \lambda$, which implies
  $\sum_{i=1}^K \partial_{x^i}\phi(t, x) = 1$, but omits $\partial_{x^i}\phi(t, x) \ge 0$.
  Without coordinate nonnegativity of the spatial gradient, the induced forecaster policy
  $\beta^*_n(m) = \int \partial_x\phi(t_n, x)\,d\widetilde{m}(x)$ (Eq. (4.3),
  `BEZ_verification_sep1.tex:646`) need not lie in $\mathcal{P}([K])$, and the final
  convex-combination inequality in the proof of Lemma 4.1 (`BEZ_verification_sep1.tex:621–623`)
  relies on $\Phi_i(t, m) \ge 0$.
- **Formalized counterexample**:
  `Papers.arxiv_2209_01256.erratum_upperbound_nonneg_grad_counterexample` (`Errata.lean`),
  with $K = 2$ and $\phi(t, x) = x^0 + (x^0 - x^1)^2 + \frac{1}{4} + 4(1 - t)$, which is
  $C^\infty$ and satisfies every stated hypothesis of Eq. (4.1) and Proposition 4.1
  (including `HasDerivativeGrowth φ 1`), yet has $\partial_{x^0}\phi(0, (0, 1)) = -1 < 0$.
- **Repair**: Add the coordinate nonnegativity condition
  $\forall t \in [0, 1),\, x \in \mathbb{R}^K,\, i \in [K],\, 0 \le \partial_{x^i}\phi(t, x)$
  to `IsSimplePDESupersolution` (`UpperBoundLift.lean`). This condition holds for the backward
  heat potential in Example 4.1 (`heatMaxPotential_fderiv_single_nonneg`,
  `heatMaxPotential_isSimplePDESupersolution`), and yields Lemma 4.1
  (`simple_supersolution_linear_lift`), Proposition 4.1 (`supersolutionStrategy_regret_le`,
  `supersolutionStrategy_sup_regret_le`, `tendsto_supersolutionStrategy_upperBound`,
  `upperBound_of_simpleSupersolution`, `tendsto_upperBound_of_simpleSupersolution`), and
  Example 4.1 (`example_upperBound_sqrt_two_log`).

### 3. Omitted signal-probability weights $\hat{a}(i)$ and $\hat{a}(-i)$ in Remark 4.2 Eq. (4.10)

- **Source location**: Remark 4.2, Eq. (4.10) (`BEZ_verification_sep1.tex:750–760`,
  `arXiv:2209.01256v1`).
- **Discrepancy**: Eq. (4.10) omits the weights $\hat{a}(i)$ and $\hat{a}(-i)$ multiplying
  the two second-order brackets, whereas both Eq. (3.8) (`BEZ_verification_sep1.tex:584–588`)
  and the HJB trace reformulation Eq. (4.11) (`BEZ_verification_sep1.tex:757–764`) include
  these weights. Without them, Eq. (4.10) disagrees with Eq. (4.11) and fails to be
  continuous as a signal probability approaches $0$. (Additionally, line 759 prints
  $e_{j^c}^\top e_{j^c}$ and $e_j^\top e_j$ in $\tilde{\Sigma}(i, a)$ where outer products
  $e_{j^c} e_{j^c}^\top$ and $e_j e_j^\top$ are required so $\tilde{\Sigma}(i, a)$ is a
  $K \times K$ PSD matrix.)
- **Formalized counterexample**:
  `Papers.arxiv_2209_01256.erratum_remark42_missing_hatAdv_counterexample` (`Errata.lean`),
  with $K = 2$, $i = 0$, $H_{xx} = 0$, $H_{mm} = I_2$, and
  $a_\varepsilon = (1 - \varepsilon)\delta_{\{0\}} + \varepsilon\delta_{\{1\}}$ for
  $\varepsilon \in (0, 1)$ (where $\hat{a}_\varepsilon(0) = 1 - \varepsilon > 0$ and
  $\hat{a}_\varepsilon(-0) = \varepsilon > 0$): the weighted generator equals $1/2$ (matching
  $a_0 = \delta_{\{0\}}$), while the unweighted expression in Eq. (4.10) equals $1 \neq 1/2$
  for every $\varepsilon \in (0, 1)$.
- **Repair**: Retain the signal weights $\hat{a}(i)$ and $\hat{a}(-i)$ in `pdeGeneratorAt` and
  `pdeUpperOperator` (`WassersteinPDE.lean`), and use outer products in `sigmaTildeMat`,
  recovering the exact HJB trace identity Eq. (4.11) (`pdeGeneratorAt_eq_trace_wpde3`) with
  positive semidefinite matrices $\Sigma(i, a)$ and $\tilde{\Sigma}(i, a)$
  (`sigmaMat_posSemidef`, `sigmaTildeMat_posSemidef`).

### 4. Uniform-adversary second-moment matrix formula in Example 5.1

- **Source location**: Example 5.1 (`BEZ_verification_sep1.tex:816`, `arXiv:2209.01256v1`).
- **Discrepancy**: For the uniform adversary $a_t(j) = 2^{-K}$ on $\{0, 1\}^K$, line 816
  writes
  $$\sum_{j} a_t(j)\bigl(\mathbf{1}_{i \in j} e_{j^c} e_{j^c}^\top + \mathbf{1}_{i \notin j} e_j e_j^\top\bigr) = \frac{1}{4} e_{[K]} e_{[K]}^\top + \frac{1}{4} I_K.$$
  Because every summand is supported on subsets not containing $i$, row $i$ and column $i$
  of the left-hand side vanish identically, whereas the right-hand side has $(i, i)$ entry
  $1/2$ and off-diagonal entries $1/4$ in row and column $i$.
- **Formalized counterexample**:
  `Papers.arxiv_2209_01256.erratum_example51_uniform_matrix_counterexample` (`Errata.lean`),
  showing for $K = 2$, $i = 0$ that the true matrix has $(0, 0)$ entry $0$ while the claimed
  matrix has $(0, 0)$ entry $1/2$.
- **Repair**: The exact second-moment matrix is
  $$\frac{1}{4} e_{\{i\}^c} e_{\{i\}^c}^\top + \frac{1}{4}\bigl(I_K - e_i e_i^\top\bigr),$$
  proved in `Papers.arxiv_2209_01256.stepSecondMoment_uniformAdv` (`LowerBoundExample.lean`). For
  any symmetric matrix $H$ satisfying $H \mathbf{1} = 0$ (in particular, the spatial Hessian of
  any shift-equivariant $\phi$), one has $e_{\{i\}^c}^\top H e_{\{i\}^c} = e_i^\top H e_i$,
  so $\mathrm{Tr}(H M(i, a^{\mathrm{unif}})) = \frac{1}{4} \mathrm{Tr}(H)$
  (`trace_mul_stepSecondMoment_uniformAdv`). Consequently, the heat equation
  $\partial_t\phi + \frac{1}{8}\Delta\phi = 0$ and the Orabona–Pál lower bound in Example 5.1
  hold as stated (`heatMaxPotential_quarter_isSimplePDESubsolution`,
  `example_lowerBound_orabona_pal`).

### 5. Explicit domain, integrability, moment, and regularity hypotheses

The formalization makes explicit the following standing domain, integrability, moment, and
regularity hypotheses left implicit in `BEZ_verification_sep1.tex` (`arXiv:2209.01256v1`) so
that all Lebesgue integrals, minimax infima, and Taylor remainder arguments avoid totalization
defaults:

- **Nonempty action space ($0 < K$)**: `valueFun_succ` and `valueGame_dpp` (`Basic.lean`),
  `rescaledValueFun_dpp` (`RescalingDPP.lean`), `simple_supersolution_linear_lift`
  (`UpperBoundLift.lean`), Proposition 4.1 (`UpperBound.lean`), Example 4.1
  (`UpperBoundExample.lean`), the infimum/minimax corollaries of Proposition 5.1 (`LowerBound.lean`),
  and Example 5.1 (`LowerBoundExample.lean`) assume `0 < K` (since `ForecasterDist K` is empty
  when $K = 0$), matching the standing convention $K \ge 2$ (`BEZ_verification_sep1.tex:205,245`).
- **DPP and regret integrability and rescaled time domain**: The regret/value path-sum,
  finite-horizon bound, and induction formulas (`regret_eq_sum_pathWeight`, `abs_regret_sub_le`,
  `bddAbove_regret`, `bddBelow_sup_regret`, `abs_valueFun_sub_le`, `regret_succ`), Theorem 2.1
  (`valueFun_succ`, `valueGame_dpp`, `Basic.lean`, `BEZ_verification_sep1.tex:355–362`), and the
  rescaled DPP (`rescaledValueFun_one`, `rescaledValueFun_dpp`, `RescalingDPP.lean`,
  `BEZ_verification_sep1.tex:407–423`) require `Integrable (maxCoord (K := K)) m` so that
  $\int \max_i x^i \, dm(x)$ and all shifted integrals are well-defined without Lebesgue
  totalization defaults; `rescaledValueFun_dpp` also requires `0 < T` and $s \in (0, 1]$.
- **Linear lifting regularity and quadratic growth (Lemmas 4.1 & 5.1)**:
  `simple_supersolution_linear_lift` (`UpperBoundLift.lean`, `BEZ_verification_sep1.tex:596–611`)
  and `simple_subsolution_linear_lift` (`LowerBound.lean`, `BEZ_verification_sep1.tex:773–784`)
  require quadratic-growth bounds on $\phi$, $\partial_x\phi$, $D^2_{xx}\phi$, and
  $\partial_t\phi$, together with `AEStronglyMeasurable` for $x \mapsto \partial_t\phi(t, x)$,
  matching the $\mathcal{C}^2(\mathcal{P}_2(\mathbb{R}^K))$ quadratic-growth convention of
  Definition 3.1 (`BEZ_verification_sep1.tex:447–453`).
- **Joint smoothness and continuity (`HasDerivativeGrowth`)**: `HasDerivativeGrowth`
  (`TaylorRemainder.lean`, `BEZ_verification_sep1.tex:656–658`) makes explicit joint
  continuity on $[0, 1] \times \mathbb{R}^K$ and joint $C^3$ regularity on
  $(-\varepsilon, 1) \times \mathbb{R}^K$, as required for the fundamental theorem of calculus
  and mixed-partial symmetry in the Taylor remainder bounds of Propositions 4.1 and 5.1.
- **Initial-belief moments in Propositions 4.1 and 5.1**: Proposition 4.1
  (`supersolutionStrategy_regret_le` and corollaries, `UpperBound.lean`,
  `BEZ_verification_sep1.tex:654–715`) assumes finite first moment
  `Integrable (fun x ↦ ‖x‖) m₀` (since coordinate nonnegativity and unit shift equivariance
  make $\phi(t, \cdot)$ $1$-Lipschitz), while Proposition 5.1 (`subsolutionAdvStrategy_regret_ge`
  and corollaries, `LowerBound.lean`, `BEZ_verification_sep1.tex:796–811`) assumes finite third
  moment `Integrable (fun x ↦ ‖x‖ ^ 3) m₀` (since a general subsolution satisfying
  `HasDerivativeGrowth` without gradient nonnegativity can grow cubically in $x$). In both
  Examples 4.1 and 5.1, $m_0 = \delta_0$ satisfies all moment hypotheses.

## Source & Attribution

- **Title**: *A PDE approach for regret bounds under partial monitoring*
- **Author(s)**: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang
- **Copyright**: Copyright © 2022 Erhan Bayraktar, Ibrahim Ekren, Xin Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.01256 (`arXiv:2209.01256`, `arXiv:2209.01256v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

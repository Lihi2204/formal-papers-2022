# Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with Parameter Convergence

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2210.12812v2` verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero
open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with Parameter Convergence*
- **Author(s)**: Sarath Pattathil, Kaiqing Zhang, Asuman Ozdaglar
- **Copyright**: Copyright © 2022 Sarath Pattathil, Kaiqing Zhang, Asuman Ozdaglar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12812 (`arXiv:2210.12812v2`, 2022-10-23; arXiv math.OC)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, algorithm, lemma, proposition, theorem, and corollary in the compiled manuscript
(`main.tex` through `\end{document}`) is formalized inside `namespace Papers.arxiv_2210_12812`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), built on shared
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`ProbabilityTheory.gibbsWeight`,
`ProbabilityTheory.IsProbDist`, `InformationTheory.discreteKLDiv`, `GameTheory.regMatrixPayoff`,
`GameTheory.IsMonotoneOperatorOn`, `GameTheory.IsNashEquilibriumOn`, and
`ProbabilityTheory.mgRegPolicyValue` / `ProbabilityTheory.mgOptimalValue`). Empirical simulation
plots in Section 7 (`Simulations.tex`) and Appendix C.4 contain no additional mathematical
theorems. Statement discrepancies repaired during formalization, together with machine-checked
counterexamples, are documented in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2210_12812/Errata.lean).

## Module Overview

- [`Defs.lean`](Papers/arxiv_2210_12812/Defs.lean): Softmax policies via `ProbabilityTheory.gibbsWeight 1`, Shannon entropy
  and $\ell^1$ strong convexity, discrete Pinsker inequality via `TauCeti`, entropy-regularized
  matrix-game saddle characterization, and discrete Lyapunov contraction lemmas.
- [`Background.lean`](Papers/arxiv_2210_12812/Background.lean): Section 2 and Appendix A — parameterized matrix games,
  nonconvexity-nonconcavity (`lemma_ncnc`), Fisher information matrix and Fréchet gradient
  derivation of vanilla NPG, MWU equivalence, and parameter non-convergence (`lemma_pitfall_NPG`).
- [`TabularMatrixMWU.lean`](Papers/arxiv_2210_12812/TabularMatrixMWU.lean): Section 3.1 and Appendix B.1 — modified
  symmetric NPG, mirror-descent three-point and strong-monotonicity identities (`lemma_MWU_a`,
  `lemma_MWU_b`), interior simplex invariance (`lemma_MWU_c`, `lemma_MWU_c_main`), and last-iterate
  linear policy and parameter convergence (`thm_Policy_conv_MWU`, `thm_Para_conv_MWU_frob`,
  `thm_Para_conv_MWU_linf`, `thm_con_MWU`).
- [`TabularMatrixONPG.lean`](Papers/arxiv_2210_12812/TabularMatrixONPG.lean): Section 3.2 and Appendix B.2 — Algorithm 1
  (Optimistic NPG), OMWU equivalence, last-iterate KL convergence (`lemma_distribution_con_cen`),
  last-iterate parameter convergence (`thm_param_con_frob`, `thm_param_con_dim`,
  `thm_param_con_linf`), and unregularized $\epsilon$-Nash equilibrium reduction
  (`cor_tab_matrix_connect_unreg`).
- [`FunctionApproxMatrix.lean`](Papers/arxiv_2210_12812/FunctionApproxMatrix.lean): Section 4 and Appendix C — full-rank
  feature matrices $\Phi = [M \mid 0]$, realizable policy polytope $\tilde{\Delta}$
  (`lemma_char_func_approx_range`), orthogonal projection matrix $\Psi$ and in-class Nash
  characterization (`thm_Nash_char_func_approx`), Algorithm 2, linear KL and parameter convergence
  (`prop_algo_lin_func_approx_kl`, `prop_algo_lin_func_approx_frob`,
  `prop_algo_lin_func_approx_linf`), and unregularized $\epsilon$-in-class NE corollary
  (`cor_fa_matrix_connect_unreg`).
- [`MonotoneGamesCore.lean`](Papers/arxiv_2210_12812/MonotoneGamesCore.lean): Section 5 and Appendices D.1–D.3 — $N$-player
  smooth monotone games, existence and softmax characterization of regularized Nash equilibria
  (`lemma_optimal_solution_N_player`), Algorithm 3 (`alg:ogda_monotone`), mirror-step lemmas
  (`lemma_1_monotone_mirror_step`, `monotone_common_1`, `monotone_common_2`), and last-iterate
  policy and parameter convergence (`thm_eg_og_conv_mono`).
- [`MonotoneGamesExt.lean`](Papers/arxiv_2210_12812/MonotoneGamesExt.lean): Section 5 Corollary and Appendices D.4–D.7 —
  unregularized $\epsilon$-NE guarantee (`cor_small_tau_N_player`), Proximal Point NPG
  (`prop_pp_conv_mono`), Extragradient NPG (`thm_eg_conv_mono`), and log-linear function
  approximation for monotone games (`lemma_func_approx_monotone`, `cor_fa_ogda_monotone_conv`,
  `cor_fa_small_tau_N_player`).
- [`MarkovGamesCore.lean`](Papers/arxiv_2210_12812/MarkovGamesCore.lean): Section 6 and Appendix E — two-player zero-sum
  discounted Markov games bridged to `PaperLib.Probability.MarkovGame.Basic`, policy evaluation
  and soft Bellman optimality, parameterized $\epsilon$-in-class NE (`IsParamEpsNashMG`,
  `IsFAInClassEpsNashMG`), equilibrium existence and uniqueness (`lemma_exist_para_NE`,
  `lemma_exist_para_NE_FA`), and $Q$-smoothness (`lemma_smooth_wrtQ_l1`, `lemma_smooth_wrtQ_l2`,
  `lemma_smooth_wrtQ_FA`, `l2NormSq_mgMatrixOpt_sub_le`, `l2NormSq_onpgFALimit_sub_le`).
- [`MarkovGamesConv.lean`](Papers/arxiv_2210_12812/MarkovGamesConv.lean): Section 6.1 and Appendix E — two-timescale
  Optimistic NPG for tabular Markov games (`alg:markov_game`), half-width inner-loop convergence
  bridge, $Q$-value and last-iterate parameter convergence (`thm_Markov_game_convergence`), and
  unregularized $\epsilon$-NE reduction (`cor_MG_relation_unreg`).
- [`MarkovGamesFABridge.lean`](Papers/arxiv_2210_12812/MarkovGamesFABridge.lean): Appendix E.2 — heterogeneous action-space
  value bounds, shifted half-width stepsize admissibility, uniform inner-loop FA ONPG convergence
  (`fa_inner_value_and_param_uniform_bound`, `fa_inner_value_and_param_uniform_bound_gen`), and
  uniform-policy collapse when active action sets are empty.
- [`MarkovGamesFAConv.lean`](Papers/arxiv_2210_12812/MarkovGamesFAConv.lean): Appendix E.2 (uniform active/redundant
  action splits) — heterogeneous-action optimal value/Q bounds (`mgFAOptValue_mem_Icc_het`),
  two-timescale FA ONPG (`faMGONPGIter`), parameter error decomposition
  (`thm_Markov_game_convergence_func_decomp`), uniform-split convergence
  (`thm_Markov_game_convergence_func_uniform`), and unregularized corollary
  (`cor_MG_relation_unreg_func_uniform`).
- [`MarkovGamesFAHetBridge.lean`](Papers/arxiv_2210_12812/MarkovGamesFAHetBridge.lean): Appendix E.2 — equivalence
  transport (`splitVec`, `unsplitVec`, `splitMat`, `unsplitMat`) to state-varying active/redundant
  action splits `D₁ s ⊕ R₁ s`, `D₂ s ⊕ R₂ s` and generalized `ℓ²` FA sensitivity
  (`l2NormSq_onpgFALimit_sub_le_gen`).
- [`MarkovGamesFAHetCore.lean`](Papers/arxiv_2210_12812/MarkovGamesFAHetCore.lean): Appendix E.2 — state-varying
  log-linear policies (`hetPolicyG`, `hetPolicyH`), constrained simplices (`tildeDeltaHet`),
  projected stage matrices (`hetFAProjQ`), and soft Bellman optimality (`mgFAHetBellmanOp`,
  `mgFAHetOptValue`, `mgFAHetOptQ`).
- [`MarkovGamesFAHetNash.lean`](Papers/arxiv_2210_12812/MarkovGamesFAHetNash.lean): Appendix E.2 — regularized and
  unregularized parameterized in-class Nash equilibrium definitions (`IsFAHetInClassEpsNashMG`),
  existence and policy-space uniqueness (`lemma_exist_para_NE_FA_het`), and canonical bridge to
  `ProbabilityTheory.mgOptimalValue` (`mgFAHetOptValue_eq_mgOptimalValue_of_const`).
- [`MarkovGamesFAHetAlgo.lean`](Papers/arxiv_2210_12812/MarkovGamesFAHetAlgo.lean): Appendix E.2 — Algorithm 7
  (`alg:markov_game_func`, `faHetMGONPGIter`) restricting inner FA ONPG updates to active states
  (`faHetActiveCount`), inductive $Q$-box contraction (`faHetMGONPG_Q_bound_and_err`), and
  state-varying parameter error decomposition (`faHetMGONPG_param_decomp`).
- [`MarkovGamesFAHetConv.lean`](Papers/arxiv_2210_12812/MarkovGamesFAHetConv.lean): Appendix E.2 — full state-varying
  convergence theorem (`thm_Markov_game_convergence_func`) scaling with active-state count $D$,
  feature left-inverse constant $F$, and $1/\tau^2$ sensitivity, plus unregularized $\epsilon$-in-class
  NE corollary (`cor_MG_relation_unreg_func`).
- [`MarkovGamesFAHetRecovery.lean`](Papers/arxiv_2210_12812/MarkovGamesFAHetRecovery.lean): Appendix E.2 Remark — exact
  tabular specialization of `thm_Markov_game_convergence_func` and `cor_MG_relation_unreg_func`
  (`thm_Markov_game_convergence_func_tabular`, `cor_MG_relation_unreg_func_tabular`) and joint
  active/inactive non-vacuity witness (`nonvacuous_markov_game_fa_conv`).
- [`Errata.lean`](Papers/arxiv_2210_12812/Errata.lean): Machine-checked counterexamples for every item in
  [Formalization Notes](#formalization-notes) together with joint non-vacuity witnesses across all game classes.

## Formalization Notes

This section records statement discrepancies and algebraic normalizations observed while
formalizing the compiled LaTeX source of Sarath Pattathil, Kaiqing Zhang, and Asuman Ozdaglar,
*Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with Parameter
Convergence* (`arXiv:2210.12812v2`, 2022-10-23). Each item cites the exact compiled source
location and links to a compiling machine-checked witness in
[`Papers/arxiv_2210_12812/Errata.lean`](Papers/arxiv_2210_12812/Errata.lean).

1. **Midpoint softmax calculation in the proof of Lemma 2.2
   (`NPG_background.tex` line 49, `arXiv:2210.12812v2`)**:
   For $\theta_1 = (0, 0)$ and $\theta_2 = (\log 4, \log 9)$, the proof states
   $g_{(\theta_1 + \theta_2)/2} = (1/3, 2/3)$, whereas $(\theta_1 + \theta_2)/2 = (\log 2, \log 3)$
   gives $g_{(\theta_1 + \theta_2)/2} = (2/5, 3/5)$ (`erratum_ncnc_midpoint_softmax`). At
   $(2/5, 3/5)$ the unregularized ($\tau = 0$) nonconvexity and nonconcavity inequalities still
   hold, while $-\tau \mathcal{H}(g_\theta)$ satisfies midpoint convexity at that specific pair;
   Lemma 2.2 (`lemma_ncnc` in `Background.lean`) proves nonconvexity-nonconcavity for all
   $\tau \ge 0$ using $\theta_1 = (0, \log 4)$ and $\theta_2 = (0, \log 16)$ for the regularized
   case.

2. **Sign of the partition-function term in the vanilla NPG $\nu$-update (Eq. (2.6),
   `Formulation.tex` line 74, `arXiv:2210.12812v2`)**:
   Substituting $\log h_{\nu_t}(b) = \nu_t(b) - \log \sum_{b'} e^{\nu_t(b')}$ into the ascent step
   $\nu_{t+1} = \nu_t + \eta F_\nu^\dagger(\nu_t) \nabla_\nu f_\tau(\theta_t, \nu_t)
   = \nu_t + \eta (Q^\top g_{\theta_t} - \tau (\mathbf{1} + \log h_{\nu_t}))$ yields
   $+\eta \tau (\log \sum_{b'} e^{\nu_t(b')} - 1)$ rather than the printed
   $-\eta \tau (\log \sum_{b'} e^{\nu_t(b')} - 1)$ (`erratum_vanilla_npg_nu_sign`). Using the
   derived plus sign (`vanillaNPGStepNu` in `Background.lean`) preserves exact equivalence to
   regularized multiplicative weights in policy space (`softmax_vanillaNPGStepNu_eq_mwu`), and
   Lemma 2.3 (`lemma_pitfall_NPG`) holds with $|\mathcal{B}| = 1$ under either sign.

3. **Sign of the entropy gradient in Appendix B.1 (Lemma B.2, Lemma B.3;
   `Appendix.tex` lines 100–115, `arXiv:2210.12812v2`)**:
   `Formulation.tex` line 61 defines Shannon entropy as
   $\mathcal{H}(\pi) = -\sum_a \pi(a) \log \pi(a) \ge 0$, so the convex regularizer in
   $g^\top Q h - \tau \mathcal{H}(g) + \tau \mathcal{H}(h)$ is $-\mathcal{H}$ with gradient
   $\nabla(-\mathcal{H})(p) = \mathbf{1} + \log p$. Writing $M z + \tau \nabla \mathcal{H}(z)$
   with literally $\nabla \mathcal{H}(p) = -(\mathbf{1} + \log p)$ reverses the sign of the KL
   three-point and strong-monotonicity terms (`erratum_mwu_entropy_grad_sign`). Defining
   `regGameOperator` with `negEntropyGrad` ($\nabla(-\mathcal{H})$) makes `lemma_MWU_a`,
   `lemma_MWU_b`, and `thm_Policy_conv_MWU` (`TabularMatrixMWU.lean`) hold as intended.

4. **Matrix norm in the $\ell^2$ parameter bounds of Theorem B.6 and Theorem 3.4
   (`Appendix.tex` lines 239 and 414, `arXiv:2210.12812v2`)**:
   With $\|Q\|_\infty = \max_{a,b} |Q_{a,b}|$ (per the paper's notation paragraph,
   `Introduction.tex` line 74), the inequality
   $\|Q (h^\star - h)\|_2^2 \le \|Q\|_\infty^2 \|h^\star - h\|_1^2$ omits an action-space
   dimension factor (`erratum_l2_maxNorm_missing_dim`). In `TabularMatrixMWU.lean` and
   `TabularMatrixONPG.lean`, we formalize both the repaired $\ell^2$ bounds using $\|Q\|_F^2$ or
   $\max(|A|, |B|)\,\|Q\|_\infty^2$ (`thm_Para_conv_MWU_frob`, `thm_Para_conv_MWU_card_maxNorm`,
   `thm_param_con_frob`, `thm_param_con_dim`) and the exact dimension-free $\ell^\infty$ parameter
   bounds (`thm_Para_conv_MWU_linf`, `thm_param_con_linf`).

5. **Feature-matrix left-inverse scaling in Proposition 4.6
   (`FA_Matrix.tex` lines 166–173 and `Appendix.tex` lines 593–627, `arXiv:2210.12812v2`)**:
   Under Assumption 4.1 ($\Phi = [M \mid 0]$ with invertible $M$), rescaling $M \mapsto c M$
   ($c > 0$) leaves the initial policies and KL trajectory invariant while scaling
   $\|\theta_t - \theta^\star\|_2^2$ by $c^{-2}$, so the parameter convergence constant $C$ cannot
   be independent of $M^{-1}$ (`erratum_fa_matrix_missing_feature_scale`). In
   `FunctionApproxMatrix.lean`, `prop_algo_lin_func_approx_frob` and
   `prop_algo_lin_func_approx_linf` include the exact left-inverse operator norm of
   $[(M^\top)^{-1} \mid 0]\,\tilde{P}\,Q$ (and similarly `cor_fa_ogda_monotone_conv` in
   `MonotoneGamesExt.lean`, `thm_Markov_game_convergence_func_uniform` in `MarkovGamesFAConv.lean`,
   and `thm_Markov_game_convergence_func` in `MarkovGamesFAHetConv.lean`).

6. **Initial-iterate index in $V_0$ of Theorem 5.3, Theorem D.6, and Theorem D.7
   (`General_Monotone.tex` line 133; `Appendix.tex` lines 1040 and 1187, `arXiv:2210.12812v2`)**:
   The Lyapunov constant is printed as $V_0 = \|\theta^t - \theta^\star\|^2 + \frac{2NC}{\eta\tau}$
   with superscript $t$ instead of $0$, which fails for $t \ge 2$ even when $F \equiv 0$
   (`erratum_monotone_V0_theta_t_typo`). All three theorems (`thm_eg_og_conv_mono`,
   `prop_pp_conv_mono`, `thm_eg_conv_mono`) are proved with initial parameter distance
   $\|\theta^0 - \theta^\star\|^2$, matching the proofs in `Appendix.tex` lines 969, 1148, and 1241.

7. **Unregularized ($\tau = 0$) boundary equilibria under softmax parameterization
   (Lemma 6.2, `Markov.tex` line 143; Lemma D.8, `Appendix.tex` line 1265; and the
   function-approximation existence lemma in Appendix E.2, `Appendix.tex` line 1780,
   `arXiv:2210.12812v2`)**:
   Because `softmax θ` is strictly positive in every coordinate for all $\theta \in \mathbb{R}^d$,
   an unregularized ($\tau = 0$) game whose unique equilibrium lies on the boundary of the simplex
   has no exact ($\epsilon = 0$) finite-parameter equilibrium (`erratum_unreg_boundary_no_finite_param_NE`).
   We formalize exact finite-parameter equilibrium existence and policy uniqueness for all $\tau > 0$
   (`lemma_exist_para_NE`, `lemma_exist_para_NE_FA`, `lemma_func_approx_monotone`), exact
   policy-space equilibrium existence for all $\tau \ge 0$ (`isPolicyNashMG_mgOptPolicy`,
   `isFAPolicyNashMG_mgFAOptPolicy`, `exists_faPolicySpaceNE_unreg`), and finite-parameter
   $\epsilon$-in-class Nash equilibrium existence for every $\epsilon > 0$ at $\tau = 0$
   (`lemma_exist_para_eps_NE_zero`, `lemma_exist_para_eps_NE_FA_zero`).

8. **Inequality direction in Definition 6.1 (`Markov.tex` line 119, `arXiv:2210.12812v2`)**:
   Definition 6.1 writes
   $V^{\tilde{\theta}, \nu}(s) - \epsilon \ge V^{\tilde{\theta}, \tilde{\nu}}(s) \ge
   V^{\theta, \tilde{\nu}}(s) + \epsilon$, which is unsatisfiable for every $\epsilon > 0$ upon
   substituting $\nu = \tilde{\nu}$ (`erratum_markov_def_para_eps_NE_unsat`), and reverses the
   minimax convention $V^{g, h^\star}(s) \ge V^{g^\star, h^\star}(s) \ge V^{g^\star, h}(s)$ of
   Player 1 minimizing and Player 2 maximizing (`Markov.tex` line 24 and Definition 4.3). In
   `MarkovGamesCore.lean`, `IsParamEpsNashMG` and `IsFAInClassEpsNashMG` use the repaired
   inequalities $V^{\tilde{\theta}, \nu}(s) - \epsilon \le V^{\tilde{\theta}, \tilde{\nu}}(s) \le
   V^{\theta, \tilde{\nu}}(s) + \epsilon$.

9. **Exponent of $1/\tau$ in the Markov-game equilibrium parameter sensitivity bound
   (`Appendix.tex` lines 1470–1474 and Theorem 6.3 / Theorem E.4, `arXiv:2210.12812v2`)**:
   Since $\theta^\star_Q = -Q h^\star_Q / \tau$, squaring $\|\theta^\star_{Q_1} - \theta^\star_{Q_2}\|_2$
   produces an outer prefactor of $1/\tau^2$ (and $1/\tau^4$ on the $\|Q^\star\|_F^2$ term via the
   $O(1/\tau)$-Lipschitz saddle sensitivity of Lemma E.2), rather than the printed $1/\tau$
   (`erratum_markov_param_sensitivity_tau_sq`). In `MarkovGamesCore.lean`, `MarkovGamesConv.lean`,
   `MarkovGamesFAConv.lean`, and `MarkovGamesFAHetConv.lean`, `l2NormSq_mgMatrixOpt_sub_le`,
   `l2NormSq_onpgFALimit_sub_le`, `thm_Markov_game_convergence`,
   `thm_Markov_game_convergence_func_uniform`, and `thm_Markov_game_convergence_func` establish
   the repaired $1/\tau^2$ sensitivity and resulting logarithmic outer-loop complexity.

10. **Lipschitzness step in Corollary 5.5 and Corollary D.9 (`Appendix.tex` lines 992–994 and
    1272–1282, `arXiv:2210.12812v2`)**:
    In `Appendix.tex` lines 992–994, the proof states that $f_i^\tau(g) = f_i(g) - \tau \mathcal{H}(g_i)$
    is Lipschitz on $\Delta^N$ because it is continuous on a compact domain. However, Shannon
    entropy is not globally Lipschitz near the boundary of $\Delta$, and Assumption 5.1
    (`General_Monotone.tex` lines 16–24) only constrains the partial gradients
    $F_i = \nabla_{g_i} f_i$ (`IsPseudoGradientOn`), which does not imply Lipschitzness of $f_i$
    (`erratum_monotone_entropy_not_lipschitz`). `MonotoneGamesCore.lean`
    (`unilateral_gap_le_of_regNE_of_smooth`) and `MonotoneGamesExt.lean` (`cor_small_tau_N_player`,
    `cor_fa_small_tau_N_player`) bypass both gaps via a cross-player difference and mean-value
    decomposition using solely Assumption 5.1 (yielding the explicit pseudo-gradient bound
    `monotoneGradBound F L` in place of any unstated cost-Lipschitz hypothesis, while
    `unilateral_gap_le_of_regNE` in `MonotoneGamesExt.lean` also records the bound under an
    explicit `IsLipschitzCosts` assumption).

11. **Cost/reward and entropy sign normalization in Markov games (`Markov.tex` lines 24, 52, 173,
    182, 189, 249 and `Appendix.tex` lines 1602, 1684, 1727, 1741–1767, `arXiv:2210.12812v2`)**:
    Section 6 and Appendix E mix opposite sign conventions across equations: `Markov.tex` line 24
    describes $r$ as a reward of Player 1 while stating that Player 1 minimizes and Player 2
    maximizes ($V_\tau^\star = \min_\theta \max_\nu V_\tau^{\theta,\nu}$, `Markov.tex` line 182),
    `Markov.tex` line 52 prints the reversed inequality $V^{g, h^\star}(s) \le V^{g^\star, h^\star}(s) \le V^{g^\star, h}(s)$,
    Eq. (6.4) (`Markov.tex` line 173) writes $r_t - \tau \log g_\theta + \tau \log h_\nu$ (whose
    expectation $g^\top r h + \tau \mathcal{H}(g) - \tau \mathcal{H}(h)$ flips the entropy signs
    relative to $x^\top Q y - \tau \mathcal{H}(x) + \tau \mathcal{H}(y)$ in Eq. (2.4) and
    `Appendix.tex` line 1334), Eq. (6.6) (`Markov.tex` line 189) sets
    $f_\tau := -g^\top Q h - \tau \mathcal{H}(g) + \tau \mathcal{H}(h)$ while `Markov.tex` line 249
    updates $Q_{t+1} = r + \gamma \mathbb{E}[f_\tau]$ vs. $r + \gamma \mathbb{E}[-f_\tau]$ in
    `Appendix.tex` lines 1602 and 1684, and `Appendix.tex` lines 1727 and 1741–1767 switch to
    $\max_{\theta_s}\min_{\nu_s}$ with $V^{\theta^\star, \nu} \ge V^\star \ge V^{\theta, \nu^\star}$
    (`erratum_markov_sign_inconsistency`). Consistent with Eq. (2.4), `Markov.tex` lines 24 and 182,
    and `Appendix.tex` lines 1321, 1334, 1454–1455, and 1657, `MarkovGamesCore.lean`
    (`ZeroSumMarkovGame`, `mgValue`, `mgBellmanOp`, `mgOptPolicy_saddle`, `IsParamEpsNashMG`) and
    all downstream Markov-game modules adopt the uniform min–max cost convention ($r$ as stage
    cost paid by Player 1 to Player 2, $f_\tau(Q; g, h) = g^\top Q h - \tau \mathcal{H}(g) + \tau \mathcal{H}(h)$,
    and $V_\tau^{g, h}$ with stage integrand $r_t + \tau \log g - \tau \log h$).

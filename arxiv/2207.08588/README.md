# Formalization of `arXiv:2207.08588v1` (Koc & Le-Ngoc, 2022)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Asil Koc and Tho Le-Ngoc, *Nature-Inspired Intelligent $\alpha$-Fair Hybrid
Precoding in Multiuser Massive Multiple-Input Multiple-Output Systems* (`arXiv:2207.08588v1`), in
Lean 4 (`Papers.arxiv_2207_08588`) using canonical `Mathlib` and `PaperLib` carriers, proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified in Asil Koc and Tho Le-Ngoc,
*Nature-Inspired Intelligent $\alpha$-Fair Hybrid Precoding in Multiuser Massive Multiple-Input
Multiple-Output Systems* (`arXiv:2207.08588v1`), together with compiling Lean 4 counterexamples on
the paper's full domain assumptions and proved amended statements in `Papers.arxiv_2207_08588`.

### 1. Section III, item (iii): Raw $\alpha \to \infty$ sum-utility limit vs. max-min certainty equivalent

- **Compiled claim (`arXiv:2207.08588v1`, Section III item (iii))**:
  $$\max \left[\lim_{\alpha \to \infty} \sum_{k=1}^{K} \frac{R_k^{1-\alpha}}{1-\alpha}\right] = \max \left[\min_k R_k\right].$$
- **Note**:
  For any fixed strictly positive rate vector $R \in \mathbb{R}_{>0}^K$ with $\min_k R_k \ge 1$,
  each term $R_k^{1-\alpha}/(1-\alpha)$ converges to $0$ as $\alpha \to \infty$ (while if some
  $R_k \in (0, 1)$, the raw sum diverges to $-\infty$). Consequently, the raw unnormalized limit on
  the left-hand side does not equal $\min_k R_k$ (and after taking $\lim_{\alpha \to \infty}$
  inside $\max$, every profile with all $R_k \ge 1$ collapses to $0$).
- **Compiling counterexample**:
  In `Papers/arxiv_2207_08588/AlphaFairnessLimits.lean`, `alphaUtilityReal_sum_two_three_tendsto_zero`
  and `exists_feasibleHP_hpAlphaFairObj_tendsto_zero_and_min_rate_two` construct an explicit
  `M = N_RF = K = 2` system with constant-modulus RF matrix `F`, noise variance `σ^2 = 1`, power
  budget `P_T = 5`, `IsFeasibleHP 5 F B`, and achieved UE rates `ueRate h F B 1 = ![2, 3]`, proving
  `Tendsto (fun α ↦ (hpAlphaFairObj α h F B 1).toReal) atTop (𝓝 0)` while `min_k R_k = 2`.
- **Proved repair**:
  Two mathematically valid max-min formulations are proved in
  `Papers/arxiv_2207_08588/AlphaFairnessLimits.lean`:
  1. `tendsto_rpow_sum_rpow_atTop`: the certainty-equivalent $L^{1-\alpha}$ mean
     $(\sum_{k=1}^K R_k^{1-\alpha})^{1/(1-\alpha)}$ converges to $\min_k R_k$ as $\alpha \to \infty$
     whenever all $R_k > 0$.
  2. `tendsto_min_rate_of_isMaxOn_alphaFairness` and
     `tendsto_min_ueRate_of_isMaxOn_hpAlphaFairObj`: for $\alpha$-fair maximizers `(F*(α), B*(α))`
     over `IsFeasibleHP P_T`, the minimum achieved rate $\min_k R_k(F^*(\alpha), B^*(\alpha))$
     converges as $\alpha \to \infty$ to $\sup_{(F,B) \in \mathcal{F}} \min_k R_k(F, B)$.

### 2. Section IV.A, Eq. (15): Unnormalized inter-group interference limit when one directional-cosine coordinate coincides

- **Compiled claim (`arXiv:2207.08588v1`, Section IV.A, Eq. (15))**:
  For quantized angle-pairs $(\hat{\lambda}_{m_g}^x, \hat{\lambda}_{n_g}^y)$ selected by
  Eq. (14),
  $$\lim_{M \to \infty} \mathbf{\Phi}_t \mathbf{e}(\hat{\lambda}_{m_g}^x, \hat{\lambda}_{n_g}^y) = \mathbf{0}, \quad \forall t \ne g.$$
- **Note**:
  By the Kronecker factorization of the 3D URA vector (`phaseResponseVec_dot_steeringVec_eq`), each
  entry $\boldsymbol{\phi}(\gamma_x, \gamma_y)^T \mathbf{e}(\lambda_x, \lambda_y)$ factors as
  $M^{-1/2} \big(\sum_{m=0}^{M_x-1} e^{-j 2\pi d m (\gamma_x - \lambda_x)}\big)
  \big(\sum_{n=0}^{M_y-1} e^{-j 2\pi d n (\gamma_y - \lambda_y)}\big)$.
  Disjointness of 2D AoD supports $\mathcal{A}_t \cap \mathcal{A}_g = \emptyset$ prevents
  $(\gamma_x, \gamma_y)$ and $(\lambda_x, \lambda_y)$ from coinciding in *both* coordinates modulo $2$,
  but allows a single coordinate to coincide (for instance $\gamma_x = \lambda_x \pmod 2$ with
  $\gamma_y \ne \lambda_y \pmod 2$). When $M_x = M_y$, the coherent factor $M_x$ in the matching
  coordinate cancels $M^{-1/2} = 1/M_x$ rather than decaying as $O(M^{-1/2})$, leaving a nonzero
  oscillating remainder bounded away from $0$.
- **Compiling counterexample**:
  In `Papers/arxiv_2207_08588/AnalogBeamformer.lean`,
  `exists_phaseResponseVec_dot_steeringVec_norm_eq_one` and
  `exists_quantized_phaseResponseVec_dot_steeringVec_norm_eq_one` verify that on every odd square
  URA `M_x = M_y = 2k + 1` (`d = 1/2`), the exact AoD pair
  `(dirCosX (π/2) (π/2), dirCosY (π/2) (π/2)) = (0, 1)` and exact quantized grid pair
  `(quantAngle M idx, quantAngle M idx) = (0, 0)` satisfy
  `‖phaseResponseVec M M (1/2) 0 1 ⬝ᵥ steeringVec M M (1/2) 0 0‖ = 1` for all `k : ℕ`, failing to
  converge to `0` as `k → ∞`.
- **Proved repair**:
  Two sharp forms are proved in `Papers/arxiv_2207_08588/AnalogBeamformer.lean`:
  1. `tendsto_phaseResponseVec_dot_steeringVec_zero` and
     `tendsto_phaseMatrix_mulVec_steeringVec_zero`: without normalizing $\mathbf{\Phi}_t$, the limit
     is $0$ when both $x$- and $y$-directional cosine differences stay bounded away from $2\mathbb{Z}$
     and both $M_x, M_y \to \infty$.
  2. `tendsto_inv_sqrt_mul_phaseResponseVec_dot_steeringVec_zero`: with the $M^{-1/2}$ normalization
     (corresponding to unit-norm steering vectors), separation in *at least one* coordinate
     ($\gamma_x - \lambda_x \notin 2\mathbb{Z}$ or $\gamma_y - \lambda_y \notin 2\mathbb{Z}$)
     combined with growth of that axis ($M_x \to \infty$ or $M_y \to \infty$) suffices for
     convergence to $0$.

### 3. Appendix A (Eqs. (38)–(47)): Gradient cross-term factoring, chain-rule factor inversion, and non-convex Lagrangian duality

- **Compiled claim (`arXiv:2207.08588v1`, Appendix A)**:
  In Eq. (41), the proof differentiates
  $\mathcal{L}_1 = \sum_{u=1}^K \log_2(1 + \mathrm{SINR}_u)^{1-\alpha}$ and writes
  $$\frac{\partial \mathcal{L}_1}{\partial \mathbf{b}_k} =
    \left[\frac{2}{\chi_k} \log_2(1 + \mathrm{SINR}_k)^{-\alpha}
      + \sum_{u \ne k}^K \frac{2 \times \mathrm{SINR}_u}{\chi_u}
        \log_2(1 + \mathrm{SINR}_u)^{-\alpha}\right] \mathbf{A}_k \mathbf{b}_k,$$
  defining $\chi_k = \frac{1-\alpha}{\ln(2)(\|\mathbf{h}_k^T \mathbf{F}\mathbf{B}\|^2 + \sigma_n^2)}$.
  Additionally: (a) lines 1993–2025 assert strong duality via $\min_{\mathbf{b}_1,\dots,\mathbf{b}_K}
  \mathcal{L} = -\bar{\beta}_0 P_T + \sum_k \bar{\beta}_k = 0$ for the non-convex problem
  Eq. (17) with positive $\bar{\beta}_k$ multiplier signs on
  $1 - |\mathbf{h}_k^T\mathbf{F}\mathbf{b}_k|^2/(\mu_k\sigma_n^2) +
  \sum_{u\ne k}|\mathbf{h}_k^T\mathbf{F}\mathbf{b}_u|^2/\sigma_n^2$; (b) the factor $1/\chi_k$
  inverts the actual chain-rule factor $(1 - \alpha) / (\ln(2)(\|\mathbf{h}_k^T\mathbf{F}\mathbf{B}\|^2 + \sigma_n^2))$
  (which places $\chi_k$ in the numerator when defined as stated, and differs from the $\alpha$-fairness
  exponent $(1-\alpha)$ placement in Eq. (6) where the $(1-\alpha)^{-1}$ normalization is
  applied outside $\log_2(1+\mathrm{SINR}_u)$ rather than raising $\log_2(1+\mathrm{SINR}_u)$ to power $1-\alpha$);
  and (c) the $p_k$ expression in Appendix A drops the modulus around the complex scalar $\mathbf{h}_k^T \mathbf{F} \mathbf{b}_k$
  (writing $(\mathbf{h}_k^T \mathbf{F} \mathbf{b}_k)^2$ in place of $|\mathbf{h}_k^T \mathbf{F} \mathbf{b}_k|^2$).
- **Note**:
  In the cross-terms $u \ne k$, the precoder vector $\mathbf{b}_k$ enters $\mathrm{SINR}_u$ through
  $|\mathbf{h}_u^T \mathbf{F} \mathbf{b}_k|^2 = \mathbf{b}_k^H \mathbf{A}_u \mathbf{b}_k$ in the
  *denominator* of $\mathrm{SINR}_u$. Differentiating therefore produces $-2 w_u \mathbf{A}_u \mathbf{b}_k$
  (a vector aligned with $\mathbf{A}_u \mathbf{b}_k$ and carrying a minus sign relative to the
  intended-signal gradient $+2 s_k \mathbf{A}_k \mathbf{b}_k$), not a positive scalar multiple of
  $\mathbf{A}_k \mathbf{b}_k$.
- **Compiling counterexample**:
  In `Papers/arxiv_2207_08588/PrecoderCalculus.lean`, `appendixA_eq_Lagrangian_1_counterexample`
  instantiates `M = N_RF = K = 2` with `F = 1`, orthogonal channels `h 0 = ![1, 0]`, `h 1 = ![0, 1]`,
  `σ^2 = 1`, `α = 0`, and `B = (![1, 1], ![0, 1])` (strictly positive SINRs `1` and `1/2`), proving
  that the exact Fréchet gradient vector `alphaFairGradVec h F B 1 0 0` equals
  `![((2 * log 2)⁻¹ : ℂ), -((6 * log 2)⁻¹ : ℂ)]`, has strictly negative inner product
  `-(3 * log 2)⁻¹` along the perturbation `![0, 1]` orthogonal to `A_0 b_0 = ![1, 0]`, and
  satisfies `∀ c : ℂ, alphaFairGradVec h F B 1 0 0 ≠ c • (A_0 b_0)`.
- **Proved repair**:
  Proposition 1 (Eq. (18)) itself holds under exact calculus without relying on the
  Appendix A factorization or convex strong duality. In `Papers/arxiv_2207_08588/PrecoderCalculus.lean`
  and `Papers/arxiv_2207_08588/DigitalPrecoder.lean`, we prove the exact real Fréchet derivative
  (`hasFDerivAt_alphaFairRealObj`), derive first-order KKT stationarity directly on the compact
  Frobenius ball `{B | bbNormSq B ≤ P_T}` (`ball_localMax_stationarity`), retain all interference
  terms `- ∑ u, w_u A_u b_k` alongside the true matrix sum, and recover `∑ k, β_k = P_T` and the
  closed-form resolvent expression `optBBVec` (`proposition_one_up_to_phase`,
  `proposition_one_global_exact`) via exact double-sum cancellation (`double_sum_cancellation`).

## Source & Attribution

- **Title**: *Nature-Inspired Intelligent α-Fair Hybrid Precoding in Multiuser Massive Multiple-Input Multiple-Output Systems*
- **Author(s)**: Asil Koc, Tho Le-Ngoc
- **Copyright**: Copyright © 2022 Asil Koc, Tho Le-Ngoc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.08588 (`arXiv:2207.08588v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: $\alpha$-fair utility and objective functionals reuse
  `Optimization.alphaUtilityReal`, `Optimization.alphaUtility`, `Optimization.alphaFairnessObj`,
  and upper semicontinuity results from `PaperLib.Optimization.AlphaFairness`, alongside
  `Mathlib` complex matrices, Kronecker products, Euclidean spaces, Fréchet calculus, and Bochner
  integration.
- **Mathematical vs. numerical content**: All mathematical definitions, derivations, and analytical
  claims from Sections II–V and Appendix A (including Proposition 1, Example 1, Algorithms 1–6,
  Jain's fairness index bounds, and $\alpha$-fairness limits) are formalized and proved. The
  Monte Carlo simulation plots and benchmark tables in Section V (Tables I–III and Figs. 3–7,
  evaluated in MATLAB over 5,000 random channel realizations) are empirical numerical illustrations
  and are not re-executed as numerical simulations; the fairness and efficiency formulas of Section V
  are formalized analytically, and `exists_joint_nondegenerate_mimo_witness` verifies all system, RF,
  BB, and metaheuristic components simultaneously on an explicit multi-group MIMO channel. Section
  IV.B and Appendix A also remark in prose that solving the entangled `(p_k, \beta_k)` parameters
  is NP-hard (citing Luo & Zhang, 2008); that complexity remark serves as algorithmic motivation for
  metaheuristics rather than a premise used in the proofs.
- **Formalization notes**: Three compiled mathematical discrepancies in `arXiv:2207.08588v1` are documented with
  explicit counterexamples and proved repairs in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2207_08588.lean`: root module re-exporting the entire formalization.
- `Papers/arxiv_2207_08588/SystemModel.lean`: 3D URA phase response (`phaseResponseVec`) and
  steering vectors (`steeringVec`), multipath channel (`pathChannelVec`), SINR (`sinr`), UE rates
  (`ueRate`, `sumRate`), Bochner expectation transmit-power identities
  (`integral_norm_sq_signal_eq_transmitPower`, `transmitPower_eq_sum_norm_sq_of_semiUnitary`), and
  feasible $\alpha$-fairness problem formulations (`hpAlphaFairObj`, `IsFeasibleHP`, `IsFeasibleBB`).
- `Papers/arxiv_2207_08588/AlphaFairnessLimits.lean`: specialization regimes at $\alpha = 0$
  (`hpAlphaFairObj_zero_eq_sumRate`) and $\alpha = 1$ (`hpAlphaFairObj_one_eq_sum_log`),
  continuous shifted transition as $\alpha \to 1$ (`tendsto_sum_alphaUtilityReal_sub_at_one`),
  certainty-equivalent and maximizer convergence as $\alpha \to \infty$
  (`tendsto_rpow_sum_rpow_atTop`, `tendsto_min_ueRate_of_isMaxOn_hpAlphaFairObj`), Section III(iii)
  counterexample (`exists_feasibleHP_hpAlphaFairObj_tendsto_zero_and_min_rate_two`), energy
  efficiency (`energyEfficiency`), Jain's fairness index bounds and equality criteria
  (`jainsFairnessIndex_mem_Icc`, `jainsFairnessIndex_eq_one_iff`), and `rateGap`.
- `Papers/arxiv_2207_08588/AnalogBeamformer.lean`: Section IV.A group AoD support (`aodSupport`),
  complete quantized cell coverage (`quantTile`, `exists_mem_quantTile`), quantized angle-pair
  selection (`IsGroupQuantPair`), block-concatenated analog beamformer (`rfBeamformer`), constant
  modulus (`rfBeamformer_isConstantModulus`) and semi-unitarity
  (`rfBeamformer_conjTranspose_mul_self`), Dirichlet-kernel asymptotic suppression
  (`tendsto_phaseResponseVec_dot_steeringVec_zero`,
  `tendsto_inv_sqrt_mul_phaseResponseVec_dot_steeringVec_zero`), unnormalized single-coordinate
  counterexample (`exists_quantized_phaseResponseVec_dot_steeringVec_norm_eq_one`), and Example 1
  (`exampleOne_rfBeamformer_witness`).
- `Papers/arxiv_2207_08588/PrecoderCalculus.lean`: exact real Fréchet derivative of
  `alphaFairRealObj` (`hasFDerivAt_alphaFairRealObj`), sphere/ball KKT stationarity
  (`ball_localMax_stationarity`), double-sum cancellation (`double_sum_cancellation`), complete
  ball KKT theorem (`alphaFair_hp_ball_localMax_kkt`), and the Appendix A gradient cross-term
  counterexample (`appendixA_eq_Lagrangian_1_counterexample`).
- `Papers/arxiv_2207_08588/DigitalPrecoder.lean`: positive definiteness of `kktDualMatrix`
  (`kktDualMatrix_posDef`), Proposition 1 closed-form precoder `optBBVec` (`proposition_one_up_to_phase`,
  `proposition_one_global_exact`), automatic SINR positivity for $\alpha > 0$
  (`sinr_pos_of_isMaxOn_of_pos`), SINR-target power-minimization reduction
  (`isMinPower_of_isMax_hpAlphaFairObj`), and normalized `2K`-parameter search-agent equivalence
  (`paramBBVec`, `bbNormSq_paramBBVec_eq`, `exists_isMaxOn_feasibleAgent_of_isMaxOn_ball`).
- `Papers/arxiv_2207_08588/Metaheuristics.lean`: `[0, 1]^d` clipping invariance and discrete
  trajectory engines for PSO-$\alpha$HP (Alg. 1), GWO-$\alpha$HP (Alg. 2), ACO-$\alpha$HP (Alg. 3,
  including $\kappa_2 \to 0^+$ concentration and $\kappa_2 \to \infty$ uniformization),
  CS-$\alpha$HP (Alg. 4, Mantegna scale positivity and 3-step greedy monotonicity), and
  FA-$\alpha$HP (Alg. 5, zero-noise unclipped convexity invariance and monotonicity).
- `Papers/arxiv_2207_08588/HybridPrecoding.lean`: packing isomorphism (`unpackSearchAgent`,
  `packSearchAgent`), resolvent alignment SINR positivity (`sinr_pos_optBBVec`), compact existence
  of global maximizers (`exists_isMaxOn_hpAlphaFairObj`), Algorithm 6 (`niAlphaHP_rfBeamformer`,
  `niAlphaHP_feasible_of_agent`, `niAlphaHP_stage2_optimality`, and iterative feasibility/monotonicity
  for all five NI-$\alpha$HP variants), and the concrete joint system witness
  (`exists_joint_nondegenerate_mimo_witness`).

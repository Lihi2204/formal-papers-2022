# A Concentration Bound for Distributed Stochastic Approximation (`arXiv:2210.04253v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Harsh Dolhare and Vivek Borkar, *"A Concentration Bound for Distributed
Stochastic Approximation"* (`arXiv:2210.04253v1`), proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2210_04253` with
zero additional megatheorem axioms or open-conjecture hypotheses.

## Formalization Notes

The notes below record four mathematical statement discrepancies encountered while formalizing Harsh
Dolhare and Vivek Borkar, *"A Concentration Bound for Distributed Stochastic Approximation"*
(`arXiv:2210.04253v1`, `Allerton-paper.tex`; note that `\newtheorem`
in `Allerton-paper.tex` uses a single shared counter across `theorem` and `lemma`). Each item cites
the exact compiled TeX location in `arXiv:2210.04253v1`, explains the mathematical adjustment used
in `namespace Papers.arxiv_2210_04253`, and points to the corresponding machine-checked
counterexample in `Papers/arxiv_2210_04253/ErrataCounterexamples.lean`.

---

### Discrepancy 1: Primitivity of $P$ and Non-Strictness of $H - I$ (Section 2, lines 80–109, Eq. (2.3) and Lemma 1)

#### Source statement (`arXiv:2210.04253v1`, `Allerton-paper.tex`, lines 80–109)
1. Section 2 assumes only that the directed communication graph $\mathcal{G}$ (hence the compatible
   row-stochastic matrix $P$) is **irreducible**, and asserts on line 90 that for $Q := P - \Pi$
   ($\Pi = \mathbf{1}\pi^\top$), *"all eigenvalues of $Q$ have magnitude strictly less than $1$"*,
   so that $Q^\top H Q - H = -I$ (Eq. (2.3)) admits a unique positive-definite solution $H$.
2. In the proof of Lemma 1 (lines 103–108), the paper writes *"since $H > I$
   in the usual order for positive definite matrices (as is obvious from (2.3) with
   $R = I$)"* and defines $\alpha := \max_{\|x\| \neq 0} \|Q x\|_H / \|x\|_H \in (0, 1)$.

#### Mathematical issue & machine-checked counterexamples
1. **Periodic irreducible chains (1a)**: Irreducibility alone permits periodic stochastic matrices.
   For the $2 \times 2$ swap matrix $P = \bigl[\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr]$,
   $P$ is row-stochastic and irreducible with $\Pi = \frac{1}{2}\mathbf{1}\mathbf{1}^\top$, yet
   $Q = P - \Pi$ satisfies $Q(1, -1)^\top = -(1, -1)^\top$ (eigenvalue $-1$ of modulus $1$), so $Q$
   is not Schur stable and $Q^\top H Q - H = -I$ has **no** positive-definite solution $H$
   (`swapMatrix_irreducible_not_schurStable_and_no_posDef_stein`).
2. **Kernel on the consensus line & rank-one $P = \Pi$ case (1b)**: Because $Q \mathbf{1} = (P - \Pi)\mathbf{1} = 0$,
   evaluating Eq. (2.3) on $\mathbf{1}$ gives $(H - I)\mathbf{1} = Q^\top H Q \mathbf{1} = 0$,
   so $H - I$ is positive **semidefinite** ($\lambda_{\min}(H) = 1$) rather than strictly positive
   definite (`not_posDef_lyapunovH_sub_one`). Moreover, when $P = \Pi$ (e.g. uniform all-to-all
   averaging $p_{ij} = 1/M$), $Q = 0$ and $\max_{\|x\| \neq 0} \|Q x\|_H / \|x\|_H = 0 \notin (0, 1)$.

#### Formalization adjustment
- `gossipResidual_isSchurStable`, `lyapunovH`, and downstream results assume `P.IsPrimitive`
  (irreducible and aperiodic, standard in consensus-based distributed stochastic approximation).
- `lyapunovH_sub_one_posSemidef` proves `(H - 1).PosSemidef` together with `lyapunovH_mulVec_one`
  ($H \mathbf{1} = \mathbf{1}$), and `gossipContractionFactor` / `exists_contraction_factor`
  produce $\alpha \in (0, 1)$ satisfying $\|Q x\|_H \le \alpha \|x\|_H$ (taking
  $\alpha = \max(1/2, \sqrt{1 - 1/\lambda_{\max}(H)}) \in (0, 1)$ across both $Q = 0$ and $Q \neq 0$).

---

### Discrepancy 2: Step-Count Growth Condition Eq. (2.6) vs. Robbins–Monro Step Sizes (Section 2, lines 131–141; Section 4, lines 412–423)

#### Source statement (`arXiv:2210.04253v1`, `Allerton-paper.tex`, lines 138–141)
For $T > 0$ and $m(n) := \min\{k \ge n : \sum_{i=n}^k a(i) \ge T\}$, Eq. (2.6)
postulates a uniform constant $C^*$ such that
$$m(n) - n \le C^* T \qquad \forall\, n \ge 0,$$
and states that *"This condition is satisfied by $a(n) = \frac{1}{1+n}$"*. Later, in Section 4
(lines 412–413 and Eq. (4.5), lines 421–422), the proof bounds $(n_{k+1} - n_k)$ by
$C^* n_k$ rather than $C^* T$, yielding the factor $n$ inside $\sum_{n \ge n_0} n e^{-D\tilde{\delta}^2/a(n)}$.

#### Mathematical issue & machine-checked counterexample
Every Robbins–Monro step-size sequence satisfies $\sum_n a(n)^2 < \infty$, hence $a(n) \to 0$ as
$n \to \infty$. Consequently, advancing the step clock by a fixed positive horizon $T > 0$ requires
an unbounded number of steps as $n \to \infty$, so no Robbins–Monro sequence can satisfy
$m(n) - n \le C^* T$ uniformly in $n$ (`no_uniform_horizon_step_bound_of_robbinsMonro`). For
$a(n) = 1/(n+1)$, the actual block span grows linearly in $n_k + 1$:
$\upsilon_k = n_{k+1} - n_k \le e^T (n_k + 1)$ (`blockSpan_one_div_succ_le`), matching the linear
factor $n_k$ used in lines 412–422.

#### Formalization adjustment
- `main_concentration_bound` states the concentration bound in full generality for any positive
  Robbins–Monro sequence (without Eq. (2.6)) in terms of the exact block-indexed series
  $\sum_k \upsilon_k \exp(-D\tilde{\delta}^2 / a(n_k))$ (and $\tilde{\delta}$ in the sub-exponential
  regime).
- `main_concentration_bound_of_blockSpan_le` recovers the index-summed bound over $n \ge n_0$ under
  the polynomial block-span hypothesis $\upsilon_k \le C_{\mathrm{span}} (n_k + 1)$ (with
  unconditional summability proved in `summable_robbinsMonro_concentration_tail`), and
  `blockSpan_one_div_succ_le` verifies $\upsilon_k \le e^T (n_k + 1)$ for $a(n) = 1/(n+1)$.

---

### Discrepancy 3: Initial Consensus Error in Lemma 2 and $\|\cdot\|_F$ vs. $\|\cdot\|_H$ Conditioning (Section 3, lines 166, 175–275, 291; Section 4, line 314)

#### Source statement (`arXiv:2210.04253v1`, `Allerton-paper.tex`, lines 175–275 and 291)
1. Lemma 2 (Eq. (3.2)) asserts that for every block $k \ge 0$,
   $\rho_k \le K_{T,k}^* + K_T \max_{0 \le l < \upsilon_k} \|\delta_{n_k,l}\|_H$ with deterministic
   $K_{T,k}^* \downarrow 0$ independent of the initial consensus discrepancy
   $z_0 = \|(I - \Pi) X(n_k)\|_H$: although Eq. (3.8) (lines 220–222) bounds
   $\|Q^m X(n_k)\|_H \le \alpha^m z_0$, the term $z_0$ is omitted when defining $K_{T,k}$ on
   line 257.
2. Lines 166, 291, and 314 condition on $\|X_{n_0} - \Pi X_{n_0}\| < \delta$ in Euclidean/Frobenius
   norm while measuring $\rho_k$ in $\|\cdot\|_H$.

#### Mathematical issue & machine-checked counterexamples
1. **Omission of initial consensus discrepancy (3a)**: At $m = 0$ ($t = T_k$), the interpolated path
   equals $X(n_k)$ while the reference ODE starts at $\Pi X(n_k)$, so
   $\rho_k \ge \|X(n_k) - \Pi X(n_k)\|_H = z_0$. For the primitive lazy gossip matrix
   $P = \bigl[\begin{smallmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{smallmatrix}\bigr]$ ($Q \neq 0$),
   $h \equiv 0$, $\widetilde{\mathcal{M}} \equiv 0$, $a(n) = 1/(n+1)$, $X_0 = (1, -1)^\top$, and the
   all-time bounded trajectory $X(n) := 2^{n_0 - n} X_0$ satisfying `IsDistributedSA P a 0 X 0` for
   **every** $n \in \mathbb{N}$ as well as $\|X(n)\|_F \le \|X(0)\|_F$, the tracking error at
   $t = t(n_0)$ equals $\sqrt{8/3}$ for every $n_0$, strictly exceeding
   $K_{T, n_0}^* + K_T \max_l \|\delta_{n_0, l}\|_H = K_{T, n_0}^* \to 0$ once $n_0$ is large
   (`counterexample_literal_lemma2_omits_consensus_error`). (In addition, Eq. (3.3) on lines
   189–190 writes $\sum_{i=1}^{m-1}$ and $\widetilde{\mathcal{M}}(n_k+1)$; the exact recursion
   unrolling sums over $0 \le i \le m - 1$ with $\widetilde{\mathcal{M}}(n_k + i + 1)$, as used on
   lines 380–392.)
2. **Norm mismatch $\|\cdot\|_F < \|\cdot\|_H$ (3b)**: Since $H \ge I$ with strict inequality off
   $\mathrm{span}\{\mathbf{1}\}$ whenever $Q \neq 0$, a zero-consensus-mean matrix $G$ can satisfy
   $\|G\|_F < \delta < \|G\|_H$ (`exists_primitive_stochastic_frobenius_lt_matHNorm`, where
   $\|G\|_F = \sqrt{2} < \sqrt{8/3} = \|G\|_H$ for $P = \bigl[\begin{smallmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{smallmatrix}\bigr]$).

#### Formalization adjustment
- `blockTrackingError_le` retains the explicit initial consensus error term
  $G_{\exp} (1 + \alpha) \|(I - \Pi) X(n_0)\|_H$ alongside the $O(\sqrt{b(n_0)})$ discretization
  term (`tendsto_blockStepCoeff_mul_sqrt_tailStepSqSum`) and the noise convolution maximum over
  $0 \le m \le n_1 - n_0$, folding the Eq. (3.9) Lipschitz drift error directly into
  `blockGronwallFactor` without assuming an a priori iterate drift bound.
- `consensus_error_next_block_le` proves that $\|(I - \Pi) X(n_{k+1})\|_H \le \alpha^{\upsilon_k} \|(I - \Pi) X(n_k)\|_H + \cdots$,
  and `main_concentration_bound` conditions on $\|(I - \Pi) X(n_0)\|_H \le c_{\mathrm{cons}}$ with
  $G_{\exp}(1 + \alpha) c_{\mathrm{cons}} \le \delta / 3$, propagating $\|(I - \Pi) X(n_k)\|_H \le c_{\mathrm{cons}}$
  inductively across all blocks $k \ge 0$ since $\alpha^{\upsilon_k} \to 0$ as $n_0 \to \infty$.

---

### Discrepancy 4: Spectral Norm of Row-Stochastic Matrices in Lemma 5 and Finite-Time Trapping Horizon $\tau$ (Section 4, lines 312 and 338–367)

#### Source statement (`arXiv:2210.04253v1`, `Allerton-paper.tex`, lines 312 and 352–356)
1. In the proof of the fifth numbered result (Lemma 5, lines 352–356), the paper writes
   *"because $P$ is a stochastic matrix, $\|P\|_2 \le 1$"*.
2. On line 312, the finite-time trapping horizon is defined as
   $\tau := \frac{3(\max_{x \in \bar{B}} V(x) - \epsilon)}{\Delta}(T + 1)$ and claimed to satisfy
   $T_{m_0} \le T_0 + \tau$ for the first block index $m_0$ with $\Pi \bar{X}(T_{m_0}) \in A^\epsilon$.

#### Mathematical issue & machine-checked counterexamples
1. **Row-stochastic matrices need not contract $\|\cdot\|_2$ (4a)**: Only *doubly* stochastic
   matrices satisfy $\|P\|_2 \le 1$ in Euclidean/spectral (or Frobenius) norm. A primitive
   row-stochastic matrix with non-uniform stationary distribution can strictly expand $\|\cdot\|_2$:
   for $P = \bigl[\begin{smallmatrix} 9/10 & 1/10 \\ 9/10 & 1/10 \end{smallmatrix}\bigr]$ and
   $x = (1, 0)^\top$, $\|x\|_2 = 1 < \sqrt{81/50} = \|P x\|_2$
   (`exists_primitive_stochastic_mulVec_l2_norm_gt`).
2. **Insufficient block slack in $\tau$ (4b)**: When $0 < \sup_{\bar{B}} V - \epsilon \ll \Delta$,
   a single block $[T_0, T_1]$ (of length $T_1 - T_0 \ge T$) is still needed before the trajectory
   is guaranteed to reach $A^{\epsilon + 2\Delta/3}$, yet $\frac{3(\sup V - \epsilon)}{\Delta}(T + 1)$
   can be strictly smaller than $T_1 - T_0$ (`counterexample_literal_trapping_time_tau`).

#### Formalization adjustment
- `LinearGrowthAndConsensus.lean` introduces `rowSupNorm` ($\max_i \|x^i\|_2$), proves exact
  non-expansiveness `rowSupNorm (P * G) ≤ rowSupNorm G` for **every** row-stochastic matrix $P$ via
  convexity (`rowSupNorm_stochastic_mul_le`), establishes the discrete Gronwall growth bound in
  `rowSupNorm` (`rowSupNorm_iterate_le_on_block`), and converts back to Frobenius norm in
  `frobenius_interpolatedPath_le_on_block`.
- `repairedTrappingTime` sets
  $\tau = \bigl(\lfloor \frac{3 \max(0, \sup V - \epsilon)}{2 \Delta} \rfloor + 1\bigr) T_{\max}$
  (since each block outside $A^{\epsilon + 2\Delta/3}$ reduces $V_0(\bar{x}(n_k))$ by at least
  $\Delta - \Delta/3 = 2\Delta/3$), which is verified to trap all trajectories in
  $N^{(\delta)}(A^{\epsilon + 2\Delta/3})$ for $t \ge T_0 + \tau$ in
  `consensus_in_sublevel_and_trapping_of_forall_tracking_lt`.

## Source & Attribution

- **Title**: *A Concentration Bound for Distributed Stochastic Approximation*
- **Author(s)**: Harsh Dolhare, Vivek Borkar
- **Copyright**: Copyright © 2022 Harsh Dolhare, Vivek Borkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.04253 (`arXiv:2210.04253v1`); arXiv stat.ML (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized arXiv version**: `arXiv:2210.04253v1` (`Allerton-paper.tex`; `v1` is the latest version on arXiv).
- **Additional external pillars or conjecture hypotheses**: none. Both the Liu–Watbled / Thoppe–Borkar two-regime exponential martingale-array inequality cited in the Appendix and the discrete Stein/Lyapunov matrix theory cited in Section 2 are proved from first principles under standard Lean axioms in `PaperLib`.
- **Statement adjustments**: four mathematical statement discrepancies in `arXiv:2210.04253v1` are documented with self-contained Lean counterexamples in `Papers/arxiv_2210_04253/ErrataCounterexamples.lean` and `## Formalization Notes` (primitivity of the gossip matrix $P$, linear-in-$n_k + 1$ block-span growth for Robbins–Monro step sizes, retention and propagation of initial consensus error in $\|\cdot\|_H$, and row-supremum iterate growth together with block-overshoot slack in the finite-time trapping horizon $\tau$).

## Module Architecture

| Module | Contents & Source Correspondence (`Allerton-paper.tex`, `arXiv:2210.04253v1`) |
|:--- |:--- |
| `PaperLib/Probability/Concentration/MartingaleExponential.lean` | Reusable two-regime exponential martingale-array inequalities (`ProbabilityTheory.measureReal_inter_abs_sum_Ico_gt_le_exp`, `ProbabilityTheory.measureReal_abs_sum_range_gt_le_exp`), conditional telescoping survival bounds (`ProbabilityTheory.measureReal_inter_iInter_div_ge`), and a Rademacher witness. |
| `Papers/arxiv_2210_04253/GossipContraction.lean` | Stationary distribution `stationaryDist`, rank-one consensus projection `stationaryProj` ($\Pi = \mathbf{1}\pi^\top$), centered gossip residual `gossipResidual` ($Q = P - \Pi$), Schur stability `gossipResidual_isSchurStable`, Stein/Lyapunov solution `lyapunovH` ($Q^\top H Q - H = -I$, Eq. (2.3)), condition ratio `lyapunovCondRatio` ($\Lambda(H)$), vector/matrix $H$-norms, canonical `gossipContractionFactor`, and `exists_contraction_factor` (Lemma 1). |
| `Papers/arxiv_2210_04253/AlgorithmAndPrelims.lean` | Distributed SA recursion `IsDistributedSA` (Eqs. (2.1)–(2.2)), single-agent row equivalence `isDistributedSA_iff_agentRow`, `noiseConv` unrolling `IsDistributedSA.unroll` (Eq. (3.3)), stationary-averaged drift `averagedDrift` (Eq. (2.8)), block clock `blockIndex` / `blockSpan` / `blockTime`, and autonomous ODE flow `autonomousFlow` via `ODE.nonautFlowGlobal`. |
| `Papers/arxiv_2210_04253/LinearGrowthAndConsensus.lean` | Row-wise Euclidean supremum norm `rowSupNorm` (non-expansive under any row-stochastic matrix $P$), one-block Frobenius growth bound `frobenius_interpolatedPath_le_on_block` (Section 4, Lemma 5, lines 338–367), squared step-size tail `tailStepSqSum`, and cross-block consensus contraction `consensus_error_next_block_le`. |
| `Papers/arxiv_2210_04253/BlockTracking.lean` | Consensus-replicated ODE reference trajectory `blockODETraj`, continuous-time tracking error `blockTrackingError` ($\rho_k$, Eq. (3.1)), discretization decay `tendsto_blockStepCoeff_mul_sqrt_tailStepSqSum`, and the discrete-Gronwall block tracking bound `blockTrackingError_le` (Section 3, Lemma 2). |
| `Papers/arxiv_2210_04253/LyapunovTrapping.lean` | Local basin Krasovskii Lyapunov structure `IsAveragedLyapunov` (Eq. (3.13)), basin invariance and finite-time flow drop `IsAveragedLyapunov.flow_drop_or_sublevel`, `repairedTrappingTime`, and deterministic sublevel trapping `consensus_in_sublevel_and_trapping_of_forall_tracking_lt` (Eq. (4.1)). |
| `Papers/arxiv_2210_04253/NoiseConcentration.lean` | Appendix martingale-array inequality `appendix_martingale_concentration` (Appendix, Theorem 6), conditional telescoping survival `prob_forall_block_le_ge` (Section 4, Lemma 4, Eq. (4.2)), filtered noise bundle `IsDistributedSANoise` (Eq. (2.5), linked to `MeasureTheory.IsMartingaleDifference`), and conditional entrywise `noiseConv` tail bound `measureReal_noiseConv_gt_le`. |
| `Papers/arxiv_2210_04253/MainConcentration.lean` | Unconditional Robbins–Monro tail summability `summable_robbinsMonro_concentration_tail`, general block-indexed concentration bound `main_concentration_bound`, and index-summed Theorem 3 `main_concentration_bound_of_blockSpan_le` (Eq. (4.5)). |
| `Papers/arxiv_2210_04253/ConcreteWitness.lean` | Harmonic step-size block-span bound `blockSpan_one_div_succ_le` ($\upsilon_k \le e^T (n_k + 1)$ for $a(n) = 1/(n+1)$), local multi-equilibrium Lyapunov witness `exists_local_multiequilibrium_lyapunov_witness`, and concrete two-agent persistent i.i.d. Rademacher witness `exists_nondegenerate_distributed_sa_witness` achieving strictly positive conditional trapping probability. |
| `Papers/arxiv_2210_04253/ErrataCounterexamples.lean` | Self-contained counterexamples for each statement discrepancy documented in `## Formalization Notes`. |
| `Papers/arxiv_2210_04253.lean` | Top-level umbrella module re-exporting all modules of the paper formalization. |

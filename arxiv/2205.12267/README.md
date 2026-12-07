# DRL-based Resource Allocation in Remote State Estimation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Gaoyang Pang, Wanchun Liu, Yonghui Li, and Branka Vucetic, *"DRL-based Resource Allocation in Remote State Estimation"* (`arXiv:2205.12267v1`, compiled `IEEE_TWC_Manuscript.tex`).

## Formalization Notes

All entries below apply strictly to the compiled text of `IEEE_TWC_Manuscript.tex` (`arXiv:2205.12267v1`, up to `\end{document}`) under the paper's standing assumptions. Every discrepancy is witnessed by a compiling Lean 4 counterexample in [`DrlActionMapping.lean`](Papers/arxiv_2205_12267/DrlActionMapping.lean).

### 1. Scenario 2 Recursive NOMA-SIC Decoding Failure Probability

- **Source location**: `IEEE_TWC_Manuscript.tex`, Section II-C.2, unnumbered display for $\hat{\varepsilon}_n(t)$ (lines 339–346).
- **Description**: In Scenario 2, the receiver performs successive interference cancellation (SIC) on each shared channel in decreasing received-power order ($P_1^{\mathrm{rx}}(t) \ge \dots \ge P_N^{\mathrm{rx}}(t)$) and stops upon the first decoding failure (line 332). The unnumbered display for $\hat{\varepsilon}_n(t)$ states, for $n > 1$,
  $$\hat{\varepsilon}_n(t) = U_{n,1} + \sum_{k=2}^n \left(U_{n,k} \prod_{i=1}^{k-1} (1 - U_{k,i})\right),$$
  with $U_{n,n} = \varepsilon(\gamma_n(t))$ and $U_{n,i} = (\mathbf{d}_n(t))^\top \mathbf{d}_i(t)\hat{\varepsilon}_i(t)$ for $i < n$. Because $U_{k,i}$ already contains the cumulative failure probability $\hat{\varepsilon}_i(t)$ rather than the per-packet block error rate $\varepsilon(\gamma_i(t))$, the telescoping product $\prod_{i=1}^{k-1}(1 - U_{k,i})$ multiplies prior survival factors repeatedly once three or more sensors share a channel.
- **Counterexample (`errata_eq12_counterexample`)**: For $N = 3$, $M = 1$ with all three sensors transmitting on channel $0$ at equal unit power and channel gain (`b = 0`, `l = 1`, `σSq = 1`), the literal formula gives $\hat{\varepsilon}_3 = 1 - (1 - \varepsilon_0)^2 (1 - \varepsilon_1)(1 - \varepsilon_2)$, whereas the serial-stopping SIC failure probability is $1 - (1 - \varepsilon_0)(1 - \varepsilon_1)(1 - \varepsilon_2) \neq \hat{\varepsilon}_3$.
- **Formalization resolution**: Both `noma2FailProb` (the literal recursive $\hat{\varepsilon}_n(t)$ formula, via `noma2FailProbRank_eq_one_sub_prod`) and the serial-stopping repair `noma2FailProbRepaired` (replacing $\hat{\varepsilon}_i$ by `shortPacketBler` in `noma2RepairedCoeff`) are formalized in [`OmaNomaAccess.lean`](Papers/arxiv_2205_12267/OmaNomaAccess.lean). Both satisfy `psiEntry_le_...` and match `psiEntry` on `noma2SingleAction`, so Proposition 1(a)–(b) hold identically under both.

### 2. Same-Slot Covariance Reset vs. Delayed-AoI Covariance Formula

- **Source location**: `IEEE_TWC_Manuscript.tex`, Section II-D, Eqs. (12)–(13) and the unnumbered AoI covariance display (lines 405–428).
- **Description**: Eq. (12) defines the remote error covariance via same-slot reset $\mathbf{P}_n(t) = \bar{\mathbf{P}}_n$ when $\zeta_n(t) = 1$, whereas Eq. (13) defines AoI with a one-slot shift ($\tau_n(t) = 1$ when $\zeta_n(t-1) = 1$) and the unnumbered AoI covariance display sets $\mathbf{P}_n(t) = f_n^{\tau_n(t)}(\bar{\mathbf{P}}_n)$ with $f_n^1(\mathbf{X}) = \mathbf{A}_n \mathbf{X}\mathbf{A}_n^\top + \mathbf{W}_n$. On consecutive successes $\zeta_n(t-1) = \zeta_n(t) = 1$, Eq. (12) evaluates to $\bar{\mathbf{P}}_n$ while Eq. (13) and the AoI covariance display give $\tau_n(t) = 1$ and hence $f_n^1(\bar{\mathbf{P}}_n) = \mathbf{A}_n \bar{\mathbf{P}}_n \mathbf{A}_n^\top + \mathbf{W}_n$.
- **Counterexample (`errata_eq20_eq22_counterexample`)**: For the positive-definite steady-state LTI system $(A, C, W, V, \bar{P}) = (1, 1, 1, 2, 1)$ satisfying `W.PosDef`, `V.PosDef`, `Pbar.PosDef`, and `IsSteadyStateKfCov`, `covIterate A W 1 Pbar` has entry $2 \neq 1 = \bar{P}_{0,0}$ and `plantCost A W Pbar 1 = 2 ≠ Pbar.trace`.
- **Formalization resolution**: Stage estimation cost `plantCost` uses the paper's AoI-indexed covariance formula `covIterate A W τ.val Pbar` from the unnumbered AoI covariance display; shifting Eq. (12) by one slot (`\zeta_n(t-1) = 1`) reconciles Eq. (12) with Eq. (13) and the AoI covariance display and leaves the spectral threshold of Proposition 1 unchanged.

### 3. Complex Range of the Scenario 3 IRC Linear Combiner

- **Source location**: `IEEE_TWC_Manuscript.tex`, Section II-C.3, unnumbered display for $\mathbf{c}_n(t)^\top$ (line 371).
- **Description**: The manuscript writes $\mathbf{c}_n(t)^\top \triangleq (\sqrt{\mathbf{p}_n^{\mathrm{tx}}(t)} \odot \mathbf{g}_n(t))^\mathrm{H} (\mathbf{R}_n(t))^{-1} \in \mathbb{R}^M$, even though the transmitted symbols, channel coefficient vectors $\mathbf{g}_n(t)$, and colored interference covariance $\mathbf{R}_n(t)$ are complex (lines 354–367).
- **Counterexample (`errata_eq18_combiner_complex`)**: For $N = 1$, $M = 1$, $\sigma^2 = 1$, $P_{\max} = 1$, transmit power $1$, and unit-gain complex channel coefficient $\mathrm{i}$ (`‖coeff ()‖ ^ 2 = 1`), the combiner coordinate `ircCombiner 1 a coeff g 0 ∅ 0` has imaginary part $-1 \neq 0$.
- **Formalization resolution**: [`IrcNomaAccess.lean`](Papers/arxiv_2205_12267/IrcNomaAccess.lean) types `ircCombiner : Fin M → ℂ` and evaluates the real post-IRC SINR as `(star h ⬝ᵥ (R⁻¹ *ᵥ h)).re`.

### 4. Scenario 2 Actor Network Output Dimension

- **Source location**: `IEEE_TWC_Manuscript.tex`, Section IV-C.2 (line 659) and Fig. 4 (`Action_mapping.pdf`).
- **Description**: Section IV-A specifies that the Gaussian PPO actor outputs both a mean $\mu$ and a standard deviation $\sigma$ for every virtual action coordinate (line 572). In Scenario 2, each sensor has $\lceil \log_2(M+1) \rceil$ binary channel-selection coordinates (line 656) plus $1$ power-control coordinate (line 658 and Fig. 4), totaling $N(\lceil \log_2(M+1) \rceil + 1)$ virtual action dimensions and hence $2N(\lceil \log_2(M+1) \rceil + 1)$ actor outputs; line 659 omits the $+1$ per sensor and states $2N \lceil \log_2(M+1) \rceil$.
- **Counterexample (`errata_noma2_actor_dim_counterexample`)**: For the $N = 3, M = 2$ configuration depicted in Fig. 4, the claimed formula evaluates to $2 \cdot 3 \cdot \lceil \log_2 3 \rceil = 12$, whereas the actual output dimension matching `noma2ActionMap` (`Fin N → Fin (Nat.clog 2 (M + 1)) → ℝ` paired with `Fin N → ℝ`) is $2 \cdot (3 \cdot \lceil \log_2 3 \rceil + 3) = 18$, and $2N\lceil \log_2(M+1)\rceil < 2(N\lceil \log_2(M+1)\rceil + N)$ holds for all $N > 0$.

## Source & Attribution

- **Title**: *DRL-based Resource Allocation in Remote State Estimation*
- **Author(s)**: Gaoyang Pang, Wanchun Liu, Yonghui Li, Branka Vucetic
- **Copyright**: Copyright © 2022 Gaoyang Pang, Wanchun Liu, Yonghui Li, Branka Vucetic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.12267 (`arXiv:2205.12267v1`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate inequalities, action-space structural theorems, and main stability theorems (`proposition_1a_sufficiency` and `proposition_1b_necessity`) are formalized and machine-checked **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`.

Scope and standing hypotheses:

- **Mathematical scope**: Covers all mathematical constructions, definitions, and proofs in Sections II–IV and the Appendix of `arXiv:2205.12267v1` (channel and short-packet BLER model, LTI plant and steady-state local Kalman filter recursion, Scenarios 1–3 multiple-access decoding failure models, MDP path law and Definition 1 mean-square stability, Proposition 1(a)–(b) across all three multiple-access schemes, PPO training equations, and continuous-to-real action mappings with surjectivity). Empirical MATLAB neural-network training curves, hyper-parameter tables, and runtime measurements in Section V (Tables I–III, Figs. 5–6) are experimental benchmarks outside the formal scope.
- **Explicit hypotheses for probability integrals & necessity**: To ensure integrability of stage MSE costs and avoid Bochner-integral default truncation values, `proposition_1a_sufficiency` and `proposition_1b_necessity` assume an initial state law `ν₀` with almost-everywhere bounded initial AoI (`∀ᵐ st ∂ν₀, ∀ n, st.aoi n ≤ K₀`), specialized directly to any deterministic initial state `Measure.dirac st₀` in `proposition_1a_sufficiency_dirac` and `proposition_1b_necessity_dirac`. Proposition 1(b) also makes explicit the paper's standing non-degeneracy conditions: `0 < Pmax`, `0 < σSq`, `0 ≤ b`, `0 < l`, `∀ u, 0 < gain u`, `∀ u, ‖coeff u‖ ^ 2 = gain u`, irreducible channel transition matrices `(Mmat n).IsIrreducible`, and positive definiteness `(W n).PosDef ∨ (Pbar n).PosDef`.
- **Source discrepancies**: Four minor formula/dimension discrepancies identified in `arXiv:2205.12267v1` are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2205_12267`](Papers/arxiv_2205_12267/) | Top-level re-export of all modules |
| [`ChannelModel.lean`](Papers/arxiv_2205_12267/ChannelModel.lean) | Short-packet BLER, best channel gain, $\mathbf{\Psi}\mathbf{M}_n$, channel stability radius $\lambda_n$ |
| [`PlantDynamics.lean`](Papers/arxiv_2205_12267/PlantDynamics.lean) | LTI dynamics, steady-state Kalman filter covariance, $f_n^\tau(\bar{\mathbf{P}}_n)$, spectral bounds |
| [`OmaNomaAccess.lean`](Papers/arxiv_2205_12267/OmaNomaAccess.lean) | Scenario 1 (OMA) & Scenario 2 (NOMA-SIC) actions, cardinalities, literal/repaired decoding error |
| [`IrcNomaAccess.lean`](Papers/arxiv_2205_12267/IrcNomaAccess.lean) | Scenario 3 multi-round IRC-SIC covariance, SINR bounds, failure probability |
| [`MdpModel.lean`](Papers/arxiv_2205_12267/MdpModel.lean) | Unified `AccessScheme`, MDP kernel & `TauCeti.Probability.markovChainLaw`, Definition 1, backward Markov engine |
| [`DrlActionMapping.lean`](Papers/arxiv_2205_12267/DrlActionMapping.lean) | PPO loss/advantage equations, Scenario 1–3 action mappings + surjectivity, witnesses, formalization notes counterexamples |
| [`StabilitySufficiency.lean`](Papers/arxiv_2205_12267/StabilitySufficiency.lean) | Persistent max-AoI policy and Proposition 1(a) sufficiency (`proposition_1a_sufficiency`) |
| [`StabilityNecessity.lean`](Papers/arxiv_2205_12267/StabilityNecessity.lean) | Virtual single-sensor lower bound and Proposition 1(b) necessity (`proposition_1b_necessity`) |

# Formalization of *Dynamic Practical Byzantine Fault Tolerance and Its Blockchain System: A Large-Scale Markov Modeling*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yan-Xia Chang, Quan-Lin Li, Qing Wang, and Xing-Shuo Song, *Dynamic Practical Byzantine Fault Tolerance and Its Blockchain System: A Large-Scale Markov Modeling* (`arXiv:2210.14003v1`, 2022).

## Overview

The paper develops a two-stage Markov modeling and matrix-analytic framework for a dynamic PBFT blockchain system:

1. **Dynamic PBFT Voting Process (Sections 2–4, Algorithm 1):** A finite-state continuous-time inhomogeneous QBD process $Q$ on $\Theta$ tracking the dynamic node count $N(t) \in \{0, \dots, 3N + 2\}$, honest votes $M(t)$, and Byzantine votes $K(t)$. Using UL-type RG-factorization, we establish the unique strictly positive stationary distribution $\boldsymbol{\pi}$, voting completion/approval/rollback probabilities ($\zeta_1, \zeta_2, \mathbf{A}, \mathbf{B}, \mathbf{C}$), and stationary block-pegging and orphan-rollback rates $r_1 = \beta \zeta_1 > 0$ and $r_2 = \beta \zeta_2 > 0$.
2. **Dynamic PBFT Blockchain Queue (Section 5, Algorithm 2):** A level-independent continuous-time QBD queue $\mathrm{M} \oplus \mathrm{M}^b / \mathrm{M}^b / 1$ with generator $T$ (batch size $b \ge 1$, external transaction arrival rate $\lambda > 0$, orphan rollback rate $r_2 > 0$, and block-pegging service rate $r_1 > 0$). We prove the stability equivalence (Theorem 2: positive recurrence iff $\lambda + r_2 b < r_1 b$), monotone convergence of Neuts' rate-matrix iteration $R_n \uparrow R$ with stopping criterion $\|R_{n+1} - R_n\| < \varepsilon$, existence and uniqueness of the matrix-geometric stationary distribution $\boldsymbol{\omega}$ via the censored boundary generator $B[R]$ (Theorem 3), the throughput identity $\mathrm{TH} = \Re_1 b$ (Theorem 4) together with exact steady-state flow conservation $\mathrm{TH} = \lambda + r_2 b$, Algorithm 2 correctness, and unconditional non-degenerate joint-hypothesis witnesses for both the standalone queue and the coupled two-stage PBFT-blockchain system.

All theorems are proved under standard Lean axioms with zero `sorry`s.

## Source & Attribution

- **Title**: *Dynamic Practical Byzantine Fault Tolerance and Its Blockchain System: A Large-Scale Markov Modeling*
- **Author(s)**: Yan-Xia Chang, Quan-Lin Li, Qing Wang, Xing-Shuo Song
- **Copyright**: Copyright © 2022 Yan-Xia Chang, Quan-Lin Li, Qing Wang, Xing-Shuo Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.14003 (`arXiv:2210.14003v1`); arXiv cs.PF (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Paper Modules (`namespace Papers.arxiv_2210_14003`)
- `Papers/arxiv_2210_14003.lean` — Umbrella re-export module.
- `Papers/arxiv_2210_14003/Model.lean` — Voting parameters (`VotingParams`, `IsValidVotingParams`), Remark 1 thresholds (`mThreshold`, `kThreshold`), state space `VotingState`, generator blocks (`votingQ1`, `votingQ0`, `votingQ2`, `votingGen`), Markov generator proof (`isMarkovGenerator_votingGen`), and irreducibility (`isBlockIrreducible_votingGen`).
- `Papers/arxiv_2210_14003/VotingProcess.lean` — UL-type RG-factorization (`votingGen_eq_rg_factorization`), Theorem 1 (`votingStationaryVec_zero`, `votingStationaryVec_level_3L`, `votingStationaryVec_level_succ`, `existsUnique_votingStationaryVec`), Section 4.2 performance measures (`blockApprovalProb`, `orphanRollbackProb`, `votingCompleteProb`, `votingInactiveProb`, `votingIncompleteProb`, `blockPegRate`, `orphanRollbackRate`), Algorithm 1 exactness (`alg1ComputeRates_eq`), and the concrete rate-gap witness (`exists_votingParams_orphanRollbackRate_lt_blockPegRate`).
- `Papers/arxiv_2210_14003/QueueModel.lean` — Queue parameters (`QueueParams`, `IsValidQueueParams`, `IsSubcriticalQueue`, `coupledQueueParams`), flat generator `queueFlatGen` (Figure 6) and block QBD generator `queueQBD` (Eq. (15)) with exact equivalence (`queueQBD_eq_queueFlatGen`), phase generator `queuePhaseGen` and uniform stationary vector `queuePhaseStatVec`, uniformized Markov kernel `queueKernel`, irreducibility (`isIrreducible_queueKernel`), invariance/global-balance equivalence (`invariant_queueKernel_iff_balance`), flow conservation (`queue_flow_conservation_of_invariant`), and subcriticality necessity (`isSubcriticalQueue_of_isPositiveRecurrent`).
- `Papers/arxiv_2210_14003/BlockchainQueue.lean` — Neuts rate iteration (`queueRateIter`, `tendsto_queueRateIter`, `exists_norm_queueRateIter_sub_lt`), minimal nonnegative rate matrix (`queueRateMatrix`, `isRateMatrix_queueRateMatrix`, `queueRateMatrix_minimal`, `realSpectralRadius_queueRateMatrix_lt_one`), boundary system uniqueness (`queueBoundaryGen`, `existsUnique_queueBoundarySolution`), Theorem 2 (`theorem2_positiveRecurrent_iff`), Theorem 3 (`theorem3_stationary_distribution`), Section 5.3 measures (`queueIdleProb`, `queueBusyProb`, `systemBlockPegRate`, `systemOrphanRate`, `blockThroughput`, `transactionThroughput`), Theorem 4 (`theorem4_transactionThroughput`, `transactionThroughput_eq_totalArrivalRate`), Algorithm 2 (`alg2_correctness`), coupled two-stage PBFT-blockchain system (`coupled_pbft_blockchain_system`), and unconditional non-degenerate joint-hypothesis witnesses (`queue_nonvacuity_witness`, `coupled_pbft_blockchain_nonvacuity`).
- `Papers/arxiv_2210_14003/Errata.lean` — Concrete counterexamples for the three minor typographical discrepancies documented below.

### Reusable `PaperLib` Foundations
- `PaperLib.Probability.Queueing.FiniteBlockTridiagonal` — Inhomogeneous finite-level block-tridiagonal CTMC generator `blockTridiagGen`, backward UL-type RG-recursion (`rgU`, `rgR`, `rgG`), M-matrix invertibility, inverse nonnegativity, and censored generator irreducibility at level 0.
- `PaperLib.Probability.Queueing.BlockTridiagonalStationary` — UL-type RG-factorization `Q = (I - R_U) U_D (I - G_L)`, R/G-measure quadratic equations, and unique strictly positive stationary vector `rgStationaryVec`.
- `PaperLib.Probability.Queueing.QbdRateMatrix` — Monotone Neuts rate iteration `neutsRateIter` and minimal nonnegative rate matrix `neutsRateMatrix` for subcritical level-independent QBD processes, spectral radius contraction `R.realSpectralRadius < 1`, Neumann series `(1 - R)⁻¹ = ∑ R^n ≥ 0`, flux conservation `R A₂ 1 = A₀ 1`, and censored boundary generator `qbdBoundaryGen`.

## Paper-to-Lean Mapping

| Paper Item (`PBFT-LCSZ-2022-1025.tex`) | Lean Declaration (`Papers.arxiv_2210_14003.*`) |
| --- | --- |
| Section 2, Remark 1 (L353–381) | `mThreshold`, `kThreshold`, `mThreshold_add_kThreshold`, `two_mul_lt_three_mul_mThreshold`, `le_three_mul_kThreshold` |
| Section 3, Eq. (5), Figs. 1–4 (L389–958) | `VotingState`, `votingQ1`, `votingQ0`, `votingQ2`, `votingGen`, `isMarkovGenerator_votingGen`, `isBlockIrreducible_votingGen` |
| Section 4.1, Eqs. (6)–(11) (L1014–1120) | `votingU`, `votingR`, `votingG`, `votingGen_eq_rg_factorization` |
| Theorem 1, Eq. (12) (L1126–1147) | `votingStationaryVec`, `votingStationaryVec_zero`, `votingStationaryVec_level_3L`, `votingStationaryVec_level_succ`, `existsUnique_votingStationaryVec` |
| Section 4.2, Eqs. (13)–(14) (L1149–1205) | `blockApprovalProb`, `orphanRollbackProb`, `votingCompleteProb`, `votingInactiveProb`, `votingIncompleteProb`, `blockPegRate`, `orphanRollbackRate`, `votingCompleteProb_add_inactive_add_incomplete` |
| Section 5.2, Eq. (15), Figs. 5–6 (L1284–1386) | `queueFlatGen`, `queueB10`, `queueA0`, `queueA1`, `queueA2`, `queueQBD`, `queueQBD_eq_queueFlatGen`, `queueKernel`, `isMarkovKernel_queueKernel`, `isIrreducible_queueKernel` |
| Theorem 2 (L1393–1444) | `queuePhaseGen`, `queuePhaseStatVec`, `queueMeanDrift_lt_iff`, `theorem2_positiveRecurrent_iff` |
| Section 5.2, Eqs. (16)–(17) (L1460–1482) | `queueRateIter`, `queueRateMatrix`, `tendsto_queueRateIter`, `exists_norm_queueRateIter_sub_lt`, `isRateMatrix_queueRateMatrix`, `queueRateMatrix_minimal` |
| Theorem 3, Eqs. (18)–(19) (L1488–1510) | `queueBoundaryGen`, `existsUnique_queueBoundarySolution`, `queueStationaryVec`, `queueStationaryMeasure`, `theorem3_stationary_distribution` |
| Section 5.3, Eqs. (20)–(21) (L1512–1538) | `queueIdleProb`, `queueBusyProb`, `systemBlockPegRate`, `systemOrphanRate` |
| Theorem 4, Eq. (22) (L1543–1568) | `blockThroughput`, `transactionThroughput`, `theorem4_transactionThroughput`, `transactionThroughput_eq_totalArrivalRate` |
| Algorithm 1 (L1598–1610) | `alg1ComputeRates`, `alg1ComputeRates_eq` |
| Algorithm 2 (L1627–1640) | `alg2_correctness`, `coupled_pbft_blockchain_system` |

## Formalization Notes

Three minor typographical discrepancies in the compiled source `PBFT-LCSZ-2022-1025.tex` (`arXiv:2210.14003v1`) were identified during formalization; each has a concrete counterexample in `Papers/arxiv_2210_14003/Errata.lean` and a sharp repair propagated to all downstream theorems:

1. **Assumption (6)(b) (`PBFT-LCSZ-2022-1025.tex:327-331`):** The prose writes the orphan-rollback condition as $M(t) \le \frac{2}{3} N(t)$ and $3L \le M(t)$, which is unsatisfiable whenever $N(t) = 3L$ (`Papers.arxiv_2210_14003.assumption6b_empty_at_lower_threshold`) and disagrees with Remark 1 (`kThreshold N ≤ K ∧ M < mThreshold N`) at $L = 1, N = 5$ (`Papers.arxiv_2210_14003.assumption6b_mismatch_remark1_witness`). The formalization follows the intended Remark 1 and Figures 2–4 thresholds `mThreshold` and `kThreshold`, which match the transition matrices in Section 3 and the summations in Section 4.2.
2. **Theorem 1, Eq. (12) (`PBFT-LCSZ-2022-1025.tex:1135-1136`):** For $3L + 1 \le k \le 3N + 2$, the displayed formula prints $\boldsymbol{\pi}_k = \varphi v_0 R_0 R_1 \cdots R_{k-1}$, referencing undefined indices $1, \dots, 3L - 1$ (`Papers.arxiv_2210_14003.theorem1_eq12_index_mismatch`, `theorem1_eq12_numLevels_lt`). In the actual UL-type RG-factorization (Eqs. (9)–(10)), level $0$ connects directly to level $3L$, so the product is $\varphi v_0 R_0 R_{3L} \cdots R_{k-1}$ (`Papers.arxiv_2210_14003.votingStationaryVec_level_3L`, `votingStationaryVec_level_succ`, `existsUnique_votingStationaryVec`).
3. **Theorem 3, Eq. (19) (`PBFT-LCSZ-2022-1025.tex:1501`):** The first boundary equation prints $\omega_0 A_1^{(0)} + \omega_1 A_2 = 0$, using the Section 3 pre-voting block $A_1^{(0)}$ (`votingPreDiag`) instead of the Section 5 queue idle block $B_1^{(0)}$ (`queueB10`, Eq. (15)). Even when $b = 3L$, $\lambda = \mu$, and $r_2 = \theta$, the matrices differ at $(0, 0)$ and $(1, 0)$, yielding a nonzero residual `(w₀ 0 + w₀ 1) * vp.θ ≠ 0` (`Papers.arxiv_2210_14003.theorem3_eq17_block_ne`, `theorem3_eq17_boundary_residual_ne_zero`, `theorem3_eq17_concrete_witness`). The formalization uses the true generator block $\omega_0 B_1^{(0)} + \omega_1 A_2 = 0$ in `Papers.arxiv_2210_14003.existsUnique_queueBoundarySolution` and `theorem3_stationary_distribution`.

Section 7 (*Numerical Analysis*, Figures 7–13) presents numerical parameter-sensitivity plots rather than formal theorems; joint-hypothesis non-vacuity of the main theorems is verified constructively via `Papers.arxiv_2210_14003.isValidVotingParams_default`, `queue_nonvacuity_witness`, and `coupled_pbft_blockchain_nonvacuity`.

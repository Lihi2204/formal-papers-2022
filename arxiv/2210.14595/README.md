# Lean 4 Formalization of *Safe and Efficient Switching Mechanism Design for Uncertified Linear Controller* (`arXiv:2210.14595v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Yiwen Lu and Yilin Mo, *"Safe and Efficient Switching Mechanism Design for Uncertified Linear Controller"* (`arXiv:2210.14595v1`), including all mathematical definitions, safety and performance-gap theorems under both Gaussian and heavy-tailed noise, asymptotic decay corollaries, non-degenerate intended-domain witnesses, and concrete counterexample proofs plus sharp repairs for minor prefactor and matrix-norm discrepancies in the source preprint.

## Source & Attribution

- **Title**: *Safe and Efficient Switching Mechanism Design for Uncertified Linear Controller*
- **Author(s)**: Yiwen Lu, Yilin Mo
- **Copyright**: Copyright © 2022 Yiwen Lu, Yilin Mo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.14595 (`arXiv:2210.14595v1`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Statement-by-Statement Formalization Map

All public declarations live strictly inside `namespace Papers.arxiv_2210_14595` and are re-exported by `Papers/arxiv_2210_14595.lean`.

| Source Item | Source Location | Lean 4 Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Weighted norms $\|v\|_P, \|Q\|_P, \|M\|_{Q,\mathrm{op}}$ | `intro.tex:42` | `posDefVecNorm`, `posDefMatNorm`, `inducedMatNorm` | `Defs.lean` |
| Discrete-time plant & LQ cost $J$ (eqs. (1)–(2)) | `problem.tex:4-15` | `linearFeedbackState`, `stageCost`, `lqCost` | `Defs.lean` |
| Switched control strategy (Algorithm 1, Fig. 1) | `problem.tex:26-52` | `switchStep`, `switchedTrajectory`, `switchedState`, `switchedCounter`, `switchedInput` | `Defs.lean` |
| Renewal subsequence & transformed system (eqs. (14)–(17)) | `proof_opt.tex:7-29` | `renewalIndex`, `blockNoise`, `transformedState`, `transformedMat`, `transformedNoise`, `steadyStateNoiseCov` | `Defs.lean` |
| Lemma 1 | `theory.tex:21-29`, `proof_safe.tex:1-30` | `lemma_ev` | `Safety.lean` |
| Theorem 2 | `theory.tex:33-65` | `thm_bounded_cost`, `thm_bounded_cost_gaussian`, `exists_intended_domain_safety_witness` | `Safety.lean` |
| Common Lyapunov dwell-time existence (eq. (12)) | `theory.tex:72-80` | `exists_dwellTime_common_lyapunov` | `GaussianSwitching.lean` |
| Theorem 3 | `theory.tex:84-96`, `proof_gauss.tex:1-33` | `thm_exp_weight_sum` | `GaussianTailSum.lean` |
| Remark 4 (jointly Gaussian weighted sum) | `theory.tex:98-100` | `remark_exp_weight_sum_jointly_gaussian` | `GaussianSwitching.lean` |
| Lemma 12 | `proof_opt.tex:33-90` | `lemma_ev2_gaussian` | `GaussianSwitching.lean` |
| Lemma 13 | `proof_opt.tex:94-126` | `lemma_escape_prob_repaired`, `lemma_escape_prob_of_ge_quarter`, `lemma_escape_prob_chernoff`, `counterexample_lemma_escape_prob` | `GaussianSwitching.lean`, `ErrataGaussian.lean` |
| Theorem 5 | `theory.tex:104-126`, `proof_opt.tex:131-173` | `thm_moment_prob_gaussian_repaired`, `thm_moment_prob_gaussian_chernoff`, `counterexample_thm_moment_prob_part2` | `GaussianSwitching.lean`, `ErrataGaussian.lean` |
| Theorem 6 | `theory.tex:130-182` | `lq_gap_bound`, `thm_gap_gaussian_repaired`, `thm_gap_gaussian_chernoff`, `counterexample_thm_gap_C2`, `counterexample_thm_gap_small_rho` | `GapBound.lean`, `GaussianSwitching.lean`, `ErrataGaussian.lean`, `ErrataGaussianGap.lean` |
| Corollary 7 | `theory.tex:186-194` | `cor_superexponential`, `cor_superexponential_isBigO`, `exists_intended_domain_gaussian_switching_witness` | `GaussianSwitching.lean` |
| Assumption 8 | `extension.tex:6-12` | `HeavyTailNoiseAssumption`, `heavyTailNoiseAssumption_iff` | `HeavyTailMoments.lean` |
| Lemma 14 | `proof_opt.tex:181-206` | `blockNoise_fourth_moment_le_repaired`, `transformedNoise_fourth_moment_le_repaired`, `counterexample_lemma_fourth_order_moment_of_response` | `HeavyTailMoments.lean`, `ErrataHeavyTail.lean` |
| Lemma 15 | `proof_opt.tex:208-224` | `lemma_ev2_heavytail_repaired`, `lemma_ev2_heavytail_repaired_of_symm` | `HeavyTailMoments.lean` |
| Lemma 16 | `proof_opt.tex:227-253` | `lemma_escape_prob_heavytail_repaired`, `counterexample_lemma_escape_prob_heavytail` | `HeavyTailMoments.lean`, `ErrataHeavyTail.lean` |
| Theorem 9 | `extension.tex:16-42`, `proof_opt.tex:257-265` | `thm_moment_prob_heavytail_repaired`, `counterexample_thm_moment_prob_heavytail_part2` | `HeavyTailSwitching.lean`, `ErrataHeavyTail.lean` |
| Theorem 10 | `extension.tex:46-60` | `thm_gap_heavytail_repaired`, `counterexample_thm_gap_heavytail` | `HeavyTailSwitching.lean`, `ErrataHeavyTail.lean` |
| Corollary 11 | `extension.tex:62-69` | `cor_heavy`, `exists_intended_domain_heavytail_witness` | `HeavyTailSwitching.lean` |

*Note*: Section 5 (`simulation.tex`, lines 1–35) presents empirical Monte Carlo trajectories and double-log plots on a simplified 8-state, 4-input Tennessee Eastman Process benchmark model validating Theorem 2 and Corollary 7, and introduces no additional mathematical claims.

## Formalization Notes

During formalization of `arXiv:2210.14595v1`, four repairable constant-factor and matrix-norm discrepancies were identified in intermediate inequalities and main-theorem prefactors. For each item below, we commit both a concrete counterexample theorem to the literal formula under all standing and local hypotheses (proved under standard Lean axioms) and a sharp repaired theorem carrying all downstream consequences, including the exact asymptotic decay rates of Corollaries 7 and 11.

1. **Small-$\rho$ prefactor in $\mathcal{E}(a)$ (`proof_opt.tex:94–126`, `theory.tex:104–144`, `arXiv:2210.14595v1`)**:
   In `proof_opt.tex:115`, Theorem 3 (`theory.tex:84–96`) is applied with $\varrho = \rho^{1/2}$ under the remark "assuming w.l.o.g. that $\rho \in (1/4, 1)$", dropping the $\min\{\rho^{-1/2} - 1, 1\}$ guard from the prefactor denominator of $\mathcal{E}(a)$. When $0 < \rho < 1/4$, $\rho^{-1/2} - 1 > 1$ strictly underestimates $\min\{\rho^{-1/2} - 1, 1\} = 1$.
   - *Counterexamples*: `Papers.arxiv_2210_14595.counterexample_lemma_escape_prob` and `Papers.arxiv_2210_14595.counterexample_thm_moment_prob_part2` (`ErrataGaussian.lean`, 1D controllable plant with $\rho = 10^{-8}$); `Papers.arxiv_2210_14595.counterexample_thm_gap_small_rho` (`ErrataGaussianGap.lean`, 2D controllable nilpotent plant with $\rho = (1/16)^{100}$).
   - *Repairs*: Retaining $\min\{\rho^{-1/2} - 1, 1\}$ in `Papers.arxiv_2210_14595.lemma_escape_prob_repaired`, `Papers.arxiv_2210_14595.thm_moment_prob_gaussian_repaired`, and `Papers.arxiv_2210_14595.thm_gap_gaussian_repaired` (`GaussianSwitching.lean`); `Papers.arxiv_2210_14595.lemma_escape_prob_of_ge_quarter` recovers the literal formula whenever $1/4 \le \rho < 1$. In addition, `lemma_escape_prob_chernoff`, `thm_moment_prob_gaussian_chernoff`, and `thm_gap_gaussian_chernoff` provide dimension-free quadratic-form Chernoff bounds yielding the exact dimension-independent exponent $c$ of Corollary 7 (`cor_superexponential`, `cor_superexponential_isBigO`).

2. **Matrix norm factors in $C_2$ (`intro.tex:42`, `theory.tex:139,168,172`, `extension.tex:47–50`, `arXiv:2210.14595v1`)**:
   `intro.tex:42` defines $\|Q\|_P = \|P^{-1/2} Q P^{-1/2}\|$ for positive semidefinite matrices, while `theory.tex:139` sets $C_2 = \|\Delta_1\| \|Q_1\|_{P_0} \sum_{s=0}^\infty \|A_1^s\|_{Q_1}$ for the generally non-symmetric matrix $\Delta_1 = B(K_0 - K_1)$. Bounding $\|M v\|_{Q_1}$ via the $Q_1$-induced operator norm $\|M\|_{Q_1,\mathrm{op}} = \|Q_1^{1/2} M Q_1^{-1/2}\|$ and comparing $\|v\|_{Q_1} \le \|Q_1\|_{P_0}^{1/2} \|v\|_{P_0}$ yields exponent $1/2$ on $\|Q_1\|_{P_0}$ rather than $1$.
   - *Counterexample*: `Papers.arxiv_2210_14595.counterexample_thm_gap_C2` (`ErrataGaussian.lean`), exhibiting $Q_1 = I$, $P_0 = 100 I$, $\Delta_1 = I$ with $\|\Delta_1\| \|Q_1\|_{P_0} = 1/100 < 1/10 = \|\Delta_1\|_{Q_1,\mathrm{op}} \|Q_1\|_{P_0}^{1/2}$.
   - *Repairs*: Defining `inducedMatNorm Q M = ‖CFC.sqrt Q * M * (CFC.sqrt Q)⁻¹‖` (`Defs.lean`) and setting $C_2 = \|\Delta_1\|_{Q_1,\mathrm{op}} \|Q_1\|_{P_0}^{1/2} \sum_{s=0}^\infty \|A_1^s\|_{Q_1,\mathrm{op}}$ in `lq_gap_bound` (`GapBound.lean`), `thm_gap_gaussian_repaired` (`GaussianSwitching.lean`), and `thm_gap_heavytail_repaired` (`HeavyTailSwitching.lean`).

3. **Heavy-tail response fourth-moment constant $\tilde{\mu}_4$ (`proof_opt.tex:181–205`, `extension.tex:20`, `arXiv:2210.14595v1`)**:
   Expanding $(v^\top P_0 v)^2$ for $v = \sum_{i=0}^{t-1} (A + B K_0)^i v_i$ produces off-diagonal products $(v_i^\top (A_0^i)^\top P_0 A_0^i v_i)(v_j^\top (A_0^j)^\top P_0 A_0^j v_j)$ plus two symmetric cross-inner-product terms $2(v_i^\top (A_0^i)^\top P_0 A_0^j v_j)^2$ ($i \neq j$), giving total off-diagonal coefficient $6$ (instead of $2$) and squared trace $\mathrm{tr}(W P_0)^2$ (instead of $\mathrm{tr}(W P_0)$).
   - *Counterexample*: `Papers.arxiv_2210_14595.counterexample_lemma_fourth_order_moment_of_response` (`ErrataHeavyTail.lean`), on a 1D controllable plant with i.i.d. Rademacher noise $w_k \in \{\pm 2\}$ where $\mathbb{E}[\|\tilde{w}_1\|_{P_0}^4] = 41 > 32 = \tilde{\mu}_{4,\mathrm{lit}}$.
   - *Repairs*: `Papers.arxiv_2210_14595.blockNoise_fourth_moment_le_repaired` and `Papers.arxiv_2210_14595.transformedNoise_fourth_moment_le_repaired` (`HeavyTailMoments.lean`) establish the sharp bound $\tilde{\mu}_{4,\mathrm{sharp}} = \frac{\|P_0\|^2 \mu_4}{1 - \rho_0^2} + \frac{6\rho_0 \mathrm{tr}(W P_0)^2}{(1 - \rho_0^2)(1 - \rho_0)}$.

4. **Omitted $\|P^{-1}\|^2$ factor in heavy-tail escape probability $\mathcal{P}(a)$ (`proof_opt.tex:227–253`, `extension.tex:33–56`, `arXiv:2210.14595v1`)**:
   `proof_opt.tex:241–252` bounds $\mathbb{P}(\|\tilde{x}_j\|_P \ge a)$ and transfers it to $\mathbb{P}(\|\tilde{x}_j\| \ge a)$ without converting via $\|v\| \le \|P^{-1}\|^{1/2} \|v\|_P$, which introduces a factor of $\|P^{-1}\|^2$. Without this factor, rescaling $P \mapsto c P$ ($c \to 0^+$) preserves all Lyapunov inequalities while sending $\mathcal{P}_{\mathrm{lit}}(a) \to 0$.
   - *Counterexamples*: `Papers.arxiv_2210_14595.counterexample_lemma_escape_prob_heavytail` ($P = 10^{-3} I$), `Papers.arxiv_2210_14595.counterexample_thm_moment_prob_heavytail_part2` ($P = 10^{-3} I$), and `Papers.arxiv_2210_14595.counterexample_thm_gap_heavytail` ($P = 10^{-12} I$, showing $J^{K_1, M, t} - J^{K_1} \ge 1/2 > 1/100 > 2 C_1 C_2 \tilde{\mathcal{G}}_{\mathrm{lit}} + (C_2^2 + C_3)\tilde{\mathcal{G}}_{\mathrm{lit}}^2$) in `ErrataHeavyTail.lean`.
   - *Repairs*: `lemma_escape_prob_heavytail_repaired` (`HeavyTailMoments.lean`), `thm_moment_prob_heavytail_repaired`, and `thm_gap_heavytail_repaired` (`HeavyTailSwitching.lean`) incorporate $\|P^{-1}\|^2$ and hold without assuming distributional symmetry.

5. **Clock-time transfer constants (`proof_opt.tex:140–173, 257–265`) and minor intermediate proof notation**:
   - In `proof_opt.tex:140–173` and `257–265`, transferring fourth-moment and tail bounds from the renewal subsequence $\tilde{x}_j$ (deterministic $j$) to fixed clock time $k$ treats the random last-renewal index $j(\omega) = \sup\{s : i(s) \le k\}$ as deterministic and bounds $\mathbb{P}(\|x_{k-\tau}\| \ge M/\mathcal{K} \mid k-\tau \in I)$ directly by the unconditional renewal bound. To close this step rigorously without conditioning on the random renewal event, `SwitchingGapTools.lean`, `BackwardTailAndMoments.lean`, and `GapBound.lean` use an unconditional backward-renewal decomposition, which yields explicit closed-form clock-time constants $B_4$, $E_{\mathrm{rep}}$ (prefactor $16n / \min(\rho^{-1/2}-1,1)^2$), and $\mathcal{P}_{\mathrm{esc}}(a) = 2\|P^{-1}\|^2 \|P\|_{P_0}^2 \tilde{\mu}_{4,\mathrm{sharp}} / ((1-\rho^{1/2})^7 a^4)$ in Theorems 5, 6, 9, and 10 while preserving the exact super-exponential exponent and polynomial decay rates of Corollaries 7 and 11.
   - Minor typographical slips in intermediate proof lines (`proof_safe.tex:18` printing $M$ instead of $M^2$; `proof_gauss.tex:17,29` reversing inequality signs in Bernoulli's inequality; `proof_opt.tex:142` writing the full block noise $\tilde{w}_j$ instead of the $(k - i(j))$-step truncated block noise) do not affect the validity of Lemma 1, Theorem 2, or Theorem 3, which are proved verbatim.

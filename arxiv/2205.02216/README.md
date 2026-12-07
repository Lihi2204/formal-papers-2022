# The Extremal GDoF Gain of Optimal versus Binary Power Control in $K$ User Interference Networks Is $\Theta(\sqrt{K})$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2205.02216v2` inside `namespace Papers.arxiv_2205_02216`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Yao-Chia Chan, Pouya Pezeshkpour, Chunhua Geng, and Syed A. Jafar, *"The Extremal GDoF Gain of Optimal versus Binary Power Control in $K$ User Interference Networks Is $\Theta(\sqrt{K})$"*, `arXiv:2205.02216v2` (`BPC_ArXiv.tex`).

All main GDoF characterizations in `arXiv:2205.02216v2` (Theorem 1, Theorem 2, Lemmas 1, 2, 4, and 5) hold verbatim as stated. Below we record two minor statement discrepancies encountered during formalization, together with compiling counterexamples on the paper's canonical carriers and the sharp amended statements used in the proofs.

---

### 1. Thermal Noise-Floor Boundary in Uniform Power Shifting (Lemma 3)

- **Source location**: Section IV (Key Lemmas), Lemma 3, Eq. (20) (`BPC_ArXiv.tex` lines 594–607).
- **Statement in `arXiv:2205.02216v2`**: For *any* topology $\boldsymbol{\alpha} \in \mathcal{A}_K$ and *any* power allocation vector $\boldsymbol{r} = (r_1, \dots, r_K) \in \Omega^K$, setting $r_{\max} \triangleq \max_{k \in [K]} r_k$ and $r'_k = r_k - r_{\max}$ yields $\boldsymbol{r}' \in \Omega^K$ and $d_k(\boldsymbol{\alpha}, \boldsymbol{r}) = d_k(\boldsymbol{\alpha}, \boldsymbol{r}')$ for all $k \in [K]$.
- **Note**:
  1. When every user is switched off ($r_k = -\infty$ for all $k$), $r_{\max} = -\infty$ and $r_k - r_{\max}$ is indeterminate unless at least one user is active ($r_{\max} > -\infty$).
  2. Even for finite $\boldsymbol{r} \in \Omega^K$ on a strictly active topology $\boldsymbol{\alpha} \in \mathcal{A}_K^+$, the GDoF formula (Eq. (6)) clips each interferer against the normalized unit thermal noise floor $0$ via $(\alpha_{kj} + r_j)^+ = \max\{0, \alpha_{kj} + r_j\}$. Raising all active transmit powers by $c = -r_{\max} \ge 0$ raises each desired signal $\alpha_{kk} + r_k$ by exactly $c$, while raising $\max_{j \ne k} (\alpha_{kj} + r_j)^+$ by *at most* $c$. When all interferers lie below the noise floor (for instance on the $2$-user identity topology $\boldsymbol{\alpha} = \boldsymbol{I}_2 \in \mathcal{A}_2^+$ with $\boldsymbol{r} = (-1/2, -1/2)$ and $\boldsymbol{r}' = (0, 0)$), $d_k(\boldsymbol{I}_2, \boldsymbol{r}) = 1/2 < 1 = d_k(\boldsymbol{I}_2, \boldsymbol{r}')$.
- **Counterexample in Lean**: `Papers.arxiv_2205_02216.lemma_pwr_counterexample` (`Papers/arxiv_2205_02216/KeyLemmas.lean`).
- **Amended statements in Lean**:
  - **Universal monotonicity**: `Papers.arxiv_2205_02216.userGdof_le_shiftPowerAlloc` and `sumGdof_le_shiftPowerAlloc` prove $d_k(\boldsymbol{\alpha}, \boldsymbol{r}) \le d_k(\boldsymbol{\alpha}, \boldsymbol{r}')$ for every topology $\boldsymbol{\alpha}$, every $\boldsymbol{r}$, and every upward shift $c \ge 0$.
  - **Exact equality at OPC-optimal allocations**: `Papers.arxiv_2205_02216.userGdof_shiftPowerAlloc_eq_of_opcOptimal` proves that whenever $\boldsymbol{r} \in \Omega^K$ achieves $D_{\Sigma, o}(\boldsymbol{\alpha})$ and the shifted vector remains in $\Omega^K$, componentwise equality $d_k(\boldsymbol{\alpha}, \boldsymbol{r}') = d_k(\boldsymbol{\alpha}, \boldsymbol{r})$ holds for all $k \in [K]$ (which is the exact case invoked in Subsections V-D and V-E).
  - **Exact equality for interference-limited receivers**: `Papers.arxiv_2205_02216.userGdof_shiftPowerAlloc_eq_of_interference_pos` proves exact equality whenever at least one interferer satisfies $\alpha_{kj} + r_j \ge 0$ (as in Figure 3).

---

### 2. Sub-Unit-SNR Range $0 < P < 1$ in Extremal Sum-Rate Gain (Corollary 1)

- **Source location**: Section III (Results: Extremal GDoF Gain), Corollary 1, Eq. (14) (`BPC_ArXiv.tex` lines 435–450), and Section V-F (lines 1131 and 1140).
- **Statement in `arXiv:2205.02216v2`**: Defines the extremal finite-SNR sum-rate gain by taking the supremum over $\boldsymbol{\alpha} \in \mathcal{A}_K$ and $P \ge 0$:
  $$\eta_K = \sup_{\boldsymbol{\alpha} \in \mathcal{A}_K,\, P \ge 0} \frac{R_{\Sigma, o}(\boldsymbol{\alpha}, P)}{R_{\Sigma, b}(\boldsymbol{\alpha}, P)},$$
  and states that $\eta_K = \mu_K$ for $K = 2, 3, 4$ ($1, 3/2, 2$, respectively).
- **Note**: In Section II (`BPC_ArXiv.tex` line 191), the power allocation variables $r_i \le 0$ ($\boldsymbol{r} \in \Omega^K$) parameterize the unit transmit power constraint via $\mathbb{E}[\lvert X_i\rvert^2] = P^{r_i} \le 1$. That equivalence holds for $P \ge 1$ ($\ge 0\,\mathrm{dB}$), where $r_i \in [-\infty, 0]$ maps $P^{r_i}$ onto $[0, 1]$. For $0 < P < 1$, however, $x \mapsto P^x$ is strictly decreasing: negative exponents $r_1 \to -\infty$ in $\Omega^K$ send $P^{r_1} \to +\infty$, driving $R_\Sigma(\boldsymbol{\alpha}, P, \boldsymbol{r}) \to +\infty$ while $R_{\Sigma, b}(\boldsymbol{\alpha}, P)$ remains bounded (for example, on the zero topology $\mathbf{0} \in \mathcal{A}_K$ at $P = 1 / 2$, $1 \le R_{\Sigma, b}(\mathbf{0}, 1 / 2) \le K$ whereas $R_\Sigma(\mathbf{0}, 1 / 2, \boldsymbol{r})$ is unbounded above over $\boldsymbol{r} \in \Omega^K$).
- **Counterexamples in Lean**: `Papers.arxiv_2205_02216.not_bddAbove_image_sumRate_of_lt_one`, `Papers.arxiv_2205_02216.cor_sum_rate_gain_sub_unit_snr_counterexample`, and `Papers.arxiv_2205_02216.exists_sub_unit_snr_sumRate_ratio_gt` (`Papers/arxiv_2205_02216/SumRateGain.lean`).
- **Amended statement in Lean**: Defining `Papers.arxiv_2205_02216.extremalSumRateGain` over $\boldsymbol{\alpha} \in \mathcal{A}_K$ and $P \ge 1$ preserves the unit transmit power constraint $P^{r_i} \in [0, 1]$ and yields the exact identities $\eta_2 = 1$, $\eta_3 = 3 / 2$, and $\eta_4 = 2$ (`Papers.arxiv_2205_02216.extremalSumRateGain_small_networks` and `extremalSumRateGain_eq_extremalGdofGain_of_le_four` in `Papers/arxiv_2205_02216/SumRateGain.lean`).

## Source & Attribution

- **Title**: *The Extremal GDoF Gain of Optimal versus Binary Power Control in $K$ User Interference Networks Is $\Theta(\sqrt{K})$*
- **Author(s)**: Yao-Chia Chan, Pouya Pezeshkpour, Chunhua Geng, Syed A. Jafar
- **Copyright**: Copyright © 2022 Yao-Chia Chan, Pouya Pezeshkpour, Chunhua Geng, Syed A. Jafar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.02216 (`arXiv:2205.02216v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every mathematical definition, network construction, lemma, theorem, corollary, and proof in `arXiv:2205.02216v2` (`BPC_ArXiv.tex`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or conditional hypotheses:

- **Two-user TIN binary power-control foundation (`PaperLib`)**: The classical two-user treating-interference-as-noise (TIN) sum-rate maximization result of Ebrahimi, Maddah-Ali, and Khandani (2006) and Gjendemsjø, Gesbert, Øien, and Kiani (2008) cited in Corollary 1 is proved from scratch under standard Lean axioms in `PaperLib.InformationTheory.ChannelCapacity.BinaryPowerControl` (`InformationTheory.twoUserTinSumRate_le_four_corners`, `InformationTheory.isGreatest_twoUserTinSumRate_Icc`).
- **Non-theorem simulation figure**: The numerical finite-SNR plot for $K = 9$ in Section VII is an illustrative numerical comparison rather than a theorem statement; the underlying $m^2$-user hierarchical topology and its asymptotic high-SNR sum-rate ratio limit are formalized in `HierarchicalNetwork.lean`, `Defs.lean`, and `SumRateGain.lean`.
- **Formalization notes**: Two statement discrepancies in `arXiv:2205.02216v2` (the thermal noise-floor boundary on non-optimal power shifts in Lemma 3 and the $P \ge 1$ transmit-power normalization range in Corollary 1) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map & Main Results

- `Papers/arxiv_2205_02216.lean`: Top-level umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2205_02216/Defs.lean`:
  - Channel-strength topologies `TopologySet K` ($\mathcal{A}_K$), optimal power-control exponent vectors `PowerAllocSet K` ($\Omega^K = [-\infty, 0]^K$ via `WithBot ℝ`), and binary power-control exponent vectors `BinaryPowerAllocSet K` ($\Omega_b^K = \{-\infty, 0\}^K$) with subset allocations `binaryPowerAlloc S`.
  - Finite-SNR TIN rates (`userRate`, `sumRate`, `opcSumRate`, `bpcSumRate`), GDoF functions (`userGdof`, `sumGdof`), and high-SNR limits `tendsto_userRate_div_logb_atTop` and `tendsto_sumRate_div_logb_atTop` (Eq. (6)).
- `Papers/arxiv_2205_02216/GdofBasic.lean`:
  - Optimal and binary sum GDoF (`opcSumGdof`, `bpcSumGdof`), compactness and attainment of optimal power allocations (`exists_mem_powerAllocSet_sumGdof_eq_opcSumGdof`, `exists_finset_sumGdof_binaryPowerAlloc_eq_bpcSumGdof`), single-user and cardinality bounds (`opcSumGdof_div_bpcSumGdof_le_natCast`), strictly active topologies `ActiveTopologySet K` ($\mathcal{A}_K^+$), extremal GDoF gain `extremalGdofGain K` ($\mu_K$), and extremal finite-SNR sum-rate gain `extremalSumRateGain K` ($\eta_K$).
- `Papers/arxiv_2205_02216/KeyLemmas.lean`:
  - User-relabeling invariance (`opcSumGdof_permTopology`, `bpcSumGdof_permTopology`) and the two-user illustrative topologies `activeExampleTopology2` and `inactiveExampleTopology2`.
  - **Lemma 1**: `extremalActiveGdofGain_mono_succ` and `extremalActiveGdofGain_mono`.
  - **Lemma 2**: `extremalGdofGain_le_max_pred` and `extremalGdofGain_succ_le_max`.
  - **Lemma 3**: universal monotonicity `userGdof_le_shiftPowerAlloc`, exact invariance at OPC-optimal allocations `userGdof_shiftPowerAlloc_eq_of_opcOptimal` and interference-limited receivers `userGdof_shiftPowerAlloc_eq_of_interference_pos`, noise-floor counterexample `lemma_pwr_counterexample`, and canonical ordered optimal allocations `exists_ordered_opcOptimal_of_mem_activeTopologySet`.
  - **Lemma 4**: lifted cross-link topology `liftedTopology` (Eq. (30)) and ordered-subset binary sum-GDoF lower bounds `bpcSumGdof_ge_single_bound` (Eq. (24)) and `bpcSumGdof_ge_subset_bound` (Eq. (23)).
- `Papers/arxiv_2205_02216/HierarchicalNetwork.lean`:
  - Hierarchical $m$-tier $m^2$-user network `hierarchicalSquareTopology m` (Figure 2) with power allocation `hierarchicalPowerAlloc m`, achieving `sumGdof = m^2` and exact `bpcSumGdof = m`, padded to $K \ge m^2$ (`paddedHierarchicalTopology`) to establish the lower bound `exists_topology_gdofGain_ge_of_sq_le` (Eq. (40)) and `natSqrt_le_extremalGdofGain`.
- `Papers/arxiv_2205_02216/SquareUpperBound.lean`:
  - **Lemma 5**: contiguous-block bound `bpcSumGdof_ge_contiguous_bound`, three-family combinatorial partition proof of `extremalActiveGdofGain_sq_le` (Eq. (41)), and combined two-part theorem `lemma_sq_bounds`.
- `Papers/arxiv_2205_02216/SmallNetworks.lean`:
  - **Theorem 1**: `extremalGdofGain_two` ($\mu_2 = 1$), `extremalGdofGain_three` ($\mu_3 = 3 / 2$), `extremalGdofGain_four` ($\mu_4 = 2$), `extremalGdofGain_five` ($\mu_5 = 9 / 4$), `extremalGdofGain_six` ($\mu_6 = 41 / 16$), bundled as `extremalGdofGain_small_networks`, together with the explicit extremal topologies `extremalTopology3`–`extremalTopology6` (Figure 1) and non-monotonicity of successive relative increases `extremalGdofGain_relative_increases` (Observation 3).
- `Papers/arxiv_2205_02216/SumRateGain.lean`:
  - **Corollary 1**: high-SNR lower bound `extremalGdofGain_le_extremalSumRateGain` ($\mu_K \le \eta_K$), pairwise two-user sum-rate subadditivity `userRate_pair_le_bpcSumRate`, exact values `extremalSumRateGain_small_networks` ($\eta_2 = 1$, $\eta_3 = 3 / 2$, $\eta_4 = 2$) for $P \ge 1$, and sub-unit-SNR counterexamples `not_bddAbove_image_sumRate_of_lt_one`, `cor_sum_rate_gain_sub_unit_snr_counterexample`, and `exists_sub_unit_snr_sumRate_ratio_gt`.
- `Papers/arxiv_2205_02216/Asymptotics.lean`:
  - **Theorem 2 & Observation 4**: non-asymptotic sandwich `extremalGdofGain_sandwich` ($\lfloor\sqrt{K}\rfloor \le \mu_K \le \frac{5}{2}\sqrt{K}$ for all $K$), perfect-square bounds `extremalGdofGain_sq_bounds` ($m \le \mu_{m^2} \le \frac{3}{2} m - \frac{1}{2}$), boundedness/coboundedness witnesses, `extremalGdofGain_liminf_limsup_bounds` ($1 \le \liminf_{K \to \infty} (\mu_K / \sqrt{K}) \le \limsup_{K \to \infty} (\mu_K / \sqrt{K}) \le 5 / 2$), and `extremalGdofGain_isTheta_sqrt` ($\mu_K = \Theta(\sqrt{K})$).

# On the Asymptotic Capacity of Information Theoretical Privacy-preserving Epidemiological Data Collection

Lean 4 formalization of Jiale Cheng, Nan Liu, and Wei Kang, *"On the Asymptotic Capacity of Information Theoretical Privacy-preserving Epidemiological Data Collection"* (`arXiv:2212.05914v1`, DOI: `10.3390/e25040625`).

## Mathematical Overview & Scope

Every compiled definition, scheme construction, lemma, theorem, and remark in `arXiv:2212.05914v1` is formalized and proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- **System Model & Operational Capacity (`Defs.lean`)**: Formalizes the $K$-user, $N$-server, $E$-colluding-server distributed linear-aggregation model (`EpidemiologicalScheme`) over an arbitrary finite field $F = GF_q$, including i.i.d. uniform user messages $W_{[1:K]} \in (F^L)^K$, upload privacy against up to $E$ colluding servers (Eq. (3)), deterministic upload/query generation (Eqs. (4), (7)), $\mathbf{f}$-oblivious deterministic server answer computation (Eq. (9)), message-query independence (Eq. (8)), collector reconstruction (Eq. (10)) with operational worst-case error probability $P_e = \max_{\mathbf{f}} \Pr\{\hat{W}^{\mathbf{f}} \ne W^{\mathbf{f}}\}$ and derived Fano decodability bound (`decodability_fano`, `decodability`, Eq. (12)), user privacy against the data collector (Eq. (13)), literal single-server data-collector privacy (Eq. (14), deriving upload-extended invariance `collector_privacy_server_with_uploads`), communication rate $R(\mathbf{f}) = L / \sum_{n=1}^N H_q(A_n^{\mathbf{f}})$ (Eq. (15), invariant across all nonzero $\mathbf{f}$ for $K \ge 2$), and the operational $\epsilon$-error capacity `capacity F K N E` ($C := \sup R$ over sequences with $L_j \to \infty$ and $P_e \to 0$).
- **Information-Theoretic Converse (`Converse.lean`)**: Formalizes Section IV ($E < N - 1$) and Section VI ($E \ge N - 1$), proving Lemmas 1–4 (Eqs. (17), (22), (23), (29)), the finite-$K$ geometric-sum converse upper bound $\overline{R}(N, E, K)$, operational capacity upper bounds (`capacity_le_converseFiniteBound`), the asymptotic limit $\frac{N - E - 1}{N}$ as $K \to \infty$, the $O(1/K) \to 0$ bound when $N = E + 1$, and operational infeasibility (`capacity_eq_zero_of_le`) when $N \le E$.
- **Cross Subspace Alignment Achievability (`Achievability.lean`, `MultiRound.lean`)**: Formalizes the Section V Cross Subspace Alignment (CSA) scheme (`csaScheme`) for $N = L + E + 1$ servers, proving the Cauchy–Vandermonde answer decomposition (Eq. (44)), zero-error reconstruction (`csaReconstruct_csaAnswer`), user privacy against $E$ colluding servers via shifted Vandermonde invertibility (Eq. (47)), server-query distributional indistinguishability (Eq. (14)), and user privacy against the data collector (Eq. (13)). `MultiRound.lean` establishes existence of valid CSA nodes and poles over any finite field with $|F| \ge 2 N - E - 1$ (`exists_csa_nodes_and_poles`), lifts the CSA block scheme to $t$ parallel rounds of growing message length $L = t(N - E - 1) \to \infty$ (`csaMultiRoundScheme`), and proves operational achievability (`isAchievableRate_csa`) and the operational capacity lower bound $\frac{N - E - 1}{N} \le C_F(K, N, E)$ (`le_capacity_of_lt`).
- **Main Results, Witnesses & Formalization Notes Verification (`MainResults.lean`)**: Proves operational Theorem 1 (Eq. (16), `theorem1_asymptotic_capacity`, `theorem1_asymptotic_capacity_of_lt`, `theorem1_asymptotic_capacity_of_ge`), Remark 1 on the strict positive gap between $\overline{R}(N, E, K)$ and $\frac{N - E - 1}{N}$ for finite $K$ (`remark1_converseFiniteBound_sub_achievable`, `remark1_finite_K_strict_gap`, `remark1_converseFiniteBound_strictAnti`), an explicit non-vacuous CSA instantiation over $\mathbb{F}_p$ for any prime $p \ge 5$ sandwiching both scheme rate and `capacity (ZMod p) 2 3 1` in $[1/3, 4/9]$ (`csaSchemeZMod_nonvacuity_witness`), and a 4-server `EpidemiologicalScheme` counterexample (`lemma4_pointwise_counterexample_zmod`) illustrating the subset-averaged formulation of Lemma 4 (see `## Formalization Notes`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2212.05914.lean` | Public umbrella importing all paper modules |
| `Papers/arxiv-2212.05914/Entropy.lean` | $q$-ary normalized Shannon/conditional entropy, mutual information, Fano's inequality, conditional polymatroid rank, and Han's subset-average inequality |
| `Papers/arxiv-2212.05914/Defs.lean` | Section II system model (`EpidemiologicalScheme`), derived Fano decodability, upload-extended privacy, rate invariance, and operational capacity `capacity` |
| `Papers/arxiv-2212.05914/Converse.lean` | Section IV ($E < N - 1$) and Section VI ($E \ge N - 1$) converse proofs (Lemmas 1–4 and operational capacity upper bounds) |
| `Papers/arxiv-2212.05914/Achievability.lean` | Section V single-block Cross Subspace Alignment (CSA) scheme construction, Cauchy–Vandermonde decodability, and privacy proofs |
| `Papers/arxiv-2212.05914/MultiRound.lean` | Field-size node/pole existence, $t$-round parallel CSA scheme ($L = t(N - E - 1) \to \infty$), operational achievability, and capacity lower bound |
| `Papers/arxiv-2212.05914/MainResults.lean` | Section III operational Theorem 1 (Eq. (16)), Remark 1, $\mathbb{F}_p$ CSA non-vacuity witness, and Lemma 4 counterexample |
| `PaperLib/LinearAlgebra/Determinant/CauchyVandermonde.lean` | Reusable Cauchy–Vandermonde matrix definition, kernel triviality, and determinant/invertibility criterion over arbitrary fields |

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in Jiale Cheng, Nan Liu, and Wei Kang, *"On the Asymptotic Capacity of Information Theoretical Privacy-preserving Epidemiological Data Collection"* (`arXiv:2212.05914v1`, `main.tex`) during formalization in Lean 4.

### 1. Lemma 4 (Eq. (29), Section IV, lines 315–337): Subset-Averaged vs. Pointwise Subset Inequality

- **Compiled source statement (`main.tex`, lines 315–321, Eq. (29))**: Lemma 4 is stated for an arbitrary fixed server subset $\mathcal{E} \subseteq [1:N]$ of cardinality $|\mathcal{E}| = E$:
  $$\left(1 - \frac{E}{N}\right) H(A_{[1:N]}^{\mathbf{f}} \mid Q_{[1:N]}^{\mathbf{f}}, Z') \ge L + H(A_{[1:N]\setminus\mathcal{E}}^{\mathbf{f}} \mid W^{\mathbf{f}}, D_{[1:K],\mathcal{E}}, Q_{[1:N]}^{\mathbf{f}}, Z') - o(L).$$
- **Discrepancy in proof step (Eq. (34), line 331)**: Eqs. (30)–(33) (lines 325–330) establish the per-subset inequality
  $$H(A_{[1:N]}^{\mathbf{f}} \mid Q_{[1:N]}^{\mathbf{f}}, Z') \ge L + H(A_{\mathcal{E}}^{\mathbf{f}} \mid Q_{\mathcal{E}}^{\mathbf{f}}, Z') + H(A_{[1:N]\setminus\mathcal{E}}^{\mathbf{f}} \mid W^{\mathbf{f}}, D_{[1:K],\mathcal{E}}, Q_{[1:N]}^{\mathbf{f}}, Z') - o(L).$$
  To lower-bound $H(A_{\mathcal{E}}^{\mathbf{f}} \mid Q_{\mathcal{E}}^{\mathbf{f}}, Z')$ by $\frac{E}{N} H(A_{[1:N]}^{\mathbf{f}} \mid Q_{[1:N]}^{\mathbf{f}}, Z')$, Eq. (35) (line 336) invokes Han's inequality:
  $$\sum_{\mathcal{E} \subseteq [1:N],\, |\mathcal{E}| = E} H(A_{\mathcal{E}}^{\mathbf{f}} \mid Q_{\mathcal{E}}^{\mathbf{f}}) \ge \frac{E}{N} \binom{N}{E} H(A_{[1:N]}^{\mathbf{f}} \mid Q_{[1:N]}^{\mathbf{f}}).$$
  Because Han's inequality bounds the *average* over all $\binom{N}{E}$ size-$E$ subsets $\mathcal{E} \subseteq [1:N]$, the conclusion holds in subset-averaged form (and hence for at least one size-$E$ subset $\mathcal{E}$), but need not hold pointwise for every fixed subset $\mathcal{E}$ when the server scheme is asymmetric.
- **Counterexample (`MainResults.lean`, `lemma4_pointwise_counterexample_zmod`)**: Starting from the 3-server CSA scheme over $\mathbb{F}_p$ for any prime $p \ge 5$ (`csaSchemeZMod`, with $K = 2, N_0 = 3, E = 1, L = 1, P_e = 0$) and adjoining a 4th idle server (0-indexed `n = 3`) via `EpidemiologicalScheme.padIdleServer` that receives constant shares/queries and outputs constant answer $0$, we obtain a valid 4-server `EpidemiologicalScheme` satisfying every standing assumption of Section II with $P_e = 0$ (and hence zero Fano slack). For $\mathbf{f} = (1, 0) \ne 0$ and the size-$1$ idle-server subset $\mathcal{E} = \{4\}$ (0-indexed `{3}` in Lean), we have $H_q(A_{\mathcal{E}}^{\mathbf{f}} \mid Q_{\mathcal{E}}^{\mathbf{f}}, Z') = 0$ and $1 + H_q(A_{[1:4]\setminus\mathcal{E}}^{\mathbf{f}} \mid W^{\mathbf{f}}, D_{[1:2],\mathcal{E}}, Q_{[1:4]}^{\mathbf{f}}, Z') = H_q(A_{[1:4]}^{\mathbf{f}} \mid Q_{[1:4]}^{\mathbf{f}}, Z') \ge 1$, so $(1 - \frac{1}{4}) H_q(A_{[1:4]}^{\mathbf{f}} \mid Q_{[1:4]}^{\mathbf{f}}, Z') < 1 + H_q(A_{[1:4]\setminus\mathcal{E}}^{\mathbf{f}} \mid W^{\mathbf{f}}, D_{[1:2],\mathcal{E}}, Q_{[1:4]}^{\mathbf{f}}, Z')$.
- **Verified repair (`Converse.lean`)**: Averaging the per-subset inequality (`lemma4_pointwise_split`) over all $\mathcal{E} \in \binom{[1:N]}{E}$ and applying conditional Han's inequality (`han_inequality_answerSub`) yields the exact subset-averaged inequality (`lemma4_converse_initial_avg`) and guarantees the existence of a size-$E$ subset $\mathcal{E}$ satisfying Eq. (29) (`lemma4_exists_subset_converse_initial`). Choosing such a subset $\mathcal{E}$ suffices verbatim for Eq. (36) and the proof of Theorem 1 (Eq. (16)).

### 2. Minor Typographical Index Slips

- **Coefficient vector ambient dimension (Section II line 158, Lemma 2 line 283)**: The text writes $\mathbf{f} \in GF_q^N$ in two places, whereas Eq. (5) ($W^{\mathbf{f}} = \sum_{k=1}^K f_k W_k$) and lines 169, 197, 261, and 316 specify $\mathbf{f} \in GF_q^K$. The formalization uses the $K$-user coefficient space `Fin K → F` throughout.
- **CSA polynomial shift and Vandermonde entry indices (Section V, Eqs. (46), (47), (53), lines 498, 515, 572)**: Eqs. (46) and (53) print $(1 + \alpha_n)^e$ for the $l$-th message symbol in place of $(l + \alpha_n)^e$ from Eq. (38) (line 368), and Eq. (47) prints $(l + \alpha_1)^E$ in the $(E, 2)$ entry of $V_E$ in place of $(l + \alpha_E)^2$. The formalization uses $(\iota_l + \alpha_n)^{e+1}$ consistently.
- **Achievable rate inequality direction (Section II, line 234)**: The prose defines $R$ to be achievable via schemes with "communication rate less than or equal to $R$" while maximizing $C := \sup R$; the intended direction is rate at least $R$, matching Section V (lines 580–585).

## Source & Attribution

- **Title**: *On the Asymptotic Capacity of Information Theoretical Privacy-preserving Epidemiological Data Collection*
- **Author(s)**: Jiale Cheng, Nan Liu, Wei Kang
- **Copyright**: Copyright © 2022 Jiale Cheng, Nan Liu, Wei Kang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05914 (`arXiv:2212.05914v1`); DOI: https://doi.org/10.3390/e25040625; arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

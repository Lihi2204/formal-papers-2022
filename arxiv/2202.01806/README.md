# Formalization of `arXiv:2202.01806v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bo Jiang, Mohamed Seif, Ravi Tandon, and Ming Li, *Answering Count Queries for Genomic Data with Perfect Privacy*, `arXiv:2202.01806v2` (IEEE Transactions on Information Forensics and Security, `10.1109/TIFS.2023.3288812`), verified against `main.tex` and the figures `geno_sys1.ps`, `example.eps`, and `HMM1.ps` (§V-E HMM generation diagram).

## Source & Attribution

- **Title**: *Answering Count Queries for Genomic Data with Perfect Privacy*
- **Author(s)**: Bo Jiang, Mohamed Seif, Ravi Tandon, Ming Li
- **Copyright**: Copyright © 2022 Bo Jiang, Mohamed Seif, Ravi Tandon, Ming Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.01806 (`arXiv:2202.01806v2`); DOI: https://doi.org/10.1109/TIFS.2023.3288812; TIFS.2023.3288812
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, proposition, corollary, example, non-vacuity witness, and counterexample in `Papers.arxiv_2202_01806` is proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.
- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2202_01806` and exported via `Papers/arxiv_2202_01806.lean`.
- **Mathematical Scope & Errata**:
  - **Theorems 1–5** and **Remark 1** hold faithfully as stated.
  - **Corollary 1**, **Remark 2**, **Proposition 1**, **Corollary 2**, and intermediate steps in **Appendices B, C, D, and E** contain localized statement or formula discrepancies in `arXiv:2202.01806v2`. Exact counterexamples (under standard Lean axioms) and sharp repaired statements are proved in Lean and documented in [Formalization Notes](#formalization-notes).
  - Section V's Monte Carlo / Hidden Markov Model empirical plots and differential-privacy comparison simulations (§V-A, §V-C–E) are numerical experiments rather than mathematical theorems; the mathematical symmetric first-order Markov prior model (`genomicMarkovTransition`, `genomicMarkovPrior`) and all analytical comparison setups from §IV–V are formalized with joint non-vacuity witnesses (`LocalExamples.lean`, `ErrataWitnesses.lean`).

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2202_01806/Defs.lean) | §III–IV, Eqs. `(1)`–`(8)`, `(11)`–`(13)` | `GenomicBase`, `nonSensitiveQueryLocs`, `overlapLocs`, `localQueryAns`, `aggQueryAns`, `marginalPMF`, `blockProb`, `condBlockProb`, `minCondBlockProb`, `overlapMismatchProb`, `dependenceRatio`, `localMech1`, `localMech2`, `IsLocallyPerfectlyPrivate`, `localErrorProb`, `localAggEAE`, `centralMech`, `IsCentrallyPerfectlyPrivate`, `IsCentrallyPerUserPrivate`, `centralEAE` |
| [LocalPrivacy.lean](Papers/arxiv_2202_01806/LocalPrivacy.lean) | §IV-A, Thms 1–2, Rmk 1, App. A | `factorizedChannel`, `dualFactorizedChannel`, `localMech1_isLocallyPerfectlyPrivate`, `localMech2_isLocallyPerfectlyPrivate`, `localErrorProb_localMech1_le_half`, `localErrorProb_localMech2_le_half`, `localErrorProb_localMech1_gt_half`, `localErrorProb_localMech2_gt_half`, `localErrorProb_localMech1_le_factorizedChannel`, `localErrorProb_localMech2_le_dualFactorizedChannel`, `localMech1_eq_of_marginalPMF_union_eq`, `localMech2_eq_of_marginalPMF_union_eq` |
| [LocalBounds.lean](Papers/arxiv_2202_01806/LocalBounds.lean) | §IV-A (`main.tex:202-205`, Prop. 1), App. D | `localError10`, `localError01`, `localAggEAE_le_sum_localErrorProb`, `abs_sum_localError_diff_le_localAggEAE`, `localAggEAE_iid_eq_mul_localErrorProb_iff`, `localAggEAE_iid_eq_mul_localErrorProb_of_or`, `localAggEAE_iid_localMech1_eq_of_gt_half`, `localAggEAE_iid_localMech2_eq_of_le_half` |
| [LocalLowerBound.lean](Papers/arxiv_2202_01806/LocalLowerBound.lean) | §IV-A, Thm 3 (`thm:lowerbound`), App. B | `invBinEntropy`, `localErrorLowerBound`, `indepFun_snd_restrict_of_isLocallyPerfectlyPrivate`, `toReal_mutualInfoRV_query_snd_le_condEntropy_sensitive`, `toReal_mutualInfoRV_query_snd_le_condEntropy_nonSensitive_overlap`, `localErrorLowerBound_le_localErrorProb` |
| [LocalTightness.lean](Papers/arxiv_2202_01806/LocalTightness.lean) | §IV-A, Rmk 2, App. C | `localErrorLowerBound_eq_of_disjoint`, `remark2_disjoint_full_dep`, `remark2_disjoint_indep_query`, `remark2_disjoint_indep_block`, `remark2_subset` |
| [LocalUniform.lean](Papers/arxiv_2202_01806/LocalUniform.lean) | §IV-A, Cor. 1 | `blockProb_uniformProd`, `overlapMismatchProb_uniformProd`, `localErrorProb_localMech1_uniformProd_le_half`, `localErrorProb_localMech2_uniformProd_le_half`, `corollary1_uniformProd_lt_half`, `corollary1_uniformProd_le_half_of_three_le_card`, `corollary1_uniformProd_gt_half` |
| [LocalIllustrativeExample.lean](Papers/arxiv_2202_01806/LocalIllustrativeExample.lean) | §IV-A Illustrative Example, Fig. 2 (`numerical`) | `exampleQueryLocs`, `exampleRef`, `exampleCase1SensitiveLocs`, `exampleCase2SensitiveLocs`, `localMech1_exampleCase1_apply`, `localMech2_exampleCase1_apply`, `localMech1_exampleCase2_apply`, `localMech2_exampleCase2_apply` |
| [MarkovPrior.lean](Papers/arxiv_2202_01806/MarkovPrior.lean) | §V Markov transition model | `genomicMarkovTransition`, `genomicMarkovPrior`, `genomicMarkovPrior_quarter_eq_prodPMF`, `genomicBasePMF` |
| [MarkovExampleMarginals.lean](Papers/arxiv_2202_01806/MarkovExampleMarginals.lean) | §V, §V-B marginals | `blockProb_markov4_pair01`, `toReal_jointMarginalPMF_markov4_case1`, `toReal_jointMarginalPMF_markov4_case2`, `case2_condBlockProb_eq`, `case2_all_supported` |
| [LocalExamples.lean](Papers/arxiv_2202_01806/LocalExamples.lean) | §IV-A, §V-B joint witnesses | `witness_case1_intermediate`, `witness_case2_low_mismatch`, `witness_case2_high_mismatch_markov`, `witness_case2_high_mismatch_iid`, `witness_skewed_mech2_beats_mech1` |
| [CentralMechanism.lean](Papers/arxiv_2202_01806/CentralMechanism.lean) | §IV-B, Thms 4–5, Apps. E–F | `centralMech_isCentrallyPerfectlyPrivate`, `isCentrallyPerUserPrivate_of_isCentrallyPerfectlyPrivate`, `centralMech_isCentrallyPerUserPrivate`, `centralMech_eq_pure_of_centralDependenceRatio_eq_one`, `centralMech_eq_aggAnsPMF_of_centralDependenceRatio_eq_zero`, `centralEAE_centralMech_eq` |
| [CentralUniform.lean](Papers/arxiv_2202_01806/CentralUniform.lean) | §IV-B uniform / binomial laws | `matchCount`, `overlapMismatchProb_uniform_eq`, `toReal_aggAnsPMF_uniform_eq_binomial`, `centralCondProb_uniform_eq_binomial` |
| [CentralCorollaries.lean](Papers/arxiv_2202_01806/CentralCorollaries.lean) | §IV-B Illustrative Example, Cor. 2 | `centralEAE_centralMech_uniform_of_disjoint`, `centralEAE_centralMech_uniform_of_overlapMismatchProb_lt_half`, `centralEAE_centralMech_uniform_of_three_le_card`, `centralEAE_centralMech_uniform_eq`, `centralExample_aggAnsPMF_toReal`, `centralExample_centralCondProb_eq_sum` |
| [ErrataWitnesses.lean](Papers/arxiv_2202_01806/ErrataWitnesses.lean) | Counterexamples & central witness | `erratum_corollary1_binary_half`, `erratum_remark2_subset_nonzero`, `erratum_remark2_disjoint_indep_query_mech2_pos`, `erratum_prop1_localMech1_strict_lt`, `erratum_prop1_localMech2_strict_lt`, `erratum_corollary2_binary_half_nonzero`, `erratum_corollary2_formula_k2_mismatch`, `erratum_corollary2_formula_k1_nonempty_sdiff`, `erratum_appendixB_cmi_ne_mi`, `erratum_appendixE_marginal_mismatch`, `witness_central_illustrative_markov` |

## Formalization Notes

### Formalization Errata and Statement Discrepancies (`arXiv:2202.01806v2`)

Source: Bo Jiang, Mohamed Seif, Ravi Tandon, Ming Li, *Answering Count Queries for Genomic Data with Perfect Privacy*, `arXiv:2202.01806v2` (`main.tex`).

All five main theorems (**Theorems 1–5**) in `arXiv:2202.01806v2` hold under their stated definitions and are formalized without modification. Below we record the mathematical discrepancies encountered in corollaries, remarks, propositions, and appendix calculations, together with compiling counterexamples (proved under standard Lean axioms) and the corresponding sharp/repaired statements formalized in `Papers.arxiv_2202_01806`.

### 1. Corollary 1 (`main.tex:371-373`) — Boundary Case $|\mathcal{X}| = 2, \mathcal{E} = 1/2$

- **Compiled statement (`main.tex:371-373`)**: For i.i.d. uniform genomic sequences over a finite alphabet $\mathcal{X}$ with $\lambda = |\mathcal{X}|^{-|\mathcal{L}|}$, Corollary 1 states that if $\mathcal{E} \le 0.5$, then $\min\{P^{(k)}_{e,1}, P^{(k)}_{e,2}\} = 0$, and if $\mathcal{E} > 0.5$, then $\min\{P^{(k)}_{e,1}, P^{(k)}_{e,2}\} = \lambda$.
- **Discrepancy**: Under the uniform prior, $\mathcal{E} = 1 - |\mathcal{X}|^{-|\mathcal{L} \cap \mathcal{S}|}$. When $|\mathcal{X}| = 2$ and $|\mathcal{L} \cap \mathcal{S}| = 1$, we obtain $\mathcal{E} = 1/2 \le 0.5$, whereas Theorem 2 yields $P^{(k)}_{e,1} = P^{(k)}_{e,2} = |\mathcal{X}|^{-|\bar{\mathcal{L}}|} \cdot \mathcal{E} = |\mathcal{X}|^{-|\mathcal{L}|} = \lambda > 0$.
- **Counterexample**: `Papers.arxiv_2202_01806.erratum_corollary1_binary_half` (`Papers/arxiv_2202_01806/ErrataWitnesses.lean`), on `Bool` (`|\mathcal{X}| = 2`) with $N = 1$, $\mathcal{L} = \mathcal{S} = \{0\}$, proving $\mathcal{E} = 1/2 \le 1/2$ and $P_{e,1} = P_{e,2} = \min\{P_{e,1}, P_{e,2}\} = 1/2 \ne 0$.
- **Repairs formalized**:
  - `Papers.arxiv_2202_01806.corollary1_uniformProd_lt_half`: $\mathcal{E} < 1/2 \implies \min\{P_{e,1}, P_{e,2}\} = 0$ for every finite nonempty alphabet $\mathcal{X}$.
  - `Papers.arxiv_2202_01806.corollary1_uniformProd_le_half_of_three_le_card`: $\mathcal{E} \le 1/2 \implies \min\{P_{e,1}, P_{e,2}\} = 0$ whenever $|\mathcal{X}| \ge 3$ (covering the genomic alphabet `GenomicBase` of size $4$).
  - `Papers.arxiv_2202_01806.corollary1_uniformProd_gt_half`: $\mathcal{E} > 1/2 \implies \min\{P_{e,1}, P_{e,2}\} = |\mathcal{X}|^{-|\mathcal{L}|}$.

### 2. Remark 2(2) (`main.tex:394-395`, `main.tex:910`) — Error When $\mathcal{L} \subseteq \mathcal{S}$

- **Compiled statement (`main.tex:394-395`, `main.tex:910`)**: Remark 2(2) writes "When $\mathcal{L} \in \mathcal{S}$: $LB(P_e) = \min\{P_{e,1}, P_{e,2}\} = 0$, which is a special case of $I(A^{(k)}; \mathbf{X}^{(k)}_{\mathcal{S}}) = h(A^{(k)})$", and Appendix C (`main.tex:910`) writes $H(A \mid \mathbf{X}_{\mathcal{S}}) = H(A_{\bar{\mathcal{L}}} \mid A_{\mathcal{L}\cap\mathcal{S}}) = 0$ and reduces to sub-case (a).
- **Discrepancy**: Here $\mathcal{L} \in \mathcal{S}$ denotes set inclusion $\mathcal{L} \subseteq \mathcal{S}$. In sub-case (a) ($I(A; \mathbf{X}_{\mathcal{S}}) = h(A)$), both $LB(P_e)$ and $\min\{P_{e,1}, P_{e,2}\}$ equal $\min\{P_A(0), P_A(1)\}$, which is nonzero whenever $A$ is non-degenerate.
- **Counterexample**: `Papers.arxiv_2202_01806.erratum_remark2_subset_nonzero` (`Papers/arxiv_2202_01806/ErrataWitnesses.lean`), on `GenomicBase` with $N = 1$, $\mathcal{L} = \mathcal{S} = \{0\}$, $v_0 = A$, and uniform prior, proving $\mathcal{L} \subseteq \mathcal{S}$ while $LB(P_e) = \min\{P_{e,1}, P_{e,2}\} = 1/4 \ne 0$.
- **Repair formalized**: `Papers.arxiv_2202_01806.remark2_subset` (`Papers/arxiv_2202_01806/LocalTightness.lean`), proving that $\mathcal{L} \subseteq \mathcal{S}$ implies $LB(P_e) = \min\{P_{e,1}, P_{e,2}\} = \min\{P_A(0), P_A(1)\}$.

### 3. Remark 2(1)(b) Intermediate Identity in Appendix C (`main.tex:392`, `main.tex:902`)

- **Compiled statement (`main.tex:392`, `main.tex:902`)**: When $\mathcal{L} \cap \mathcal{S} = \emptyset$ and $I(A^{(k)}; \mathbf{X}^{(k)}_{\mathcal{S}}) = 0$, Remark 2(1)(b) claims $LB(P_e) = \min\{P_{e,1}, P_{e,2}\} = 0$, and Appendix C (`main.tex:902`) writes $P_{e,1} = P_{e,2} = 0$.
- **Discrepancy**: Query-level independence $I(A; \mathbf{X}_{\mathcal{S}}) = 0$ implies $P_{e,1} = 0$, so the headline Remark 2(1)(b) equality $\min\{P_{e,1}, P_{e,2}\} = 0$ holds. However, $P_{e,2}$ need not vanish unless full block independence $\mathbf{X}_{\mathcal{L}} \perp \mathbf{X}_{\mathcal{S}}$ holds, because $P_{e,2}$ sums $\min_w P_{\mathbf{X}_{\bar{\mathcal{L}}} \mid \mathbf{X}_{\mathcal{S}}}(u \mid w)$ over all $u \ne v_{\bar{\mathcal{L}}}$.
- **Counterexample**: `Papers.arxiv_2202_01806.erratum_remark2_disjoint_indep_query_mech2_pos` using `disjointIndepQueryCounterexamplePMF` (`Papers/arxiv_2202_01806/ErrataWitnesses.lean`), on `Fin 2 → GenomicBase` with $\mathcal{L} = \{0\}$, $\mathcal{S} = \{1\}$, proving `Disjoint L S`, $I(A; \mathbf{X}_{\mathcal{S}}) = 0$, and $P_{e,1} = 0$, while $P_{e,2} = 1/2 \ne 0$.
- **Statements formalized**: `Papers.arxiv_2202_01806.remark2_disjoint_indep_query` (for $I(A; \mathbf{X}_{\mathcal{S}}) = 0$, yielding $LB(P_e) = P_{e,1} = \min\{P_{e,1}, P_{e,2}\} = 0$) and `Papers.arxiv_2202_01806.remark2_disjoint_indep_block` (for $\mathbf{X}_{\mathcal{L}} \perp \mathbf{X}_{\mathcal{S}}$, yielding $LB(P_e) = P_{e,1} = P_{e,2} = 0$).

### 4. Proposition 1 and Appendix D (`main.tex:439-444`, `main.tex:934-940`)

- **Compiled statement (`main.tex:439-444`, `main.tex:934-936`, `main.tex:938-940`)**: Proposition 1 states unconditionally that when users' sequences are i.i.d., $\mathbb{E}[|Y - A|] = \sum_{k=1}^K \min[P_{e,1}^{(k)}, P_{e,2}^{(k)}]$. Appendix D attempts to prove equality by claiming $|\mathbb{E}[Y - A]|$ matches this sum, writing (`main.tex:934-936`, compiled Eq. `(40)`)
  $$|\mathbb{E}[Y - A]| = K \left| P_{\mathbf{X}_{\mathcal{L}}}(v_{\mathcal{L}}) - \min_w P_{\mathbf{X}_{\bar{\mathcal{L}}} \mid \mathbf{X}_{\mathcal{S}}}(v_{\bar{\mathcal{L}}} \mid w) P_{\mathbf{X}_{\mathcal{L} \cap \mathcal{S}}}(v_{\mathcal{L} \cap \mathcal{S}}) \right|$$
  for $\mathcal{M}_1$, and (`main.tex:938-940`, compiled Eq. `(41)`)
  $$|\mathbb{E}[Y - A]| = K \left| 1 - P_{\mathbf{X}_{\mathcal{L}}}(v_{\mathcal{L}}) - \sum_{u_{\bar{\mathcal{L}}} \ne v_{\bar{\mathcal{L}}}} \min_w P_{\mathbf{X}_{\bar{\mathcal{L}}} \mid \mathbf{X}_{\mathcal{S}}}(u_{\bar{\mathcal{L}}} \mid w) \right|$$
  for $\mathcal{M}_2$.
- **Discrepancy**: For $K \ge 2$ i.i.d. users with common channel $W_0$, $\mathbb{E}[|Y - A|] = K \cdot P_e$ holds **if and only if** one of the directional errors vanishes ($P(Y^{(k)}=1, A^{(k)}=0) = 0$ or $P(Y^{(k)}=0, A^{(k)}=1) = 0$). Whenever both false-positive and false-negative errors are positive (which occurs for $\mathcal{M}_1$ when $0 < \mathcal{E} \le 1/2$ and $\min_w P(v_{\bar{\mathcal{L}}} \mid w) > 0$, and for $\mathcal{M}_2$ when $\mathcal{E} > 1/2$ and the optimal $P_{e,2}$ overlaps with true positives), cancellation across users yields strict inequality $\mathbb{E}[|Y - A|] < \sum_{k=1}^K \min[P_{e,1}^{(k)}, P_{e,2}^{(k)}]$. Moreover, the Appendix D $\mu_1$ formula (`main.tex:934-936`) and $\mu_2$ formula (`main.tex:938-940`) omit the $2\mathcal{E}-1$ factor and the $\mathcal{E} \le 1/2$ threshold / $v_{\bar{\mathcal{L}}}$ overlap term, respectively.
- **Counterexamples**:
  - `Papers.arxiv_2202_01806.erratum_prop1_localMech1_strict_lt` via `prop1CounterexamplePMF` (`K = 2, N = 2`, `GenomicBase`, $\mathcal{E} = 1/3 \le 1/2$): $P_{e,1} = 1/4 < 2/3 = P_{e,2}$, $\mathrm{EAE} < 2 \min\{P_{e,1}, P_{e,2}\}$, and the Appendix D $\mu_1$ formula (`main.tex:934-936`) yields `1/3` instead of $|\mathbb{E}[Y - A]| = 1/6$.
  - `Papers.arxiv_2202_01806.erratum_prop1_localMech2_strict_lt` (`K = 2, N = 4`, Markov prior $\phi = 1/2$, $\mathcal{E} = 3/4 > 1/2$): both directional errors are positive ($1/3$ and $1/24$), $\mathrm{EAE} < 2 P_{e,2}$, and the Appendix D $\mu_2$ formula (`main.tex:938-940`) yields `11/12` instead of $|\mathbb{E}[Y - A]| = 7/12$.
- **Repairs formalized**: `Papers.arxiv_2202_01806.localAggEAE_iid_eq_mul_localErrorProb_iff` (exact necessary-and-sufficient criterion for $K \ge 2$), `localAggEAE_iid_eq_mul_localErrorProb_of_or`, and exact equality specializations `localAggEAE_iid_localMech1_eq_of_gt_half`, `localAggEAE_iid_localMech1_eq_of_overlapMismatchProb_eq_zero`, `localAggEAE_iid_localMech1_eq_of_minCondBlockProb_eq_zero`, and `localAggEAE_iid_localMech2_eq_of_le_half` (`Papers/arxiv_2202_01806/LocalBounds.lean`).

### 5. Corollary 2 (`main.tex:546-549`) — Binary $\mathcal{E} = 1/2$ Threshold and Closed-Form EAE

- **Compiled statement (`main.tex:546-549`)**: Under i.i.d. uniform sequences over alphabet $\mathcal{X}$ (size $C_x = |\mathcal{X}|$) with $\lambda = |\mathcal{X}|^{-|\mathcal{L}|}$, Corollary 2 states: "When $\mathcal{E} \le 0.5$, $\text{EAE} = 0$, when $\mathcal{E} > 0.5$, $\text{EAE} = 2\{\sum_{a=0}^N a P_A(a) F_A(a) - N\lambda^2\}$" (writing $N$ for the user count $K$).
- **Discrepancies**:
  1. **Binary boundary at $\mathcal{E} = 1/2$**: As in Corollary 1, when $|\mathcal{X}| = 2$ and $|\mathcal{L} \cap \mathcal{S}| = 1$, $\mathcal{E} = 1/2 \le 0.5$ while $\mathrm{EAE} > 0$.
  2. **Closed-form expression (`paperCorollary2Formula`)**: Using Theorem 5 (`centralEAE_centralMech_eq`), when $\mathcal{L} \cap \mathcal{S} \ne \emptyset$ and $|\mathcal{X}| \ge 2$, $\min_w P_{A \mid \mathbf{X}_{\mathcal{S}}}(a \mid w)$ vanishes for $a > 0$ and equals $(1 - |\mathcal{X}|^{-|\bar{\mathcal{L}}|})^K$ for $a = 0$, while
     $$\sum_{a, y} |y - a| P_A(y) P_A(a) = 2 \sum_{a=0}^K a P_A(a)\bigl(F_A^{<}(a) + F_A(a) - 1\bigr)$$
     and $\sum_y y P_A(y) = K \lambda$. Thus the exact centralized expected absolute error is
     $$2 \sum_{a=0}^K a P_A(a)\bigl(F_A^{<}(a) + F_A(a) - 1\bigr) - \bigl(1 - |\mathcal{X}|^{-|\bar{\mathcal{L}}|}\bigr)^K K\lambda,$$
     differing from $2\{\sum_{a=0}^K a P_A(a) F_A(a) - K\lambda^2\}$ both in the self-convolution sum (missing $F_A^{<}(a) - 1$ and replacing the linear mean $K\lambda$ with $K\lambda^2$) and in the $\bar{\mathcal{L}} \ne \emptyset$ factor $(1 - |\mathcal{X}|^{-|\bar{\mathcal{L}}|})^K$.
- **Counterexamples**:
  - `Papers.arxiv_2202_01806.erratum_corollary2_binary_half_nonzero` (`Bool`, $K = 1, N = 1$, $\mathcal{L} = \mathcal{S} = \{0\}$): $\mathcal{E} = 1/2 \le 1/2$ while $\mathrm{EAE} = 1/2 \ne 0$.
  - `Papers.arxiv_2202_01806.erratum_corollary2_formula_k2_mismatch` (`Fin 3`, $K = 2, N = 1$, $\mathcal{L} = \mathcal{S} = \{0\}$): $\mathcal{E} = 2/3 > 1/2$, true $\mathrm{EAE} = 56/81$, whereas `paperCorollary2Formula` evaluates to `64/81`.
  - `Papers.arxiv_2202_01806.erratum_corollary2_formula_k1_nonempty_sdiff` (`GenomicBase`, $K = 1, N = 2$, $\mathcal{L} = \{0, 1\}$, $\mathcal{S} = \{1\}$): $\mathcal{E} = 3/4 > 1/2$, true $\mathrm{EAE} = 9/128$, whereas `paperCorollary2Formula` evaluates to `15/128`.
- **Repairs formalized**: `Papers.arxiv_2202_01806.centralEAE_centralMech_uniform_of_disjoint`, `centralEAE_centralMech_uniform_of_card_eq_one`, `centralEAE_centralMech_uniform_of_overlapMismatchProb_lt_half` ($\mathcal{E} < 1/2 \implies \mathrm{EAE} = 0$), `centralEAE_centralMech_uniform_of_three_le_card` ($|\mathcal{X}| \ge 3, \mathcal{E} \le 1/2 \implies \mathrm{EAE} = 0$), and the exact formula `centralEAE_centralMech_uniform_eq` (`Papers/arxiv_2202_01806/CentralCorollaries.lean`).

### 6. Appendix B Intermediate Step (`main.tex:852`)

- **Compiled statement (`main.tex:852`)**: The proof of Theorem 3 writes $I(A; Y) = I(A; Y \mid \mathbf{X}_{\mathcal{S}})$ from the local perfect privacy constraint $Y \perp \mathbf{X}_{\mathcal{S}}$.
- **Discrepancy**: Independence $Y \perp \mathbf{X}_{\mathcal{S}}$ yields the chain-rule inequality $I(A; Y) \le I((A, \mathbf{X}_{\mathcal{S}}); Y) = I(\mathbf{X}_{\mathcal{S}}; Y) + I(A; Y \mid \mathbf{X}_{\mathcal{S}}) = I(A; Y \mid \mathbf{X}_{\mathcal{S}})$, which need not be an equality (though the resulting upper bound $I(A; Y) \le H(A \mid \mathbf{X}_{\mathcal{S}})$ and Theorem 3 itself remain valid).
- **Counterexample**: `Papers.arxiv_2202_01806.erratum_appendixB_cmi_ne_mi` (`Papers/arxiv_2202_01806/ErrataWitnesses.lean`), for a one-time-pad mechanism $Y = \mathbf{1}_{X_0 = X_1}$ on two independent uniform `Bool` coordinates with $\mathcal{L} = \{0\}$, $\mathcal{S} = \{1\}$, giving local perfect privacy, $I(A; Y) = 0$, and $I(A; Y \mid \mathbf{X}_{\mathcal{S}}) = \log 2 \ne 0$.
- **Repaired derivation formalized**: `Papers.arxiv_2202_01806.toReal_mutualInfoRV_query_snd_le_condEntropy_sensitive` (`Papers/arxiv_2202_01806/LocalLowerBound.lean`) proves $I(A; Y) \le I((A, \mathbf{X}_{\mathcal{S}}); Y) \le H(A \mid \mathbf{X}_{\mathcal{S}})$ via the data-processing inequality.

### 7. Appendix E Output Marginal Formula (`main.tex:949-950`, `main.tex:957`)

- **Compiled statement (`main.tex:949-950`, `main.tex:957`)**: In `main.tex:949-950`, the diagonal term $a = y$ retains dummy index $a$ inside $\min_w P_{A \mid \mathbf{X}_{\mathcal{S}}}(a \mid w)$ instead of $y$; then `main.tex:957` writes the output marginal $P_{Y \mid \mathbf{X}_{\mathcal{S}}}(y \mid \mathbf{x}_{\mathcal{S}})$ as $1 + P_A(y) - P_A(y)\sum_a \min_w P_{A \mid \mathbf{X}_{\mathcal{S}}}(a \mid w)$.
- **Discrepancy**: Grouping the sum of $\min_w P_{A \mid \mathbf{X}_{\mathcal{S}}}(a \mid w)$ over $a \ne y$ together with the diagonal term $\min_w P_{A \mid \mathbf{X}_{\mathcal{S}}}(y \mid w)$ gives
  $$P_{Y \mid \mathbf{X}_{\mathcal{S}}}(y \mid \mathbf{x}_{\mathcal{S}}) = P_A(y)\left(1 - \sum_a \min_w P_{A \mid \mathbf{X}_{\mathcal{S}}}(a \mid w)\right) + \min_w P_{A \mid \mathbf{X}_{\mathcal{S}}}(y \mid w),$$
  which does not have the spurious constant $1$. Theorem 4 itself holds as stated because this expression is independent of $\mathbf{x}_{\mathcal{S}}$ and sums to $1$ over $y$, hence equals $P_Y(y)$.
- **Counterexample**: `Papers.arxiv_2202_01806.erratum_appendixE_marginal_mismatch` (`Papers/arxiv_2202_01806/ErrataWitnesses.lean`), on `GenomicBase` with $K = 1, N = 1$, $\mathcal{L} = \mathcal{S} = \{0\}$, uniform prior, and $y = 0$, proving $P_Y(0) = 3/4$ while `main.tex:957` yields `7/4`.
- **Repaired proof formalized**: `Papers.arxiv_2202_01806.centralMech_isCentrallyPerfectlyPrivate` (`Papers/arxiv_2202_01806/CentralMechanism.lean`).

### Minor Notational and Typographical Notes

- `main.tex:241, 345, 810, 822`: Prose descriptions and Appendix A optimization steps write strict $\mathcal{E} < 1/2$ (vs $\mathcal{E} \ge 1/2$ in `810`), whereas Equations `(6)`–`(7)` ( and , `main.tex:223, 229`), Theorem 2 (`main.tex:273, 280`), and Figure 2 (, `example.eps`) use $\mathcal{E} \le 1/2$ vs $\mathcal{E} > 1/2$. At the boundary $\mathcal{E} = 1/2$, Theorem 2's two branches agree ($2\mathcal{E} - 1 = 0$), and the formalization follows Equations `(6)`–`(7)`.
- `main.tex:278`: Writes $v^{(k)}_{\mathcal{L}}$ instead of $v_{\mathcal{L}}$.
- `main.tex:493`: In the centralized $R_c = 0$ case, writes off-diagonal probability $P_A(a)$ instead of $P_A(y)$ (clarified immediately afterward as sampling from $P_A$, formalized in `centralMech_eq_aggAnsPMF_of_centralDependenceRatio_eq_zero`).
- `main.tex:499, 548, 975`: Write $N$ (the sequence length symbol) instead of $K$ (the number of users) as the upper summation limit / multiplier in Theorem 5, Corollary 2, and Appendix F; similarly `main.tex:513` writes $(3/4)^{(n-a)}$ instead of $(3/4)^{3-a}$ in the $K = 3$ illustrative example.
- `main.tex:555`: Refers to the Markov transition matrix $\mathcal{T}$ as going "from time $j$ to $j-1$" for $j \in [1, |X|]$ (matching $(X_j, X_{j+1})$ for $1 \le j \le N-1$).
- `main.tex:595`: Writes $\mathcal{S} \cap \mathcal{L} = 4$ for $|\mathcal{S} \cap \mathcal{L}| = 4$.
- `main.tex:602`: Section V-B Case 2 (uniform $X_1$, $\mathcal{S} = \{3, 4\}$, $\mathcal{L} = \{4, 5\}$) writes $\mathcal{E} = 1/4 < 0.5$, whereas for a uniform nucleotide distribution over $\{A, T, G, C\}$ with $|\mathcal{L} \cap \mathcal{S}| = 1$ the overlap mismatch probability is $\mathcal{E} = 1 - 1/4 = 3/4 > 0.5$ (in which regime $\mathcal{M}_1$ releases $0$ identically, as reflected in `witness_case2_high_mismatch_iid`).
- `main.tex:609`: Writes "$i$-th user" and uses $k$ simultaneously as sequence position index and user index in $P_{X_{k+1}^{(k)} \mid X_k^{(k)}}$.
- `main.tex:630`: Writes $b = 0.5$ in a setting where `main.tex:609` specifies $a \ge b$ and $a + 3b = 1$ (so $b \le 1/4$).

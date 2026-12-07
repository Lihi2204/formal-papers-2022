# Scalable Tube Model Predictive Control of Uncertain Linear Systems Using Ellipsoidal Sets (`arXiv:2204.02134v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Scalable tube model predictive control of uncertain linear systems using ellipsoidal sets* (`arXiv:2204.02134v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization of *Scalable tube model predictive control of uncertain linear systems using ellipsoidal sets* (`arXiv:2204.02134v3`), the following statement discrepancies and minor notational issues were identified and resolved under standard Lean axioms.

### 1. Block-Diagonality of $P_\Delta$ in Componentwise Perturbation Bounds (Section 2 & Proposition 1)

- **Source location**: `main.tex`, lines 163–170 (Eqs. (3)–(4)) and lines 265–277 (Proposition 1, Eq. (14)).
- **Note**: Section 2 assumes $P_\Delta \in \mathbb{R}^{n_\Delta \times n_\Delta}$ is positive definite without requiring $P_\Delta$ to be block-diagonal with respect to the $\delta$-block partition $\Delta = \mathrm{diag}(\Delta^1, \ldots, \Delta^\delta)$. When $\delta \ge 2$ and $P_\Delta$ has nonzero off-diagonal blocks across uncertainty channels, the componentwise inequalities
  $$p^\top \Pi_j^\top P_\Delta \Pi_j p \le q^\top \Pi_j^\top \Pi_j q \quad (\forall j \in \{1, \ldots, \delta\})$$
  do not imply the existence of a block-diagonal $\Delta$ with $p = \Delta q$ and $\Delta^\top P_\Delta \Delta \preccurlyeq I_{n_\Delta}$.
- **Counterexample (`SystemAndTube.lean`)**: `Papers.arxiv_2204_02134.erratum1_pqBlockBound_not_implies_exists_delta` constructs an explicit $\delta = 2$ system with $P_\Delta = \begin{bmatrix} 2 & 1 \\ 1 & 2 \end{bmatrix} \succ 0$ and vectors $p = (2/3, 2/3)^\top$, $q = (1, 1)^\top$ satisfying Eq. (4) for $j = 1, 2$ ($8/9 \le 1$ on each block), yet the unique diagonal matrix $\Delta$ with $p = \Delta q$ is $\Delta = \frac{2}{3} I_2$, which violates $\Delta^\top P_\Delta \Delta \preccurlyeq I_2$ (since $(1, 1) \Delta^\top P_\Delta \Delta (1, 1)^\top = 8/3 > 2$).
- **Resolution**: Along actual LFT realizations $\Delta \in \mathcal{D}$ (Eqs. (2)–(3)), Proposition 1 holds without extra structure on $P_\Delta$ (`inclusion_of_inclusionLMI_delta`). Under the componentwise bound in Eq. (4), adding `IsBlockDiag nΔ plant.PΔ` restores exact equivalence (`pqBlockBound_iff_exists_delta_of_isBlockDiag`) and yields Proposition 1 (`inclusion_of_inclusionLMI`).

### 2. Disturbance-Free Index Range in Terminal Cost Bound (Proposition 5 & Appendix A.3)

- **Source location**: `main.tex`, lines 733–749 (Proposition 5, Eqs. (46)–(47)) and lines 1043–1053 (Appendix A.3).
- **Note**: Proposition 5 states that Eq. (47) holds "with $w_k = 0$ for all $k > 0$" (and Appendix A.3 writes "$w_l = 0$ for all $l > k$"), omitting the disturbance $w_k$ at the initial index $l = k$ of the tail sum $\sum_{l=k}^\infty (x_l^\top Q_x x_l + u_l^\top Q_u u_l) \le x_k^\top P_C x_k$. If $x_k = 0$ and $w_k \ne 0$ with $w_l = 0$ for all $l > k$, then $x_k^\top P_C x_k = 0$ whereas $x_{k+1} = B_w w_k$ can yield a strictly positive stage cost at $l = k + 1$.
- **Counterexample (`TerminalCostDesign.lean`)**: For every $k \in \mathbb{N}$, `Papers.arxiv_2204_02134.erratum2_pcDesign_disturbance_at_k` constructs a non-degenerate LFT plant satisfying `IsOfflineFeasible` and Eq. (46) with $P_C \succ 0$, $x_0 \in \mathcal{X}_T$, $w_l \in \mathcal{W}$ for all $l$, and $w_l = 0$ for all $l > k$, for which $x_k^\top P_C x_k$ is strictly less than the $l = k, k+1$ partial sum (and hence strictly less than the infinite tail sum).
- **Resolution**: Requiring $w_l = 0$ for all $l \ge k$ (`hw : ∀ l ≥ k, w l = 0`) makes the telescoping Lyapunov sum valid (`proposition_5_pcDesign`).

### 3. Non-Compactness of $\mathbb{X}_N(\mathcal{X}_T)$ at Polytopic Corners (Definition 1 & Theorem 1)

- **Source location**: `main.tex`, lines 798–804 (Eq. (50)) and lines 808–824 (Theorem 1).
- **Note**: Definition 1 (Eq. (50)) requires the invariant region $\mathbb{X}$ to be compact, and the proof of Theorem 1 (line 823) defines $c = \max_{x \in \mathbb{X}_N(\mathcal{X}_T)} \|x\|$. Because the online optimization problem in Eq. (49) (line 767) enforces strict positivity $\alpha_{0|k} > 0$, every feasible initial state $x_0 \in \mathbb{X}_N(\mathcal{X}_T)$ must lie inside an open-interior ellipsoid $z_0 \oplus \alpha_0 \bar{\mathcal{X}} \subseteq \mathrm{proj}_x(\mathcal{C})$ with $\alpha_0 > 0$. At a sharp polytopic corner of $\mathrm{proj}_x(\mathcal{C})$, points arbitrarily close to the corner belong to $\mathbb{X}_N(\mathcal{X}_T)$ while the corner itself cannot contain any positive-radius ellipsoid inside $\mathcal{C}$, so $\mathbb{X}_N(\mathcal{X}_T)$ is bounded (`isBounded_feasibleInitialSet_of_isCompact`) but need not be closed or compact.
- **Counterexample (`Stability.lean`)**: `Papers.arxiv_2204_02134.erratum3_feasibleInitialSet_not_isCompact` exhibits a non-degenerate 2-state LFT plant with compact polytopic constraint set $\mathcal{C}$ ($0 \in \mathrm{int}(\mathcal{C})$), feasible offline design, and $N = 1$ for which $(2, 2) \in \overline{\mathbb{X}_1(\mathcal{X}_T)} \setminus \mathbb{X}_1(\mathcal{X}_T)$, proving $\neg \mathrm{IsClosed}(\mathbb{X}_1(\mathcal{X}_T))$ and $\neg \mathrm{IsCompact}(\mathbb{X}_1(\mathcal{X}_T))$.
- **Resolution**: Boundedness of $\mathbb{X}_N(\mathcal{X}_T)$ yields a finite upper bound $c \ge 0$ on $\|x\|$ over $\mathbb{X}_N(\mathcal{X}_T)$, establishing the Regional ISpS trajectory bound on $\mathbb{X}_N(\mathcal{X}_T)$ (`IsRegionallyISpSInSet`), while $\overline{\mathbb{X}_N(\mathcal{X}_T)}$ is compact with $0$ in its interior (`theorem_1_recursiveFeasibility_and_isps`).

### 4. Minor Notational and Indexing Notes

- **Control law boundary index (Eq. (11), line 246)**: Line 246 writes $u_{l|k} = K x_{l|k}$ for $l > N$; since $x_{N|k} \in \mathcal{X}_{N|k} \subseteq \mathcal{X}_T$ already lies in the terminal set at step $l = N$ (as used in Appendix A.4, line 1060), terminal feedback applies for $l \ge N$ (`tubeControlLaw` / `switchingControl`).
- **Positivity of $\alpha_{N|k}$ in Eq. (49) (line 767)**: Line 767 places $\alpha_{l|k} > 0$ on the line quantified over $l \in \mathbb{N}_0^{N-1}$, whereas Eq. (10) (line 228) and Appendix A.2 (line 1037) require $\alpha_{l|k} > 0$ for all $l \in \{0, \ldots, N\}$.
- **Candidate terminal shift in Theorem 1 (Eq. (51), line 817)**: Eq. (51) sets $(z_{N|k+1}, \alpha_{N|k+1}) = ((A + B K) z^*_{N|k}, \alpha^*_{N|k})$, whereas Proposition 4 guarantees transition into $\mathcal{X}_T = \mathcal{X}(0, 1)$, so `(z_{N|k+1}, α_{N|k+1}) = (0, 1)` is used in `exists_onlineFeasible_next`.
- **Matrix entry typo in Section 5.1 (Eq. (52), line 868)**: Row 3 of $C_q$ for $n_m = 3$ is printed as $[0, 0, -1, 0, 1, 1]$ rather than $[0, 0, -1, 0, 1, 0]$ for the relative displacement $x_5 - x_3$.

## Source & Attribution

- **Title**: *Scalable tube model predictive control of uncertain linear systems using ellipsoidal sets*
- **Author(s)**: Anilkumar Parsi, Andrea Iannelli, Roy S. Smith
- **Copyright**: Copyright © 2022 Anilkumar Parsi, Andrea Iannelli, Roy S. Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.02134 (`arXiv:2204.02134v3`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All declarations live inside `namespace Papers.arxiv_2204_02134` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The formalization covers all analytical results in Sections 1.1, 2, 3, 4, and Appendix A of `arXiv:2204.02134v3`, together with a concrete discrete-time uncertain mass-spring-damper benchmark modeled on Section 5.1; numerical solver timings and simulation plots in Section 5 (Figures 1–4 and Table 1) are outside the scope of formal proof.

| Source Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1.1: Quadratic form LMI (Lemma 1) | `quadForm_nonpos_iff_blockMatrix_le_zero`, `quadForm_nonpos_iff_blockMatrix_le_zero_of_isSymm` | `Preliminaries.lean` |
| Section 1.1: Quadratic $\mathcal{S}$-procedure (Lemma 2) | `sProcedure_sufficient`, `sProcedure_iff_of_slater` | `Preliminaries.lean` |
| Section 1.1: Schur complement (Lemma 3) | `schurComplement_le_zero_iff_topLeft`, `schurComplement_le_zero_iff_botRight` | `Preliminaries.lean` |
| Section 2: LFT dynamics, uncertainty & constraints (Eqs. (1)–(7)) | `LFTPlant`, `LFTPlant.deltaSet`, `LFTPlant.pqBlockBound`, `pqBlockBound_iff_exists_delta_of_isBlockDiag`, `LFTPlant.disturbanceSet`, `LFTPlant.constraintPolytope` | `SystemAndTube.lean` |
| Section 3.1: Homothetic ellipsoidal tube & control law (Eqs. (9)–(12)) | `baseEllipsoid`, `tubeEllipsoid`, `tubeEllipsoid_eq_vadd_smul`, `mem_tubeEllipsoid_iff_cholesky`, `tubeControlLaw` | `SystemAndTube.lean` |
| Section 3.2: Initial condition SOCP (Eq. (13)) | `initCondConstraint`, `initCondConstraint_iff_mem_tubeEllipsoid` | `ConstraintReformulations.lean` |
| Section 3.2: Proposition 1 (Eq. (14)) | `inclusionLMI`, `inclusion_of_inclusionLMI_delta`, `inclusion_of_inclusionLMI` | `ConstraintReformulations.lean` |
| Section 3.2 & App. A.1: Lemma 4 (Eq. (29)) | `stateInputTightening`, `stateInputTightening_eq_sSup`, `mem_constraintPolytope_iff_tightening`, `constraintPolytope_of_tightening` | `ConstraintReformulations.lean` |
| Section 3.2 & App. A.2: Proposition 2 (Eq. (30)) | `termConsLMI`, `subset_baseEllipsoid_iff_termConsLMI` | `ConstraintReformulations.lean` |
| Section 3.3: Proposition 3 (Eqs. (32)–(33)) | `stageCostLMI`, `stageCost_le_of_stageCostLMI`, `exists_stageCostLMI_of_posDef`, `termCostLMI`, `termCost_le_of_termCostLMI`, `exists_termCostLMI_of_posDef` | `CostReformulations.lean` |
| Section 3.4: Proposition 4 (Eqs. (34)–(36)) | `IsTerminalInvariant`, `IsTubeTerminalInvariant`, `invarianceLMI`, `proposition_4_invariance`, `candidate_inclusionLMI_of_invarianceLMI` | `OfflineDesign.lean` |
| Section 3.4: Terminal constraints, contractivity & offline SDP (Eqs. (43)–(45)) | `offlineConstraintLMI_iff`, `IsTerminalContractiveLFT`, `contractive_lft_of_invarianceLMI`, `OfflineSolution`, `IsOfflineFeasible` | `OfflineDesign.lean` |
| Section 3.4 & App. A.3: Proposition 5 (Eqs. (46)–(47)) | `pcDesignLMI`, `proposition_5_pcDesign`, `exists_pcDesign_of_invarianceLMI`, `IsOfflineFeasible.exists_pcDesign` | `TerminalCostDesign.lean` |
| Section 4.1: Online SDP (Eqs. (48)–(49)) & Algorithm 1 | `OnlineSolution`, `IsOnlineFeasible`, `feasibleInitialSet`, `exists_onlineFeasible_next`, `etmpcControl`, `etmpcRollout` | `OnlineMPC.lean` |
| Section 1.1 & Section 4.2: Comparison functions & Regional ISpS (Eq. (50)) | `IsClassK`, `IsClassKL`, `IsRegionallyISpSInSet`, `IsRegionallyISpS`, `IsRegionallyISS` | `Stability.lean` |
| Section 4.2: Theorem 1 | `theorem_1_recursiveFeasibility_and_isps` | `Stability.lean` |
| Section 4.2 & App. A.4: Proposition 6 | `switchingControl`, `switchingRollout`, `proposition_6_stability` | `Stability.lean` |
| Section 5.1: Mass-spring-damper benchmark (Eq. (52)) | `msdPlant`, `msdOfflineSol`, `msdPC`, `msdInitialState`, `msd_joint_nonvacuity` | `Examples.lean` |

## Module Structure

- `Papers/arxiv-2204.02134.lean`: Root umbrella module importing all paper components.
- `Papers/arxiv-2204.02134/Preliminaries.lean`: Section 1.1 background matrix inequalities and block-diagonal projection helpers.
- `Papers/arxiv-2204.02134/SystemAndTube.lean`: Sections 2 and 3.1 LFT plant model, perturbation sets, and homothetic ellipsoidal tubes.
- `Papers/arxiv-2204.02134/ConstraintReformulations.lean`: Section 3.2 initial condition, tube inclusion LMI, polytopic constraint tightening, and terminal containment LMI.
- `Papers/arxiv-2204.02134/CostReformulations.lean`: Section 3.3 worst-case stage and terminal cost LMIs.
- `Papers/arxiv-2204.02134/OfflineDesign.lean`: Section 3.4 terminal invariance, offline constraints, contractivity, and offline SDP feasibility.
- `Papers/arxiv-2204.02134/TerminalCostDesign.lean`: Section 3.4 terminal cost matrix $P_C$ Lyapunov bound and constructive existence.
- `Papers/arxiv-2204.02134/OnlineMPC.lean`: Section 4.1 online SDP, Algorithm 1 closed-loop rollout, and one-step recursive feasibility.
- `Papers/arxiv-2204.02134/Stability.lean`: Section 4.2 Regional ISpS, Theorem 1, and Proposition 6 convergence guarantees.
- `Papers/arxiv-2204.02134/Examples.lean`: Section 5.1 mass-spring-damper benchmark verifying joint satisfiability of all hypotheses and conclusions.

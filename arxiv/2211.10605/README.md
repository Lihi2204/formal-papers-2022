# `Papers/arxiv-2211.10605`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yilong Chen, Haocheng Hua, Jie Xu, and Derrick Wing Kwan Ng,
*"ISAC Meets SWIPT: Multi-functional Wireless Systems Integrating Sensing, Communication, and
Powering"* (`arXiv:2211.10605v2`).

## Source & Attribution

- **Title**: *ISAC Meets SWIPT: Multi-functional Wireless Systems Integrating Sensing, Communication, and Powering*
- **Author(s)**: Yilong Chen, Haocheng Hua, Jie Xu, Derrick Wing Kwan Ng
- **Copyright**: Copyright © 2022 Yilong Chen, Haocheng Hua, Jie Xu, Derrick Wing Kwan Ng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.10605 (`arXiv:2211.10605v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Coverage

- **Paper scope**: Formalizes all definitions, optimization formulations ($(\mathrm{P}1)$,
  $(\mathrm{P}2)$, $(\mathrm{P}3)$, duals, co-located C-R/C-E and R-E TS/PS designs, and
  benchmarks), propositions (Propositions 1–4; the fourth carries internal TeX label
  `\label{prop5}`), lemmas (Lemmas 1–4), remarks (Remarks 1–2), footnotes (Footnotes 4, 6, 7, 9,
  11), Appendices A–C, and analytical characterizations of Sections II–VI from
  `arXiv:2211.10605v2`. In Section V-C2, the preprint cites "Proposition 4" for CRB and power
  tightness in single-antenna power splitting, whereas compiled Proposition 4
  treats low-SNR $(\mathrm{P}3)$; the cited CRB/power tightness and inline PS Pareto curve hold
  directly and are proved in `ColocatedRE.lean` (`singleAntenna_ps_pareto_lower_bound`,
  `singleAntenna_ps_pareto_tightness`). Four compiled claims and formulas that fail under the
  paper's standing assumptions are documented with Lean counterexamples and sharp repairs in
  [Formalization Notes](#formalization-notes). Joint satisfiability of standing hypotheses is verified on concrete
  $M = 2, N_{\mathrm{S}} = 3$ domain instances in [DomainWitnesses.lean](Papers/arxiv_2211_10605/DomainWitnesses.lean).

## Module Map

- [Papers/arxiv_2211_10605.lean](Papers/arxiv_2211_10605/): root export module re-exporting all 12
  submodules in `namespace Papers.arxiv_2211_10605`.
- [SystemModel.lean](Papers/arxiv_2211_10605/SystemModel.lean): Sections II–III system model (ULA steering vectors and
  derivatives, point-target and extended-target CRBs, achievable rate, harvested energy, C-R-E
  regions, E-max and C-min corner covariances, $\sqrt{P}$ E-max prefactor counterexample, and
  problems $(\mathrm{P}1)$ and $(\mathrm{P}2)$).
- [ExtendedTarget.lean](Papers/arxiv_2211_10605/ExtendedTarget.lean): Section V-A CRB reformulation, Appendix B Lemmas 2–3
  (block-diagonal Schur and diagonal inverse-trace inequalities), and general extended-target
  C-min optimality.
- [PointTarget.lean](Papers/arxiv_2211_10605/PointTarget.lean): Section III-A general point-target C-min optimality,
  Section IV Schur-complement LMI reformulation, dual matrices $\boldsymbol{Z}$ and
  $\boldsymbol{D}$, weak duality, and Lemma 1.
- [ConvexDuality.lean](Papers/arxiv_2211_10605/ConvexDuality.lean): Unitary EVD nullspace partitions, thin SVD, log-det
  concavity and inverse-trace convexity, Hadamard equality, unconstrained waterfilling uniqueness,
  Telatar R-max optimality, and finite-dimensional Slater strong duality.
- [PointTargetDual.lean](Papers/arxiv_2211_10605/PointTargetDual.lean): Section IV-A and Appendix A Proposition 1
  (Lagrangian maximizer and uniqueness), plus Section IV-B dual subgradients and missing-$j$
  counterexamples.
- [PointTargetSolution.lean](Papers/arxiv_2211_10605/PointTargetSolution.lean): Section IV-C Slater strong duality for
  $(\mathrm{P}1)$, Proposition 2 (rank $\le 1$ when $\boldsymbol{D}^* \succ \boldsymbol{0}$),
  Remark 1, and Footnote 11 kernel/span decompositions.
- [PointTargetColocated.lean](Papers/arxiv_2211_10605/PointTargetColocated.lean): Section IV-D co-located C-R and C-E
  reductions (eqs. (25)–(26)), C-min/R-max and C-min/E-max vertex coincidences, and rank-two
  counterexamples to unconditional rank-one claims in Section IV-D1/D2 and Footnote 9.
- [ExtendedTargetSolution.lean](Papers/arxiv_2211_10605/ExtendedTargetSolution.lean): Section V-A Proposition 3
  ($(\mathrm{P}2) \leftrightarrow (\mathrm{P}2.1) \leftrightarrow (\mathrm{P}2.2)$) and Remark 2,
  Section V-B and Appendix C low-SNR problem $(\mathrm{P}3)$, Lemma 4, Proposition 4
  (`\label{prop5}`, under $r < M$ and $\widetilde{\boldsymbol{H}}_{\mathrm{ID}} \neq \boldsymbol{0}$),
  and $r = M$ slack-CRB counterexample.
- [ColocatedRE.lean](Papers/arxiv_2211_10605/ColocatedRE.lean): Section V-C co-located R-E time-switching and
  power-splitting unnumbered inline Pareto boundaries, strict TS vs. PS separation, and comparison
  with separate receivers.
- [ParetoPhenomena.lean](Papers/arxiv_2211_10605/ParetoPhenomena.lean): Section VI analytical characterizations underlying
  Figs. 6–7 (ULA orthogonality, $\gamma = 0$ Pareto collapse, $\gamma = 1$ orthogonal conflict,
  and rank-deficiency contrasts between E-max and R-max covariances).
- [Benchmarks.lean](Papers/arxiv_2211_10605/Benchmarks.lean): Section VI benchmark comparisons (Time Division, EMT-ID, and
  EMT-Combined feasibility, dominance by $(\mathrm{P}1)$ and $(\mathrm{P}2)$, and strict rate
  separation theorems).
- [DomainWitnesses.lean](Papers/arxiv_2211_10605/DomainWitnesses.lean): Concrete joint non-vacuity domain witnesses
  ($M = 2, N_{\mathrm{S}} = 3$) for $(\mathrm{P}1)$, $(\mathrm{P}2)$, $(\mathrm{P}3)$, and TS/PS
  tightness and separation.
- [Formalization Notes](#formalization-notes): Compiled claims and formulas in `arXiv:2211.10605v2`
  with verified Lean counterexamples and sharp repairs.

## Formalization Notes

This document records the compiled claims and formulas in Yilong Chen, Haocheng Hua, Jie Xu, and
Derrick Wing Kwan Ng, *"ISAC Meets SWIPT: Multi-functional Wireless Systems Integrating Sensing,
Communication, and Powering"* (`arXiv:2211.10605v2`) that are mathematically false under the paper's
standing assumptions, together with concrete counterexamples and sharp repairs formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Maximum-Energy Vertex Covariance Prefactor (Section III-A)

- **Compiled location**: `arXiv:2211.10605v2`, Section III-A (C-R-E Region Characterization,
  corner-point discussion for the E-max vertex covariance $\boldsymbol{S}_{\mathrm{EH}}$).
- **Published formula**: $\boldsymbol{S}_{\mathrm{EH}} =
  \sqrt{P}\,\boldsymbol{v}_{\mathrm{EH},1}\boldsymbol{v}_{\mathrm{EH},1}^H$, where
  $\boldsymbol{v}_{\mathrm{EH},1}$ is the unit-norm eigenvector corresponding to the largest
  eigenvalue of $\boldsymbol{H}_{\mathrm{EH}}^H \boldsymbol{H}_{\mathrm{EH}}$.
- **Mathematical issue**: Because $\|\boldsymbol{v}_{\mathrm{EH},1}\|^2 = 1$, this matrix has trace
  $\mathrm{tr}(\boldsymbol{S}_{\mathrm{EH}}) = \sqrt{P}$, which does not saturate the transmit power
  budget $P$ whenever $P \neq 1$ and achieves strictly less harvested energy than
  $P\,\boldsymbol{v}_{\mathrm{EH},1}\boldsymbol{v}_{\mathrm{EH},1}^H$ whenever $P > 1$ and
  $\boldsymbol{H}_{\mathrm{EH}}\boldsymbol{v}_{\mathrm{EH},1} \neq \boldsymbol{0}$.
- **Counterexample**: [`ehMaxCovarianceLiteralSqrt_counterexample_M6_P10`](Papers/arxiv_2211_10605/SystemModel.lean)
  constructs an explicit $M = 6, N_{\mathrm{EH}} = 2, P = 10$ instance showing that
  $\mathrm{tr}(\sqrt{10}\,\boldsymbol{v}_{\mathrm{EH},1}\boldsymbol{v}_{\mathrm{EH},1}^H) =
  \sqrt{10} < 10$ and its harvested energy is strictly below that of
  $10\,\boldsymbol{v}_{\mathrm{EH},1}\boldsymbol{v}_{\mathrm{EH},1}^H$.
- **Sharp repair**: [`ehMaxCovariance`](Papers/arxiv_2211_10605/SystemModel.lean) defines
  $\boldsymbol{S}_{\mathrm{EH}} = P\,\boldsymbol{v}_{\mathrm{EH},1}\boldsymbol{v}_{\mathrm{EH},1}^H$,
  and [`harvestedEnergy_le_ehMaxCovariance`](Papers/arxiv_2211_10605/SystemModel.lean) proves global E-max optimality over all
  $\boldsymbol{S} \succeq \boldsymbol{0}$ with $\mathrm{tr}(\boldsymbol{S}) \le P$.

### 2. Missing Imaginary Unit in Dual Subgradient $z_2$-Components (Section IV-B)

- **Compiled location**: `arXiv:2211.10605v2`, Section IV-B (ellipsoid-method subgradients for
  $g(\lambda,\nu,\boldsymbol{Z})$, $-\lambda_{\min}(\boldsymbol{D}) \le 0$, and
  $-\lambda_{\min}(\boldsymbol{Z}) \le 0$).
- **Published formulas**: For the complex variable $z_2$, the printed subgradient entries evaluate
  combinations of the form $(w + w^\dag) + j(w - w^\dag)$ (specifically
  $\mathrm{tr}((\boldsymbol{\dot{A}}^H\boldsymbol{A} + \boldsymbol{A}^H\boldsymbol{\dot{A}})
  \boldsymbol{S}^*) + j\,\mathrm{tr}((\boldsymbol{\dot{A}}^H\boldsymbol{A} -
  \boldsymbol{A}^H\boldsymbol{\dot{A}})\boldsymbol{S}^*)$ for $g$,
  $\boldsymbol{q}_1^H(\boldsymbol{\dot{A}}^H\boldsymbol{A} +
  \boldsymbol{A}^H\boldsymbol{\dot{A}})\boldsymbol{q}_1 +
  j\,\boldsymbol{q}_1^H(\boldsymbol{\dot{A}}^H\boldsymbol{A} -
  \boldsymbol{A}^H\boldsymbol{\dot{A}})\boldsymbol{q}_1$ for $\boldsymbol{D}$, and
  $-(q_{2,1}^* q_{2,2} + q_{2,2}^* q_{2,1}) - j(q_{2,1}^* q_{2,2} - q_{2,2}^* q_{2,1})$ for
  $\boldsymbol{Z}$).
- **Mathematical issue**: Since $w - w^\dag = 2j\,\mathrm{Im}(w)$ is purely imaginary, multiplying
  by $j$ instead of $-1 = j \cdot j$ (i.e., omitting the outer $j$ on $j(w - w^\dag)$) produces the
  purely real quantity $2\,\mathrm{Re}(w) - 2\,\mathrm{Im}(w)$ with zero imaginary part. Under the
  real inner product $\mathrm{Re}(\Delta z_2^\dag s_2)$, this vector is orthogonal to purely
  imaginary steps $\Delta z_2 \in j\mathbb{R}$ and violates the subgradient inequality whenever
  $\mathrm{Im}(w) \neq 0$.
- **Counterexample**: [`pointDualSubgrad_literal_im_zero_and_counterexample`](Papers/arxiv_2211_10605/PointTargetDual.lean)
  proves that all three literal formulas (`pointDualSubgradObjLiteralZ2`,
  `pointDualSubgradDLiteralZ2`, `pointDualSubgradZLiteralZ2`) have imaginary part identically equal
  to $0$ and constructs concrete $M = 2$ ULA and $2 \times 2$ counterexamples violating all three
  subgradient inequalities along $j$.
- **Sharp repair**: [`pointDualSubgradObj`](Papers/arxiv_2211_10605/PointTargetDual.lean),
  [`pointDualSubgradD`](Papers/arxiv_2211_10605/PointTargetDual.lean), and [`pointDualSubgradZ`](Papers/arxiv_2211_10605/PointTargetDual.lean) use
  $2w^\dag = (w + w^\dag) + j \cdot [j(w - w^\dag)]$ (and $-2(q_{2,1}^* q_{2,2})^*$ for
  $\boldsymbol{Z}$), proved exact in [`pointDualFn_subgrad_ineq`](Papers/arxiv_2211_10605/PointTargetDual.lean),
  [`pointDualD_minEig_subgrad_ineq`](Papers/arxiv_2211_10605/PointTargetDual.lean), and
  [`dualZMatrix_minEig_subgrad_ineq`](Papers/arxiv_2211_10605/PointTargetDual.lean).

### 3. Unconditional Rank-One Reductions in Co-Located C-R, Co-Located C-E, and Footnote 9

- **Compiled locations**: `arXiv:2211.10605v2`, Section III-B Footnote 9, Section IV-D1 eq. (25),
  and Section IV-D2 eq. (26).
- **Published claims**: Equations (25) and (26) state that for co-located C-R and co-located C-E
  receivers with point-target sensing, problem $(\mathrm{P}1)$ reduces to replacing the $2 \times 2$
  Schur-complement CRB constraint by $\boldsymbol{a}_t^T \boldsymbol{S} \boldsymbol{a}_t^\dag \ge
  (\|\boldsymbol{\dot{a}}_r\|^2 \Gamma_{\mathrm{S},1})^{-1}$ and admits a rank-one optimal solution
  by Proposition 2. Footnote 9 asserts the same simplified constraint for the C-E tradeoff boundary.
- **Mathematical issue**: The exact CRB constraint
  $\mathrm{CRB}_1(\boldsymbol{S}) \le \Gamma_{\mathrm{S}}$ includes the contribution from
  $\boldsymbol{\dot{a}}_t^T \boldsymbol{S} \boldsymbol{\dot{a}}_t^\dag$, whereas the simplified
  lower bound $\boldsymbol{a}_t^T \boldsymbol{S} \boldsymbol{a}_t^\dag \ge
  (\|\boldsymbol{\dot{a}}_r\|^2 \Gamma_{\mathrm{S},1})^{-1}$ is equivalent to
  $\mathrm{CRB}_1(\boldsymbol{S}) \le \Gamma_{\mathrm{S}}$ only for rank-one matrices (or more
  generally when $\boldsymbol{\dot{a}}_t^T \boldsymbol{S} \boldsymbol{\dot{a}}_t^\dag$ contributes
  nothing via $\boldsymbol{D}^* \succ \boldsymbol{0}$ forcing rank at most one). When the optimal
  dual matrix $\boldsymbol{D}^*$ is singular along $\boldsymbol{\dot{a}}_t^\dag$, a rank-two
  covariance $\boldsymbol{S}$ with $\boldsymbol{a}_t^T \boldsymbol{S} \boldsymbol{a}_t^\dag <
  (\|\boldsymbol{\dot{a}}_r\|^2 \Gamma_{\mathrm{S},1})^{-1}$ can allocate power along
  $\boldsymbol{\dot{a}}_t^\dag$ to satisfy $\mathrm{CRB}_1(\boldsymbol{S}) \le \Gamma_{\mathrm{S}}$
  while delivering strictly higher rate or harvested energy in directions orthogonal to
  $\boldsymbol{a}_t^\dag$.
- **Counterexamples**:
  - [`erratum_colocated_CR_rank1_infeasible_rank2_feasible`](Papers/arxiv_2211_10605/PointTargetColocated.lean): for $M = 2,
    N_{\mathrm{S}} = 4, P = 1$, $(\mathrm{P}1)$ for co-located C-R is feasible with strictly
    positive rate via a rank-two covariance, while every covariance satisfying eq. (25) and every
    rank-one covariance is infeasible.
  - [`erratum_colocated_CE_eq26_strictly_suboptimal`](Papers/arxiv_2211_10605/PointTargetColocated.lean): for $M = 2,
    N_{\mathrm{S}} = 4, P = 1$, a rank-two feasible covariance for co-located C-E achieves rate
    $\log_2(5/2)$, strictly exceeding the upper bound $\log_2(11/5)$ satisfied by all solutions to
    eq. (26) and all rank-one feasible covariances.
  - [`erratum_footnote9_ce_edge_rank1_strictly_suboptimal`](Papers/arxiv_2211_10605/PointTargetColocated.lean): for $M = 2,
    N_{\mathrm{S}} = 4, P = 1$, a rank-two feasible covariance on the point-target C-E boundary
    harvests energy $3/2$, strictly exceeding the upper bound $6/5$ satisfied by all covariances
    meeting Footnote 9's condition and all rank-one feasible covariances.
- **Sharp repair**: [`colocated_CR_rank_le_one_of_posDef_dualD`](Papers/arxiv_2211_10605/PointTargetColocated.lean) and
  [`colocated_CE_rank_le_one_of_posDef_dualD`](Papers/arxiv_2211_10605/PointTargetColocated.lean) prove that rank $\le 1$
  and reductions (25)–(26) hold under the condition $\boldsymbol{D}^* \succ \boldsymbol{0}$;
  [`colocated_CR_cmin_rmax_coincide`](Papers/arxiv_2211_10605/PointTargetColocated.lean) and
  [`colocated_CE_cmin_emax_coincide`](Papers/arxiv_2211_10605/PointTargetColocated.lean) establish the exact equivalence
  for rank-one matrices and C-min/R-max and C-min/E-max coincidence.

### 4. Low-SNR Proposition 4: CRB Tightness and Multiplier Positivity When $r = M$ (Section V-B and Appendix C)

- **Compiled location**: `arXiv:2211.10605v2`, Section V-B and Appendix C (Proposition 4, eq. (33)).
- **Published claim**: Proposition 4 and its proof in Appendix C assert without
  requiring $r < M$ (i.e., joint channel nullspace dimension $d = M - r > 0$) or
  $\widetilde{\boldsymbol{H}}_{\mathrm{ID}} \neq \boldsymbol{0}$ that at optimality of the low-SNR
  problem $(\mathrm{P}3)$ the CRB constraint holds with equality, the optimal dual variables satisfy
  $\mu^* > 0$, $\nu^* > 0$, and $\boldsymbol{E}^* \succ \boldsymbol{0}$, and the unique optimal
  covariance $\boldsymbol{S}_1^*$ is given by eq. (33).
- **Mathematical issue**: When $r = M$ ($d = 0$), the nullspace power scalar $p_0$ disappears from
  the power and CRB constraints. Even under strict Slater feasibility, an optimal covariance
  $\boldsymbol{S}_1^*$ can have strictly slack CRB $\mathrm{tr}((\boldsymbol{S}_1^*)^{-1}) <
  \Gamma_{\mathrm{S},2}$, which forces $\mu^* = 0$ by complementary slackness, makes
  $\boldsymbol{E}^* = \boldsymbol{0}$ singular (violating $\boldsymbol{E}^* \succ \boldsymbol{0}$),
  causes eq. (33) to vanish, and allows multiple distinct optimal covariances.
- **Counterexample**: [`erratum_r_eq_M_slack_crb_counterexample`](Papers/arxiv_2211_10605/ExtendedTargetSolution.lean) for
  $r = M = 2, d = 0$ constructs a strictly Slater-feasible $(\mathrm{P}3)$ instance admitting two
  distinct optimal covariances ($\boldsymbol{I}_2$ and $\mathrm{diag}(3/2, 1/2)$) with strictly
  slack CRB $2 < 10$, proving that every strong-duality multiplier tuple satisfies
  $\mu^* = 0$, $\nu^* = 1$, and $\boldsymbol{E}^* = \boldsymbol{0}$.
- **Sharp repair**: [`prop4_optimalP3`](Papers/arxiv_2211_10605/ExtendedTargetSolution.lean) proves Proposition 4 and eq. (33) rigorously under the side conditions $0 < d$ ($r < M$) and
  $\widetilde{\boldsymbol{H}}_{\mathrm{ID}} \neq \boldsymbol{0}$ alongside Slater feasibility.

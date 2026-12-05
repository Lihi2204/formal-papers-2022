# Alternating Direction Method of Multipliers for Convex Programming: A Lift-and-Permute Scheme (`arXiv:2203.16271v1`)

## Formalization Notes

During formalization of Shiru Li, Yong Xia, and Tao Zhang, *Alternating direction method of multipliers for convex programming: a lift-and-permute scheme* (`arXiv:2203.16271v1`, `main.tex`), five statement discrepancies were identified in the compiled preprint and resolved via explicit counterexamples and sharp amended statements in `Papers/arxiv-2203.16271/Errata.lean`, `Papers/arxiv-2203.16271/LiftPermuteEquiv.lean`, and `Papers/arxiv-2203.16271/AccelerationDPBALM.lean`.

### 1. Initialization Condition at $k = 0$ in Section 3.1 (Lemma 1, Theorem 3, Lemma 2)

- **Source locations (`arXiv:2203.16271v1`)**: `main.tex`, Section 3.1, Lemma 1 (lines 618–620), Theorem 3 (lines 636–638), and Lemma 2 (lines 698–700).
- **Note**: Lemma 1 and Lemma 2 state that for Algorithm 1 and Algorithm 2, $v^{k+1} = \lambda^{k+1}$ and $\bar{y}^{k+1} = b$ hold for all $k \ge 0$ without restricting the initial multiplier $\bar{y}^0$. In both algorithms, the $\lambda$-optimality equation and dual update read
  $$0 = b - \bar{y}^k - \beta_2(v^{k+1} - \lambda^{k+1}), \qquad \bar{y}^{k+1} = \bar{y}^k + \beta_2(v^{k+1} - \lambda^{k+1}),$$
  which indeed yields $\bar{y}^{k+1} = b$ for all $k \ge 0$, but implies
  $$v^{k+1} - \lambda^{k+1} = \frac{1}{\beta_2}(b - \bar{y}^k),$$
  so $v^{k+1} = \lambda^{k+1}$ holds if and only if $\bar{y}^k = b$ (hence unconditionally for all $k \ge 1$, and at $k = 0$ if and only if $\bar{y}^0 = b$). In Theorem 3, substituting $v^1 = \lambda^1$ at $k = 0$ requires $\bar{y}^0 = b$ as well.
- **Counterexamples (`Errata.lean`)**: On $n = m = 1$ with $f(x) = \frac{1}{2} x^2$, $A = I_1$, $b = 0$, $\beta_1 = \beta_2 = 1$, and initial state $(v^0, \lambda^0, \bar{x}^0, \bar{y}^0) = (0, 0, 0, 1)$ (so $\bar{y}^0 \neq b$), step $k = 0$ of both Algorithm 1 and Algorithm 2 yields $\bar{y}^1 = 0 = b$ while $v^1 = -\frac{1}{2} \neq \frac{1}{2} = \lambda^1$ (`exists_algo1_step_zero_v_ne_lam`, `not_forall_algo1_step_v_eq_lam`, `exists_algo2_step_zero_v_ne_lam`, `not_forall_algo2_step_v_eq_lam`).
- **Amended statements (`LiftPermuteEquiv.lean`)**: `algo1_yBar_eq_b` and `algo2_yBar_eq_b` establish $\bar{y}^{k+1} = b$ for all $k \ge 0$, `algo1_v_eq_lam_of_yBar_eq_b` and `algo2_v_eq_lam_of_yBar_eq_b` establish $v^{k+1} = \lambda^{k+1}$ whenever $\bar{y}^k = b$ (in particular after any prior step or when initialized at $\bar{y}^0 = b$), and `algo1_equiv_balm` / `algo2_equiv_dpBalm` state the full step equivalences with Balanced ALM and Dual-Primal Balanced ALM under $\bar{y}^k = b$ and $v^k = \lambda^k$.

### 2. Boundary Cross-Term Sign in Section 4.2 (Lemma 4, Theorem 9, Theorem 10)

- **Source locations (`arXiv:2203.16271v1`)**: `main.tex`, Section 4.2, Lemma 4 (Eq. (73), lines 1145–1154), Theorem 9 (unnumbered $O(1/K)$ ergodic rate theorem for Eq. (3), lines 1175–1183), and Theorem 10 (lines 1205–1215).
- **Note**: In the proof of Lemma 4, adding Eq. (75) (containing $(\widetilde{\lambda}^k)^\top A(x - x^{k+1}) = -(\widetilde{\lambda}^k)^\top A(x^{k+1} - x)$) and Eq. (76) (containing $(\lambda^{k+1} - \lambda)^\top A x^{k+1}$) yields the cross term
  $$+(\lambda^{k+1} - \widetilde{\lambda}^k)^\top A(x^{k+1} - x),$$
  whereas Eq. (73) prints the negated cross term $+(\widetilde{\lambda}^k - \lambda^{k+1})^\top A(x^{k+1} - x)$. Propagating the negated sign into the telescoping sums flips the boundary cross term in Theorem 9 for Eq. (3) from $+(\lambda^{-1} - \lambda^0)^\top A(x^0 - x)$ to $-(\lambda^{-1} - \lambda^0)^\top A(x^0 - x)$, and in Theorem 10 from $+r^{-1}(\lambda^{-1} - \lambda^0)^\top A(x^0 - x)$ to $-r^{-1}(\lambda^{-1} - \lambda^0)^\top A(x^0 - x)$.
- **Counterexamples (`Errata.lean`)**: Three explicit $n = m = 1$ quadratic counterexamples with $A = I_1$, $b = 0$ refute the printed inequalities:
  1. One-step bound in Lemma 4 / Eq. (73) (`exists_accel_dpBalm_one_step_gt_printed_bound`, `not_forall_accel_dpBalm_one_step_le_printed_bound`): $f(x) = \frac{1}{2} x^2$ ($\mu = 1$), $r^0 = 1$, $\delta' = 1$ ($\delta^0 = 1$, $H = 2 I_1$), $\theta^{-1} = 1$, $x^0 = 0$, $\lambda^{-1} = \lambda^0 = 1$, and comparator $(x, \lambda) = (1, 0)$ give $(x^1, \lambda^1) = (-\frac{1}{2}, \frac{3}{4})$ and left-hand side $-\frac{9}{8} > -\frac{15}{8}$.
  2. Theorem 9 (unnumbered $O(1/K)$ theorem for Eq. (3)) (`exists_dpBalm_ergodic_gt_printed_bound`, `not_forall_dpBalm_ergodic_le_printed_bound`): $f(x) = \frac{1}{2} x^2$, $r = 100$, $\delta' = \frac{1}{10}$ ($\delta = \frac{1}{1000}$), $K = 0$, $x^0 = 0$, $\lambda^{-1} = 10$, $\lambda^0 = 0$, and comparator $(x, \lambda) = (-\frac{1}{5}, 0)$ give $(x^1, \lambda^1) = (\frac{10}{101}, \frac{10000}{1111})$ and left-hand side $\frac{10015289}{5610550} > \frac{11}{20}$.
  3. Theorem 10 (weighted $O(1/K^2)$ theorem) (`exists_accel_dpBalm_weighted_gt_printed_bound`): $f(x) = x^2$ ($\mu = 2$), $r^k = \frac{2(k + 100)}{3}$ ($r^{-1} = 66$), $\delta' = \frac{1}{10}$, $\theta^k = r^k / r^{k+1}$, $K = 0$, $x^0 = 0$, $\lambda^{-1} = 10$, $\lambda^0 = 0$, and comparator $(x, \lambda) = (-\frac{1}{5}, 0)$ give $(x^1, \lambda^1) = (\frac{297}{2060}, \frac{900}{103})$ and left-hand side $\frac{7334465}{63654} > \frac{107}{9}$.
- **Amended statements (`AccelerationDPBALM.lean`)**: `aa2_one_step_bound`, `dpBalm_ergodic_rate`, `aa2_weighted_ergodic_rate`, and `aa2_quadratic_rate_schedule` formalize the sharp inequalities with the exact $+(\lambda^{k+1} - \widetilde{\lambda}^k)^\top A(x^{k+1} - x)$ and $+r^{-1}(\lambda^{-1} - \lambda^0)^\top A(x^0 - x)$ signs.

### 3. Display Sign Typo in $\mathrm{prox}_{\varphi_{Ax = \sigma y}}$ (Section 2.2)

- **Source location (`arXiv:2203.16271v1`)**: `main.tex`, Section 2.2, lines 347–353.
- **Note**: In the display expression for the Euclidean projection onto $\{z = (x, y) \mid Ax = \sigma y\}$, the sign preceding $\binom{A^\top}{-\sigma I}(AA^\top + \sigma^2 I)^{-1}(A \;\; -\sigma I)z$ is printed as $+$ instead of $-$, whereas Eq. (7) and Eqs. (13)–(14) immediately below use the exact minus sign. `Papers/arxiv-2203.16271/LiftingDRS.lean` (`drsProjAxEqSigmaY`, `proximalOp_drsIndicatorAxEqSigmaY_prodL2`) formalizes the exact orthogonal projection matching Eq. (7) and Eqs. (13)–(14).

### 4. Step-Size Schedule Convention at $k = -1$ in Theorems 8 and 10

- **Source locations (`arXiv:2203.16271v1`)**: `main.tex`, Section 4.1 (Theorem 8, lines 1063–1070) and Section 4.2 (Theorem 10, lines 1205–1213).
- **Note**: Theorems 8 and 10 state the particular choice $r^k = \mu(k+1)/3$ while their right-hand side bounds involve $r^{-1} > 0$ (and $\theta^{-1} = r^{-1} / r^0$), which would vanish if $r^k = \mu(k+1)/3$ were evaluated literally at $k = -1$. In `AccelerationBALM.lean`, `aa1_quadratic_rate_schedule` uses the shifted schedule $r^k = \mu(k+2)/3$ ($k \in \mathbb{Z}$, so $r^{-1} = \mu/3 > 0$), while `aa1_quadratic_rate_schedule_shift1` matches the paper's literal formula $r^k = \mu(k+1)/3$ for $k \ge 0$ with the implicit positive initial parameter $r^{-1} = \mu/3$. In `AccelerationDPBALM.lean`, `aa2_quadratic_rate_schedule` uses the shifted schedule $r^k = \mu(k+2)/3$ ($k \in \mathbb{Z}$, so $r^{-1} = \mu/3 > 0$).

## Source & Attribution

- **Title**: *Alternating direction method of multipliers for convex programming: a lift-and-permute scheme*
- **Author(s)**: Shiru Li, Yong Xia, Tao Zhang
- **Copyright**: Copyright © 2022 Shiru Li, Yong Xia, Tao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.16271 (`arXiv:2203.16271v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a `sorry`-free Lean 4 formalization, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of every mathematical definition, lemma, proposition, theorem, corollary, and remark in Sections 1–4 of Shiru Li, Yong Xia, and Tao Zhang, *Alternating direction method of multipliers for convex programming: a lift-and-permute scheme* (`arXiv:2203.16271v1`, `main.tex`). All declarations live inside `namespace Papers.arxiv_2203_16271` and are re-exported by `Papers/arxiv-2203.16271.lean`.

Where `arXiv:2203.16271v1` contains minor statement discrepancies in Sections 3.1 (Lemma 1, Theorem 3, Lemma 2 at iteration $k = 0$ when $\bar{y}^0 \neq b$) and 4.2 (Lemma 4, Theorem 9 for Eq. (3), and Theorem 10 due to a flipped cross-term sign), the main modules prove the sharp amended statements while `Papers/arxiv-2203.16271/Errata.lean` formalizes the verbatim printed expressions together with explicit `Fin 1` quadratic counterexamples (detailed in `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section & Items | Lean Module | Key Declarations (`Papers.arxiv_2203_16271`) |
|:--- |:--- |:--- |
| **Section 1**: Problem (P), two-block Eq. (4), duals Eq. (19) and compact dual, Balanced ALM Eq. (1), DP-BALM Eq. (3) | `Papers/arxiv-2203.16271/Core.lean` | `IsClosedProperConvex`, `primalFeasible`, `IsPrimalMinimizer`, `balmPrecond`, `balmPrecondInv`, `balmStep`, `balmIter`, `IsBalmStep`, `dpBalmStep`, `dpBalmIter`, `IsDpBalmStep`, `exists_nontrivial_balm_dpBalm_fin2` |
| **Section 2.1**: Primal lifted ADMM Eq. (5), normal equations, Sherman–Morrison–Woodbury solve | `Papers/arxiv-2203.16271/LiftingDRS.lean` | `primalLiftedFeasible`, `IsPrimalLiftedAdmmStep`, `isMinOn_primalLiftedAdmmYObj_iff`, `normalEq_eq_iff_shermanMorrisonWoodbury`, `exists_shermanMorrisonWoodbury_iff` |
| **Section 2.2**: Lifted reformulation Eq. (6), explicit proximal operators, Theorems 1 & 2 (DRS $\iff$ BALM / DP-BALM) | `Papers/arxiv-2203.16271/LiftingDRS.lean` | `drsIndicatorSigmaYEqB`, `drsPotentialF`, `drsIndicatorAxEqSigmaY`, `drsProjAxEqSigmaY`, `IsDrsStep`, `drs_step_implies_balmStep`, `balmStep_lifts_to_drs_step`, `IsDrsReversedStep`, `drs_reversed_step_implies_dpBalmStep`, `dpBalmStep_lifts_to_drs_reversed_step` |
| **Section 3 (setup)**: Lifted dual Eq. (20), $\mathcal{L}_{\beta_1,\beta_2}$, Scheme 1, Table 1 20-to-4 order classification | `Papers/arxiv-2203.16271/LiftPermute.lean` | `dualLiftFeasible`, `dualLiftLag`, `dualLiftProxLag`, `DualLiftBlock`, `DualLiftState`, `IsScheme1CycleStep`, `scheme1_cyclic_rotate`, `isScheme1BlockStep_swap_ux_ly`, `scheme1_table1_classification` |
| **Section 3.1**: Orders 1–4 (Algorithms 1–4), Lemmas 1–2, Theorems 3–6 | `Papers/arxiv-2203.16271/LiftPermuteEquiv.lean` | `IsAlgo1Step`, `algo1_yBar_eq_b`, `algo1_v_eq_lam_of_yBar_eq_b`, `algo1_equiv_balm`, `IsAlgo2Step`, `algo2_equiv_dpBalm`, `IsAlgo4Step`, `algo4_equiv_balm`, `IsAlgo5Step`, `algo5_equiv_dpBalm` |
| **Section 3.2**: Compact dual, proximal ADMM (Algorithm 5 & Algorithm 6), Corollaries 1 & 2 | `Papers/arxiv-2203.16271/LiftPermuteEquiv.lean` | `IsDualProxAdmm12Step`, `balm_equiv_dualProxAdmm12`, `IsDualProxAdmm22Step`, `dpBalm_equiv_dualProxAdmm22` |
| **Section 4.1**: Accelerated Balanced ALM (Algorithm 7), Lemma 3, Theorem 7 ($O(1/K)$ BALM ergodic rate), Theorem 8, Remark 1 | `Papers/arxiv-2203.16271/AccelerationBALM.lean` | `IsAa1Step`, `IsAa1Sequence`, `aa1_one_step_bound`, `balm_ergodic_rate`, `aa1_weighted_ergodic_rate`, `aa1_quadratic_rate_schedule`, `aa1_equiv_accelDualProxAdmm` |
| **Section 4.2**: Accelerated DP-BALM (Algorithm 8), amended Lemma 4, repaired Theorem 9 ($O(1/K)$ DP-BALM rate), amended Theorem 10, Remark 2 | `Papers/arxiv-2203.16271/AccelerationDPBALM.lean` | `IsAa2Step`, `IsAa2Sequence`, `aa2_one_step_bound`, `dpBalm_ergodic_rate`, `aa2_weighted_ergodic_rate`, `aa2_quadratic_rate_schedule`, `apadmm_equiv_gdbalm1` |
| **Formalization notes & Counterexamples**: Verbatim printed Section 3.1 & 4.2 specifications and `Fin 1` quadratic disproofs | `Papers/arxiv-2203.16271/Errata.lean` | `exists_algo1_step_zero_v_ne_lam`, `exists_algo2_step_zero_v_ne_lam`, `exists_accel_dpBalm_one_step_gt_printed_bound`, `exists_dpBalm_ergodic_gt_printed_bound`, `exists_accel_dpBalm_weighted_gt_printed_bound` |

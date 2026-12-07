# Identifiability Analysis of Noise Covariances for LTI Stochastic Systems with Unknown Inputs (`arXiv:2209.07104`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled source `NCI_TAC_V3.tex` of
He Kong, Salah Sukkarieh, Travis J. Arnold, Tianshi Chen, Biqiang Mu, and Wei Xing Zheng,
*Identifiability Analysis of Noise Covariances for LTI Stochastic Systems with Unknown Inputs*
(`arXiv:2209.07104v1`, submitted `2022-09-15`). Every counterexample is formalized in
`namespace Papers.arxiv_2209_07104` on genuine finite-dimensional real matrix carriers satisfying
all standing plant assumptions (`IsAdmissiblePlant A G C` and full column rank `C.rank = Fintype.card n`).

---

### 1. Proposition 2 (Decoupling Rank Conditions, `NCI_TAC_V3.tex:451–478`)

#### Source statement
Given the plant model (1) with $C \in \mathbb{R}^{p \times n}$ of full column rank and
$H = [C(B - A M D),\, D] \in \mathbb{R}^{p \times 2q}$:
- **(i)** For case (a), there exists a nonzero $K \in \mathbb{R}^{r \times p}$ such that $K H = 0$
  if and only if $\mathrm{rank}(H) = 2q$; for $\mathrm{rank}(H) = 2q$ to hold, it is necessary that
  $\mathrm{rank}(B - A M D) = q$, $n \ge q$, $\mathrm{rank}(D) = q$, and $p \ge 2q$.
- **(ii)** For case (b), there exists a nonzero $K$ with $K H = 0$ if and only if $\mathrm{rank}(B) = q$.
- **(iii)** For case (c), there exists a nonzero $K$ with $K H = 0$ if and only if $B - A M D = 0$
  and $\mathrm{rank}(D) = q$.

#### Formalization note
By rank–nullity on the rows of $H \in \mathbb{R}^{p \times 2q}$ (for nonempty row dimension $r \ge 1$),
a nonzero left annihilator $K \in \mathbb{R}^{r \times p}$ satisfying $K H = 0$ exists if and only if
$\mathrm{rank}(H) < p$, rather than when $H$ (or $B$ or $D$) has full column rank:

1. **Square full-rank boundary ($p = 2q$ in case (a), or $p = q$ in cases (b) and (c))**: when
   $\mathrm{rank}(H) = p$, $H$ has trivial left nullspace ($K H = 0 \implies K = 0$). Indeed, Section IV
   Example 1 (`NCI_TAC_V3.tex:1079–1146`) exhibits a case-(a) system with $p = 2, q = 2, \mathrm{rank}(H) = 2 = p$
   having no nonzero $K$ with $K H = 0$.
2. **Column-deficient unknown-input matrices ($\mathrm{rank}(H) < \min(p, 2q)$, $\mathrm{rank}(B) < q$, or $\mathrm{rank}(D) < q$)**:
   when $H$ has fewer independent columns than $p$, a nonzero $K$ with $K H = 0$ still exists even
   though $\mathrm{rank}(H) < 2q$ (or $\mathrm{rank}(B) < q$, $\mathrm{rank}(D) < q$).

Meanwhile, the second clause of part (i) ($\mathrm{rank}(H) = 2q \implies \mathrm{rank}(B - A M D) = q
\land q \le n \land \mathrm{rank}(D) = q \land 2q \le p$) and the identity $B - A M D = 0$ in case (c)
hold unconditionally.

#### Amended Lean statements & counterexamples (`Decoupling.lean`)
- **Exact decoupling criterion**: `exists_ne_zero_mul_decouplingMat_eq_zero_iff` proves
  $(\exists K \ne 0,\, K H = 0) \iff \mathrm{rank}(H) < p$.
- **Amended Proposition 2**:
  - `rank_decouplingMat_eq_two_mul_card_necessary` proves the four necessary conditions from
    $\mathrm{rank}(H) = 2q$, and `exists_ne_zero_mul_decouplingMat_eq_zero_of_rank_eq` proves
    existence of $K \ne 0$ with $K H = 0$ when $\mathrm{rank}(H) = 2q < p$.
  - `decoupling_caseB_iff` and `exists_ne_zero_mul_decouplingMat_eq_zero_of_isCaseB` prove
    $\mathrm{rank}(H) = \mathrm{rank}(B)$ and $(\exists K \ne 0,\, K H = 0) \iff \mathrm{rank}(B) < p$
    in case (b).
  - `decoupling_caseC`, `decoupling_caseC_iff`, and `exists_ne_zero_mul_decouplingMat_eq_zero_of_isCaseC`
    prove $B - A M D = 0$, $\mathrm{rank}(H) = \mathrm{rank}(D)$, and
    $(\exists K \ne 0,\, K H = 0) \iff \mathrm{rank}(D) < p$ in case (c).
- **Counterexamples** (each satisfying `IsAdmissiblePlant A G C` and `C.rank = Fintype.card n`):
  - Case (a): `exists_caseA_nonzero_K_and_rank_H_lt_two_mul_q` and `exists_caseA_rank_H_eq_two_mul_q_and_no_nonzero_K`.
  - Case (b): `exists_caseB_nonzero_K_and_rank_B_lt_q` and `exists_caseB_rank_B_eq_q_and_no_nonzero_K`.
  - Case (c): `exists_caseC_nonzero_K_and_rank_D_lt_q` and `exists_caseC_rank_D_eq_q_and_no_nonzero_K`.

---

### 2. Theorem 3, Case (a) (Strong Detectability from Decoupling, `NCI_TAC_V3.tex:487–547`)

#### Source statement
For cases (a)–(c), $C$ being of full column rank and the decoupling condition $K H = 0$ ($K \ne 0$)
are sufficient for the strong detectability conditions in Lemma 1 (rank matching and minimum phase).

#### Formalization note
In **cases (b) and (c)**, full column rank of $C$ alone already implies both rank matching and
minimum phase (hence strong detectability and existence of a strong estimator), even without assuming
existence of a nonzero $K$.

In **case (a)**, however, existence of $K \ne 0$ with $K H = 0$ is equivalent to $\mathrm{rank}(H) < p$
and does not imply $\mathrm{rank}(H) = 2q$:
1. Without $\mathrm{rank}(D) = q$, both rank matching and minimum phase can fail (e.g. $n = 1, p = 2,
   q = 2$, $A = [2]$, $B = [0, 1]$, $C = [1, 0]^\top$, $D = \mathrm{diag}(1, 0)$, $K = [0, 1]$).
2. Even if one additionally assumes $\mathrm{rank}(D) = q$ (as invoked at `NCI_TAC_V3.tex:496–521`),
   the matrix $I_n - z^{-1} X C$ in the upper-left block of $X(z)\overline{\mathcal{M}}(z)$ at
   `NCI_TAC_V3.tex:538–544` need not be nonsingular for $|z| \ge 1$ when $\mathrm{rank}(H) < 2q$:
   for $n = 1, p = 3, q = 1$, $A = [2]$, $B = [0]$, $G = [1]$, $C = [1, 0, 0]^\top$,
   $D = [1, 0, 0]^\top$, and $K = [0, 1, 0]$, the plant is in case (a) with $\mathrm{rank}(C) = 1$,
   $\mathrm{rank}(D) = 1 = q$, $K \ne 0$, $K H = 0$, and rank matching holds, yet at $z = 2$ the
   Rosenbrock matrix $\mathcal{M}(2)$ annihilates $[1, -1]^\top$ and has rank $1 < n + \mathrm{rank}[B^\top, D^\top]^\top = 2$.

When $\mathrm{rank}(H) = 2q$ holds (as intended via Proposition 2(i)), both $\mathrm{rank}(D) = q$
and $\mathrm{rank}[C(B - A M D),\, D] = 2q$ hold, which rules out any nontrivial kernel vector of
$\mathcal{M}(z)$ for every $z \ne 0$ (in particular for all $|z| \ge 1$).

#### Amended Lean statements & counterexamples (`Decoupling.lean`)
- **Cases (b) and (c) (unconditional)**: `theorem1_caseB` and `theorem1_caseC`.
- **Rank matching from full-column-rank $D$**: `theorem1_isRankMatching_of_rank_D`.
- **Amended Case (a)**: `theorem1_caseA_of_rank_decouplingMat` proves rank matching, minimum phase,
  strong detectability, and existence of a strong estimator under `C.rank = Fintype.card n` and
  `(decouplingMat A B C D).rank = 2 * Fintype.card q` (jointly inhabited on Case (a) with $K \ne 0$
  and $K H = 0$ by `exists_caseA_decoupled_stronglyDetectable_witness`).
- **Counterexamples**: `exists_caseA_decoupled_not_stronglyDetectable` (counterexample to unguarded Case (a))
  and `exists_caseA_decoupled_rankD_not_minimumPhase` (counterexample to Case (a) even with `D.rank = Fintype.card q`).

---

### 3. Proposition 5 & Corollary 6 Sufficiency (Separate Identifiability of $Q$, `NCI_TAC_V3.tex:844–965`)

#### Source statement
Given the plant model (1) with $C$ of full column rank (and $K H = 0$):
- **Proposition 5 (ii)–(iv)**: $\mathcal{A}_Q = (K C G) \otimes (K C G)$ has full column rank $g^2$
  if and only if $\mathrm{rank}(H) + g = \mathrm{rank}([H,\, C G])$ in case (a),
  $\mathrm{rank}(B) + g = \mathrm{rank}([B,\, G])$ in case (b), and
  $B - A M D = 0 \land \mathrm{rank}(D) + g = \mathrm{rank}([D,\, C G])$ in case (c).
- **Corollary 6 (ii), (iv)** ($G = I_n$): $\mathcal{A}_Q$ has full column rank $n^2$ if and only if
  $\mathrm{rank}([C,\, D]) = \mathrm{rank}(H) + n$ in case (a), and
  $B - A M D = 0 \land \mathrm{rank}(D) + n = \mathrm{rank}([D,\, C])$ in case (c).

#### Formalization note
The block-elimination identity in the proof of Proposition 5(ii) (`NCI_TAC_V3.tex:891–911`),
$$\mathrm{rank}\begin{bmatrix} H & C G \\ 0 & K C G \end{bmatrix}
  = \mathrm{rank}\begin{bmatrix} H & C G \\ 0 & 0 \end{bmatrix}
  = \mathrm{rank}([H,\, C G]),$$
establishes the **necessity (`→`) direction unconditionally** for every $K$ satisfying $K H = 0$
(because $\mathrm{rank}(H) + \mathrm{rank}(K C G) \le \mathrm{rank}\begin{bmatrix} H & C G \\ 0 & K C G \end{bmatrix}
= \mathrm{rank}([H,\, C G]) \le \mathrm{rank}(H) + g$). Moreover, in **Corollary 6(ii)** ($G = I_n$,
case (a)) and **Corollary 6(iii)** ($G = I_n$, case (b)), both sides are impossible for every $K$
with $K H = 0$, so Corollary 6(ii) and 6(iii) hold as stated without extra assumptions on $K$.

For the **sufficiency (`←`) direction** of Proposition 5(ii)–(iv) and Corollary 6(iv), however, an
arbitrary nonzero $K$ satisfying $K H = 0$ may annihilate a strictly larger subspace than
$\mathrm{col}(H)$ (i.e. $\ker(K) \supsetneq \mathrm{col}(H)$, equivalently
$\mathrm{rank}(K) + \mathrm{rank}(H) < p$). For instance, in Section IV Example 3
(`NCI_TAC_V3.tex:1260–1336`, case (b) with $n = 2, p = 3, q = 1, g = 1$), $\mathrm{rank}(B) + g = 2
= \mathrm{rank}([B,\, G])$ holds and the paper's full-nullspace choice of $K$ ($\mathrm{rank}(K) = 2$)
gives $\mathrm{rank}(\mathcal{A}_Q) = 1$; whereas choosing the nonzero vector $K = [1, 1, 1]$ still
satisfies $K H = [0, 0]$ (and $r = 1 \ge g = 1$), yet $K C G = [0]$ so $\mathrm{rank}(\mathcal{A}_Q) = 0 < 1$.

When $K$ is chosen so its rows span the full left nullspace of $H$ (`IsFullLeftAnnihilator K H`,
i.e., $K H = 0$ and $\mathrm{rank}(K) + \mathrm{rank}(H) = p$, equivalently $\ker(K) = \mathrm{col}(H)$),
$\ker(K) \cap \mathrm{col}(C G) = \mathrm{col}(H) \cap \mathrm{col}(C G)$ and all sufficiency
directions hold.

#### Amended Lean statements & counterexamples (`SeparateIdentifiability.lean`)
- **Unconditional necessity (`→`)**: `prop3_caseA_mp`, `prop3_caseB_mp`, `prop3_caseC_mp`, and
  `cor1_caseC_mp` (plus unconditional `cor1_caseA_not_fullColRank`, `cor1_caseA_rank_ne`,
  `cor1_caseA_iff`, and `cor1_caseB_not_fullColRank`).
- **Exact equivalences (`↔`) for maximal left annihilators (`IsFullLeftAnnihilator K H`)**:
  `prop3_onlyQ_iff`, `prop3_caseB_iff`, `prop3_caseC_iff`, and `cor1_caseC_iff` (inhabited in
  Case (b) by `Examples.ex3_K_ranks` and in Case (c) by `exists_designMatQ_fullColRank_caseC_witness`).
- **Counterexamples for non-maximal $K \ne 0$**: `exists_prop3_caseA_converse_counterexample`,
  `exists_prop3_caseB_converse_counterexample` (Example 3 plant with $K = [1, 1, 1]$),
  `exists_prop3_caseC_converse_counterexample`, and `exists_cor1_caseC_converse_counterexample`.

## Source & Attribution

- **Title**: *Identifiability Analysis of Noise Covariances for LTI Stochastic Systems with Unknown Inputs*
- **Author(s)**: He Kong, Salah Sukkarieh, Travis J. Arnold, Tianshi Chen, Biqiang Mu, Wei Xing Zheng
- **Copyright**: Copyright © 2022 He Kong, Salah Sukkarieh, Travis J. Arnold, Tianshi Chen, Biqiang Mu, Wei Xing Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.07104 (`arXiv:2209.07104v1`, submitted `2022-09-15`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, stochastic autocovariance identities,
unknown-input decoupling theory, Hautus strong-detectability results, Kronecker least-squares
identifiability characterizations, and Section IV numerical examples of `arXiv:2209.07104v1`
(`NCI_TAC_V3.tex`).

- **Monte Carlo plot (Figure 1)**: Section IV includes an empirical 500-run CVX
  simulation histogram (`figure.eps`) for Example 3 with $Q = 1$ and $R = 0.1 I_3$. While empirical
  CVX solver runs are not mathematical theorems, `Examples.lean` formalizes the exact stochastic
  realization of Example 3 at $(Q, R) = (1, 0.1 I_3)$ on a genuine probability space and proves
  stationarity of the decoupled measurement differences together with unique algebraic recovery of $Q$
  from $S_0$.
- **Statement discrepancies**: Three minor linear-algebraic side conditions omitted in Proposition 2,
  Theorem 3 (case (a)), and the sufficiency direction of Proposition 5 / Corollary 6 are documented
  with self-contained counterexamples in `## Formalization Notes`.

## Module Map & Source Correspondence

All declarations reside in `namespace Papers.arxiv_2209_07104` and are re-exported by
[`Papers/arxiv_2209_07104.lean`](Papers/arxiv_2209_07104/).

| Module | Source section / items (`NCI_TAC_V3.tex`) | Main declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2209_07104/Defs.lean) | Sec. II (plant model (1)), Sec. III.A (measurement difference and decoupling equations (4)–(10)), Sec. III.B–D (autocovariance identities (12)–(16), sample autocovariances (18), least-squares formulations for $Q$ and $R$) | `IsAdmissiblePlant`, `plantState`, `plantOutput`, `leftPseudoInv`, `decouplingMat`, `rawMeasDiff`, `decoupledMeasDiff`, `autoCovZero`, `autoCovOne`, `vecMean_decoupledMeasDiff_eq_zero`, `vecCov_decoupledMeasDiff`, `vecCrossCov_decoupledMeasDiff_succ`, `vecCrossCov_decoupledMeasDiff_add_of_two_le`, `exists_secondOrderRealization_stationary`, `IsCaseA`–`IsCaseD`, `isCase_exhaustive`, `eq_zero_of_isCaseD`, `designMat`, `designMatQ`, `designMatR`, `kmMatrix`, `sampleAutoCovZero`, `sampleAutoCovOne`, `designMat_mulVec_vec`, `designMatQ_mulVec_vec`, `designMatR_mulVec_vec` |
| [`Decoupling.lean`](Papers/arxiv_2209_07104/Decoupling.lean) | Sec. II Lemma 1 (rank matching (2) & minimum phase (3)), Sec. III.A Proposition 2 (equation (11)) & Theorem 3 | `lemma1_hasStrongEstimator_iff`, `lemma1_isStronglyDetectable_iff`, `exists_ne_zero_mul_decouplingMat_eq_zero_iff`, `rank_decouplingMat_eq_two_mul_card_necessary`, `exists_ne_zero_mul_decouplingMat_eq_zero_of_rank_eq`, `decoupling_caseB_iff`, `decoupling_caseC`, `decoupling_caseC_iff`, `theorem1_caseB`, `theorem1_caseC`, `theorem1_isRankMatching_of_rank_D`, `theorem1_caseA_of_rank_decouplingMat`, plus formalization notes counterexamples and positive Case (a) witness |
| [`JointIdentifiability.lean`](Papers/arxiv_2209_07104/JointIdentifiability.lean) | Sec. III.B Proposition 4 (necessary conditions (20) & row-dimension lower bound) | `prop2_joint_necessary`, `card_le_of_designMat_fullColRank`, `prop2_r_lowerbound_ceil`, `prop2_joint_iff_of_eq_dim`, `prop2_isCaseD_of_fullColRank`, `prop2_eq_zero_of_fullColRank`, `exists_jointIdentifiable_witness_fin_two` |
| [`SeparateIdentifiability.lean`](Papers/arxiv_2209_07104/SeparateIdentifiability.lean) | Sec. III.C Proposition 5 & Corollary 6, Sec. III.D Proposition 7 | `IsFullLeftAnnihilator`, `prop3_card_le`, `prop3_caseA_mp`, `prop3_onlyQ_iff`, `prop3_caseB_mp`, `prop3_caseB_iff`, `prop3_caseC_mp`, `prop3_caseC_iff`, `cor1_card_le`, `cor1_caseA_not_fullColRank`, `cor1_caseA_rank_ne`, `cor1_caseA_iff`, `cor1_caseB_not_fullColRank`, `cor1_caseC_mp`, `cor1_caseC_iff`, `prop4_designMatR_necessary`, plus counterexamples and full-rank witnesses |
| [`Examples.lean`](Papers/arxiv_2209_07104/Examples.lean) | Sec. IV Examples 1–3 | `ex1_admissible`, `ex1_decouplingMat_eq`, `ex1_mul_decouplingMat_eq_zero_iff`, `ex1_designMats_eq_zero`, `ex2_admissible`, `ex2_decouplingMat_eq`, `ex2_general_rank_bounds`, `ex2_K_ranks`, `ex3_admissible`, `ex3_decouplingMat_eq`, `ex3_general_kmMatrix_rank_le`, `ex3_K_ranks`, `ex3_stochastic_realization` |

# Run and Frequency Quotas for $q$-Binary Trials (`arXiv:2206.13053v6`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jungtaek Oh, *"Run and Frequency quotas for $q$-binary trials"*
(`arXiv:2206.13053v6`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2206_13053`.

## Formalization Notes

The notes below record statement discrepancies and minor typographical notes encountered while
formalizing Jungtaek Oh, *"Run and Frequency quotas for $q$-binary trials"*, `arXiv:2206.13053v6`
(`q-sooner_and_laterf_combine_2022-12-03.tex`, submitted 2022-06-27).
Note that in the compiled LaTeX preamble (`\newtheorem{lemma}{Lemma}[section]`), labels of the form
`\label{lemma:6.1}`–`\label{lemma:6.16}` appear in Section 7 and compile as Lemmas 7.1–7.16, while
`\newtheorem{remark}{Remark}` numbers Remarks 1–53 sequentially across the paper.

Every substantive repair below is verified in Lean 4 on the paper's actual carriers
(`qBinaryMeasure`, `U_q`, and the combinatorial $q$-coefficients `coeffA`–`coeffT`) by a concrete
counterexample satisfying all standing hypotheses ($0 < q \le 1$, $0 \le \theta \le 1$,
$k_1, k_2 \ge 1$).

---

### 1. Coefficient Recurrences and Threshold Definitions

#### 1.1 Base-case weight $q^{x_1 y_1}$ vs. $1$ at $s = 1$ for $(0, 1)$-type coefficients
- **Source locations (`arXiv:2206.13053v6`)**:
  - Lemma 3.4 (`\label{lemma:3.4}`, line 889) for $D_q^{k_1, k_2}(m, r, s)$
  - Lemma 3.11 (`\label{lemma:3.11}`, line 2648) for $\overline{H}_{q, 0, 0}^{\infty, k_2}(u, v, s)$
  - Lemma 3.12 (`\label{lemma:3.12}`, line 2792) for $H_{q, k_1, 0}^{\infty, k_2}(m, r, s)$
  - Lemma 4.3 (`\label{lemma:4.3}`, line 4152) for $\overline{J}_q(u, v, s)$
  - Lemma 4.4 (`\label{lemma:4.4}`, line 4256) for $J_{q, 0, k_2}(m, r, s)$
  - Lemma 7.1 (`\label{lemma:6.1}`, line 7934) for $\overline{M}_{q, 0, 0}^{k_1, \infty}(u, v, s)$
  - Lemma 7.2 (`\label{lemma:6.2}`, line 8064) for $M_{q, 0, k_2}^{k_1, \infty}(m, r, s)$
  - Lemma 7.9 (`\label{lemma:6.9}`, line 9643) for $\overline{Q}_{q, k_1, 0}(u, v, s)$
  - Lemma 7.10 (`\label{lemma:6.10}`, line 9810) for $Q_{q, k_1, k_2}(m, r, s)$
- **Note**: Each of these nine $(0, 1)$-type sums weights $(x_1, \ldots, x_s)$ and
  $(y_1, \ldots, y_s)$ by $q^{y_1 x_1 + (y_1 + y_2) x_2 + \cdots + (y_1 + \cdots + y_s) x_s}$. At
  $s = 1$, a single pair $([x_1], [y_1])$ represents the alternating word $0^{y_1} 1^{x_1}$, which
  contains $y_1 x_1$ inversions $(0, 1)$ and therefore contributes $q^{x_1 y_1}$ (`q ^ (m.toNat * r.toNat)`
  or `q ^ (u.toNat * v.toNat)`), whereas the printed piecewise recurrences list $1$ at $s = 1$.
- **Lean repairs & counterexamples**:
  - Repaired recurrences: `coeffD_rec`, `coeffHBar_rec`, `coeffH_rec`, `coeffJBar_rec`, `coeffJ_rec`
    (`WaitingCoefficients.lean`), and `coeffMBar_rec`, `coeffM_rec`, `coeffQBar_rec`, `coeffQ_rec`
    (`JointRunCoefficients.lean`).
  - Counterexamples at $q = 1/2$: `coeffD_counterexample_printed_lemma_3_4`,
    `coeffHBar_counterexample_printed_lemma_3_11`, `coeffH_counterexample_printed_lemma_3_12`,
    `coeffJBar_counterexample_printed_lemma_4_3`, `coeffJ_counterexample_printed_lemma_4_4`,
    `coeffMBar_counterexample_printed_lemma_7_1`, `coeffM_counterexample_printed_lemma_7_2`,
    `coeffQBar_counterexample_printed_lemma_7_9`, `coeffQ_counterexample_printed_lemma_7_10`.

#### 1.2 Threshold index $S_{m, s}^{k_1 - 1}$ vs. $S_{m, s}^{k_1}$ in $L_{q, k_1, 0}(m, r, s)$
- **Source location (`arXiv:2206.13053v6`)**: Section 4.2.2, Definition 4.8 (line 5675), propagated
  into Theorem 4.4 (`\label{thm:4.4}`, line 5803).
- **Note**: Section 3.2 (line 1622) defines $S_{r, s}^k$ using strict inequality
  $\exists j,\ x_j > k$, so "at least one success run of length $\ge k_1$" corresponds to
  $S_{m, s}^{k_1 - 1}$ (as used in $K_{q, k_1, 0}$ on line 5466 and Lemma 4.8 `\label{lemma:4.8}` on
  lines 5695–5699). Line 5675 prints $(x_1, \ldots, x_s) \in S_{m, s}^{k_1}$ instead of
  $S_{m, s}^{k_1 - 1}$.
- **Lean repair & counterexamples**: `coeffL` (`CoefficientDefs.lean`) uses
  `exceedsCompositionsInt m s (k₁ - 1)`. Witnessed on the coefficient recurrence by
  `coeffL_counterexample_printed_def_4_8` (`WaitingCoefficients.lean`) and directly on the waiting
  time $\widetilde{W}_L^{(0)}$ at $q = \theta = 1/2, k_1 = 2, k_2 = 1, n = 3$ by
  `laterRunSuccFreqFailFailWaitingTime_counterexample_printed_def_4_8` (`MixedWaiting.lean`).

#### 1.3 Recursive condition $0 \le s$ vs. $r < s$ in Lemma 6.1 ($U_q^k(r, s, t)$)
- **Source location (`arXiv:2206.13053v6`)**: Section 6.1, Lemma 6.1 (`\label{lemma3.1-n}`, line 7087).
- **Note**: Weak compositions of $s \ge 0$ successes into $r$ cells admit zero-length cells
  whenever $0 \le s \le r k$; imposing $r < s$ on the $r > 1$ branch sets valid non-zero values such
  as $U_{1/2}^1(2, 1, 1) = 3/2$ to $0$.
- **Lean repair & counterexample**: `U_q_rec` and `U_q_counterexample_printed_lemma_6_1`
  (`CellSums.lean`).

#### 1.4 Empty $s = 1$ base cases in Lemmas 7.6 and 7.14
- **Source locations (`arXiv:2206.13053v6`)**:
  - Section 7.3, Lemma 7.6 (`\label{lemma:6.6}`, line 8913) for $O_{q, k_1, 0}^{\infty, k_2}(m, r, s)$
  - Section 7.4, Lemma 7.14 (`\label{lemma:6.14}`, line 10389) for $S_{q, k_1, k_2}(m, r, s)$
- **Note**: At $s = 1$, $O_{q, k_1, 0}^{\infty, k_2}$ sums over $(x_1, \ldots, x_{s-1}) \in
  S_{m, 0}^{k_1 - 1}$ and $S_{q, k_1, k_2}$ sums over $(y_1, \ldots, y_{s-1}) \in S_{r, 0}^{k_2 - 1}$.
  An empty tuple of length $0$ cannot contain a part $\ge k_1 \ge 1$ (resp. $\ge k_2 \ge 1$), so both
  sums vanish identically at $s = 1$ (matching the analogous coefficients $E_{q, 0, k_2}^{k_1, \infty}$,
  $G_{q, k_1, 0}^{\infty, k_2}$, and $R_{q, k_1, k_2}$), whereas lines 8913 and 10389 print $1$.
- **Lean repairs & counterexamples**: `coeffO_rec`, `coeffS_rec`,
  `coeffO_counterexample_printed_lemma_7_6`, and `coeffS_counterexample_printed_lemma_7_14`
  (`JointRunCoefficients.lean`).

#### 1.5 Second double-sum bounds in Lemma 7.8 ($P_{q, k_1, 0}^{\infty, k_2}(m, r, s)$)
- **Source location (`arXiv:2206.13053v6`)**: Section 7.3, Lemma 7.8 (`\label{lemma:6.8}`, line 9221).
- **Note**: In $P_{q, k_1, 0}^{\infty, k_2}(m, r, s)$, every $y_j$ satisfies $1 \le y_j \le k_2 - 1$
  while $(x_1, \ldots, x_s) \in S_{m, s}^{k_1 - 1}$. As derived in the author's proof on line 9248,
  splitting on $x_s = a$ gives second double-sum bounds $b \in [1, k_2 - 1]$ and
  $a \in [k_1, m - (s - 1)]$, whereas line 9221 prints $b \in [k_2, r - (s - 1)]$ and
  $a \in [1, k_1 - 1]$.
- **Lean repair & counterexample**: `coeffP_rec` and `coeffP_counterexample_printed_lemma_7_8`
  (`JointRunCoefficients.lean`).

---

### 2. Waiting-Time and Longest-Run Distribution Formulas

#### 2.1 Lower summation bound $i = 0$ vs. $i = 1$ in Theorem 3.1 and Remark 5 ($f_{q, S}^{(0)}$ and $P_S^{(0)}$)
- **Source location (`arXiv:2206.13053v6`)**: Section 3.1, Theorem 3.1 (`\label{thm:3.1}`, lines
  1092–1093) and Remark 5 (`q-sooner_and_laterf_combine_2022-12-03.tex`, line 1566).
- **Note**: For $n > k_2$, the failure-quota branch $W_S^{(0)} = n$ decomposes prefixes as
  $u \, 1 \, 0^{k_2}$ where $u$ has length $n - k_2 - 1$ and $i$ zeros. When $u = 1^{n - k_2 - 1}$
  ($1 \le n - k_2 \le k_1 - 1$), $u$ contains $i = 0$ zeros (for instance `10` at $k_1 = 2, k_2 = 1,
  n = 2$), which is omitted if the sum starts at $i = 1$.
- **Lean repairs & counterexamples**: `qBinaryMeasure_real_soonerRunFailWaitingTime_gt`,
  `qBinaryMeasure_one_real_soonerRunFailWaitingTime_gt`,
  `soonerRunFailWaitingTime_counterexample_printed_thm_3_1` (at $q = 1/2$), and
  `soonerRunFailWaitingTime_one_counterexample_printed_remark_5` (at $q = 1$, giving a counterexample to the printed
  `i = 1` lower summation limit in Remark 5, line 1566) (`RunQuotaWaiting.lean`).

#### 2.2 Duplicated $S(s - 1, \cdot)$ summand in Remark 5 ($f_S^{(1)}$ at $q = 1$)
- **Source location (`arXiv:2206.13053v6`)**: Section 3.1, Remark 5 (lines 1557–1558).
- **Note**: Specializing $A_q^{k_1, k_2} + B_q^{k_1, k_2}$ at $q = 1$ via Remarks 1–2 yields
  $S(s, k_2, i)[S(s - 1, k_1, n - k_1 - i) + S(s, k_1, n - k_1 - i)]$, whereas lines 1557–1558 repeat
  $S(s - 1, k_1, n - k_1 - i)$ twice.
- **Lean repair & counterexample**: `qBinaryMeasure_one_real_soonerRunSuccWaitingTime_gt` and
  `soonerRunSuccWaitingTime_one_counterexample_printed_remark_5` (`RunQuotaWaiting.lean`).

#### 2.3 Failure-threshold subscript $k_2$ vs. $k_2 - 1$ in Theorem 3.2 ($f_{q, L}^{(1)}$)
- **Source location (`arXiv:2206.13053v6`)**: Section 3.2, Theorem 3.2 (`\label{thm:3.2}`, lines
  3006–3007).
- **Note**: In $W_L^{(1)} = n$, the failure quota $\ge k_2$ must already be met in the prefix,
  requiring $(y_1, \ldots, y_s) \in S_{i, s}^{k_2 - 1}$, i.e., coefficients $E_{q, 0, k_2}^{k_1, \infty}$
  and $F_{q, 0, k_2}^{k_1, \infty}$ (as derived in the proof on lines 3180–3181 and specialized in
  Remark 14 on line 3392), whereas lines 3006–3007 print subscript $k_2 - 1$.
- **Lean repair & counterexample**: `qBinaryMeasure_real_laterRunSuccWaitingTime_eq` and
  `laterRunSuccWaitingTime_counterexample_printed_thm_3_2` (`RunQuotaWaiting.lean`).

#### 2.4 Inner summation start $s = 1$ vs. $s = k_1$ in Theorem 4.2 and Remark 20 ($\widehat{W}_L^{(0)}$)
- **Source location (`arXiv:2206.13053v6`)**: Section 4.1.2, Theorem 4.2 (`\label{thm:4.2}`, line
  4367) and Remark 20 (line 4730).
- **Note**: A prefix with $i \ge k_1$ total successes can arrange those $i$ successes into as
  few as $s = 1$ contiguous success block (for example `110` at $k_1 = 2, k_2 = 1, n = 3$), matching
  line 4695 of the proof ($s = 1, \ldots, i$), whereas Theorem 4.2 and Remark 20 start at $s = k_1$.
- **Lean repairs & counterexamples**: `qBinaryMeasure_real_laterFreqSuccRunFailFailWaitingTime_eq`,
  `qBinaryMeasure_one_real_laterFreqSuccRunFailFailWaitingTime_eq`,
  `laterFreqSuccRunFailFailWaitingTime_counterexample_printed_thm_4_2`, and
  `laterFreqSuccRunFailFailWaitingTime_one_counterexample_printed_remark_20` (`MixedWaiting.lean`).

#### 2.5 Swapped composition-sum arguments of $M$ and $S$ in Remark 21 ($\widetilde{W}_S^{(1)}$ at $q = 1$)
- **Source location (`arXiv:2206.13053v6`)**: Section 4.2.1, Remark 21 (lines 5305–5306).
- **Note**: In $\widetilde{W}_S^{(1)} = n$ ($n > k_1$), $i$ failures form $s$ unrestricted
  failure blocks ($M(s, i)$) while $n - k_1 - i$ pre-terminal successes form $s - 1$ or $s$ blocks
  bounded below $k_1$ ($S(s - 1, k_1, n - k_1 - i) + S(s, k_1, n - k_1 - i)$); lines 5305–5306 swap
  $i$ and $n - k_1 - i$ between $M$ and $S$.
- **Lean repair & counterexample**: `qBinaryMeasure_one_real_soonerRunSuccFreqFailSuccWaitingTime_gt`
  and `soonerRunSuccFreqFailSuccWaitingTime_one_counterexample_printed_remark_21`
  (`MixedWaiting.lean`).

#### 2.6 Sign $- i k$ vs. $+ i k$ in Remark 31 ($L_n^{(1)} = k$ at $q = 1$)
- **Source location (`arXiv:2206.13053v6`)**: Section 6.1, Remark 31 (line 7269).
- **Note**: Removing $i$ cells of exact size $k$ from $n - y$ total successes leaves
  $n - y - i k$ successes (`C(n - y - i k, y + 1 - i, k - 1)`, matching Remark 30 on line 7149),
  whereas line 7269 prints $C(n - y + i k, y + 1 - i, k - 1)$.
- **Lean repair & counterexample**: `qBinaryMeasure_one_real_longestSuccessRun_eq` and
  `longestSuccessRun_one_counterexample_printed_remark_31` (`LongestRunDistributions.lean`).

#### 2.7 Upper summation limit $y = n$ vs. $y = n - k$ in Theorem 6.2 ($L_n^{(1)} \le k$)
- **Source location (`arXiv:2206.13053v6`)**: Section 6.2, Theorem 6.2 (line 7414).
- **Note**: The event $L_n^{(1)} \le k$ includes sequences with $y > n - k$ failures (in
  particular the all-failure sequence $0^n$ at $y = n$), as shown in the proof (lines 7420, 7483) and
  Remark 33 (line 7497), whereas Theorem 6.2 prints upper limit $y = n - k$.
- **Lean repair & counterexample**: `qBinaryMeasure_real_longestSuccessRun_le` and
  `longestSuccessRun_le_counterexample_printed_thm_6_2` (`LongestRunDistributions.lean`).

#### 2.8 Duplicated $S(s, \cdot)$ summand in Remark 34 and $S(s + 1, \cdot)$ vs. $R(s + 1, \cdot)$ in Remark 44
- **Source locations (`arXiv:2206.13053v6`)**:
  - Section 7.1, Remark 34 (line 7875) for $P_{1, \theta}(L_n^{(1)} \le k_1 \wedge L_n^{(0)} \le k_2)$
  - Section 7.3, Remark 44 (line 9573) for $P_{1, \theta}(L_n^{(1)} \ge k_1 \wedge L_n^{(0)} \le k_2)$
- **Discrepancies**:
  - In Remark 34, specializing $A_q(s) + B_q(s) + C_q(s + 1) + D_q(s)$ at $q = 1$ requires
    $S(s - 1, k_1 + 1, n - i)$ from $A_1$, whereas line 7875 prints $S(s, k_1 + 1, n - i)$ three times.
  - In Remark 44, specializing $G_{q, k_1, 0}^{\infty, k_2 + 1}(n - i, i, s + 1)$ at $q = 1$ via
    Remark 11 yields $R(s + 1, k_1, n - i)$, whereas line 9573 prints $S(s + 1, k_1, n - i)$.
- **Lean repairs & counterexamples**:
  `qBinaryMeasure_one_real_longestSuccessRun_le_and_longestFailureRun_le`,
  `qBinaryMeasure_one_real_le_longestSuccessRun_and_longestFailureRun_le`,
  `jointLongestRun_le_le_one_counterexample_printed_remark_34`, and
  `jointLongestRun_ge_le_one_counterexample_printed_remark_44` (`LongestRunDistributions.lean`).

---

### 3. Minor Typographical Notes (Value-Preserving)

- **Dummy parameter names in Section 7**: Definition 7.6 of $O_{q, k_1, 0}^{\infty, k_2}(m, r, s)$
  (lines 8880, 8895) writes $S_{u, s - 1}^{k_1 - 1}$ and $S_{v, s}^0$ for $S_{m, s - 1}^{k_1 - 1}$
  and $S_{r, s}^0$; Lemma 7.14 (`\label{lemma:6.14}`, lines 10384–10387) similarly writes
  $(u - a, v - b)$ on the right-hand side of $S_{q, k_1, k_2}(m, r, s)$ for $(m - a, r - b)$.
- **Arity and $q = 1$ notation in Remark 53**: Line 11063 writes the 4-argument expression
  $R(s, n - i, k_1, n - i)$ for the 3-argument count $R(s, k_1, n - i)$ (defined immediately below on
  line 11072) and leaves $\prod_{j = 1}^i (1 - \theta q^{j - 1})$ unreduced to $(1 - \theta)^i$ at
  $q = 1$; `qBinaryMeasure_one_real_le_longestSuccessRun_and_le_longestFailureRun` states the clean
  $q = 1$ form with $(1 - \theta)^i$ and `exceedsPosCount s k₁ (n - i : ℕ)`.
- **Natural-domain boundary extensions**: Where the manuscript states $0 < q < 1$, $0 < \theta < 1$,
  or restricts support displays to $n \ge \min(k_1, k_2)$ / $n \ge k_1 + k_2$, the Lean theorems hold
  on the full closed interval $0 \le q \le 1$, $0 \le \theta \le 1$ and provide explicit vanishing or
  indicator formulas for all $n \in \mathbb{N}$.

## Source & Attribution

- **Title**: *Run and Frequency quotas for q-binary trials*
- **Author(s)**: Jungtaek Oh
- **Copyright**: Copyright © 2022 Jungtaek Oh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.13053 (`arXiv:2206.13053v6`, submitted 2022-06-27; source file `q-sooner_and_laterf_combine_2022-12-03.tex`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Statement discrepancies identified during formalization are documented with concrete counterexamples in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Canonical Probability & Combinatorial Carriers**:
  - The infinite $q$-binary trial trajectory measure `qBinaryMeasure q θ : Measure (ℕ → Bool)` (`0 ≤ q ≤ 1`, `0 ≤ θ ≤ 1`) is constructed via Ionescu–Tulcea's theorem (`ProbabilityTheory.Kernel.trajMeasure`) with geometric transition probabilities $P(X_j = 0 \mid F_{j-1} = i - 1) = 1 - \theta q^{i-1}$, specializing at $q = 1$ to the IID Bernoulli product measure (`Measure.infinitePi`, `iIndepFun`).
  - $q$-calculus and composition enumerations are stated directly on `TauCeti.qPochhammer`, `QAnalogue.qInt`, `QAnalogue.qFactorial`, `QAnalogue.qBinom`, `Combinatorics.weakCompositions`, and `Combinatorics.posCompositionsOfLength`.
- **Coverage (`arXiv:2206.13053v6`, Sections 1–7)**:
  - **Sections 1–2**: Cylinder inversion-weight formulas, conditional failure law (Eq. 1.2), IID Bernoulli specialization at $q = 1$ and $q \to 1^-$ left-hand limit theorems along `𝓝[<] 1` (Eq. 1.3), 10-trial longest-run example (`0011110110`), $q$-Newton binomial theorem (Eq. 2.4), and $q$-binomial distribution of $Z_n$ (Definition 2.1, Eqs. 2.5–2.6). *(Note: Figure 1 on line 220 references an external graphic `q-sequence` absent from the arXiv source bundle; the surrounding $q$-sequence probability law is formalized directly via `qBinaryMeasure_real_prefixWords_eq` and `cond_qBinaryMeasure_real_eq_false`.)*
  - **Sections 3–5**: Measurable `ℕ∞`-valued stopping times and directional decompositions for all eight sooner and later waiting times ($W_S, W_L, \widehat{W}_S, \widehat{W}_L, \widetilde{W}_S, \widetilde{W}_L, \overline{W}_S, \overline{W}_L$), all 20 waiting-time bilinear $q$-coefficients (`coeffA`–`coeffL`) with two-sided recurrences (Lemmas 3.1–3.12, 4.1–4.8) and $q = 1$ composition-count factorizations, exact PMFs (Theorems 3.1–3.2, 4.1–4.4, 5.1, 5.3), the closed-form $q$-binomial tail-difference identity for $\overline{W}_S$ (Theorem 5.2), classical $q = 1$ reductions (Remarks 1–29), and $q \to 1^-$ left-hand convergence theorems.
  - **Sections 6–7**: Cell-weighted weak-composition sums `U_q` and `V_q` with recurrences (Lemmas 6.1–6.2) and $q = 1$ reductions (Remarks 30, 32), marginal longest success run PMF and CDF (Theorems 6.1–6.2, Remarks 31, 33), all 16 joint longest-run bilinear $q$-coefficients (`coeffMBar`–`coeffT`) with recurrences (Lemmas 7.1–7.16) and $q = 1$ evaluations (Remarks 35–38, 40–43, 45–52), all four joint $(L_n^{(1)}, L_n^{(0)})$ quadrant distributions (Theorems 7.1–7.4, Remarks 34, 39, 44, 53), $q \to 1^-$ convergence, and four-quadrant total-probability consistency (`jointLongestRun_four_quadrant_sum_eq_one`).
  - **Statement Discrepancies**: 25 boundary, summation-index, and subscript discrepancies in `arXiv:2206.13053v6` are repaired and accompanied by machine-checked rational counterexamples; see `## Formalization Notes`.

## Module Map

| Module | Sections | Key Contents |
|:--- |:--- |:--- |
| `CompositionSums.lean` | Secs. 2–3 | `allBoolWords`, `zeroOnePairs`, `listLongestRun`, `boundedPosCompositions`, `exceedsCompositions`, `exp00`–`exp01`, `runPairQSum`, step recurrences |
| `WordAndCellSums.lean` | Secs. 3–5, 7 | `buildWord01`, `buildWord10`, `buildWord00`, `buildWord11`, quadrant word-sum bijections `sum_words_quadrant{01,10,00,11}_eq` |
| `CellSums.lean` | Sec. 6 | `weakCellExp`, `U_q`, `V_q`, `U_q_rec` (Lemma 6.1), `V_q_rec` (Lemma 6.2), `List Bool` longest-run bridges |
| `StochasticModel.lean` | Secs. 1–2 | `prefixWords`, `successCount`, `failureCount`, `qBinaryMeasure`, Eqs. (1.1)–(1.3), `prod_one_add_mul_pow_eq_sum_qBinom` (Eq. 2.4), `qBinaryMeasure_real_successCount_eq` (Eqs. 2.5–2.6) |
| `WaitingTimes.lean` | Secs. 1, 3–5 | `longestSuccessRun`, `longestFailureRun`, `longestRun_ten_trial_example`, `hittingTime`, `directionalWaitingTime`, 8 waiting times + 16 directional components + measurability |
| `ClassicalCounts.lean` | Secs. 3–7 | `unrestrictedPosCount` ($M$), `boundedWeakCount` ($C$), `boundedPosCount` ($S$), `exceedsPosCount` ($R$), closed forms, `U_q_one`, `V_q_one`, continuity & $q \to 1^-$ limits |
| `CoefficientDefs.lean` | Secs. 3–4, 7 | All 36 bilinear $q$-coefficients (`coeffA`–`coeffT`), continuity, stopping-time suffix-stripping word bridges |
| `WaitingCoefficients.lean` | Secs. 3–4 | `coeffA_rec`–`coeffL_rec` (Lemmas 3.1–3.12, 4.1–4.8), `coeffA_one`–`coeffL_one` (Remarks 1–4, 6–13, 16–19, 22–25), counterexamples |
| `JointRunCoefficients.lean` | Sec. 7 | `coeffMBar_rec`–`coeffT_rec` (Lemmas 7.1–7.16), `coeffMBar_one`–`coeffT_one` (Remarks 35–38, 40–43, 45–52), counterexamples |
| `RunQuotaWaiting.lean` | Sec. 3 | Exact PMFs, $q = 1$ specializations, $q \to 1^-$ limits, and counterexamples for $W_S$ (Theorem 3.1, Remark 5) and $W_L$ (Theorem 3.2, Remark 14) |
| `MixedWaiting.lean` | Sec. 4 | Exact PMFs, $q = 1$ specializations, $q \to 1^-$ limits, and counterexamples for $\widehat{W}_S, \widehat{W}_L, \widetilde{W}_S, \widetilde{W}_L$ (Theorems 4.1–4.4, Remarks 15, 20, 21, 26) |
| `FrequencyQuotaWaiting.lean` | Sec. 5 | Exact PMFs, closed-form $q$-binomial difference formula (Theorem 5.2), $q = 1$ specializations, and $q \to 1^-$ limits for $\overline{W}_S, \overline{W}_L$ (Theorems 5.1–5.3, Remarks 27–29) |
| `LongestRunDistributions.lean` | Secs. 6–7 | Marginal $L_n^{(1)}$ PMF/CDF (Theorems 6.1–6.2, Remarks 31, 33), four-quadrant joint $(L_n^{(1)}, L_n^{(0)})$ PMFs (Theorems 7.1–7.4, Remarks 34, 39, 44, 53), `jointLongestRun_four_quadrant_sum_eq_one`, counterexamples |

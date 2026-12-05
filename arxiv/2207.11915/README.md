# Parallelism Resource of Numerical Algorithms. Version 1 (`arXiv:2207.11915v1`)

## Formalization Notes

The notes below record six formula, boundary, and domain discrepancies identified while formalizing
**Valentina N. Aleeva and Rifkhat Zh. Aleev, *Parallelism Resource of Numerical Algorithms.
Version 1*, `arXiv:2207.11915v1`** (`AleevaAleevV1.tex`). All
items occur in Section 3 (Gauss--Jordan and five-point Jacobi grid analyses) and are accompanied
below by compiling counterexamples and amended statements under standard Lean axioms.

---

### 1. Transposed Right-Hand Exponents in Lemma 9

* **Source location**: `AleevaAleevV1.tex`
  (`arXiv:2207.11915v1`), Section 3.3.5, Lemma 9, Statement 3 (line 1697) and
  the concluding specialization to $v^1$ (line 1702).
* **Description**:
  For $KJ = 2^s$, stage $p \ge 3$ with $s \ge 5p - 8$, and nesting level $l \in \{1, 2, 3, 4, 5\}$,
  Statement 3 considers the operation count for $v^{p-t}$ ($t \ge 2$) and its specialization to
  $v^1$ ($t = p - 1$). The left-hand fractions in lines 1697 and 1702 are written as:
  $$\frac{KJ}{2^{2+l} \times 32^{t-2}} \qquad \text{and} \qquad
    \frac{KJ}{2^{2+l} \times 32^{p-3}}.$$
  Since $KJ = 2^s$ and $32 = 2^5$, these evaluate to:
  $$\frac{2^s}{2^{2+l} \times 32^{t-2}} = 2^{s - (2 + l + 5(t - 2))} = 2^{s - l - 5t + 8}$$
  for general $t \ge 2$, and to:
  $$\frac{2^s}{2^{2+l} \times 32^{p-3}} = 2^{s - (2 + l + 5(p - 3))} = 2^{s - l - 5p + 13}$$
  at $t = p - 1$ (for $v^1$). In the displayed equations on lines 1697 and 1702 of
  `AleevaAleevV1.tex`, the two right-hand expressions $2^{s-l-5p+13}$ and $2^{s-l-5t+8}$ were
  transposed (while the subsequent proof of Lemma 11 on line 1765 uses the $v^1$ exponents
  $2^{s+12-5p}, \dots, 2^{s+8-5p} = 2^{s-l-5p+13}$ for $l = 1, \dots, 5$).
* **Counterexample in Lean**:
  In `Papers/arxiv-2207.11915/JacobiPowerOfTwo.lean`, the theorem
  `Papers.arxiv_2207_11915.lemma9_rhs_swap_counterexample` evaluates $(p, t, s, l) = (4, 2, 12, 1)$,
  which satisfies $p \ge 3$, $s \ge 5p - 8 = 12$, $2 \le t \le p - 1$, and $l \in \{1, 2, 3, 4, 5\}$:
  $$\frac{2^{12}}{2^{2+1} \times 32^{2-2}} = 512 = 2^{12 - 1 - 5 \cdot 2 + 8} \neq
    2^{12 - 1 - 5 \cdot 4 + 13} = 16.$$
* **Amended statements in Lean**:
  `Papers.arxiv_2207_11915.jacobiOpsVEarlier_pow_two` (proving the $2^{s+8-l-5t}$ identity for
  $v^{p-t}$) and `Papers.arxiv_2207_11915.jacobiOpsVEarlier_pow_two_v1` (proving the
  $2^{s+13-l-5p}$ identity for $v^1$).

---

### 2. Omitted $+ 1$ Term in the Statement of Lemma 13 for $r = -2$ and Standing Threshold $s \ge 9$ in Lemma 14

* **Source location**: `AleevaAleevV1.tex`
  (`arXiv:2207.11915v1`), Section 3.3.6, Lemma 13 (line 2049), Lemma 14
  (line 2098), and Proposition 5 (line 2152).
* **Description**:
  In Subsection 3.3.6, for $s \equiv r \pmod 5$ with $r = -2$ and stopping stage
  $p = 2 + \frac{s - r}{5}$, the proof of Lemma 13 explicitly computes (lines 2073–2078):
  $$P(2^s, p) - P(2^{s-1}, p - 1)
    = 5 \cdot 2^s + 2^0 \cdot \frac{2^{s+2} - 1}{31}
      - 5 \cdot 2^{s-1} - 2^4 \cdot \frac{2^{s-3} - 1}{31}
    = 5 \cdot 2^{s-1} + 1 + 16 \cdot \frac{2^{s-3} - 1}{31}.$$
  However, in the displayed statement of Lemma 13 (line 2049) and its restatement in Proposition 5
  (line 2152), the $+ 1$ term derived at line 2078 was omitted, writing
  $5 \cdot 2^{s-1} + 2^4 \cdot \frac{2^{s-3} - 1}{31}$.

  In addition, Lemma 14 (lines 2082–2102) states the two-sided difference
  bound for $r = -2$:
  $$41 \cdot 2^{s-4} < P(2^s, p) - P(2^{s-1}, p - 1) < 21 \cdot 2^{s-3} - 16$$
  under the subsection's standing assumption $s \ge 9$ (stated in Remark 12 on line 1962 and
  explicitly in Proposition 5 on line 2126). Because Lemma 14 applies Corollary 3
  to $\frac{2^{s-3} - 1}{31}$, which requires $\frac{s - 3}{5} \ge 2$ (so
  $s \ge 13$ when $s \equiv -2 \pmod 5$), the upper bound $< 21 \cdot 2^{s-3} - 16$ holds for all
  $s \ge 9$ with $s \equiv -2 \pmod 5$ (even with the $+ 1$ term included, since
  $1 + 16 \cdot \frac{2^{5q}-1}{31} \le 2^{5q} - 31 < 2^{5q} - 16$ for all $q \ge 2$), whereas at
  $s = 8$ ($q = 1$) one has $P(2^8, 4) - P(2^7, 3) = 1313 - 656 = 657 > 21 \cdot 2^5 - 16 = 656$.
  (In lines 2091, 2093, 2099, 2143, 2145, 2153, and 2154, the difference is also printed
  typographically as $P(2^{s-1}, p) - P(2^{s-1}, p)$ in place of $P(2^s, p) - P(2^{s-1}, p)$ or
  $P(2^s, p) - P(2^{s-1}, p - 1)$.)
* **Counterexamples in Lean**:
  - `Papers.arxiv_2207_11915.lemma13_r_neg_two_missing_add_one_counterexample`: at $s = 13$
    ($r = -2$, $p = 5$, satisfying $s \ge 9$ and all hypotheses of Lemma 13 and Proposition 5),
    $P_{\mathcal{J}}(2^{13}) - P_{\mathcal{J}}(2^{12}) = 42017 - 21008 = 21009$, whereas
    $5 \cdot 2^{12} + 2^4 \cdot \frac{2^{10} - 1}{31} = 21008 \neq 21009$.
  - `Papers.arxiv_2207_11915.lemma14_s_eq_eight_counterexample`: at $s = 8$ ($r = -2$, $p = 4$),
    $P_{\mathcal{J}}(2^8) - P_{\mathcal{J}}(2^7) = 657 > 21 \cdot 2^5 - 16 = 656$, confirming that
    the standing threshold $s \ge 9$ of Subsection 3.3.6 is required in Lemma 14.
* **Amended statements in Lean**:
  `Papers.arxiv_2207_11915.jacobiWidth_pow_two_sub_pred_of_eq_neg_two` (proving the exact
  identity $P_{\mathcal{J}}(2^s) - P_{\mathcal{J}}(2^{s-1}) = 5 \cdot 2^{s-1} + 1 + 2^4 \cdot \frac{2^{s-3} - 1}{31}$ from line 2078 of the proof),
  `Papers.arxiv_2207_11915.jacobiWidth_pow_two_sub_pred_bounds_of_eq_neg_two` (proving the
  strict inequality $41 \cdot 2^{s-4} < P_{\mathcal{J}}(2^s) - P_{\mathcal{J}}(2^{s-1}) < 21 \cdot 2^{s-3} - 16$ for all $s \ge 9$ with $s \equiv -2 \pmod 5$), and
  `Papers.arxiv_2207_11915.jacobiWidth_general_est_of_eq_neg_two` (Proposition 5 for $r = -2$).

---

### 3. Uneliminated-Column Domain in $L_{j_l}$ and Lemma 3

* **Source location**: `AleevaAleevV1.tex`
  (`arXiv:2207.11915v1`), Section 3.2, equations defining $L_{j_l}$ and $u_p$
  (lines 819–844) and Lemma 3 (unlabeled in the TeX source, bounding $T^{u_p}$, lines 914–965).
* **Description**:
  In Subsection 3.2, the logical term $u_p$ for permutation $(j_1, \dots, j_n)$ is written on
  lines 820–844 as the conjunction of $(a_{lj_l}^{j_1 \dots j_{l-1}} \neq 0)$ together with
  $$L_{j_l} = \bigwedge_{j=1}^{j_l - 1} (a_{lj}^{j_1 \dots j_{l-1}} = 0) \qquad (j_l \ne 1).$$
  The proof of Lemma 3 on lines 914–965 groups step-$l$ atomic clauses under the bound
  $\le n - (l - 1)$ remaining columns (generating the recurrence
  $m_n(k + 1) = \lceil m_n(k) / 8 \rceil + n - (k + 1)$ and giving $T^{u_{p_0}} = 3n - 1$ and
  $T^{u_p} \le 3n - 1$). If already-eliminated columns $j \in \{j_1, \dots, j_{l-1}\}$ are
  retained literally inside $L_{j_l}$, step $l$ can have up to $j_l \le n$ clauses instead of at
  most $n - (l - 1)$: for $n = 2$ and the identity permutation $(j_1, j_2) = (1, 2)$, keeping
  $j = 1$ in $L_{j_2}$ leaves three distinct clauses—$(a_{11} \neq 0)$ at nesting level $1$, and
  $(a_{21}^{1} = 0)$ and $(a_{22}^{1} \neq 0)$ at nesting level $4$—whose conjunction in any
  binary tree (including the doubling scheme) has nesting level at least $6 > 3 \cdot 2 - 1 = 5$.
  Restricting $L_{j_l}$ to the uneliminated columns
  $j \in \{1, \dots, j_l - 1\} \setminus \{j_1, \dots, j_{l-1}\}$ is semantically lossless
  whenever prior pivots are nonzero (since eliminated columns satisfy
  $a_{l j_r}^{j_1 \dots j_{l-1}} = 0$ identically by `gaussJordanStepsAux_unit_cols`) and
  restores both $T^{u_{p_0}} = 3n - 1$ and $T^{u_p} \le 3n - 1$ for all $n \ge 2$ and all
  permutations.
* **Counterexample in Lean**:
  In `Papers/arxiv-2207.11915/GaussJordan.lean`, the theorem
  `Papers.arxiv_2207_11915.lemma3_unreduced_Lj_counterexample` proves at $n = 2$,
  $\sigma = \mathrm{id}$ that retaining $j = 0$ in $L_{j_2}$ yields nesting level $6$ under the
  doubling scheme and nesting level $\ge 6 > 5 = 3 \cdot 2 - 1$ for every binary conjunction tree
  containing those three clauses, while the reduced-column term `gaussJordanUExpr σ` has exact
  nesting level $5$.
* **Amended statements in Lean**:
  `Papers.arxiv_2207_11915.gaussJordanUExpr`,
  `Papers.arxiv_2207_11915.evalBool_gaussJordanUExpr_eq_some_true_iff` (proving exact semantic
  equivalence with the full first-nonzero-column branch condition),
  `Papers.arxiv_2207_11915.nestingLevel_gaussJordanUExpr_reversePerm` ($T^{u_{p_0}} = 3n - 1$),
  and `Papers.arxiv_2207_11915.nestingLevel_gaussJordanUExpr_le` ($T^{u_\sigma} \le 3n - 1$).

---

### 4. Constant-Boundary Stabilization for $K = J = 1$ in Lemma 4, Lemma 5, and Theorem 2

* **Source location**: `AleevaAleevV1.tex`
  (`arXiv:2207.11915v1`), Section 3.3.1 (line 1035), Section 3.3.2 Lemma 4 (lines 1093–1122),
  Section 3.3.3 Lemma 5 (lines 1132–1180), and Section 3.4 Theorem 2 (lines 2184–2187).
* **Description**:
  In Subsection 3.3.1 (line 1035), the five-point grid stencil sets boundary values to literal
  constants $u_{0j} = u_{k0} = u_{K+1,j} = u_{k,J+1} = 0$ (nesting level $0$). On a $1 \times 1$
  grid ($K = J = 1$), all four neighbors of the sole interior cell $(1, 1)$ lie on this zero
  boundary. Consequently, $u_{11}^n$ does not depend on $u_{11}^{n-1}$ and stabilizes
  syntactically to $u_{11}^1$ (nesting level $5$) for every $n \ge 1$: stage $p \ge 2$ adds $0$
  nesting levels rather than $5$ (counterexample to Lemma 5 for $K = J = 1, p \ge 2$). Likewise, $v^n$
  stabilizes at nesting level $8$ for all $n \ge 1$, so whenever stopping occurs at $n_0 \ge 2$
  (for instance, $u^0 = 0$, $u_{11}^1 = f_{11} / e_{11} \ge \epsilon$, and $u_{11}^2 = u_{11}^1$
  so $|u_{11}^2 - u_{11}^1| = 0 < \epsilon$), the true algorithm height is $8$ rather than
  $5n_0 + 3 + \lceil \log_2(1 \cdot 1) \rceil = 5n_0 + 3$. When $KJ \ge 2$, every interior cell
  has at least one interior neighbor, restoring both Lemma 4 ($D_{\mathcal{J}} = 5n_0 + 3 +
  \lceil \log_2(KJ) \rceil$) and Lemma 5 ($T^{u_{kj}^n} = 5n$).
* **Counterexamples in Lean**:
  In `Papers/arxiv-2207.11915/JacobiGrid.lean`:
  - `Papers.arxiv_2207_11915.lemma4_one_one_counterexample`: on the $1 \times 1$ discrete
    Poisson stencil ($e_{11} = 4, f_{11} = 1, u^0 = 0, \epsilon = 1/8$), $n_0 = 2$ is the first
    stopping step (`¬ jacobiGridStop ... 1`, `jacobiGridStop ... 2`, `evalReal = some (1 / 4)`),
    yet `algHeight (jacobiGridQDetRep 1 1 P (1 / 8)) ParamTuple.empty (fun _ ↦ 1) = 8 ≠ 13 =
    jacobiHeight 1 1 2`.
  - `Papers.arxiv_2207_11915.lemma5_one_one_counterexample`: for every $1 \times 1$ stencil
    $P$, `nestingLevel (jacobiUExpr 1 1 P 2 1 1) = 5 ≠ 10 = jacobiUNestingLevel 2` and stage $2$
    contributes $0 \ne 5$ nesting levels.
* **Amended statements in Lean**:
  `Papers.arxiv_2207_11915.jacobiUExpr_one_one_stabilizes`,
  `Papers.arxiv_2207_11915.jacobiVExpr_one_one_stabilizes`,
  `Papers.arxiv_2207_11915.nestingLevel_jacobiUExpr_one_one`,
  `Papers.arxiv_2207_11915.nestingLevel_jacobiVExpr_one_one`,
  `Papers.arxiv_2207_11915.algHeight_jacobiGridQDetRep_general`, and
  `Papers.arxiv_2207_11915.algHeight_jacobiGridParamQDet` (proving `8` when $KJ = 1$ and
  $5n_0 + 3 + \lceil \log_2(KJ) \rceil$ for all $KJ \ge 2$).

---

### 5. Stage $p \ge 2$ Boundary-Zero Level Collapse and $(K, J)$ Perimeter Dependence in Lemma 6, Remarks 10–11, Propositions 3–5, and Theorem 2

* **Source location**: `AleevaAleevV1.tex`
  (`arXiv:2207.11915v1`), Section 3.3.4 Lemma 6 (Statement 1, lines 1195–1205
  and 1251–1256), Remark 10 (after Proposition 3, asserting dependence only on $KJ$, lines
  1518–1521), Subsection 3.3.5 Proposition 4 (lines 1792–1818) and Remark 11
  (lines 1821–1844), Subsection 3.3.6 Proposition 5, and
  Section 3.4 Theorem 2 (lines 2189–2205).
* **Description**:
  Because out-of-bounds neighbors in `AleevaAleevV1.tex` line 1035 are constant $0$ (nesting
  level $0$), at every stage $p \ge 2$ on a grid with $KJ \ge 2$, the $2K + 2J$ boundary-adjacent
  multiplications $c \cdot 0$ have nesting level $1$ rather than global level $5(p - 1) + 1$.
  Likewise, the two corner pair-additions at $(1, 1)$ (adding left and bottom boundary products)
  and $(K, J)$ (adding right and top boundary products) drop to nesting level $2$ rather than
  $5(p - 1) + 2$. Hence, within stage $p \ge 2$, computing $V_p$ executes
  $$4KJ - (2K + 2J) \text{ operations at level } 5(p - 1) + 1 \qquad\text{and}\qquad
    2KJ - 2 \text{ operations at level } 5(p - 1) + 2$$
  rather than $4KJ$ and $2KJ$. As a result, the true operation-deduplicated width `algOpWidthWN`
  of `jacobiGridQDetRep` depends on the grid perimeter $2K + 2J$ as well as the product $KJ$: on
  grids with $KJ = 2^s$ ($s \ge 1$) and pairwise distinct coefficients (`distinctGridCoeffs K J`),
  $$\mathrm{algOpWidthWN}(\mathcal{J}_{K,J}) = \max\bigl(4 \cdot 2^s,\; P_{\mathcal{J}}(2^s) - (2K + 2J)\bigr),$$
  which is strictly smaller than the idealized recurrence $P_{\mathcal{J}}(2^s)$ (e.g., $66 < 82$
  on $4 \times 4$ and $296 < 328$ on $8 \times 8$), and distinguishes equal-area grids of
  different perimeters ($4 \times 4$ vs. $8 \times 2$ at stage $2$ level $6$: $64 \ne 60$).
* **Counterexamples in Lean**:
  - `Papers.arxiv_2207_11915.lemma6_vp_boundary_collapse_counterexample` (in
    `Papers/arxiv-2207.11915/JacobiGridWidth.lean`): establishes the $2 \times 2$ stage-$2$ drops
    ($8 \ne 16$, $6 \ne 8$), the $4 \times 4$ stage-$2$ ($48 < 64$, `ncard ≤ 64 < 80`) and
    stage-$3$ (`ncard ≤ 66 < 82`, exact $66$ on `distinctGridCoeffs 4 4`) collapses, the
    $8 \times 8$ stage-$3$ collapse (`ncard ≤ 296 < 328`), and the $4 \times 4$ vs. $8 \times 2$
    perimeter refutation ($4 \cdot 4 = 8 \cdot 2$, yet $48 \ne 44$ for $V_2$ and $64 \ne 60$ on
    `opSetAtLevel`).
  - `Papers.arxiv_2207_11915.algOpWidthWN_distinctGridCoeffs_four_eight` (in
    `Papers/arxiv-2207.11915/JacobiPowerOfTwo.lean`): exact `algOpWidthWN = 66 = 82 - 16` on
    $4 \times 4$ and `296 = 328 - 32` on $8 \times 8$ for every $n_0 \ge 1$.
* **Amended statements in Lean**:
  `Papers.arxiv_2207_11915.jacobiExactOpsVp`, `opsAtLevelSum_jacobiStageVExprs`,
  `algOpWidthWN_jacobiGridQDetRep_le`, `algOpWidthWN_jacobiGridQDetRep_eq_of_distinct`,
  `algOpWidthWN_distinctGridCoeffs`, `algOpWidthWN_jacobiGridQDetRep_pow_two_le`,
  `algOpWidthWN_distinctGridCoeffs_pow_two`, and `algOpWidthWN_distinctGridCoeffs_pow_two_sub`.

---

### 6. Non-Power-of-Two Doubling-Scheme Rounding in Lemmas 6–8, Table 1, Proposition 3, and Theorem 2

* **Source location**: `AleevaAleevV1.tex`
  (`arXiv:2207.11915v1`), Section 3.3.4 Lemma 6 (Statements 2–3, lines
  1207–1226), Lemma 7 (lines 1321–1386), Table 1 (lines
  1389–1407), Lemma 8 (lines 1415–1460), Proposition 3 (lines
  1462–1516), and Section 3.4 Theorem 2 (lines 2189–2205).
* **Description**:
  For a balanced binary doubling-scheme chain (`doublingChain`) on $m = KJ$ uniform-level terms,
  round $q \ge 1$ executes $\lfloor (m + 2^{q-1} - 1) / 2^q \rfloor$ binary operations
  (`opsAtLevel_doublingChain_of_uniform_add`), because an unmatched tail element at an odd round
  carries forward and pairs in a later round. When $m = 2^s$, this coincides identically with
  $\lfloor m / 2^q \rfloor$ (`jacobiExactOuterOpsVPrev_pow_two`,
  `jacobiExactOuterOpsVEarlier_pow_two`). For non-power-of-two $m = KJ$, however, Lemma 6
  (Statements 2–3) writes $\lfloor KJ / 2^q \rfloor$, which undercounts carry-node operations and
  shifts the stopping stage of $v^1$: for $KJ = 7$, $v^1$ executes $2 \ne 1$ operations at
  level $10$ and $1 \ne 0$ operation at level $11$ (stage $3$, giving a counterexample to Lemma 7's claim that $v^1$
  finishes in stage $2$ for $KJ \le 7$); for $KJ = 13$, $2 \ne 1$ operations at level $11$; and
  for $KJ = 255$, $32 \ne 31$ operations at level $11$ and $1 \ne 0$ operation at level $16$
  (reaching stage $4$, giving a counterexample to Lemma 7's stage-$3$ bound for $KJ \le 255$).
* **Counterexample in Lean**:
  In `Papers/arxiv-2207.11915/JacobiGridWidth.lean`,
  `Papers.arxiv_2207_11915.lemma6_7_nonpow2_doubling_counterexample` establishes all five exact
  discrepancies on `jacobiVExpr` for $KJ \in \{7, 13, 255\}$.
* **Amended statements in Lean**:
  `Papers.arxiv_2207_11915.jacobiExactOuterOpsVPrev`,
  `Papers.arxiv_2207_11915.jacobiExactOuterOpsVEarlier`,
  `Papers.arxiv_2207_11915.jacobiExactStageTotalOps`,
  `Papers.arxiv_2207_11915.opsAtLevel_jacobiVExpr_vPrev_general`,
  `Papers.arxiv_2207_11915.opsAtLevel_jacobiVExpr_earlier_general`,
  `Papers.arxiv_2207_11915.algOpWidthWN_jacobiGridQDetRep_le`, and
  `Papers.arxiv_2207_11915.algOpWidthWN_jacobiGridQDetRep_eq_of_distinct` (while
  `JacobiRadixWidth.lean` and `JacobiPowerOfTwo.lean` additionally formalize the paper's idealized
  floor-sum recurrence `jacobiWidth` and all its mixed-radix, power-of-two, and estimation
  properties).

## Source & Attribution

- **Title**: *Parallelism Resource of Numerical Algorithms. Version 1*
- **Author(s)**: Valentina N. Aleeva, Rifkhat Zh. Aleev
- **Copyright**: Copyright © 2022 Valentina N. Aleeva, Rifkhat Zh. Aleev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.11915 (`arXiv:2207.11915v1`); arXiv cs.CC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

This directory contains a formalization in Lean 4 of all mathematical definitions, constructions,
examples, lemmas, propositions, corollaries, theorems, and algorithmic analyses of
`arXiv:2207.11915v1` (*Parallelism Resource of Numerical Algorithms. Version 1*, by Valentina N.
Aleeva and Rifkhat Zh. Aleev) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). All paper-specific definitions, structures, lemmas, propositions, corollaries, and
theorems are placed inside `namespace Papers.arxiv_2207_11915` and re-exported through
`Papers/arxiv-2207.11915.lean`.

Experimental C++/OpenMP/MPI source-code listings (Figures 3–6) and `Tornado` execution benchmark
plots (Figures 7–10) in Subsection 5.3 are empirical software measurements rather than
mathematical theorems; the analytical acceleration and effectiveness formulas $S = T_1 / T_p$ and
$E = S / p$ from Subsection 5.3 are formalized. All ten trial-operation algorithms listed in
Subsection 4.3 are formalized across `ScalarProduct`, `GaussJordanQDet`, `JacobiGrid`, `QSystem`,
`QSystemTrial`, and `ParallelPrograms`. In Proposition 2, the lower bound
$P_{\mathcal{G}} \ge \frac{3}{2}(n + 1)!$ holds for expression-level widths `algWidthUC` and
`algWidthUCDedup` (matching Eq. (8)), while cross-expression subexpression deduplication
(`algOpWidthUC`) merges shared level-$1$ divisions and yields exact width $7 < 9$ at $n = 2$
(`algOpWidthUC_gaussJordanQDetRep_two`).

Six formula, boundary, and domain discrepancies in Section 3 (transposed right-hand exponents in
Lemma 9, omitted $+ 1$ term and standing $s \ge 9$ threshold in Lemmas 13–14 / Proposition 5,
already-eliminated columns in $L_{j_l}$ of Lemma 3, $K = J = 1$ constant-boundary stabilization
in Lemmas 4–5 / Theorem 2, stage $p \ge 2$ boundary-zero collapse and $(K, J)$ perimeter
dependence in Lemma 6 / Remarks 10–11 / Propositions 3–5 / Theorem 2, and non-power-of-two doubling
rounding in Lemmas 6–8 / Table 1 / Proposition 3 / Theorem 2) are documented in
`## Formalization Notes` with counterexamples and amended theorems.

---

## Section-to-Module Mapping

| Source Section (`AleevaAleevV1.tex`) | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 2.1 (Examples 1–3, lines 117–226) | `Papers/arxiv-2207.11915/QExpressions.lean` | Expressions over variable set $B$ and operations $Q$ (including unary `neg`, `abs`, `sqrt`, `not`), nesting level $T^w$, operation subexpressions (`opSubexprsAtLevel`) and operation counts $O_r^w$, sequential and doubling chains with general nesting-level, operation-count, and evaluation theorems, variable interpretations into $\mathbb{R}$, guarded partial evaluation (`evalReal`, `evalBool`), and Examples 1–3. |
| Section 2.1 (lines 165–224, 425–446) | `Papers/arxiv-2207.11915/QExprChains.lean` | Chain typing closure (`isRealExpr_doublingChain_add`, `isRealExpr_seqChain_add`, `isBoolExpr_doublingChain_and`), sequential sum evaluation (`evalReal_seqChain_add`), exact round-$q$ operation counts and distinctness of level-$r$ operation subexpressions for uniform-level doubling chains (`opsAtLevel_doublingChain_of_uniform_pow_two`, `nodup_opSubexprsAtLevel_doublingChain_of_uniform_add`), and leftmost/rightmost variable preservation. |
| Sections 2.2–2.5 (Theorem 1, lines 227–560) | `Papers/arxiv-2207.11915/QDeterminant.lean` | Dimension parameter tuples $\bar{N}$, well-typed unconditional/logical/conditional/infinite $Q$-terms (`IsLogicalQTerm`, `IsRealQTerm`), $Q$-determinant representations (Eqs. (2)–(4)), `IsWellTyped`, `toQTerm`, end-to-end `QDeterminantRep.evalReal`, expression sets $W$ and $W(\bar{N})$ (Eqs. (5)–(6)), realizability over `opSetAtLevel`, alternating harmonic series counterexample (Example 5), and Theorem 1. |
| Section 2.6 (Remark 5, lines 564–640) | `Papers/arxiv-2207.11915/QParallelismResource.lean` | Active expression set $\widetilde{W}(\bar{N})$, height $D_{\mathcal{A}}$, full-$W(\bar{N})$ operation-deduplicated width `algOpWidthWN` (Eqs. (8), (10)), list/expression-deduplicated/active width variants (`algWidthUC`, `algWidthActive`, `algWidthUCDedup`, `algWidthActiveDedup`, `algOpWidthUC`, `algOpWidthActive`), Remark 5 independence when $I = \emptyset$, and genuine stop-index/interpretation dependence of height and `algOpWidthWN` when $I \neq \emptyset$ (`remark5InterpDepRep`). |
| Section 3.1 (Proposition 1, lines 665–700) | `Papers/arxiv-2207.11915/ScalarProduct.lean` | Scalar product algorithm $\mathcal{S}$: syntactic doubling-scheme expression `scalarProductQExpr`, parameterized $Q$-determinant representation `scalarProductQDetRep` ($N = \{n\}$), `isWellTyped_scalarProductQDetRep`, end-to-end `evalReal_scalarProductQDetRep_out`, and Proposition 1 (realizability, $D_{\mathcal{S}} = \lceil \log_2 n \rceil + 1$, and $P_{\mathcal{S}} = n$ across list, deduplicated, op-deduplicated, and full-$W(\bar{N})$ widths). |
| Section 3.2 (Lemmas 1–3, lines 702–965) | `Papers/arxiv-2207.11915/GaussJordan.lean` | Gauss--Jordan elimination $\mathcal{G}$ on an $n \times (n+1)$ augmented matrix, step-by-step pivot updates, algebraic correctness solving $A \vec{x} = \vec{b}$, unique pivot-permutation existence from $\det A \ne 0$ (`exists_gaussJordanBranchCondition_of_det_ne_zero`), recursive expressions `gaussJordanExprAux` and `gaussJordanWExpr`, staged 3-round doubling logical conditions `gaussJordanUExpr`, branch injectivity, recurrence $m_n(k+1) = \lceil m_n(k)/8 \rceil + n - (k+1)$, Lemmas 1–3, and `lemma3_unreduced_Lj_counterexample`. |
| Section 3.2 (Lemma 1, Proposition 2, lines 834–1013) | `Papers/arxiv-2207.11915/GaussJordanQDet.lean` | Parameterless ($k = 0$) finite-conditional $Q$-determinant `gaussJordanQDetRep`, well-typedness, realizability (Lemma 1), `evalReal_gaussJordanQDetRep` and `evalReal_gaussJordanQDetRep_of_det_ne_zero`, Proposition 2 ($D_{\mathcal{G}} = 3n$, list and expression-deduplicated widths $P_{\mathcal{G}} \ge \frac{3}{2}(n+1)!$ for $n \ge 2$), subexpression-deduplicated width `7 < 9` at $n = 2$ (`algOpWidthUC_gaussJordanQDetRep_two`), and column-pivoting variant $\mathcal{B}$ (`gaussJordanMaxPivotQDetRep`). |
| Sections 3.3.1–3.3.3 (Lemmas 4–5, lines 1015–1180) | `Papers/arxiv-2207.11915/JacobiGrid.lean` | Five-point Jacobi grid iteration $u_{kj}^n$ and 2D discrete Poisson stencil witness, Manhattan domain of dependence $I_n(k, j)$, stopping criterion $v^n$, parameterless `jacobiGridQDetRep` and runtime `ParamTuple 2` `jacobiGridParamQDet`, well-typedness, realizability, semantic evaluation (`evalReal_jacobiGridQDetRep_of_first`, `_of_exists`), exact general heights (`8` on $1 \times 1$ and $5n_0 + 3 + \lceil \log_2(KJ) \rceil$ for $KJ \ge 2$), and $1 \times 1$ counterexamples to Lemmas 4–5 (`lemma4_one_one_counterexample`, `lemma5_one_one_counterexample`). |
| Section 3.3.4 (Lemma 6, lines 1185–1317) | `Papers/arxiv-2207.11915/JacobiGridWidth.lean` | Idealized Lemma 6 stage counts (`jacobiOpsVp`, `jacobiOpsVPrev`, `jacobiOpsVEarlier`, `jacobiStageTotalOps`) and exact syntactic Stage-$p$ counts (`jacobiExactOpsVp`, `jacobiExactOuterOpsVPrev`, `jacobiExactOuterOpsVEarlier`, `jacobiExactStageTotalOps`), `algOpWidthWN` upper bound and distinct-coefficient tightness (`algOpWidthWN_jacobiGridQDetRep_le`, `algOpWidthWN_distinctGridCoeffs`), and counterexamples to boundary-zero collapse, perimeter dependence, and non-power-of-two `doublingChain` rounding (`lemma6_vp_boundary_collapse_counterexample`, `lemma6_7_nonpow2_doubling_counterexample`). |
| Section 3.3.4 (Lemmas 7–8, Table 1, Proposition 3, Corollary 1, lines 1319–1663) | `Papers/arxiv-2207.11915/JacobiRadixWidth.lean` | Idealized stage-and-level maximization recurrence `jacobiWidth`, Lemma 7 and Table 1 ($KJ \in \{1, \dots, 255\}$), Lemma 8 (stage $p \ge 4$), Proposition 3 (mixed-radix expansion and $c_i$ recurrence for $KJ \ge 256$), and Corollary 1 (four increment cases and global strict monotonicity). |
| Sections 3.3.5, 3.3.6 & 3.4 (Lemmas 9–14, Propositions 4–5, Remark 11, Corollaries 2–3, Table 2, Theorem 2, lines 1665–2219) | `Papers/arxiv-2207.11915/JacobiPowerOfTwo.lean` | Power-of-two specialization $KJ = 2^s$: Lemma 9 with syntactic `opsAtLevel_jacobiVExpr_*` bridges, Lemmas 10–11, Proposition 4, Remark 11, Corollary 2, Table 2, Corollary 3, exact power-of-two bridge relating `algOpWidthWN` on `jacobiGridQDetRep` to `max (4 * 2^s) (jacobiWidth (2^s) - (2*K + 2*J))` (`algOpWidthWN_distinctGridCoeffs_pow_two`), Lemmas 12–14, Proposition 5, and Final Theorem 2 (`final_theorem_parallelism_resource`). |
| Sections 4.1–4.2 (lines 2220–2838, Figures 1–2) | `Papers/arxiv-2207.11915/QSystem.lean` | Bounded-iteration expression sets $W(\bar{L})$ and $W(\bar{N}, \bar{L})$, bounded-iteration height and width, comparison metrics $\Delta D$ and $\Delta P$, JSON flowchart model and verbatim 38-vertex, 45-edge Figure 1 Gauss--Seidel flowchart validity, branch exhaustion procedure, Figure 2 truncated one-iteration $2 \times 2$ Gauss--Seidel $Q$-determinant (`pureCond 2`, `evalReal_gs2OneIterQDet`), and level-grouping array of lists. |
| Section 4.3 (lines 2840–2921) | `Papers/arxiv-2207.11915/QSystemTrial.lean` | All Subsection 4.3 trial-operation $Q$-determinants and comparisons: dense matrix multiplication (`matMulDoublingQDet`, `matMulSeqQDet`, `matMulQDet_trial_comparison`), sequential scalar product (`scalarProductSeqQDetRep`, `scalarProductQDet_trial_comparison`), conditional maximum element in a sequence (`maxSeqQDet`, `evalReal_maxSeqQDet`), and quadratic-equation solvers with and without unary negation (`quadEqUnaryNegQDet`, `quadEqNoNegQDet`, `quadEqQDet_trial_comparison`). |
| Sections 5 & 6 (lines 2923–3363, Figures 3–10) | `Papers/arxiv-2207.11915/ParallelPrograms.lean` | Parallel doubling array reduction for dense matrix multiplication (`doublingArrayReduce`), multi-round Gauss--Jordan unique active branch theorem from $\det A \ne 0$ (`gaussJordanStage2_of_det_ne_zero`), parameterless classical Jacobi $Q$-determinant `classicalJacobiQDet` (Subsection 5.2.3) with well-typedness, evaluation, realizability, exact heights for $n = 1$ and $n \ge 2$, $\ell_\infty$ contraction, and $2 \times 2$ witness, analytical speedup and efficiency metrics (Subsection 5.3), and Section 6 two-level broad-sense height minimization directly over `QDeterminantRep`s (`BroadSenseProblem`, `BroadSenseSelection`, `matMulBroadSenseSelection`). |

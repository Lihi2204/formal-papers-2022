# Convergence Rates of the Kaczmarz–Tanabe Method (`arXiv:2210.02602v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the definitions, spectral theory, convergence-rate bounds,
perturbation estimates, and incremental algorithms for the Kaczmarz–Tanabe method for real linear
systems $A x = b$, proving all results in Lean under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title:** Convergence rates of the Kaczmarz-Tanabe method for linear systems
- **Author(s):** Chuan-gang Kang
- **Copyright:** Dedicated to the public domain under CC0 1.0 by the author via arXiv source
  distribution metadata (`SOURCE_LICENSE.txt`).
- **Source:** [arXiv:2210.02602](https://arxiv.org/abs/2210.02602) (`arXiv:2210.02602v1`,
  dated 2022-10-05)
- **Source Paper License:** CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/),
  legal code at
  [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Disclaimer of Warranties:** The source work is provided as-is without warranties of any kind
  (Section 4(b) of CC0 1.0; see
  [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice:** This Lean 4 formalization and `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original author is implied.

## Scope

- All definitions and equations in Sections 1–3; all lemmas, propositions, theorems, and corollaries
  in Sections 1–3 (with sharp amended hypotheses, exact `{1,2,4}`-inverse characterization, and
  compiling counterexamples where the unrestricted preprint statements fail — see `## Formalization Notes`);
  Process I and Process II of Algorithm 4.1 in Section 4 (both the printed forward loop, shown
  equivalent to reversed row order, and the repaired backward loop); the complete `6 × 4` rank-3
  verification for Model Problem 1 in Section 5.1; the analytic partial differential operator
  identity, boundary vanishing, and $C^2$ regularity for Model Problem 2 in Section 5.2; and
  non-degenerate joint-hypothesis and sharpness witnesses.
- Empirical floating-point numerical experiments and rendered plots in Section 5 (the $n = 32$
  finite-difference discretization tables/figures for Model Problem 2 and the `2700 × 2500` MATLAB
  AIR Tools II Head Phantom tomography experiments/plots in Model Problem 3) are purely numerical
  illustrations without formal mathematical claims.

## Section-to-Module Mapping

| Paper Section | Content Covered | Lean Module |
|:--- |:--- |:--- |
| Section 1–2 (Eqs. (1)–(8)) | Row projectors $P_i$, partial products $Q_j$, $Q$, $M$, $A_{\mathcal{S}}$, $\tilde{Q}$, $\mathcal{L}$, projection bridges via `A.pinv`, Proposition 1.4 ($I - A_{\mathcal{S}}^T M A = Q$), cyclic Kaczmarz to Kaczmarz–Tanabe subsequence $x_{km} = y_k$ | [`Papers/arxiv_2210_02602/Defs.lean`](Papers/arxiv_2210_02602/Defs.lean) |
| Section 1–2 (Lemmas 1.1–1.2, Thms 1.3, 1.5, Lemma 1.6, Thm 1.7, Eqs. (9)–(11), (21), Lemmas 2.1, 2.3, 2.5, 2.7, Cors. 2.2, 2.4, 2.6, Thm 2.8) | Fixed-point characterization of $Q$ on $N(A)$, $\lVert Q\rVert_2 \le 1$ (with equality when $\mathrm{rank}(A) < n$), $\lVert\tilde{Q}\rVert_2 < 1$, invertibility of $I - \tilde{Q}$, `{1,2,4}`-inverse and range/full-row-rank pseudoinverse identities, $D_r$-invariance, single-step Kaczmarz error identities and rank-1 projector bounds/counterexamples, complex Hermitian/skew-Hermitian forms, Gram skew identity, kernel equalities $N(A) = N(I - Q^T Q) = N((I - Q^T Q)^{1/2})$ | [`Papers/arxiv_2210_02602/TanabeTheory.lean`](Papers/arxiv_2210_02602/TanabeTheory.lean) |
| Section 2–3 (Thms 2.9, 2.10, Cor 2.11, Thms 3.1, 3.3) | Residual monotonicity under $\lVert\mathcal{L}\rVert_2 \le 1$, singular-value rate factors $\mathcal{K}(A)$ and $\bar{\mathcal{K}}(A) \in [0, 1)$, fluctuation factor $\Phi(A)$, exact $\lVert((I - Q^T Q)^{1/2})^\dagger\rVert_2$ formula, consistent convergence rates and global convergence $y_k \to P_{N(A)} y_0 + A^\dagger b$, general and range/rank-qualified perturbation error bounds | [`Papers/arxiv_2210_02602/ConvergenceRates.lean`](Papers/arxiv_2210_02602/ConvergenceRates.lean) |
| Section 4–5 (Alg. 4.1, Model Problems 1–2, Table 1, Cor. 2.11 / Thm. 3.3 supplements) | Printed forward Process I/II (proved equal to $Q^T$ and reversed-row Kaczmarz–Tanabe) and repaired backward Process I/II, Model Problem 1 (`6 × 4` rank-3 system, $A^\dagger b = (15, 10, 15, 10)^T / 13$, convergence, perturbation norm), Model Problem 2 analytic PDE identity and $C^2$ Dirichlet verification, residual monotonicity sharpness witness, $\bar{\mathcal{K}}(A) = \lVert\tilde{Q}\rVert_2^2$ equivalence, rank-deficient full-rate perturbation counterexample, and non-degenerate joint-hypothesis witness | [`Papers/arxiv_2210_02602/Algorithm.lean`](Papers/arxiv_2210_02602/Algorithm.lean) |

## Verification

- Build: `lake build --no-ansi -q Papers.arxiv_2210_02602.Defs Papers.arxiv_2210_02602.TanabeTheory Papers.arxiv_2210_02602.ConvergenceRates Papers.arxiv_2210_02602.Algorithm`
- Linters: `lake exe runLinter --no-build Papers.arxiv_2210_02602.Defs Papers.arxiv_2210_02602.TanabeTheory Papers.arxiv_2210_02602.ConvergenceRates Papers.arxiv_2210_02602.Algorithm`
- Module system: `lake exe module-system Papers.arxiv_2210_02602.Defs Papers.arxiv_2210_02602.TanabeTheory Papers.arxiv_2210_02602.ConvergenceRates Papers.arxiv_2210_02602.Algorithm`
- Axioms: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), verified via `lake exe axioms --module Papers.arxiv_2210_02602.Algorithm`

## Formalization Notes

All items below refer strictly to the compiled source
`Convergence_rates_of_the_Kaczmarz-Tanabe_method_for_linear_systems.tex`
(`arXiv:2210.02602v1`, dated 2022-10-05). Each item cites the exact source location, summarizes
the mathematical discrepancy under the paper's standing assumptions, records the compiling Lean
counterexample on canonical matrix/Euclidean carriers, and gives the amended theorem.

### 1. Pseudoinverse Identity (Theorem 1.5, Section 1)

- **Source location:** Theorem 1.5 (Section 1, line 183):
  $(I - \tilde{Q})^{-1} A_{\mathcal{S}}^T M = A^\dagger$.
- **Discrepancy:** While $I - \tilde{Q}$ is unconditionally invertible
  (`Papers.arxiv_2210_02602.isUnit_one_sub_kaczmarzTildeMatrix`), the algebraic identity
  $(I - Q) A^\dagger = A_{\mathcal{S}}^T M A A^\dagger$ yields
  $(I - \tilde{Q})^{-1} A_{\mathcal{S}}^T M (A A^\dagger) = A^\dagger$. On systems that do not have
  full row rank ($\mathrm{rank}(A) < m$, so $A A^\dagger \neq I_m$),
  $(I - \tilde{Q})^{-1} A_{\mathcal{S}}^T M$ is a $\{1,2,4\}$-inverse of $A$ rather than
  $A^\dagger$.
- **Counterexample:** `Papers.arxiv_2210_02602.exists_inv_one_sub_kaczmarzTildeMatrix_mul_ne_pinv` in
  `Papers/arxiv_2210_02602/TanabeTheory.lean` instantiates
  $A = \begin{pmatrix} 1 \\ 1 \end{pmatrix} \in \mathbb{R}^{2 \times 1}$ (nonzero rows), for which
  $(I - \tilde{Q})^{-1} A_{\mathcal{S}}^T M = \begin{pmatrix} 0 & 1 \end{pmatrix} \neq
  \begin{pmatrix} 1/2 & 1/2 \end{pmatrix} = A^\dagger$.
- **Amended theorems:** `Papers.arxiv_2210_02602.inv_one_sub_kaczmarzTildeMatrix_mul_rowMatrix_mul_scaling_mul_self`
  (unconditional identity $G A = A^\dagger A$),
  `Papers.arxiv_2210_02602.isMinNormInverse_inv_one_sub_kaczmarzTildeMatrix_mul` and
  `Papers.arxiv_2210_02602.isReflexiveInverse_inv_one_sub_kaczmarzTildeMatrix_mul` (confirming
  that $G = (I - \tilde{Q})^{-1} A_{\mathcal{S}}^T M$ is unconditionally a $\{1,2,4\}$-inverse of
  $A$), `Papers.arxiv_2210_02602.inv_one_sub_kaczmarzTildeMatrix_mul_rowMatrix_mul_scaling_mul_rangeProj`
  (unconditional identity with $A A^\dagger$),
  `Papers.arxiv_2210_02602.inv_one_sub_kaczmarzTildeMatrix_mul_toEuclideanLin_of_mem_range` (exact agreement on
  $R(A)$), and `Papers.arxiv_2210_02602.inv_one_sub_kaczmarzTildeMatrix_mul_eq_pinv_of_rank_eq` (matrix equality
  under full row rank $\mathrm{rank}(A) = m$).

### 2. Single-Step Kaczmarz Contraction Factor (Theorem 1.7, Section 1)

- **Source location:** Theorem 1.7 (Section 1, lines 191–197):
  $\lVert x_{k+1} - P_{N(A)} x_0 - x^\dagger \rVert_2^2 \le (1 - \lVert a_{k+1} \rVert_2^{-2}
  \lVert (a_{k+1}^T P_{k+1})^\dagger \rVert_2^{-2}) \lVert x_k - P_{N(A)} x_0 - x^\dagger \rVert_2^2$
  with $\lVert (a_{k+1}^T P_{k+1})^\dagger \rVert_2 \ge \lVert A^\dagger \rVert_2$.
- **Discrepancy:** With the hyperplane projector $P_i = I - a_i a_i^T / \lVert a_i \rVert_2^2$
  defined in Eq. (5), one has $a_i^T P_i = 0$ identically, so
  $(a_{k+1}^T P_{k+1})^\dagger = 0$ and the lower bound $\ge \lVert A^\dagger \rVert_2$ fails
  whenever $A \neq 0$. Moreover, even when $P_{k+1}$ is replaced by the rank-1 orthogonal projector
  $P_{e_k} = \lVert e_k \rVert_2^{-2} e_k e_k^T$ onto $\mathrm{span}(e_k)$ (so that
  $a_{k+1}^T P_{e_k} e_k = a_{k+1}^T e_k$), (i) no uniform factor strictly below $1$ holds at steps
  where $\langle a_{k+1}, e_k \rangle = 0$, and (ii) the claimed side inequality
  $\lVert (a_{k+1}^T P_{e_k})^\dagger \rVert_2 \ge \lVert A^\dagger \rVert_2$ still fails in
  general (for $A = \mathrm{diag}(2, 1)$, $b = 0$, $x_0 = e_0$, row $0$ gives
  $\lVert (a_0^T P_{e_0})^\dagger \rVert_2 = 1/2 < 1 = \lVert A^\dagger \rVert_2$; the true lower
  bound is $\lVert (a_i^T P_{e_k})^\dagger \rVert_2 \ge \lVert a_i \rVert_2^{-1}$).
- **Counterexamples:** `Papers.arxiv_2210_02602.row_mul_kaczmarzRowProj_eq_zero`,
  `Papers.arxiv_2210_02602.exists_kaczmarzRowProj_pinv_norm_lt_pinv_norm` (on $A = I_2$),
  `Papers.arxiv_2210_02602.exists_kaczmarzIter_error_norm_sq_eq_self` (on $A = I_2$, $b = 0$,
  $x_0 = e_1$, where $\lVert e_1 \rVert_2^2 = \lVert e_0 \rVert_2^2 = 1 > 0$), and
  `Papers.arxiv_2210_02602.exists_errorProj_pinv_norm_lt_pinv_norm` (on $A = \mathrm{diag}(2, 1)$,
  showing $\lVert (a_0^T P_{e_0})^\dagger \rVert_2 < \lVert A^\dagger \rVert_2$ even for $P_{e_0}$)
  in `Papers/arxiv_2210_02602/TanabeTheory.lean`.
- **Amended theorems:** `Papers.arxiv_2210_02602.kaczmarzIter_error_succ` (exact single-step error drop
  $\lVert e_{k+1} \rVert_2^2 = \lVert e_k \rVert_2^2 - \langle a_i, e_k \rangle^2 / \lVert a_i \rVert_2^2 \le \lVert e_k \rVert_2^2$),
  `Papers.arxiv_2210_02602.norm_kaczmarzStep_error_sq_eq_pinv_factor` and
  `Papers.arxiv_2210_02602.kaczmarzIter_error_sq_eq_pinv_factor` (the exact identity with the
  rank-1 error projector $P_{e_k} = \lVert e_k \rVert_2^{-2} e_k e_k^T$ when $e_k \neq 0$ and
  $\langle a_i, e_k \rangle \neq 0$), and
  `Papers.arxiv_2210_02602.inv_norm_rowVec_le_norm_errorProj_pinv` (the true lower bound
  $\lVert a_i \rVert_2^{-1} \le \lVert (a_i^T P_{e_k})^\dagger \rVert_2$).

### 3. Skew-Hermitian Quadratic-Form Identity (Section 2)

- **Source location:** Lemma 2.5 (Section 2, lines 262–267):
  $\langle \frac{W - W^H}{2} x, x \rangle = \mathrm{Im}\langle W x, x \rangle$.
- **Discrepancy:** The left-hand side is purely imaginary and equals $i\,\mathrm{Im}\langle W x, x \rangle$
  (missing the imaginary unit $i$ on the right-hand side).
- **Counterexample:** `Papers.arxiv_2210_02602.exists_half_sub_conjTranspose_inner_ne_im` in
  `Papers/arxiv_2210_02602/TanabeTheory.lean` with $W = (i) \in \mathbb{C}^{1 \times 1}$ and $x = (1)$.
- **Amended theorem:** `Papers.arxiv_2210_02602.inner_half_sub_conjTranspose_eq_I_mul_im` in
  `Papers/arxiv_2210_02602/TanabeTheory.lean`.

### 4. Consistency and Sub-Unit Singular Values in Exact Convergence Rates (Theorem 2.10, Corollary 2.11, Section 2)

- **Source location:** Theorem 2.10 (Section 2, lines 354–451) and
  Corollary 2.11 (Section 2, lines 454–459).
- **Discrepancy:** Both statements assume only that $A$ has nonzero rows and $b \in \mathbb{R}^m$
  is arbitrary, omitting the consistency hypothesis $b \in R(A)$ needed for the error recurrence
  $e_{k+1} = Q e_k$. Additionally, in Eq. (17) (line 437), the index
  range $i = 1, \dots, p$ omits the restriction $\sigma_i < 1$ even though lines 428–433 set the
  pseudoinverse eigenvalue $\lambda_i = 0$ when $\sigma_i = 1$.
- **Counterexample:** `Papers.arxiv_2210_02602.exists_inconsistent_kaczmarzTanabeError_violates_rate` in
  `Papers/arxiv_2210_02602/ConvergenceRates.lean` exhibits $A = \begin{pmatrix} 1 \\ 1 \end{pmatrix}$
  (nonzero rows), inconsistent $b = (1, -1)^T$, and $y_0 = 0$, giving
  $\lVert e_1 \rVert_2^2 = 1 > 0 = \mathcal{K}(A)\,\lVert e_0 \rVert_2^2$.
- **Amended theorems:** `Papers.arxiv_2210_02602.norm_kaczmarzTanabeError_succ_sq_le_strict`,
  `Papers.arxiv_2210_02602.norm_kaczmarzTanabeError_sq_le_strict_pow`, `Papers.arxiv_2210_02602.norm_kaczmarzTanabeError_succ_sq_le`,
  `Papers.arxiv_2210_02602.norm_kaczmarzTanabeError_sq_le_pow`, `Papers.arxiv_2210_02602.tendsto_kaczmarzTanabeIter` (under
  $b \in R(A)$), and `Papers.arxiv_2210_02602.l2_opNorm_pinv_sqrt_one_sub_transpose_mul_self` (with $\sigma_i < 1$)
  in `Papers/arxiv_2210_02602/ConvergenceRates.lean`.

### 5. Perturbation Bound Hypotheses and Singular-Value Filtering (Theorem 3.3, Section 3)

- **Source location:** Theorem 3.3 (Section 3, lines 511–521,
  and proof lines 537–549).
- **Discrepancy:** Relying on Theorem 1.5, the proof asserts
  $\lVert A_{\mathcal{S}}^T M \rVert_2 \le 2 \lVert A^\dagger \rVert_2$ for any matrix with
  nonzero rows and any $b^\delta \in \mathbb{R}^m$, which requires $b \in R(A)$ and
  $b^\delta - b \in R(A)$ (or full row rank $\mathrm{rank}(A) = m$). Moreover, when
  $\mathrm{rank}(A) < n$, $Q$ has unit singular value $\sigma_1 = 1$, so $\mathcal{K}(A) = 1$
  makes $(1 - \mathcal{K}^{(k+1)/2}) = 0$ in Eq. (24) (failing even when
  $\mathrm{rank}(A) = m$); therefore Eq. (24) must use the sub-unit rate
  factor $\bar{\mathcal{K}}(A) \in [0, 1)$ and filtered fluctuation factor
  $\max_{\sigma_i < 1} \{(1 - \sigma_i^2)^{-1}, 1\}$ (on line 547, the intermediate algebraic factor
  $(2 - \mathcal{K})$ also differs from $(1 + \mathcal{K}^{1/2})$, although the resulting factor $4$
  in line 548 remains valid since $1 + \bar{\mathcal{K}}^{1/2} \le 2$).
- **Counterexamples:** `Papers.arxiv_2210_02602.exists_perturbed_error_violates_two_mul_pinv` in
  `Papers/arxiv_2210_02602/ConvergenceRates.lean` exhibits $A = (1, 1, 1, 1, 1)^T \in \mathbb{R}^{5 \times 1}$ (nonzero
  rows), consistent $b = 0$, $b^\delta = e_4$, and $y_0 = 0$, yielding
  $\lVert e_1^\delta \rVert_2 = 1 > 2 / \sqrt{5} = \mathcal{K}^{1/2}\lVert e_0^\delta\rVert_2 +
  2\lVert A^\dagger \rVert_2 \lVert b^\delta - b \rVert_2$; and
  `Papers.arxiv_2210_02602.exists_rank_lt_perturbed_error_violates_full_rate` in `Papers/arxiv_2210_02602/Algorithm.lean`
  exhibits $A = (1, 0) \in \mathbb{R}^{1 \times 2}$ (nonzero rows, full row rank $1 < 2$,
  $b = 0, b^\delta = (1) \in R(A)$, $y_0 = 0$), where $\mathcal{K}(A) = 1$ yields
  $\lVert e_1^\delta \rVert_2 = 1 > 0 = \mathcal{K}^{1/2}\lVert e_0^\delta\rVert_2 +
  4(1 - \mathcal{K}^{1/2})\Phi(A)\lVert A^\dagger \rVert_2 \lVert b^\delta - b \rVert_2$.
- **Amended theorems:** `Papers.arxiv_2210_02602.norm_kaczmarzTanabePerturbedError_le_general` (general bound with
  $\lVert A_{\mathcal{S}}^T M \rVert_2$ for $b \in R(A)$),
  `Papers.arxiv_2210_02602.norm_kaczmarzTanabePerturbedError_succ_le` /
  `Papers.arxiv_2210_02602.norm_kaczmarzTanabePerturbedError_le` (under $b \in R(A)$ and $b^\delta - b \in R(A)$),
  and `Papers.arxiv_2210_02602.norm_kaczmarzTanabePerturbedError_le_of_rank_eq` (under $\mathrm{rank}(A) = m$) in
  `Papers/arxiv_2210_02602/ConvergenceRates.lean`.

### 6. Process I Loop Direction in Algorithm 4.1 (Section 4) and Index Range in Eq. (29) (Section 5.1)

- **Source location:** Algorithm 4.1 (Section 4, lines 558–578)
  and Eq. (29) vs Table 1 (Section 5.1, lines 635–653).
- **Discrepancy:**
  1. In Process I of Algorithm 4.1, Steps 4–7 sweep forward
     $i = 1, \dots, m$ computing $A_{\mathcal{S}}(:, i) = Q a_i$ and $Q \leftarrow Q P_i$, which
     yields $Q_{\mathrm{alg}} = P_1 \cdots P_m = Q^T$ and the column matrix (of size $n \times m$,
     corresponding to $A_{\mathcal{S}}^T$ rather than $A_{\mathcal{S}} \in \mathbb{R}^{m \times n}$)
     for the row-reversed system $(A_{\mathrm{rev}}, b_{\mathrm{rev}})$, rather than Section 1's
     $Q = P_m \cdots P_1$ and $A_{\mathcal{S}}^T$.
  2. In Eq. (29), the perturbation formula writes $i = 1, \dots, 5$
     for the $6$-row Model Problem 1, whereas Table 1 reports
     $\lVert b^\delta - b \rVert_2 = 3.6742 \approx \sqrt{6 \cdot 1.5^2}$ (and $11.0227 \approx
     \sqrt{6 \cdot 4.5^2}$), corresponding to perturbing all $6$ entries $i = 1, \dots, 6$.
- **Counterexamples:** `Papers.arxiv_2210_02602.kaczmarzAlgForwardQ_eq_transpose`,
  `Papers.arxiv_2210_02602.kaczmarzAlgForwardIter_eq_reverseRows`, and
  `Papers.arxiv_2210_02602.exists_kaczmarzAlgForward_ne_iterMatrix` (showing $Q_{\mathrm{alg}} \neq Q$ and
  $C_{\mathrm{alg}} \neq A_{\mathcal{S}}^T$ on $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$);
  and `Papers.arxiv_2210_02602.tanabeModel1Perturbed_diff_norm_sq_gt_five_sum` /
  `Papers.arxiv_2210_02602.tanabeModel1Perturbed_diff_norm_pointOne` ($\sqrt{27/2} \approx 3.6742$ vs
  $\sqrt{45/4} \approx 3.3541$) in `Papers/arxiv_2210_02602/Algorithm.lean`.
- **Amended theorems:** `Papers.arxiv_2210_02602.kaczmarzAlgBackwardQ_eq_iterMatrix`,
  `Papers.arxiv_2210_02602.kaczmarzAlgBackwardColMatrix_eq_rowMatrix_transpose`, and
  `Papers.arxiv_2210_02602.kaczmarzAlgBackwardIter_eq_kaczmarzTanabeIter` in
  `Papers/arxiv_2210_02602/Algorithm.lean` verify that sweeping Process I backward ($i = m$ down
  to $1$) produces $Q$, $A_{\mathcal{S}}^T$, and the exact Kaczmarz–Tanabe iterates $\{y_k\}$.

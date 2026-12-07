# Formalization of `arXiv:2209.02873v3`: Stability and Robustness of Compact Schemes for Variable-Coefficient PDEs

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies, typographical notes, and proof-step refinements encountered while formalizing `revision_1.tex` (`arXiv:2209.02873v3`) under standard Lean axioms. Every item below corresponds to compiled LaTeX in `revision_1.tex` (where `theorem`, `lemma`, and `remark` share a single global counter across the paper) and is accompanied by a compiling counterexample theorem in `namespace Papers.arxiv_2209_02873` together with the repaired Lean statement.

---

### 1. Branch-tag vs. scalar-set indexing in Lemma 2

- **Source location**: `revision_1.tex` (`arXiv:2209.02873v3`), Section 2.1, Lemma 2 and Eqs. (25)–(27), lines 263–285 (and Remark 7, lines 396–398).
- **Note**: Equations (26)–(27) define the index family $\mathscr{A}_N$ as a set of scalar $(N-1)$-tuples with $s_1 \in \{-B_1, -C_1\}$ and $s_0(s_1, x_1)$ branching on whether $s_1 = -C_1$ or $s_1 \in \{A_1, -B_1\}$. When $-B_1 = -C_1$ (for instance at $\mu = 90/17$ on `constCoeffPDE` with $N = 2, \delta v = 1$, where $-B_1 = -C_1 = 229/102$), the scalar set $\{-B_1, -C_1\}$ collapses to a singleton of cardinality $1 < 2 = F_3$, and at $x_1 = 0$ no scalar function $s_0$ can satisfy both $s_0(-C_1) = 1$ and $s_0(-B_1) = x_1$.
- **Counterexample**: `Papers.arxiv_2209_02873.lem2_scalar_set_collapse_counterexample` (`VariableCoeffStability.lean`).
- **Resolution**: `CompactBranchTag` (`Defs.lean`) indexes $\mathscr{A}_N$ (`compactPathSet`) by symbolic branch tags (`tagA`, `tagNegB`, `tagNegC`) rather than scalar values, so `card_compactPathSet` equals $F_{N+1}$ unconditionally (Remark 7) and `prod_mul_last_eq_sum_compactPathSet` (`PathTreeRecurrence.lean`) holds for all ring elements $A_j, B_j, C_j$.

### 2. Degenerate $A_{j-1} = 0$ case in the proof of Theorem 3

- **Source location**: `revision_1.tex` (`arXiv:2209.02873v3`), Section 2.1, proof of Theorem 3 and Eqs. (31)–(32), lines 318–338.
- **Note**: The proof invokes a two-dimensional solution space for the three-term recurrence $A_{j-1}\beta_j + B_{j-1}\beta_{j-1} + C_{j-1}\beta_{j-2} = 0$ and normalizes two independent solutions by $\beta_0' = \beta_0'' = 1$ with $\beta_1' \ne \beta_1''$. When the leading recurrence coefficient $A_1(\lambda) = n_1 - \lambda r_1$ vanishes while $B_1(\lambda) = m_1 - \lambda q_1 \ne 0$ (which occurs on `constCoeffPDE` at $N = 2$, $\delta z = 1$, $\delta v = 1$, $\lambda = -14$, where $A_1(-14) = 0$ and $B_1(-14) = 83/6 \ne 0$), every solution of $C_1\beta_0 + B_1\beta_1 + A_1\beta_2 = 0$ with $\beta_0 = 1$ forces $\beta_1 = -C_1 / B_1$, so no pair of solutions satisfies $\beta_0' = \beta_0'' = 1$ and $\beta_1' \ne \beta_1''$.
- **Counterexample**: `Papers.arxiv_2209_02873.real_part_v_proof_step_counterexample` (`VariableCoeffStability.lean`).
- **Resolution**: Theorem 3 itself remains valid without assuming $A_j \ne 0$: `compactPolyD1_eq_neg_one_pow_mul_det` (`CharacteristicPoly.lean`) proves the polynomial identity $D_N^1 = (-1)^{N-1}\det\mathrm{tridiag}(C, B, A)$ directly from the three-term recurrence, yielding the exact equivalence `eval_compactCharD1_eq_zero_iff_mem_spectrum` (`VariableCoeffStability.lean`) whenever $X$ is invertible.

### 3. Sign of $B$ in the trigonometric identity (Eq. (44))

- **Source location**: `revision_1.tex` (`arXiv:2209.02873v3`), Section 3, Eq. (44), lines 583–588.
- **Note**: For real $A, B, C$ with $\frac{B^2}{4AC} = \cos^2(\phi/2) \in [0, 1]$ and $\phi \in [0, \pi]$, Eq. (44) writes $\frac{2B^2 - 4AC + 2B\sqrt{B^2 - 4AC}}{4AC} = \cos\phi + i\sin\phi$. Because $\cos(\phi/2) \ge 0$ on $[0, \pi]$, $\cos(\phi/2) = \frac{|B|}{2\sqrt{AC}}$; when $B < 0$ and $\frac{B^2}{4AC} \in (0, 1)$ (for example $A = 1, B = -1, C = 1$, $\phi = 2\pi/3$), the left-hand side equals $\cos\phi - i\sin\phi \ne \cos\phi + i\sin\phi$.
- **Counterexample**: `Papers.arxiv_2209_02873.eq_lemma_1_neg_B_counterexample` (`ConstantCoeffStability.lean`).
- **Resolution**: `ConstantCoeffSpectrum.lean` proves both the sign-guarded identity `eq_lemma_1_of_nonneg` (for $0 \le B$) and the general branch-independent quadratic-root identity `eq_lemma_1_general` covering both signs of $B$.

### 4. Diagonal dominance of $X_1$ in Section 3.1

- **Source location**: `revision_1.tex` (`arXiv:2209.02873v3`), Section 3.1, line 596.
- **Note**: Line 596 remarks that the constant-coefficient matrix $X_1$ is "evidently diagonally dominant, and hence invertible" without restricting the spatial step $\delta z > 0$. Since $c_1 = \frac{2 + \delta z}{24\delta v}$, $c_2 = \frac{5}{6\delta v} = \frac{20}{24\delta v}$, and $c_3 = \frac{2 - \delta z}{24\delta v}$, interior rows have $|c_1| + |c_3| = \frac{2\delta z}{24\delta v}$ for $\delta z \ge 2$, which exceeds $|c_2|$ whenever $\delta z > 10$ (and already fails weak row diagonal dominance at $\delta z = 12$, $N = 4$).
- **Counterexample**: `Papers.arxiv_2209_02873.constMatX1_not_rowDiagDominant_dz_twelve` (`ConstantCoeffStability.lean`).
- **Resolution**: Invertibility of $X_1$ itself holds unconditionally for **all** $\delta z > 0$, $\delta v > 0$, and $N \ge 2$: because $c_2^2 - 4 c_1 c_3 = \frac{96 + \delta z^2}{144\,\delta v^2} > \frac{1}{6\delta v^2} > 0$, no Chebyshev node $\cos^2(k\pi/N) \in [0, 1]$ can annihilate the Toeplitz determinant (`det_constMatX1_ne_zero` and `isUnit_constMatX1` in `ConstantCoeffSpectrum.lean`).

### 5. Simultaneous $A = B = 0$ case in the proof of Theorem 10

- **Source location**: `revision_1.tex` (`arXiv:2209.02873v3`), Section 3.1, proof of Theorem 10, line 626.
- **Note**: Line 626 argues that if either $A = y_3 - \lambda c_3 = 0$ or $C = y_1 - \lambda c_1 = 0$, iterating the homogeneous three-term recurrence forces $\beta_j = 0$ for all $j = 1, \dots, N-1$, so $\lambda$ cannot be an eigenvalue of $W_1$. Iteration from $\beta_0 = 0$ uses $A\beta_{j+1} = -B\beta_j - C\beta_{j-1}$ when $C = 0$ (requiring $A \ne 0$) or backward from $\beta_N = 0$ when $A = 0$ (requiring $C \ne 0$), and also fails when $A = B = 0$ simultaneously: at the unique real root $\delta z_0 \in [3, 4]$ of $\delta z^3 - 12\delta z^2 + 72\delta z - 144 = 0$, $y_3 / c_3 = y_2 / c_2$, so $\lambda = y_2 / c_2 > 0$ gives $A = B = 0$ and $\beta = (0, \dots, 0, 1)^{\mathsf{T}}$ is a genuine eigenvector of $W_1$.
- **Counterexample**: `Papers.arxiv_2209_02873.constCoeff_A_eq_zero_eigenvalue_counterexample` (`ConstantCoeffStability.lean`).
- **Resolution**: Theorem 10 (`re_pos_of_mem_spectrum_constMatW1` in `ConstantCoeffSpectrum.lean`) remains unconditionally valid for all $N \ge 2$, $c > 0$, $\delta z > 0$, and $\delta v > 0$: `tridiagonalMatrix_const_det_eq_zero_or_cos_sq` handles both $A C = 0$ (forcing $B = 0$, hence $\lambda = y_2 / c_2 > 0$) and $A C \ne 0$ uniformly via the Toeplitz determinant formula.

### 6. Typographical index in the $(N-1, N-1)$ entry of $P = X X^{\mathsf{T}}$ (Section 4)

- **Source location**: `revision_1.tex` (`arXiv:2209.02873v3`), Section 4 (Gram matrix $P = X X^{\mathsf{T}}$), line 920.
- **Note**: Row $N - 1$ of $X$ (Eq. (15)) has nonzero entries $p_{N-1}$ in column $N - 2$ and $q_{N-1}$ in column $N - 1$, so $(X X^{\mathsf{T}})_{N-1, N-1} = p_{N-1}^2 + q_{N-1}^2$ (as correctly used two lines later in the Gershgorin disc $R_{N-1}(p_{N-1}^2 + q_{N-1}^2, \dots)$ on line 932). The displayed formula for $P = X X^{\mathsf{T}}$ at line 920 prints $q_{N-1}^2 + r_{N-1}^2$ instead of $p_{N-1}^2 + q_{N-1}^2$.
- **Counterexample**: `Papers.arxiv_2209_02873.paperBenchmarkPDE_gramMatX_erratum_eq_p_B` (`GramMatrix.lean`).
- **Resolution**: `gramMatX_apply` (`GramMatrix.lean`) proves the exact pentadiagonal formula with $p_{N-1}^2 + q_{N-1}^2$ in the $(N-1, N-1)$ corner (and $q_1^2$ when $N = 2$).

### 7. Non-strict inequality in the Gershgorin inverse-norm bound (Section 4)

- **Source location**: `revision_1.tex` (`arXiv:2209.02873v3`), Section 4 (Gershgorin inverse-norm bound), line 942.
- **Note**: From $\sigma_{\min}(P) \ge \min_{1 \le l \le N-1}(g_l - s_l) > 0$ (line 937) and $\|X^{-1}\|_2 = \sigma_{\min}(P)^{-1/2}$ (Section 4), the displayed inverse-norm bound at line 942 writes a strict inequality $\|X^{-1}\|_2 < (\min_l (g_l - s_l))^{-1/2}$ instead of $\le$. Equality holds whenever $P$ attains its Gershgorin minimum eigenvalue, including at $N = 2$ (where $P$ is $1 \times 1$ with $s_1 = 0$) and at $N = 3$ for pure diffusion $a(z) = 0$, $b(z) = 1$ (where $P$ is $2 \times 2$ with positive off-diagonal entry and equal diagonal entries).
- **Counterexamples**: `Papers.arxiv_2209_02873.eq_normx_equality_benchmark_two` and `Papers.arxiv_2209_02873.eq_normx_equality_pure_diffusion_three` (`InverseNormBounds.lean`).
- **Resolution**: `l2_opNorm_inv_compactMatX_le_of_pos_le_rowDomMargin` (`InverseNormBounds.lean`) states the sharp non-strict inequality $\|X^{-1}\|_2 \le g^{-1/2}$.

### 8. Mesh-Péclet condition vs. $\delta z < 2$ in Theorem 13

- **Source location**: `revision_1.tex` (`arXiv:2209.02873v3`), Section 4, Theorem 13, lines 908–912.
- **Note**: Theorem 13 states the variable-coefficient bound under the constant-coefficient condition $\delta z < 2$ without bounding $|\delta z\,\gamma_i|$. Unlike Section 3 (where $\gamma_i \equiv 1$), variable coefficients allow $|\delta z\,\gamma_i| \ge 2$ even when $\delta z < 2$: for $a(z) = 36z - 54$, $b(z) = 1$ on $[0, 3]$ with $N = 3$, one has $\delta z = 1 < 2$, yet $\det X = 0$ so $X$ is singular (as the proof itself notes on line 935, positivity of $g_l - s_l$ holds "for sufficiently small $\delta z$").
- **Counterexample**: `Papers.arxiv_2209_02873.singular_compactMatX_dz_lt_two_counterexample` (`StepNormBounds.lean`).
- **Resolution**: `exists_stepBound_l2_opNorm_compactMatW_le` (`StepNormBounds.lean`) proves that for every `CompactConvDiffPDE` there exist a spatial mesh-step threshold $\delta z_0 > 0$ and a constant $C > 0$ such that whenever $N \ge 2$ and $\delta z \le \delta z_0$, for all $\delta v > 0$, $X$ is invertible and $\|W\|_2 \le C\,\frac{\delta v}{\delta z^2}$ (while `l2_opNorm_inv_constMatX1_le` in `InverseNormBounds.lean` gives the explicit $0 < \delta z \le 2$ bound in the constant-coefficient normalization).

### 9. Non-normality of $W$ in Theorem 14

- **Source location**: `revision_1.tex` (`arXiv:2209.02873v3`), Section 4, Theorem 14 and Remark 15, lines 974–984.
- **Note**: The proof of Theorem 14 deduces $\|(I + W)^{-1}\|_2 < 1$ (and hence $\kappa_2(I + W) \le 1 + \|W\|_2$) solely from the spectral condition $\mathrm{Re}(\lambda) > 0$ for every eigenvalue $\lambda \in \sigma_{\mathbb{C}}(W)$, which gives $|(1 + \lambda)^{-1}| < 1$, i.e. spectral radius $\rho((I + W)^{-1}) < 1$. Because $W = X^{-1} Y$ is generally non-normal, $\rho((I + W)^{-1}) < 1$ does not imply $\|(I + W)^{-1}\|_2 < 1$ or $\kappa_2(I + W) \le 1 + \|W\|_2$, either for variable-coefficient PDEs at large mesh Péclet numbers or for the constant-coefficient PDE at large $\delta z$.
- **Counterexamples**: `Papers.arxiv_2209_02873.theo_condition_num_variable_counterexample` and `Papers.arxiv_2209_02873.theo_condition_num_constCoeff_counterexample` (`ConditionNumber.lean`).
- **Resolution**: `ConditionNumber.lean` establishes both:
  1. **Unconditional asymptotic conditioning (Theorem 14 and Remark 15)**: `exists_stepBound_l2CondNumber_one_add_le` proves without any auxiliary matrix-positivity hypothesis that for every `P : CompactConvDiffPDE`, there exist $\delta z_0 > 0$ and $C > 0$ such that for all $N \ge 2$ with $\delta z \le \delta z_0$ and all $\delta v > 0$, $X$ is invertible, every eigenvalue of $W$ satisfies $\mathrm{Re}(\lambda) > 0$, and $\kappa_2(I + W) \le 1 + C\,\frac{\delta v}{\delta z^2}$ (and $\kappa_2(I + \tilde{W}) \le 1 + \frac{C}{2}\frac{\delta v}{\delta z^2}$), via a discrete Sturm–Liouville integrating-factor similarity symmetrization.
  2. **Exact non-asymptotic unit-constant bound under symmetric-part coercivity**: via the congruence $W + W^{\mathsf{T}} = X^{-1}(Y X^{\mathsf{T}} + X Y^{\mathsf{T}})(X^{-1})^{\mathsf{T}}$ (`symmPart_compactMatW_eq_congruence`), positive definiteness of $Y X^{\mathsf{T}} + X Y^{\mathsf{T}}$ yields $\|(I + W)^{-1}\|_2 < 1$ and $\kappa_2(I + W) \le 1 + \|W\|_2$ for all $N \ge 2$ and $\delta v > 0$ (`l2CondNumber_one_add_le_of_posDef_symmPart`, `l2CondNumber_one_add_compactMatWTilde_le_of_posDef_symmPart`), verified unconditionally for all $N \ge 2$ on `paperBenchmarkPDE` (`paperBenchmarkPDE_all_N_stability_and_conditioning` in `BenchmarkAllNStability.lean`).

### 10. Duplicated monomials in Table 1 for $D_7^1$

- **Source location**: `revision_1.tex` (`arXiv:2209.02873v3`), Section 5, Table 1, lines 1030–1034.
- **Note**: For $N = 7$, the symbolic expansion of $D_7^1$ has $F_7 = 13$ monomials (`compactPolyD1_seven` in `CharacteristicPoly.lean`), whereas lines 1031–1032 of Table 1 repeat the pair of terms $-A_1 B_3 B_4 B_5 B_6 C_2 + A_2 A_4 B_1 B_6 C_3 C_5$ twice across the line break, printing 15 terms in total. (The numerical roots in the third column of Table 1 are unaffected and match the true polynomial `compactPolyD1`.)
- **Counterexample**: `Papers.arxiv_2209_02873.table1_D7_duplicate_terms_counterexample` (`NumericalTables.lean`).
- **Resolution**: `compactPolyD1_seven` (`CharacteristicPoly.lean`) gives the exact 13-term expansion of $D_7^1$, and `paperBenchmarkPDE_table1_roots` (`NumericalTables.lean`) verifies all six numerical roots for $N = 7$ against `paperBenchmarkPDE.compactCharD1 7 (1 / 10)`.

### 11. Printed value of $\|Y\|_\infty$ at $N = 25$ in Table 3

- **Source location**: `revision_1.tex` (`arXiv:2209.02873v3`), Section 5, Table 3, line 1076.
- **Note**: For `paperBenchmarkPDE` ($a(z) = z + 1$, $b(z) = (z + 1)^2$ on $[0, 1]$), the exact $\ell^\infty$ operator norm (maximum row $\ell^1$ sum) of $Y$ is $\frac{12(2N - 2)^2 - 5}{3} = \frac{48 N^2 - 96 N + 43}{3}$ for every $N \ge 5$ (`paperBenchmarkPDE_rowL1_bound_and_attained` in `BenchmarkNormY.lean`). At $N = 25$ this equals $\frac{27643}{3} = 9214.333\dots$ (consistent with the `.33` fractional part in every other row $N = 50, 100, 200, 400, 800$ and with the fourth-column upper bound $\sqrt{(27643/3)\,\|Y\|_1} \approx 9215.83$), whereas column 2 of line 1076 prints `9214.83`.
- **Counterexample**: `Papers.arxiv_2209_02873.paperBenchmarkPDE_table3_normY_N25_erratum` (`BenchmarkNormY.lean`).
- **Resolution**: `paperBenchmarkPDE_table3_bounds` (`BenchmarkNormY.lean`) verifies the exact rational values of $\|Y\|_\infty$ and $\|Y\|_1$ together with the resulting $\|Y\|_2$ upper bounds across all six rows $N \in \{25, 50, 100, 200, 400, 800\}$.

### 12. Closed spatial interval $[z_l, z_r]$ for endpoint evaluation and uniform bounds in `CompactConvDiffPDE`

- **Source location**: `revision_1.tex` (`arXiv:2209.02873v3`), Section 2, lines 96, 101, 104, 110, 124–126, and 137–138.
- **Note**: The PDE formulation writes $z \in (z_l, z_r)$ while defining the uniform spatial grid $z_0 = z_l, \dots, z_N = z_r$ (lines 124–126), imposing boundary data and evaluating finite-difference quotients touching $a(z_0), b(z_0), a(z_N), b(z_N)$ (lines 101, 137–138), and requiring uniform boundedness of $a, b$ and their derivatives along with $b(z) > \varepsilon > 0$.
- **Resolution**: `CompactConvDiffPDE` (`Defs.lean`) takes $a, b \in C^2([z_l, z_r])$ and $b(z) > \varepsilon > 0$ on the closed interval $[z_l, z_r]$ (`Set.Icc zLeft zRight`), ensuring genuine endpoint values and compact-interval bounds (`bddAbove_abs_a_Icc`, `bddAbove_abs_b_Icc`) without unguarded totalizations.

## Source & Attribution

- **Title**: *A novel difference equation approach for the stability and robustness of compact schemes for variable coefficient PDEs*
- **Author(s)**: Anindya Goswami, Kuldip Singh Patel, Pradeep Kumar Sahu
- **Copyright**: Copyright © 2022 Anindya Goswami, Kuldip Singh Patel, Pradeep Kumar Sahu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.02873 (`arXiv:2209.02873v3`, `revision_1.tex`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical definitions, lemmas, theorems, remarks, and numerical benchmark tables of `arXiv:2209.02873v3` (*"A novel difference equation approach for the stability and robustness of compact schemes for variable coefficient PDEs"*, Sections 2–5 and the symbolic recurrence/root framework underlying Appendix A) inside `namespace Papers.arxiv_2209_02873`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems.

- **Variable-coefficient compact schemes (Section 2)**: fourth-order spatial compact discretization of $\partial_v u + a(z)\,\partial_z u - b(z)\,\partial_z^2 u = 0$ on $[z_l, z_r]$, equivalence of the $\theta$-method, Backward Euler ($\theta = 1$), and Crank–Nicolson ($\theta = 1/2$) nodal stencils with the tridiagonal matrix systems $(X + Y) U^{m+1} = X U^m + F_B^m$ and $(X + \tilde{Y}) U^{m+1} = (X - \tilde{Y}) U^m + F_{CN}^m$, strict row diagonal dominance and invertibility of $X$ when $|\delta z\,\gamma_i| < 2$, the path-tree expansion and three-term recurrence of $D_N^1$ and $D_N^2$ (`|\mathscr{A}_N| = F_{N+1}`, Remark 7 and Lemma 2), the determinant identity $D_N^1(\mu) = (-1)^{N-1}\det(Y - \mu X)$, the eigenvalue characterization $D_N^1(\mu) = 0 \iff \mu \in \sigma_{\mathbb{C}}(W)$ for $W = X^{-1}Y$ (Theorem 3), and Schur stability criteria for Backward Euler ($(I + W)^{-1}$, Theorem 5) and Crank–Nicolson ($(I + \tilde{W})^{-1}(I - \tilde{W})$, Theorem 8).
- **Constant-coefficient compact schemes (Section 3)**: affine spatial rescaling reducing $\partial_v \psi + a\,\partial_x \psi - b\,\partial_x^2 \psi = 0$ ($a \ne 0$, $b > 0$) to $\partial_v u + c\,\partial_z u - c\,\partial_z^2 u = 0$ ($c = a^2/b > 0$), closed-form complex Toeplitz tridiagonal determinant and eigenvalue analysis showing unconditional invertibility of $X_1$, strict right-half-plane spectrum $\mathrm{Re}(\lambda) > 0$ for $W_1 = X_1^{-1} Y_1$ (Theorem 10), and unconditional Schur stability of Backward Euler (Theorem 11) and Crank–Nicolson (Theorem 12) for all $N \ge 2$, $c > 0$, $\delta z > 0$, and $\delta v > 0$ (even when $\delta z \ge 2$ and $X_1$ loses diagonal dominance).
- **Operator-norm and condition-number bounds (Section 4)**: exact pentadiagonal entries of the Gram matrix $P = X X^{\mathsf{T}}$, Gershgorin minimum-eigenvalue bounds yielding $\|X^{-1}\|_2 \le g^{-1/2}$ (and uniform $\|X^{-1}\|_2 \le \frac{12}{7}\delta v$ when $|\delta z\,\gamma_i| \le 1$), Schur's-test bound $\|Y\|_2 \le \sqrt{\|Y\|_\infty \|Y\|_1}$, existence of a spatial mesh-step threshold $\delta z_0 > 0$ and constant $C > 0$ ensuring $\|W\|_2 \le C\,\frac{\delta v}{\delta z^2}$ for all $\delta v > 0$ when $\delta z \le \delta z_0$ (Theorem 13 and Remark 16), unconditional small-$\delta z$ spectral stability and Euclidean condition-number bounds $\kappa_2(I + W) \le 1 + C\,\frac{\delta v}{\delta z^2}$ and $\kappa_2(I + \tilde{W}) \le 1 + \frac{C}{2}\frac{\delta v}{\delta z^2}$ (Theorem 14 and Remark 15), and exact non-asymptotic bounds $\kappa_2(I + W) \le 1 + \|W\|_2$ when $Y X^{\mathsf{T}} + X Y^{\mathsf{T}}$ is positive definite.
- **Benchmark problem and verified numerical tables (Section 5)**: for the paper's variable-coefficient test problem $a(z) = z + 1$, $b(z) = (z + 1)^2$ on $[0, 1]$ (`paperBenchmarkPDE`), closed-form row/column $\ell^1$ bounds and attainment for $Y$ (Table 3), closed-form Gershgorin Gram margin bounds for $\|X^{-1}\|_2$ (Table 2), Stieltjes sign structure and diagonal-congruence positive definiteness of $Y X^{\mathsf{T}} + X Y^{\mathsf{T}}$ proving unconditional Schur stability and $\kappa_2(I + W) \le 1 + \|W\|_2$ for **all** $N \ge 2$ and $\delta v > 0$, existence and spectral completeness of all 28 characteristic roots in Table 1 ($N = 2, \dots, 8$, $\delta v = 1/10$) within $10^{-4}$ (1 ULP), and verified rational interval bounds matching Tables 2 and 4 across $(N, M) = (25, 800)$ through $(800, 819200)$.
- **Statement and proof refinements**: twelve minor typographical, boundary-guard, or non-normal matrix discrepancies identified in `revision_1.tex` (`arXiv:2209.02873v3`) are documented in `## Formalization Notes`, together with compiling Lean counterexample theorems and amended statements. Appendix A consists of illustrative MATLAB scripts implementing the symbolic recurrence and root-positivity test already formalized in `PathTreeRecurrence.lean`, `CharacteristicPoly.lean`, `VariableCoeffStability.lean`, and `NumericalTables.lean`.

## Module Guide

The 18 leaf modules are organized under `Papers/arxiv_2209_02873/` (theorem, lemma, and remark numbers below follow the single shared global counter in `revision_1.tex`):

| Module | Contents & Source Correspondence (`revision_1.tex`) |
|:--- |:--- |
| `Defs.lean` | `CompactConvDiffPDE`, uniform grid and central/forward finite-difference operators, compact coefficients $\gamma_i, \zeta_i, \alpha_i, p_i, q_i, r_i, l_i, m_i, n_i$ (Eqs. (9)–(13)), tridiagonal matrices $X, Y, W, \tilde{Y}, \tilde{W}$ (Eqs. (15), (16), (18), (35)), linear pencil entries $A_j, B_j, C_j$ (Eqs. (22)–(24)), and tagged branch-path combinatorics (`CompactBranchTag`, `compactPathSet`, Eqs. (26)–(27)). |
| `SchemeMatrixEquiv.lean` | Interior/Dirichlet grid vectors, `IsCompactSchemeStep`, forcing vectors, nodal-stencil-to-matrix equivalences (Eq. (11) $\leftrightarrow$ Eq. (14); Eqs. (17)–(18), (34)–(35)), and strict row diagonal dominance / invertibility of $X$ when $|\delta z\,\gamma_i| < 2$. |
| `SpecialPDEs.lean` | Specializations of `CompactConvDiffPDE` to the rescaled constant-coefficient PDE (`constCoeffPDE`, Section 3, Remark 9) and the Section 5 variable-coefficient benchmark PDE (`paperBenchmarkPDE`, $a(z) = z + 1$, $b(z) = (z + 1)^2$ on $[0, 1]$). |
| `PathTreeRecurrence.lean` | Fibonacci cardinality $|\mathscr{A}_N| = F_{N+1}$ (`card_compactPathSet`, Section 2.1, Remark 7), path-sum expansion Lemma 2 (Eqs. (25)–(27), `prod_mul_last_eq_sum_compactPathSet`), polynomials $D_N^1, D_N^2$ (Eq. (29)), and three-term recurrences (`compactPolyD1_add_two`, `compactPolyD2_add_two`, Eq. (30)). |
| `CharacteristicPoly.lean` | Tridiagonal determinant bridge $D_N^1 = (-1)^{N-1}\det\mathrm{tridiag}(C, B, A)$ (`compactPolyD1_eq_neg_one_pow_mul_det`), polynomial `compactCharD1`, degree $N - 1$ and leading-coefficient identity when $\det X \ne 0$, and symbolic expansions `compactPolyD1_four`–`compactPolyD1_eight` (Table 1). |
| `VariableCoeffStability.lean` | Spectral equivalence Theorem 3 (`eval_compactCharD1_eq_zero_iff_mem_spectrum`), Backward Euler and Crank–Nicolson Schur stability Theorems 5 and 8, PDE-level corollaries, non-vacuity witnesses, and Section 2 counterexamples. |
| `ConstantCoeffSpectrum.lean` | Trigonometric identity (Eq. (44)), complex constant-tridiagonal Toeplitz determinant and eigenvalue formulas, unconditional invertibility of $X_1$ (`isUnit_constMatX1`), and Theorem 10 (Section 3.1, `re_pos_of_mem_spectrum_constMatW1`). |
| `ConstantCoeffStability.lean` | Unconditional Schur stability of constant-coefficient Backward Euler Theorem 11 (`isSchurStable_backwardEuler_const`) and Crank–Nicolson Theorem 12 (`isSchurStable_crankNicolson_const`), spatial rescaling (`constCoeff_pde_rescaling`, Eqs. (36)–(37)), boundary witnesses ($\delta z = 12$, $\delta z = 2$), and Section 3 counterexamples. |
| `GramMatrix.lean` | Pentadiagonal Gram matrix $P = X X^{\mathsf{T}}$ (Section 4, `gramMatX_apply`), positive definiteness, nonnegativity for $|\delta z\,\gamma_i| \le 2$, row/column $\ell^1$ sums of $Y$ (Section 4), and the $(N-1, N-1)$ typo counterexample. |
| `InverseNormBounds.lean` | Spectral identity $\|X^{-1}\|_2 = (\lambda_{\min}(X X^{\mathsf{T}}))^{-1/2}$ (Section 4), Gershgorin row-margin bound $\|X^{-1}\|_2 \le g^{-1/2}$ (Section 4), equality witnesses at $N = 2, 3$, uniform bounds $\|X^{-1}\|_2 \le \frac{12}{7}\delta v$ and $\|X_1^{-1}\|_2 \le \sqrt{12/5}\,\delta v$, and Schur's-test bound for $\|Y\|_2$ (Section 4). |
| `StepNormBounds.lean` | Spatial mesh-step threshold theorem `exists_stepBound_l2_opNorm_compactMatW_le` (amended Theorem 13), Crank–Nicolson counterpart (Remark 16), and singular-$X$ counterexample for unguarded $\delta z < 2$. |
| `SymmConditioning.lean` | Discrete Sturm–Liouville integrating-factor similarity symmetrization (`compactMatW_posDef_conj_exists`) supporting Theorem 14 and Remark 15 in `ConditionNumber.lean`. |
| `ConditionNumber.lean` | Unconditional small-$\delta z$ asymptotic conditioning and spectral stability (`exists_stepBound_l2CondNumber_one_add_le`, Theorem 14 and Remark 15), congruence identity for $W + W^{\mathsf{T}}$, sharp contractivity $\|(I + W)^{-1}\|_2 < 1$ and $\kappa_2(I + W) \le 1 + \|W\|_2$ under positive definiteness of $Y X^{\mathsf{T}} + X Y^{\mathsf{T}}$, and non-normal counterexamples. |
| `BenchmarkNormY.lean` | Exact rational formulas for `paperBenchmarkPDE` coefficients, sharp row and column $\ell^1$ bounds and attainment for $Y$, operator-norm bound `l2_opNorm_paperBenchmarkPDE_compactMatY_le`, Table 3 verification, and the $N = 25$ rounding/typo counterexample. |
| `BenchmarkNormX.lean` | Closed-form Gram row-dominance margin `benchmarkGramMarginLB`, sharp bound `rowDomMargin_gramMatX_paperBenchmarkPDE_ge` for all $N \ge 6$, and `l2_opNorm_inv_paperBenchmarkPDE_le` (Table 2). |
| `BenchmarkStieltjes.lean` | Symmetric matrix `symmPartXY` ($= Y X^{\mathsf{T}} + X Y^{\mathsf{T}}$), explicit pentadiagonal entry formulas, and Stieltjes nonpositivity of all off-diagonal entries on `paperBenchmarkPDE` for $N \ge 2$, $\delta v > 0$. |
| `BenchmarkAllNStability.lean` | Concave quadratic weight $d_i = (i + 1)(N - 1 - i) > 0$ proving strict diagonal dominance after diagonal similarity, `paperBenchmarkPDE_symmPartXY_posDef`, and all-$N$ Schur stability and conditioning `paperBenchmarkPDE_all_N_stability_and_conditioning`. |
| `NumericalTables.lean` | Verified root existence and spectral completeness within $10^{-4}$ for all 28 eigenvalues in Table 1 ($N = 2, \dots, 8$, $\delta v = 1/10$), $D_7^1$ duplicate-term counterexample, and verified interval bounds for Tables 2 and 4. |

# Preconditioned Chebyshev BiCG for Parameterized Linear Systems (`arXiv:2212.04295v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of:

- **Siobhán Correnty, Elias Jarlebring, and Daniel B. Szyld**, *Preconditioned Chebyshev BiCG for parameterized linear systems*, `arXiv:2212.04295v3` (`submission3_black.tex`).

All declarations are exported under `namespace Papers.arxiv_2212_04295` via the umbrella module [`Papers.arxiv_2212_04295`](Papers/arxiv_2212_04295/).

## Formalization Notes

All section, theorem, equation, and line references below refer to `arXiv:2212.04295v3` (`submission3_black.tex`).

---

### 1. Section 4 (Equation (4.3) and $L_\sigma$ display, lines 327 & 343): Block Index Typo $P_{d+2}$ vs. $P_{d-2}$

- **Source location**: Section 4, Equation (4.3) (line 327) and the display defining $L_\sigma$ (line 343).
- **Note**: In both $(K - \sigma M)\Pi$ and its lower block triangular factor $L_\sigma$, the $(d-1, d-3)$ block entry (block row $d-1$, block column $d-3$ in $0$-based indexing) is printed as $(-P_d + P_{d+2})$. Under the cyclic column permutation $\Pi$ (which moves block column $0$ to block column $d-1$ and shifts block columns $1, \dots, d-1$ one position left), block column $d-2$ of $K - \sigma M$ moves to block column $d-3$. In Equation (2.3), that block entry in the last row of $K - \sigma M$ is $(-P_d + P_{d-2})$, whereas the Chebyshev expansion Equation (1.3) has coefficients only for indices $0, \dots, d$, so $P_{d+2}$ is also out of range.
- **Amended formalization**: `Papers.arxiv_2212_04295.blockLBlocks` in [`BlockLUPreconditioner.lean`](Papers/arxiv_2212_04295/BlockLUPreconditioner.lean) uses `-P (Fin.last d) + P ⟨j.1 + 1, ...⟩` (which at $j = d - 3$ is $-P_d + P_{d-2}$), and `blockL_mul_blockU` proves $L_\sigma U_\sigma = (K - \sigma M)\Pi$ for all $d \ge 2$.
- **Compiling counterexamples**: [`BlockLUPreconditioner.lean`](Papers/arxiv_2212_04295/BlockLUPreconditioner.lean) proves `exists_wrong_lastRow_permutation_fin_three` ($d = 3, n = 1$) and `exists_wrong_lastRow_permutation_fin_four` ($d = 4, n = 1$) on invertible real Chebyshev companion pencils with $a = 2$, $\sigma = 1 \in (-a, a)$, all $P_\ell \neq 0$, and $P(\sigma)$ invertible, showing that replacing the $(d-1, d-3)$ entry by $-P_d + Q$ (with $Q = 0$ or $Q = P_d$) violates both $L_\sigma U_\sigma = (K - \sigma M)\Pi$ and the block formula for $(K - \sigma M)\Pi$.

---

### 2. Section 5 (Shifted Residual Three-Term Recurrence, line 445): Sign of Leading Term ($-\tilde{\alpha}_i$ vs. $+\tilde{\alpha}_i$)

- **Source location**: Section 5, unnumbered displayed equation for $\tilde{r}_{i+1}$ on line 445, immediately above Equation (5.12) (line 448).
- **Note**: Substituting $\tilde{r}_i = (1/\zeta_i) r_i$ into the seed three-term recurrence Equation (5.9) yields:
  $$\tilde{r}_{i+1} = -\frac{\zeta_i \alpha_i}{\zeta_{i+1}} \left(\frac{1}{-\mu+\sigma} I + M(K-\sigma M)^{-1}\right)\tilde{r}_i + \frac{\zeta_{i-1}}{\zeta_{i+1}}\frac{\beta_i \alpha_i}{\alpha_{i-1}}\tilde{r}_{i-1} + \left(1 - \frac{\zeta_{i-1}}{\zeta_{i+1}}\frac{\beta_i \alpha_i}{\alpha_{i-1}}\right)\tilde{r}_i.$$
  Equation (5.12) (line 448) defines $\tilde{\alpha}_i := -\alpha_i(\zeta_i / \zeta_{i+1})$ and $\tilde{\beta}_i := (\zeta_{i-1}/\zeta_i)^2 \beta_i$. Because the negative sign is already absorbed into $\tilde{\alpha}_i$, the leading coefficient on line 445 is $+\tilde{\alpha}_i$, rather than the printed $-\tilde{\alpha}_i$ (the coefficients of $\tilde{r}_{i-1}$ and $\tilde{r}_i$ satisfy $\tilde{\beta}_i \tilde{\alpha}_i / \tilde{\alpha}_{i-1} = (\zeta_{i-1}/\zeta_{i+1})(\beta_i \alpha_i / \alpha_{i-1})$ and match Equation (5.12)). Algorithm 1 is unaffected because lines 10–13 compute $\zeta_{i+1}$, $\tilde{\alpha}_i$, $\tilde{\beta}_i$, $\tilde{v}_{i+1}$, and $\tilde{u}_{i+1}$ directly from Equations (5.11)–(5.14).
- **Amended formalization**: `shiftedResidual_threeTerm` in [`ExactChebyshevBiCG.lean`](Papers/arxiv_2212_04295/ExactChebyshevBiCG.lean) proves the exact three-term recurrence with leading coefficient $+\tilde{\alpha}_i$.
- **Compiling counterexamples**: `shiftedResidual_printed_sign_ne` in [`ExactChebyshevBiCG.lean`](Papers/arxiv_2212_04295/ExactChebyshevBiCG.lean) proves that the printed $-\tilde{\alpha}_i$ recurrence fails whenever $\tilde{\alpha}_i \neq 0$ and $\bigl(\frac{1}{-\mu+\sigma} I + M(K-\sigma M)^{-1}\bigr)\tilde{r}_i \neq 0$, and `exists_nondegenerate_exactChebyshevBiCG_witness` realizes this concretely at step $i = 1$ of a non-degenerate $d = 3, n = 2$ real Chebyshev BiCG execution ($a = 1, \sigma = 0, \mu = -1/2$, $\alpha_0 = 1/2$, $\alpha_1 = -1/11$, $\zeta_0 = 1$, $\zeta_1 = 2$, $\zeta_2 = 17/11$, $\tilde{\alpha}_1 = 2/17 \neq 0$).

---

### 3. Section 8.3 (Equation (8.20) and Theorem 8.4, line 743): Smallest vs. Largest Singular Value

- **Source location**: Section 8.3, Equation (8.20), the definition of $\sigma_j(\mathbf{T}_j)$ on line 743, Equation (8.24), and Theorem 8.4 (Equation (8.25)).
- **Note**: In Equation (8.20), using the QR factorization $\mathbf{T}_j = Q_{j-1}\tilde{R}_j$ with orthogonal $Q_{j-1}$, the spectral norm satisfies $\|\tilde{R}_j^{-1}\|_2 = \|\mathbf{T}_j^{-1}\|_2 = 1/\sigma_{\min}(\mathbf{T}_j)$, where $\sigma_{\min}(\mathbf{T}_j)$ is the *smallest* singular value of $\mathbf{T}_j$. Line 743 instead defines $\sigma_j(\mathbf{T}_j)$ as "the largest singular value of $\mathbf{T}_j$". When $\sigma_{\max}(\mathbf{T}_j) > \sigma_{\min}(\mathbf{T}_j)$, substituting $\sigma_{\max}(\mathbf{T}_j)$ relaxes the inner-residual requirement Equation (8.25) by a factor of $\kappa_2(\mathbf{T}_j) = \sigma_{\max}(\mathbf{T}_j)/\sigma_{\min}(\mathbf{T}_j)$, so the conclusion $\|r_j^{\mathrm{in}}\|_2 \le \|r_j^{\mathrm{app}}\|_2 + \varepsilon$ of Theorem 8.4 (and the stronger residual-difference bound $\|r_j^{\mathrm{in}} - r_j^{\mathrm{app}}\|_2 \le \varepsilon$) need not hold.
- **Amended formalization**: `conv_theorem_repaired` and `conv_theorem_repaired_canonical` in [`InexactChebyshevBiCG.lean`](Papers/arxiv_2212_04295/InexactChebyshevBiCG.lean) formalize Theorem 8.4 using the smallest singular value $\sigma_{\min}(\mathbf{T}_j)$ (represented as `(bmT.toEuclideanLin).singularValues (j - 1)` in 0-indexed nonincreasing singular-value ordering) and prove both $\|r_j^{\mathrm{in}} - r_j^{\mathrm{app}}\|_2 \le \varepsilon$ and Theorem 8.4's triangle-inequality conclusion $\|r_j^{\mathrm{in}}\|_2 \le \|r_j^{\mathrm{app}}\|_2 + \varepsilon$, together with the intended-domain witness `exists_nondegenerate_conv_theorem_repaired_witness` ($\sigma_{\max} = 7 > \sigma_{\min} = 1$).
- **Compiling counterexample**: `exists_counterexample_theorem2_largest_singularValue` in [`InexactChebyshevBiCG.lean`](Papers/arxiv_2212_04295/InexactChebyshevBiCG.lean) constructs an invertible $4 \times 4$ ($d = 2, n = 2$) real Chebyshev companion system ($a = 1, \sigma = 0, \mu = 1/2$, $P(\mu) = \frac{3}{4} I_2$ invertible, $j = 2$, $\varepsilon = 4$) satisfying all standing hypotheses, Givens QR relations, and the inner-residual bound Equation (8.25) with $\sigma_{\max}(\mathbf{T}_2) = 7$, yet both $\|r_2^{\mathrm{in}} - r_2^{\mathrm{app}}\|_2^2 = 3685/49 > 16 = \varepsilon^2$ and $\|r_2^{\mathrm{app}}\|_2 + \varepsilon = 58/7 < \sqrt{4585}/7 = \|r_2^{\mathrm{in}}\|_2$.

## Source & Attribution

- **Title**: *Preconditioned Chebyshev BiCG for parameterized linear systems*
- **Author(s)**: Siobhán Correnty, Elias Jarlebring, Daniel B. Szyld
- **Copyright**: Copyright © 2022 Siobhán Correnty, Elias Jarlebring, Daniel B. Szyld (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.04295 (`arXiv:2212.04295v3`); arXiv math.NA (2022; v3 updated 2023-10-09)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, algebraic formulations, block matrix factorizations, Krylov subspace theorems, exact and inexact BiCG algorithms, and convergence bounds in `arXiv:2212.04295v3` (`submission3_black.tex`).

Explicit scope boundary:
- **In scope**: Rescaled Chebyshev polynomial interpolation, the $dn \times dn$ companion linearization $(K - \mu M) u(\mu) = \tilde{b}$ and its equivalence/invertibility results (Theorem 2.1), right shift-and-invert preconditioning (plus the left-preconditioned counterpart mentioned in Section 1), the block LU factorization $(K - \sigma M)\Pi = L_\sigma U_\sigma$ and recursive forward/backward block solves, Krylov shift-and-scaling invariance, dual bi-Lanczos relations, residual collinearity (Lemma 5.1), three-term recurrences, Algorithm 1 (exact) and Algorithm 2 (inexact), flexible error operators, Givens QR coefficient bounds, Theorem 8.4 (repaired with $\sigma_{\min}(\mathbf{T}_j)$), and the algebraic sum-of-products matrix structures for the Helmholtz (Equation (6.2)) and time-delay (Equation (7.1)) problems.
- **Outside scope**: Continuous finite-element assembly of the parameterized Helmholtz PDE (Equation (6.1), solved externally in FEniCS) and empirical MATLAB/`Chebfun` numerical runs, figures, and CPU-time measurements (Sections 6, 7, and 8.4).

## Module Structure & Source Correspondence

| Source Section (`arXiv:2212.04295v3`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2 (Eqs. (1.2)–(2.6), Thm. 2.1, Rem. 2.2), Sec. 3–4 (Eqs. (3.1), (4.1)), & Sec. 6–7 (Eqs. (6.2), (7.1); plus left-preconditioning from Sec. 1 remark) | [`ChebyshevLinearization.lean`](Papers/arxiv_2212_04295/ChebyshevLinearization.lean) | `chebyshevTau`, `chebyshevTauPoly`, `chebyshevNode`, `paramMatrix`, `chebMatrixPoly`, `IsChebyshevInterpolant`, `helmholtzMatrix`, `timeDelayMatrix`, `companionK`, `companionM`, `companionPencil`, `companionRhs`, `companionSol`, `companionPencil_mulVec_eq_companionRhs_iff`, `existsUnique_companionPencil_mulVec_eq_companionRhs`, `isUnit_companionPencil_iff_isUnit_chebMatrixPoly`, `rightPrecond_mulVec_iff`, `leftPrecond_mulVec_iff` |
| Sec. 4 (Eqs. (4.3)–(4.5), $L_\sigma$, $U_\sigma$) | [`BlockLUPreconditioner.lean`](Papers/arxiv_2212_04295/BlockLUPreconditioner.lean) | `chebyshevU`, `blockCyclicPerm`, `blockL`, `blockU`, `blockL_mul_blockU`, `blockUInv`, `blockLInv`, `isUnit_blockL_iff_isUnit_chebMatrixPoly`, `companionPencil_inv_mulVec`, `companionPencil_inv_transpose_mulVec`, `blockLForwardSolve`, `blockLTransposeBackwardSolve` |
| Sec. 3–5 (Eqs. (3.3)–(3.8), (4.2), Lemma 5.1, Eqs. (5.6)–(5.14), Alg. 1, Rem. 5.2 Eq. (5.15); plus left-preconditioning) | [`ExactChebyshevBiCG.lean`](Papers/arxiv_2212_04295/ExactChebyshevBiCG.lean) | `krylovSubspace_shift_scale_eq`, `IsDualBiLanczosDecomp`, `biLanczos_rightPrecond_shifted_iff`, `finrank_inter_dotOrthogonal_eq_one`, `lemma1_krylov_residual_colinearity`, `zeta_eq_eval_residualPoly`, `seedResidual_threeTerm`, `shiftedResidual_threeTerm`, `ExactBiCGState`, `exactBiCGStep`, `exactLeftBiCGStep`, `exactShiftInvariant_step`, `exactBiCGPostProcess_eq_of_residual_eq_zero`, `adjointRightPrecond_mulVec_iff` |
| Sec. 8.1–8.3 (Eqs. (8.1)–(8.11), Rems. 8.1–8.3, Alg. 2, Eqs. (8.12)–(8.25), Thm. 8.4) | [`InexactChebyshevBiCG.lean`](Papers/arxiv_2212_04295/InexactChebyshevBiCG.lean) | `underlineI`, `mul_rectTridiagonal_eq`, `flexErrorOp`, `flex_fac_errorOp_eq`, `inexactSolCoeffs`, `inexactBiCGStep_spec`, `inexactPostProcess`, `innerResidual`, `inexactResidual_eq_of_flex_fac`, `givensStep`, `givensChain`, `exists_givensQR_of_isUpperHessenberg`, `deltaK`, `givensTailNormBound`, `abs_inexactSolCoeffs_le_inv_singularValues`, `norm_exactResidualFormula_last_eq`, `conv_theorem_repaired`, `conv_theorem_repaired_canonical` |

## Intended-Domain Non-Vacuity Witnesses

Each module constructs a concrete non-degenerate intended-domain witness over `ℝ` (with non-diagonal Chebyshev coefficient matrices $P_\ell$, $d \ge 2$, $n = 2$, nonzero highest-degree coefficient $P_d$, distinct $\mu \neq \sigma \in (-a, a)$, and invertible $P(\mu)$, $P(\sigma)$, $K - \sigma M$, and $K - \mu M$):

- `ChebyshevLinearization.lean`: `exists_nondegenerate_chebyshev_linearization_witness` ($d = 3, n = 2$).
- `BlockLUPreconditioner.lean`: `exists_nondegenerate_blockLU_preconditioner_witness` ($d = 3, n = 2$).
- `ExactChebyshevBiCG.lean`: `exists_nondegenerate_exactChebyshevBiCG_witness` ($d = 3, n = 2$, $2$-step exact BiCG trace, residual collinearity, post-processing, and shifted residual sign counterexample).
- `InexactChebyshevBiCG.lean`: `exists_nondegenerate_conv_theorem_repaired_witness` ($d = 2, n = 2, j = 2$, $\sigma_{\max}(\mathbf{T}_2) = 7 > \sigma_{\min}(\mathbf{T}_2) = 1$, nonzero inner residuals).

## Building & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2212_04295
lake exe axioms --module Papers.arxiv_2212_04295
```

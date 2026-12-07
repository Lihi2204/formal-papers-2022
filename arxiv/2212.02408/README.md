# Low-Rank $LDL^T$ Algorithm for Lyapunov Operator $\varphi$-Functions (`arXiv:2212.02408v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical points in `arXiv:2212.02408v2` where the formalization supplies explicit domain/norm hypotheses or clarifies indexing, together with their amended formulations and compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2212_02408/ErrataCounterexamples.lean).

1. **Principal-logarithm branch cut and Maclaurin series convergence on $\Omega_m$ (Section 2.2, unnumbered Maclaurin series for Eq. (14) and unnumbered relative error bound)**:
   - *Discrepancy*: The unnumbered Maclaurin expansion for $h_{m+l}(\mathcal{L}) = \log(e^{-\mathcal{L}} T_{0,m}^{(l)}(\mathcal{L}))$ (Eq. (14)) and the unnumbered relative quasi-backward error bound $\|\Delta \mathcal{L}_A\| / \|\mathcal{L}_A\| \le \bar{h}_{m+l}(\theta_{m+l}) \le \mathrm{Tol}$ state that $h_{m+l}(\mathcal{L}) = \sum_{k=m+l+1}^\infty c_k \mathcal{L}^k$ across all of $\Omega_m = \{\mathcal{L} : \|e^{-\mathcal{L}} T_{0,m}^{(l)}(\mathcal{L}) - I\| < 1\}$. Even when $m = l = 0$ ($T_{0,0}^{(0)}(\mathcal{L}) = I$), taking $\mathcal{L}$ with spectrum containing $2\pi i$ gives $e^{-\mathcal{L}} T_{0,0}^{(0)}(\mathcal{L}) = e^{-\mathcal{L}} = I \in \Omega_0$ and $h_0(\mathcal{L}) = \log(I) = 0$, while the Maclaurin series $\sum_{k=1}^\infty c_k \mathcal{L}^k = -\mathcal{L}$ converges to $-\mathcal{L} \ne 0$ (and diverges for larger multiples $2\pi k i$).
   - *Counterexample*: `erratum_2_10_branch_cut` in `ErrataCounterexamples.lean` sets $l = m = 0$ and $A = \begin{pmatrix} 0 & -\pi \\ \pi & 0 \end{pmatrix} \in \mathbb{R}^{2 \times 2}$, proving $L = \mathcal{L}_{2A} \in \Omega_0$ and `backwardErrorH 0 0 L = 0`, whereas the Maclaurin series converges to `-L ≠ 0`.
   - *Repair*: `BackwardErrorSeries.lean` and `BackwardErrorBounds.lean` prove the Maclaurin expansion and quasi-backward error bound both inside the local convergence ball (`hasSum_backwardErrorH_of_norm_lt`) and along any star-shaped segment $[0, s^{-1}\mathcal{L}_A] \subset \Omega_m$ on which the series converges (`hasSum_backwardErrorH_of_ray`, `rel_quasiBackwardError_le`).

2. **Arbitrary consistent matrix norm in power bound (Section 2.2, unnumbered norm power bound and Algorithm 3 `select_m_s`)**:
   - *Discrepancy*: The unnumbered norm power bound in Section 2.2 asserts $\|\mathcal{L}_A^p\|^{1/p} \le 2 \max_{0 \le j \le p} \|A^j\|^{1/p} \|A^{p-j}\|^{1/p}$ for "any consistent matrix norm". Because $\mathcal{L}_A^p[X] = \sum_{j=0}^p \binom{p}{j} A^j X (A^{p-j})^T$ (Eq. (17)) involves $(A^{p-j})^T$, the bound fails for a general consistent matrix norm unless it is compatible with transposition/Kronecker products (such as the Frobenius norm or the Kronecker $\ell^1$-operator norm). Additionally, in Algorithm 3 (`select_m_s`), the `for` loop on lines 1–3 computes $d_p = \max\{\|A^k\|_1 \|A^{p-k}\|_1 : k = 0, \dots, p\}$ for $p = 2, \dots, p_{\max} + 1$, while line 4 evaluates $\alpha_p = 2 \max(d_p^{1/p}, d_{p+1}^{1/(p+1)})$ starting at $p = 1$ (referencing undefined $d_1$).
   - *Counterexample*: `erratum_2_29_l1_counterexample` in `ErrataCounterexamples.lean` constructs the similarity-weighted $\ell^1$ consistent matrix norm $\|M\|_w = \|W M W^{-1}\|_1$ with $W = \mathrm{diag}(1, 10)$ on $\mathbb{R}^{2 \times 2}$ (`weightedL1Norm2_consistent`) and proves that for $A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ and $X = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$, $\|A\|_w = 1/10$ and $\|X\|_w = 1$ while $\|\mathcal{L}_A[X]\|_w = 10 > 1/5 = 2 \|A\|_w \|X\|_w$.
   - *Repair*: `ParameterSelection.lean` proves the norm power bound for both the Frobenius norm (`opNorm_lyapunovCLM_pow_rpow_inv_le`) and the Kronecker $\ell^1$-operator norm (`l1OpNorm_lyapunovKroneckerMatrix_pow_rpow_inv_le`), defines `alg2Dp` starting from $p = 1$ with the `2 max(d_p^{1/p}, d_{p+1}^{1/(p+1)})` formula, and restricts `alg2FeasiblePairs` to $2 \le p \le p_{\max}$.

## Source & Attribution

- **Title**: *A low-rank algorithm for solving Lyapunov operator $\varphi$-functions within the matrix-valued exponential integrators*
- **Author(s)**: Dongping Li, Xiuying Zhang, Hongjiong Tian
- **Copyright**: Copyright © 2022 Dongping Li, Xiuying Zhang, Hongjiong Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02408 (`arXiv:2212.02408v2`); arXiv `math.NA` (2022; v2 revised 2025-01-03)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, identities, quasi-backward error analysis, parameter-selection bounds, $LDL^T$ low-rank factorizations, algorithms, and model differential matrix equations of `arXiv:2212.02408v2` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), entirely inside `namespace Papers.arxiv_2212_02408`.

### Scope Notes

- All compiled mathematical definitions, recurrence identities, Theorem 1, Lemma 1, parameter-selection bounds, Algorithms 1–5, and the differential Lyapunov and differential Riccati equations of Examples 1–3 are proved unconditionally under standard Lean axioms.
- Floating-point runtime timings, MATLAB `randn` pseudorandom sampling, and empirical benchmark plots (Table 2, Figs. 1–5) are numerical timing/accuracy experiments rather than mathematical theorems and are outside the formalization scope.

## Module Map

- [`Papers/arxiv-2212-02408.lean`](Papers/arxiv_2212_02408/): top-level umbrella re-exporting all 10 formalization modules.
- [`LyapunovPhi.lean`](Papers/arxiv_2212_02408/LyapunovPhi.lean): algebraic and continuous Lyapunov operators $\mathcal{L}_A[X] = AX + XA^T$ (`lyapunovLinearMap`, `lyapunovCLM`), $\mathrm{Lyap}(N)$ (`IsLyapunovOperator`), operator $\varphi$-functions $\varphi_l(\mathcal{L}_A)$ (`lyapunovPhi`, `lyapunovPhiApply`), binomial power expansion (Eq. (17)), closed-form identities (Eqs. (4)–(6)), exponential congruence $\varphi_0(\mathcal{L}_A)[X] = e^A X (e^A)^T$ (Section 3), and exact linear MDE solutions (Eq. (1), Eq. (22)).
- [`ScalingRecurrence.lean`](Papers/arxiv_2212_02408/ScalingRecurrence.lean): general addition/scaling identity for Banach-algebra $\varphi$-functions (Section 2.1), integer scaling recurrence (Eq. (7)), exact scaling-and-recursive evaluation (Eqs. (8)–(10)), truncated Taylor polynomials $T_{l,m}$, $T_{j,m}$, and $T_{0,m}$ (Eqs. (11)–(13)), and the scaling-and-recursive procedure (`alg1Solve`, Algorithm 2).
- [`BackwardError.lean`](Papers/arxiv_2212_02408/BackwardError.lean): domain $\Omega_m$ (Section 2.2), operator logarithm $h_{m+l}(L) = \log(e^{-L} T_{0,m}^{(l)}(L))$ (Eq. (14)), remainder expansion (Section 2.2), exponential representations, and Theorem 1 (Eq. (15): `thm1_cleared`, `thm1_quasiBackwardError`).
- [`BackwardErrorSeries.lean`](Papers/arxiv_2212_02408/BackwardErrorSeries.lean): Maclaurin expansion $h_{m+l}(L) = \sum_{k=m+l+1}^\infty c_k L^k$ (Section 2.2), vanishing of coefficients for $k \le m + l$, leading coefficient $c_{m+l+1} = -1/(m+l+1)!$, local norm-radius convergence, and star-shaped ray convergence (`hasSum_backwardErrorH_of_ray`).
- [`BackwardErrorBounds.lean`](Papers/arxiv_2212_02408/BackwardErrorBounds.lean): majorant series $\bar{h}_{m+l}(x)$ (Section 2.2), maximal parameter threshold $\theta_{m+l}$, boundedness of the threshold set for $m + l \ge 1$, and relative quasi-backward error bounds (Eq. (16) and Section 2.2).
- [`ParameterSelection.lean`](Papers/arxiv_2212_02408/ParameterSelection.lean): spectral-radius bound $\rho(\mathcal{L}_A) \le 2\rho(A)$ and explicit Rota–Strang adapted operator norm $\|\cdot\|_\epsilon$ (Section 2.2), Al-Mohy–Higham norm power bound, Frobenius and Kronecker $\ell^1$ power bounds, Table 1 values, and `select_m_s` (Algorithm 3, `selectMS`).
- [`BlockLDLT.lean`](Papers/arxiv_2212_02408/BlockLDLT.lean): block-row and block-diagonal $LDL^T$ algebra (`blockRowFin`, `blockDiagFin`, `blockRow2`, `blockDiag2`, `blockRow3Step`, `blockDiag3Step`) and Lemma 1 (Eq. (18), `poly_lyapunovLinearMap_eq_ldlt`).
- [`LowRankLDLT.lean`](Papers/arxiv_2212_02408/LowRankLDLT.lean): Hankel factorization of $B_l$ (Section 3, Eq. (19)), downward recurrence, forcing splitting, exponential congruence update (Eq. (20)), and `phi_lyap_ldl` (Algorithm 4, `phiLyapLDL`, `phiLyapLDL_prod_eq`, `phiLyapLDL_mid_isSymm`).
- [`Experiments.lean`](Papers/arxiv_2212_02408/Experiments.lean): nonlinear matrix ODE variation-of-constants formula (Eq. (2)) and exponential Euler scheme (Eq. (3)), relative Frobenius error (Section 4), 2D finite-difference heat matrix and differential Lyapunov equation (Example 2, Eq. (22)) with $LDL^T$ splitting (Algorithm 5), and differential Riccati equation (Example 3) with exact Fréchet derivative and exponential Rosenbrock schemes (`exprb2`, `exprb3`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2212_02408/ErrataCounterexamples.lean): compiling counterexamples on concrete matrices and Banach-algebra elements verifying the mathematical points recorded in `## Formalization Notes` and related boundary cases.

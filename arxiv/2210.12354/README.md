# Formalization of `arXiv:2210.12354`: ${}_pR_q(A, B; z)$ and Its Fractional Calculus Properties

Lean 4 formalization of Ravi Dwivedi and Reshma Sanjhira, *"On the matrix function ${}_pR_q(A, B; z)$ and its fractional calculus properties"* (`arXiv:2210.12354v1`), establishing all sound definitions, convergence results (Theorem 3.1(1)), contiguous relations and matrix differential formulas (Section 4), integral representation and Riemann–Liouville fractional calculus (Sections 5–6), and special function and Figure 1 matrix polynomial reductions (Section 7), while formally refuting Theorem 3.1(2)–(4) and the Section 5 intermediate convergence assertion under standard Lean axioms and supplying sharp corrected formulations for Sections 4, 6, and 7.

## Formalization Notes

Mathematical discrepancies identified in the source file `CiM-573-Dwivedi_Sanjhira.tex` (Ravi Dwivedi and Reshma Sanjhira, *On the matrix function ${}_pR_q(A, B; z)$ and its fractional calculus properties*, `arXiv:2210.12354v1`, DOI `10.46298/cm.10205`) under all standing and local paper hypotheses are documented below, paired with standard-Lean-axioms counterexamples and (where repairable) sharp corrected formalizations.

---

### Refuted Claims

### 1. Theorem 3.1(2)–(4) (`CiM-573-Dwivedi_Sanjhira.tex:134–143`)

While Theorem 3.1(1) ($p \le q + 1$) holds unconditionally for positive-stable $A$ and $D_j$ (`Papers.arxiv_2210_12354.theorem_3_1_1`), parts (2), (3), and (4) are false under all standing and local positive-stability hypotheses (`A, B, C_i, D_j` positive stable and $D_j + k I$ invertible for all $k \ge 0$). The reason is that in Eq. (3.1), the factor $\Gamma^{-1}(n A + B)$ grows or decays roughly like $(n \beta(A))!^{-1}$ (or $(n \alpha(A))!^{-1}$ on scalars $a I$), so when $A \ne I$ the growth order of $\Gamma^{-1}(n A + B) \frac{1}{n!}$ differs from $(n!)^{-2}$:

1. **Theorem 3.1(2), $|z| < 1$ convergence (`L138`)**: For $p = 3, q = 1$, $A = \frac{1}{2} I$, $B = I$, $C_1 = C_2 = C_3 = I$, $D_1 = I$, and $z = \frac{1}{2}$ (`‖z‖ < 1`), every matrix is positive stable, yet at $n = 2m$ the term norm equals $(2m)! / (m! \, 4^m) \ge 1$ for all $m \ge 3$, so the series diverges.
   - Lean refutation: `Papers.arxiv_2210_12354.refuted_theorem_3_1_2a`.
2. **Theorem 3.1(2), $|z| > 1$ divergence (`L138`)**: For $p = 3, q = 1$, $A = 2 I$, $B = I$, $C_1 = C_2 = C_3 = I$, $D_1 = I$, and $z = 2$ (`1 < ‖z‖`), every matrix is positive stable, yet `‖U_n(2)‖ = n! 2^n / (2n)! ≤ (1/2)^n` for $n \ge 3$, so the series converges absolutely.
   - Lean refutation: `Papers.arxiv_2210_12354.refuted_theorem_3_1_2b`.
3. **Theorem 3.1(3), $|z| = 1$ convergence when $\sum \beta(D_j) > \sum \alpha(C_i)$ (`L139–L140`)**: For $p = 3, q = 1$, $A = \frac{1}{2} I$, $B = I$, $C_1 = C_2 = C_3 = I$, $D_1 = 4 I$, and $z = 1$, we have $\beta(D_1) = 4 > 3 = \alpha(C_1) + \alpha(C_2) + \alpha(C_3)$, yet at $n = 2m$ the term norm is $6 (2m)! / (m! (2m+3)(2m+2)(2m+1)) \ge 1$ for all $m \ge 3$, so the series diverges.
   - Lean refutation: `Papers.arxiv_2210_12354.refuted_theorem_3_1_3`.
4. **Theorem 3.1(4), $p > q + 2$ divergence for $z \ne 0$ (`L141`)**: For $p = 4, q = 1$, $A = 3 I$, $B = I$, $C_1 = C_2 = C_3 = C_4 = I$, $D_1 = I$, and $z = 1$, we have $p > q + 2$ and $z \ne 0$, yet `‖U_n(1)‖ = (n!)^2 / (3n)! ≤ 1 / n!`, so the series converges absolutely.
   - Lean refutation: `Papers.arxiv_2210_12354.refuted_theorem_3_1_4`.

Bundled negations and non-vacuity:
- Joint non-vacuity of all standing and local positive-stability hypotheses on non-scalar, non-normal upper-triangular `Fin 2` matrices: `Papers.arxiv_2210_12354.nonvacuity_theorem_3_1_hypotheses`.
- Bundled and componentwise refutations: `Papers.arxiv_2210_12354.refuted_theorem_3_1`, `Papers.arxiv_2210_12354.refuted_theorem_3_1_of_nonempty`, `Papers.arxiv_2210_12354.refuted_theorem_3_1_parts_of_nonempty`.

### 2. Theorem 5.1 Proof Convergence Assertion (`CiM-573-Dwivedi_Sanjhira.tex:349`)

- **Source location**: `CiM-573-Dwivedi_Sanjhira.tex:349`.
- **Note**: In the proof of Theorem 5.1 (`L288–L354`), line 349 asserts that the inner integrand series $\sum_{n \ge 0} \Gamma^{-1}(nA+B) (C_1)_n \cdots (C_{p-1})_n (D_1)_n^{-1} \cdots (D_{q-1})_n^{-1} \frac{z^n}{n!}$ converges absolutely for $p \le q + 2$ and $|z| < 1$. Because $A$ is unrestricted positive stable rather than $A = I$, this fails already for $p = 4, q = 2$ ($p - 1 = (q - 1) + 2$), $A = \frac{1}{2} I$, $B = I$, $C = (I, I, I, I)$, $D = (I, 2I)$, $z = \frac{1}{2}$, where all Theorem 5.1 hypotheses hold (`C_4`, `D_2`, `D_2 - C_4` positive stable, `C_4 D_j = D_j C_4`) yet the inner series diverges.
- **Counterexample and formalization**: `Papers.arxiv_2210_12354.refuted_theorem_5_1_proof_line_349`. (For $A = I$ and $p \le q + 2$, unit-disk convergence holds and Theorem 5.1 is proved unconditionally in `Papers.arxiv_2210_12354.theorem_5_1_one_of_le`, alongside `theorem_5_1_of_le` for $p \le q + 1$ and `theorem_5_1_of_summable` under explicit convergence.)

---

### Repaired Local Discrepancies

### 3. Section 4, Eq. (3.7) (`CiM-573-Dwivedi_Sanjhira.tex:195`)

- **Note**: Eq. (3.7) writes the summation index as $n \ge 1$: $(\theta + C_i) R = \sum_{n \ge 1} (C_i + n I) U_n(z)$. This omits the $n = 0$ term $C_i \Gamma^{-1}(B)$ and fails at $z = 0$ (e.g., for $p = 1, q = 0, A = B = C_1 = I$, LHS is $I$ whereas RHS is $0$).
- **Counterexample**: `Papers.arxiv_2210_12354.refuted_eq_3_7_ge_one`.
- **Formalization**: Summing over $n \ge 0$ gives the sharp identity $(\theta + C_i) R = \sum_{n \ge 0} (C_i + n I) U_n(z)$ (`Papers.arxiv_2210_12354.theta_add_mul_pRq_eq_tsum`, `theta_add_mul_pRq_eq_tsum_of_le`), so Eq. (3.8) (`theta_add_mul_pRq_eq_shift`) holds as stated.

### 4. Section 4, Eq. (3.10) & Theorem 4.1 Eq. (4.11) (`CiM-573-Dwivedi_Sanjhira.tex:207, 228, 239–244`)

- **Note**: Eqs. (3.10) and (4.11) involve ${}_pR_q(D_j - I; \dots)$ and ${}_pR_q(D_j - r I; \dots)$ under only the standing hypothesis that $D_j + k I$ is invertible for $k \ge 0$, without requiring invertibility of $D_j - I$ (for Eq. (3.10)) or $D_j - r I + k I$ for $0 \le k < r$ (for Eq. (4.11)). When $D_1 = I$, the right-hand sides vanish identically while the left-hand sides are nonzero at $z = 1$ / $x = 1$.
- **Counterexamples**: `Papers.arxiv_2210_12354.refuted_eq_3_10_without_denom_invertible`, `Papers.arxiv_2210_12354.refuted_eq_4_11_without_shifted_invertibility`.
- **Formalization**: Proved under explicit shifted denominator invertibility (`IsUnit (D j - 1).det` for Eq. (3.10) in `theta_add_pRq_mul_sub_one_eq_shift`, and `IsDenomInvertible (shiftParam D j (-(r : ℂ) • 1))` for Eq. (4.11) in `theorem_4_1_eq_4_11_of_summable` / `theorem_4_1_eq_4_11`).

### 5. Section 4, Theorem 4.1, Eq. (4.12) (`CiM-573-Dwivedi_Sanjhira.tex:247–252`)

- **Note**: Eq. (4.12) states $(z^2 \frac{d}{dz})^r (z^{C_i - (r - 1)I} {}_pR_q(A, B; z)) = (C_i)_r z^{C_i + r I} {}_pR_q(C_i + r I; A, B; z)$. The prefactor exponent $C_i - (r - 1) I$ agrees with the true exponent only for $r = 0, 1$ and fails for $r \ge 2$ (for $r = 2, p = 1, q = 0, A = B = I, C_1 = 2 I, x = 1$, the LHS evaluates to $20 e I$ while the RHS exceeds $80 I$).
- **Counterexample**: `Papers.arxiv_2210_12354.refuted_eq_4_12`.
- **Formalization**: Replacing $x^{C_i - (r - 1)I}$ with $x^{C_i}$ gives the sharp identity $(x^2 \frac{d}{dx})^r (x^{C_i} {}_pR_q(A, B; x)) = (C_i)_r x^{C_i + r I} {}_pR_q(C_i + r I; A, B; x)$ for all $r \in \mathbb{N}$ and $x > 0$ (`Papers.arxiv_2210_12354.theorem_4_1_eq_4_12_repaired_of_summable`, `theorem_4_1_eq_4_12_repaired`).

### 6. Section 5, Theorem 5.1 Proof Line 337 (`CiM-573-Dwivedi_Sanjhira.tex:337–347`)

- **Note**: In the Schur bound on `‖t^{C_p - I}‖ ‖(1 - t)^{D_q - C_p - I}‖` for $0 < t < 1$, line 337 prints $t^{\alpha(C_p) - 1} (1 - t)^{\alpha(D_q - C_p) - 1}$ with the upper spectral real part $\alpha$ instead of the lower spectral real part $\beta$ (since $\ln t < 0$, $t^M$ is bounded by $t^{\beta(M)} = t^{\mathrm{spectralLowerRe}(M)}$), and line 343 drops the singular logarithmic factor $(-\ln t)^k$.
- **Formalization resolution**: `theorem_5_1_of_summable` uses `Matrix.integrableOn_beta_integrand` from `PaperLib.Analysis.Matrix.MatrixBeta` (which integrates the exact Schur bound with $\beta$ and $(-\ln t)^k$).

### 7. Section 6, Eqs. (6.1)–(6.2) & Theorem 6.3, Eq. (6.8) (`CiM-573-Dwivedi_Sanjhira.tex:359–363, 388–425`)

- **Note**:
  1. Eq. (6.2) (`L363`) prints ${\bf D}_a^\mu f(x) = ({\bf I}_a^{n - \mu} {\bf D}^n f(x))$ (the Caputo differentiation order), whereas the paper's proof (`L418–L423`) computes the left-sided Riemann–Liouville fractional derivative ${\bf D}^r {\bf I}^{r - \mu}$ (`r = ⌊Re μ⌋ + 1`).
  2. Lines `388–389` write $\int_0^z$ for complex $z$, whereas $t^{D_j - I}$ and the real-interval Riemann–Liouville integral Eq. (6.1) require real $x > 0$. Lines `389–394` also typographically omit $\Gamma^{-1}(n A + B)$ before restoring it in lines `396–400`.
  3. Theorem 6.3 prose (`L405`) says "fractional integral" instead of "fractional derivative", and Eq. (6.8) (`L411`) prints the exponent $z^{D_j - (\mu - 1)I}$ instead of $z^{D_j - (\mu + 1)I}$. For $p = q = 1, A = B = C_1 = I, D_1 = 3 I, \mu = \frac{1}{2}, x = 2$ (where $D_1$ and $D_1 - \mu I = \frac{5}{2} I$ are both positive stable), the literal right-hand side is $4$ times the true nonzero fractional derivative.
- **Counterexample**: `Papers.arxiv_2210_12354.refuted_theorem_6_3`.
- **Formalization**: Formalized with `rlIntegral`, `rlDeriv` (${\bf D}^r {\bf I}^{r - \mu}$, bridged to `MeasureTheory.riemannLiouvilleDerivOrder`), and the exact exponent $x^{D_j - (\mu + 1)I}$ for $x > 0$ (`Papers.arxiv_2210_12354.theorem_6_3_repaired_of_summable`, `theorem_6_3_repaired_of_le`, `theorem_6_3_repaired_one_of_le`, `theorem_6_3_real`).

### 8. Section 7, Legendre and Gegenbauer Matrix Polynomials (`CiM-573-Dwivedi_Sanjhira.tex:531–544`)

- **Note**: The displayed formulas for $P_k(x, D)$ (`L533–L536`) and $C_k^D(x)$ (`L540–L543`) leave the second ${}_2R_1$ parameter $B$ unspecified as ${}_2R_1(\dots \mid 0, B; \frac{1-x}{2})$. Changing $B$ alters the right-hand side by $\Gamma^{-1}(B)$ at $x = 1$ (e.g., $B = I$ gives $I$ while $B = 3I$ gives $\frac{1}{2} I$ for $k = 0, x = 1, D = I$).
- **Counterexamples**: `Papers.arxiv_2210_12354.refuted_legendre_free_B`, `Papers.arxiv_2210_12354.refuted_gegenbauer_free_B`.
- **Formalization**: Fixing $B = I$ in `legendreMatrixPoly` and `gegenbauerMatrixPoly` yields the classical matrix polynomials matching the Figure 1 Jacobi reductions (`jacobiMatrixPoly_zero_zero_eq_legendre`, `gegenbauerMatrixPoly_eq_jacobi`, `legendreMatrixPoly_eq_shiftedLegendre`).

## Source & Attribution

- **Title**: *On the matrix function $_pR_q(A, B; z)$ and its fractional calculus properties*
- **Author(s)**: Ravi Dwivedi, Reshma Sanjhira
- **Copyright**: Copyright © 2022–2023 Ravi Dwivedi and Reshma Sanjhira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12354 (`arXiv:2210.12354v1`, submitted October 2022); DOI: https://doi.org/10.46298/cm.10205; *Communications in Mathematics*, Volume 31 (2023), Issue 1 (published online November 4, 2022), cm:10205
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2210_12354`, compile with zero `sorry`s, and depend solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Because parts (2)–(4) of Theorem 3.1 and the Section 5 line-349 convergence claim for general positive-stable $A$ do not hold as stated, those statements are formally refuted rather than proved, and downstream results in Sections 4–6 are formalized under valid convergence and shifted-invertibility hypotheses alongside counterexamples and corrected formulations.

## Refuted Key Results

- **Theorem 3.1(2)–(4)** (`CiM-573-Dwivedi_Sanjhira.tex:134–143`, `arXiv:2210.12354v1`): refuted in `Papers.arxiv_2210_12354.refuted_theorem_3_1`, `Papers.arxiv_2210_12354.refuted_theorem_3_1_of_nonempty`, `Papers.arxiv_2210_12354.refuted_theorem_3_1_parts_of_nonempty`, `Papers.arxiv_2210_12354.refuted_theorem_3_1_2a` (part (2), $|z| < 1$ diverges for $p=3, q=1, A = \frac{1}{2}I, z = \frac{1}{2}$), `Papers.arxiv_2210_12354.refuted_theorem_3_1_2b` (part (2), $|z| > 1$ converges for $p=3, q=1, A = 2I, z = 2$), `Papers.arxiv_2210_12354.refuted_theorem_3_1_3` (part (3), $|z|=1, \sum \beta(D_j) > \sum \alpha(C_i)$ diverges for $p=3, q=1, A = \frac{1}{2}I, D_1 = 4I, z = 1$), and `Papers.arxiv_2210_12354.refuted_theorem_3_1_4` (part (4), $p > q + 2, z \ne 0$ converges for $p=4, q=1, A = 3I, z = 1$), with non-scalar non-normal hypothesis non-vacuity in `Papers.arxiv_2210_12354.nonvacuity_theorem_3_1_hypotheses`; see `## Formalization Notes`. Downstream results not formalized (depend on refuted Theorem 3.1(2)–(4)): the general-$A$, $p = q + 2$, $|z| < 1$ convergence assertion in Theorem 5.1 (`CiM-573-Dwivedi_Sanjhira.tex:349`); all numbered theorems in Sections 4–7 are formalized under valid convergence and shifted-invertibility hypotheses.
- **Theorem 5.1 proof convergence assertion** (`CiM-573-Dwivedi_Sanjhira.tex:349`, `arXiv:2210.12354v1`): refuted in `Papers.arxiv_2210_12354.refuted_theorem_5_1_proof_line_349` for $p=4, q=2, A=\frac{1}{2}I, B=I, C=(I,I,I,I), D=(I,2I), z=\frac{1}{2}$; see `## Formalization Notes`. Downstream results not formalized (depend on refuted Theorem 5.1 proof line 349): Theorem 5.1 for unrestricted $A$ when $p = q + 2$ and $|z| < 1$ (whereas Theorem 5.1 is proved in `Papers.arxiv_2210_12354.theorem_5_1_of_le`, `Papers.arxiv_2210_12354.theorem_5_1_one_of_le`, and `Papers.arxiv_2210_12354.theorem_5_1_of_summable`).

## Module Structure

- `Papers/arxiv_2210_12354.lean`: umbrella re-export module (`Papers.arxiv_2210_12354`).
- `Papers/arxiv_2210_12354/Defs.lean`: non-commutative `orderedMatProd` / `orderedPrefix` / `orderedSuffix`, denominator invertibility `IsDenomInvertible`, Eq. (3.1) definitions `pRqCoeff` / `pRqTerm` / `pRq`, `shiftParam`, and complex/real power-series differentiation lemmas (`hasDerivAt_pRq_of_summable`, `iteratedDeriv_pRq_of_summable`, `theta_pRq_of_summable`).
- `Papers/arxiv_2210_12354/Convergence.lean`: Euler reflection and spectral-cycle norm bounds on `Matrix.invGamma (n • A + B)` and Theorem 3.1(1) entire absolute convergence (`theorem_3_1_1`, `summable_norm_pRqTerm_of_le`, `differentiable_pRq_of_le`), plus unit-disk convergence for $A = I, p \le q + 2$ (`summable_norm_pRqTerm_one_of_le`).
- `Papers/arxiv_2210_12354/ConvergenceErrata.lean`: non-vacuity witness (`nonvacuity_theorem_3_1_hypotheses`), individual and bundled refutations of Theorem 3.1(2)–(4) (`refuted_theorem_3_1*`), and disproof of Theorem 5.1 proof line 349 (`refuted_theorem_5_1_proof_line_349`).
- `Papers/arxiv_2210_12354/ContiguousDifferential.lean`: Section 4 contiguous relations (Eqs. (3.6), repaired (3.7), (3.8)–(3.10), unnumbered L211, (4.8)–(4.9)) and Theorems 4.1–4.2 (Eqs. (4.10), (4.11) with shifted-invertibility counterexample, repaired (4.12) via `xSqDerivOp` with counterexample `refuted_eq_4_12`, and Eq. (3.23)).
- `Papers/arxiv_2210_12354/IntegralFractional.lean`: Theorem 5.1 Euler Beta integral representation (`theorem_5_1_of_summable`, `theorem_5_1_of_le`, `theorem_5_1_one_of_le`), complex-order Riemann–Liouville operators `rlIntegral` / `rlDerivOrder` / `rlDeriv` bridged to `MeasureTheory.riemannLiouvilleIntegral` and `MeasureTheory.riemannLiouvilleDerivOrder`, Lemma 6.1 (`lemma_6_1`), Theorem 6.2 (`theorem_6_2*`), and Theorem 6.3 (`refuted_theorem_6_3` + repaired `theorem_6_3_repaired*`).
- `Papers/arxiv_2210_12354/SpecialCases.lean`: Section 7 reductions to generalized/Gauss/confluent hypergeometric matrix functions (`genHypergeom`, `gaussHypergeom`, `confluentHypergeom`), generalized $M$-series (`genMSeries`), Mittag-Leffler / Prabhakar / Salim / Bessel–Maitland matrix functions (`mittagLefflerOneMat`, `mittagLefflerTwoMat`, `prabhakarMat`, `salimMat`, `besselMaitlandMat`, bridged to `NormedSpace.mittagLeffler` and `Complex.prabhakar`), and Figure 1 matrix polynomials (`jacobiMatrixPoly`, repaired `legendreMatrixPoly` bridged to `Polynomial.shiftedLegendre`, repaired `gegenbauerMatrixPoly`, `chebyshevFirstMatrixPoly`, `chebyshevSecondMatrixPoly`, `konhauserMatrixPoly`, `laguerreMatrixPoly`) with inter-family reductions and free-$B$ counterexamples.
- `## Formalization Notes`: full catalogue of formal refutations, counterexamples, and repaired statements.

## Reusable `PaperLib` Foundations

This formalization relies on the following `PaperLib` matrix-analysis, fractional-calculus, and special-function modules:
- `PaperLib.Analysis.Matrix.SchurExponential`: spectral real-part bounds, `Matrix.IsPositiveStable`, Van Loan Schur exponential bound, and `Matrix.cpow`.
- `PaperLib.Analysis.Matrix.MatrixGamma`, `MatrixGammaLimit`, `MatrixBeta`: matrix Pochhammer, `Matrix.gamma`, `Matrix.invGamma`, `Matrix.beta`, Jódar–Cortés limit, Beta–Gamma identity, and non-normal `Fin 2` Jordan witnesses.
- `PaperLib.Analysis.SpecialFunctions.RiemannLiouville`, `FractionalDerivative`: `MeasureTheory.riemannLiouvilleIntegral` and `MeasureTheory.riemannLiouvilleDerivOrder`.
- `PaperLib.Analysis.BanachAlgebra.MittagLeffler`: `NormedSpace.mittagLeffler` and `Matrix.mittagLeffler_smul_one`.

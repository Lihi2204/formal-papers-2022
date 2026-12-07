# Asymptotic Convergence for Stationary Iterative Methods (`arXiv:2202.05587v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`) of the mathematical definitions, lemmas, and theorems in:

- **Title**: *Formalization of Asymptotic Convergence for Stationary Iterative Methods*
- **Authors**: Mohit Tekriwal, Joshua Miller, Jean-Baptiste Jeannin
- **arXiv**: [`arXiv:2202.05587v3`](https://arxiv.org/abs/2202.05587v3) (submitted `2022-02-11`, updated `2024-03-15`, `CC BY 4.0`)

## Formalization Notes

All items below concern `arXiv:2202.05587v3` (`2024-03-15`, `CC BY 4.0`) and its accompanying Coq development. Routine Coq-to-Lean index-offset conventions (for example, `Fin (n + 1)` vs `0 < n` guards and `P = 1` prose vs `Ah 2 h` `3 × 3` indexing) are handled directly in the formalization. Three equations/Coq statements exhibit algebraic or sign mismatches that admit concrete Lean counterexamples; each is recorded with its repaired Lean formulation below.

---

### 1. Missing $-\mu_i$ factor in Eq. (20) (Section 5.1, proof of Theorem 2)

- **Source statement (`arXiv:2202.05587v3`, Section 5.1, Eq. (20), `samplepaper.tex:788-794`)**:
  During the proof of Reich's theorem (Theorem 2), after deriving Eq. (14)–(15) ($\bar{z}_i' A_2 z_i = -\mu_i \bar{z}_i' A_1 z_i$) and Eq. (16) ($\bar{z}_i' A z_i = (1 - \mu_i) \bar{z}_i' A_1 z_i$), Eq. (20) substitutes into $(1 - \bar{\mu}_i)\bar{z}_i' A_2 z_i$ and writes
  $$\bar{z}_i' A z_i = (1 - \bar{\mu}_i)\bar{z}_i' D z_i + (1 - \bar{\mu}_i)\bar{z}_i' A_2 z_i = (1 - \bar{\mu}_i)\bar{z}_i' D z_i + \frac{1 - \bar{\mu}_i}{1 - \mu_i}\bar{z}_i' A z_i.$$
- **Note**:
  From Eq. (15) and Eq. (16), $\bar{z}_i' A_2 z_i = -\mu_i \bar{z}_i' A_1 z_i = \frac{-\mu_i}{1 - \mu_i}\bar{z}_i' A z_i$ (for $\mu_i \neq 1$). The intermediate substitution $(1 - \bar{\mu}_i)\bar{z}_i' A_2 z_i$ therefore equals $\frac{-\mu_i(1 - \bar{\mu}_i)}{1 - \mu_i}\bar{z}_i' A z_i$, not $\frac{1 - \bar{\mu}_i}{1 - \mu_i}\bar{z}_i' A z_i$; the $-\mu_i$ factor was dropped in the last expression of Eq. (20). (Note that Eq. (21) and Eq. (22) recover the exact intended result.)
- **Compiling Lean counterexample (`Papers/arxiv_2202_05587/GaussSeidel.lean`)**:
  `Papers.arxiv_2202_05587.reich_6_counterexample` constructs the $2 \times 2$ real symmetric positive definite Poisson tridiagonal matrix `A := Matrix.poissonTridiag 2` ($\begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$), its Gauss–Seidel eigenpair `μ := 1 / 4`, `z := ![2, 1]`, and proves `IsUnit A`, `∀ i, 0 < A i i`, `A.IsSymm`, `isPositiveDefinite A`, `-(gsA1 A)⁻¹ * gsA2 A` has `(μ, z)` as an eigenpair, `1 - μ ≠ 0`, while both the substitution step
  $$(1 - \bar{\mu})\, (z^* \cdot \mathrm{gsA}_2(A)\, z) = -\tfrac{3}{2} \neq 6 = \frac{1 - \bar{\mu}}{1 - \mu}\,(z^* \cdot A z)$$
  and the full Eq. (20) equality ($6 \neq \tfrac{3}{4}\cdot 10 + 6 = \tfrac{27}{2}$) fail.
- **Amended Lean theorems (`Papers/arxiv_2202_05587/GaussSeidel.lean`)**:
  - `Papers.arxiv_2202_05587.reich_6_repaired` restores the missing $-\mu$ factor when `μ ≠ 1`.
  - `Papers.arxiv_2202_05587.reich_algebraic_identity` proves the division-free identity `(1 - cMod μ ^ 2) * (star z ⬝ᵥ (RtoCMat A *ᵥ z)) = cMod (1 - μ) ^ 2 * (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z))` unconditionally for every eigenpair, directly yielding `reich_sufficiency` and `reich_sufficiency_lambda`.

---

### 2. Sign mismatch in `S_mat_simp` (Section 6.2 / companion Coq development)

- **Source statement (companion Coq development for Section 6.2; omitted from the printed `arXiv:2202.05587v3` text)**:
  For the Jacobi model problem, `A1_J n h` and `A2_J n h` split the negated 1D Dirichlet Laplacian $A_J = -A_h$ (`ahNeg n h`), yet `S_mat_simp` states:
  `S_mat_J n h = RtoC_mat (addmx 1%:M (oppmx (mulmx (invmx (A1_J n h)) (Ah n h))))`,
  i.e., $S_{\mathrm{mat},J} = I - (A_{1,J})^{-1} A_h$ rather than $I - (A_{1,J})^{-1} (-A_h)$.
- **Note**:
  Since $A_{1,J} + A_{2,J} = -A_h$, we have $-(A_{1,J})^{-1} A_{2,J} = I - (A_{1,J})^{-1}(-A_h) = I + (A_{1,J})^{-1} A_h$. Using $+A_h$ flips the sign of $(A_{1,J})^{-1} A_h$, producing $2$ on the diagonal instead of $0$.
- **Compiling Lean counterexample (`Papers/arxiv_2202_05587/Jacobi.lean`)**:
  - `Papers.arxiv_2202_05587.not_S_mat_simp_literal` proves for every `n : ℕ` and `h ≠ 0` that `sMatJ n h ≠ RtoCMat (1 - (jacobiExA1 n h)⁻¹ * Matrix.dirichletLaplacian1D (n + 1) h)`.
  - `Papers.arxiv_2202_05587.S_mat_simp_counterexample` checks explicitly at `n = 2`, `h = 1` that `(sMatJ 2 1) 0 0 = 0` while the unnegated RHS `(0, 0)` entry equals `2`.
- **Amended Lean theorems (`Papers/arxiv_2202_05587/Jacobi.lean`)**:
  - `Papers.arxiv_2202_05587.S_mat_simp_repaired` proves `sMatJ n h = RtoCMat (1 - (jacobiExA1 n h)⁻¹ * (-Matrix.dirichletLaplacian1D (n + 1) h))` for all `h ≠ 0`.
  - `Papers.arxiv_2202_05587.S_mat_J_eq_one_sub_smul` and `S_mat_J_apply_ne_zero` simplify this to `RtoCMat (1 - (h ^ 2 / 2) • Matrix.dirichletLaplacian1D (n + 1) h)` and verify the exact tridiagonal entries (`0` on the diagonal, `1 / 2` on the first off-diagonals).

---

### 3. Unnegated right-hand side `+b` in `Jacobi_converges` (Section 6.2)

- **Source statement (`arXiv:2202.05587v3`, Section 6.2, `samplepaper.tex:973-976`)**:
  For the model problem in Eq. (24) (`samplepaper.tex:901-927`), the Jacobi splitting `(M_J 2 h, N_J 2 h)` splits the negated coefficient matrix $A_J = -A_h$ (shifting the negation to the right-hand side of Eq. (24)), yet the formal statement of `Jacobi_converges` defines `A := Ah 2 h` and `x := (A^-1) *m b` while passing the unnegated vector `b` into the negated-splitting iteration `X_m k.+1 x0 b (M_J 2 h) (N_J 2 h)`.
- **Note**:
  Because `M_J 2 h + N_J 2 h = -Ah 2 h`, iterating `X_m k.+1 x0 b (M_J 2 h) (N_J 2 h)` solves $(-A_h) y = b$, so the iterates converge to $y = (-A_h)^{-1} b = -A_h^{-1} b = -x$ rather than $+x$. Consequently, for any $b \neq 0$ and any $x_0$, $\|X_m - x\| \to 2\|x\| > 0$.
- **Compiling Lean counterexample (`Papers/arxiv_2202_05587/Jacobi.lean`)**:
  - `Papers.arxiv_2202_05587.jacobi_converges_literal_false_of_ne_zero` proves that for every `n : ℕ`, `b ≠ 0`, `x0`, and `0 < h`, `Tendsto (fun m ↦ vecNorm (iterSeq (m + 1) x0 b (jacobiExA1 n h) (jacobiExA2 n h) - (Matrix.dirichletLaplacian1D (n + 1) h)⁻¹ *ᵥ b)) atTop (nhds 0)` is false.
  - `Papers.arxiv_2202_05587.jacobi_converges_counterexample` gives the concrete witness `b := fun _ ↦ 1`, `x0 := 0`, `h := 1` on `Fin 3`.
- **Amended Lean theorems (`Papers/arxiv_2202_05587/Jacobi.lean`)**:
  - `Papers.arxiv_2202_05587.jacobi_converges_neg_rhs_general` and `jacobi_converges_neg_rhs` use the negated splitting `(jacobiExA1, jacobiExA2)` together with `-b` and prove convergence to `+(dirichletLaplacian1D _ h)⁻¹ *ᵥ b`.
  - `Papers.arxiv_2202_05587.jacobi_converges_general` and `jacobi_converges` use the positive Dirichlet Laplacian splitting `(jacobiA1 A, jacobiA2 A)` with unnegated `+b` and prove convergence to `+A⁻¹ *ᵥ b`.

## Source & Attribution

- **Title**: *Formalization of Asymptotic Convergence for Stationary Iterative Methods*
- **Author(s)**: Mohit Tekriwal, Joshua Miller, Jean-Baptiste Jeannin
- **Copyright**: Copyright © 2022 Mohit Tekriwal, Joshua Miller, Jean-Baptiste Jeannin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.05587v3 (`arXiv:2202.05587v3`, submitted `2022-02-11`, updated `2024-03-15`); arXiv math.NA / cs.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Key Enhancements

1. **Axioms**: Every theorem in `Papers.arxiv_2202_05587` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No extra axioms or unproven external hypotheses are used.
2. **Eigenvalue formulations (`HasEigenvalue`, `spectralRadius`, and Jordan-diagonal `lambda`)**: `iter_convergence` and `reich_sufficiency` quantify over all eigenvalues `Module.End.HasEigenvalue S.mulVecLin μ`, `iter_convergence_spectralRadius` and `reich_sufficiency_spectralRadius` state the spectral-radius forms (`spectralRadius ℂ S < 1`, matching Theorem 1), and `iter_convergence_lambda` and `reich_sufficiency_lambda` state the Jordan-diagonal indexed forms `∀ i : Fin (n + 1), cMod (lambda S i) < 1` (via `jordanForm`, `lambda`, `jordan_ii_is_eigen`, and `forall_cMod_lambda_lt_one_iff`).
3. **Elimination of `Hypothesis Lambda_eq`**: In Section 6.2 of `arXiv:2202.05587v3`, the Coq script bridged `lambda S_mat` to the analytic cosine eigenvalue formula `lambda_J` via an assumed `Hypothesis Lambda_eq`. Here `hasEigenvalue_S_mat_J_iff` proves unconditionally (for every `n : ℕ` and `h ≠ 0`) that `μ : ℂ` is an eigenvalue of `(sMatJ n h).mulVecLin` if and only if `μ = lambdaJ i.1 n h` for some `i : Fin (n + 1)`, using the exact orthonormal Discrete Sine Transform Type I (DST-I) similarity diagonalization.
4. **Arbitrary-size 1D Dirichlet Laplacian instantiation**: Both `ah_pd_general` / `gauss_seidel_ah_converges_general` and `jacobi_converges_neg_rhs_general` / `jacobi_converges_general` are proved for arbitrary dimension `n + 1`, with the source `3 × 3` benchmarks (`ahMat 2 h`, matching the paper's `Ah 2%N h` even though the prose temporarily writes $P = 1$) obtained as direct specializations.
5. **Source statement discrepancies**: Three minor typos/sign mismatches (Section 5.1 Eq. (20), Section 6.2 `Jacobi_converges`, and the companion Coq lemma `S_mat_simp`) are documented in `## Formalization Notes` with compiling Lean counterexamples and amended forms.

## Section-to-Module Mapping

| Source Section / Appendix (`arXiv:2202.05587v3`) | Lean Module | Key Formalized Items |
|:--- |:--- |:--- |
| Section 4.1–4.2 (Tables 1–4) | [`Papers/arxiv_2202_05587/Preliminaries.lean`](Papers/arxiv_2202_05587/Preliminaries.lean) | `cMod` + Table 1, `conjc` + Table 2, `conjugateTransposeC`, `RtoCMat`, `RtoCVec`, `eVec`, `vecNorm`, `vecNormC` + Table 3, `matrixNorm`, `matFrobNorm` + Table 4, `matrixNorm_le_matFrobNorm` |
| Section 2–3 (Theorem 1, Lemmas 1–2), Section 4.3, Appendices A–E (Lemma 3 / `ratio_test`) | [`Papers/arxiv_2202_05587/IterativeConvergence.lean`](Papers/arxiv_2202_05587/IterativeConvergence.lean) | `iterSeq`, `iterError_eq_pow`, `subproof_1`, `is_lim_seq_geom_nec`, `ratio_test`, `lim_npowk_mul_to_zero`, `choice_to_ring_le`, `each_entry_zero_lim`, `subproof_2`, `jordanForm`, `lambda`, `jordan_ii_is_eigen`, `forall_cMod_lambda_lt_one_iff`, `iter_convergence`, `iter_convergence_spectralRadius`, `iter_convergence_lambda` |
| Section 5 (Theorem 2 / Reich's theorem, Example 1), Section 6.1 | [`Papers/arxiv_2202_05587/GaussSeidel.lean`](Papers/arxiv_2202_05587/GaussSeidel.lean) | `isPositiveDefinite`, `gsA1`, `gsA2`, `reich_2_identity`–`reich_4_identity`, `reich_6_repaired`, `reich_algebraic_identity`, `reich_6_counterexample`, `reich_sufficiency`, `reich_sufficiency_lambda`, `ostrowski_reich_gaussSeidel_iff`, `gauss_seidel_converges`, `ahMat`, `ah_pd_general`, `gauss_seidel_ah_converges_general`, `gauss_seidel_ah_nonvacuous_witness` |
| Section 2, Section 6.2 | [`Papers/arxiv_2202_05587/Jacobi.lean`](Papers/arxiv_2202_05587/Jacobi.lean) | `jacobiA1`, `jacobiA2`, `jacobi_iterSeq_succ_apply`, `jacobi_iter_convergence`, `ahNeg`, `jacobiExA1`, `jacobiExA2`, `sMatJ`, `S_mat_simp_repaired`, `S_mat_simp_counterexample`, `lambdaAh`, `lambdaJ`, `lambda_simp`, `eig_less_than_1`, `hasEigenvalue_S_mat_J_iff`, `lambda_J_is_an_eigenvalue`, `forall_cMod_lambda_S_mat_J_lt_one`, `jacobi_converges_counterexample`, `jacobi_converges_neg_rhs_general`, `jacobi_converges_general`, `jacobi_ah_nonvacuous_witness` |

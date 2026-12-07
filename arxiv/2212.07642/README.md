# Formalization of `arXiv:2212.07642v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stefano Baranzini and Ivan Beschastnyi,
*Morse index and determinant of block Jacobi matrices via optimal control* (`arXiv:2212.07642v1`,
submitted 2022-12-15).

All definitions, intermediate lemmas, main theorems, corollaries, remarks, and Section 5
applications are formalized inside `namespace Papers.arxiv_2212_07642` and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three local, repairable
discrepancies in the source preprint (sign of the eigenvalue in the second sentence of Lemma 1,
missing `+ 1` factor in the degenerate Toeplitz determinant formula, and an extraneous factor of
`4` in the intermediate tail inequality of Section 5.2) are each accompanied by a formal
counterexample and a proved sharp repair; see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Morse index and determinant of block Jacobi matrices via optimal control*
- **Author(s)**: Stefano Baranzini, Ivan Beschastnyi
- **Copyright**: Copyright © 2022 Stefano Baranzini, Ivan Beschastnyi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.07642 (`arXiv:2212.07642v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2212_07642.lean`: Umbrella export importing all modules below.
- `Papers/arxiv_2212_07642/Defs.lean`: Section 1 definitions — block Jacobi matrices
  (`blockJacobiMatrix`), discrete LQR systems (`LQRSystem`), Assumption 1
  (`LQRSystem.InvertibilityAssumption`), propagator $P_i^j$ (`LQRSystem.propagator`), endpoint
  map $E^k$ (`LQRSystem.endpointMap`), quadratic functional $\mathcal{J}_s^k$
  (`LQRSystem.functionalQuad`), LQR-to-Jacobi correspondence (`LQRSystem.jacobiMatrix`,
  `LQRSystem.ofBlockJacobi`), symplectic step matrices $M_k(s)$ (`LQRSystem.stepMatrix`),
  discrete flow $\Phi_k(s)$ (`LQRSystem.flow`, `flow1`--`flow4`), and $\mathcal{Q}_k^\perp$
  (`LQRSystem.QPerpMatrix`).
- `Papers/arxiv_2212_07642/LagrangeMultiplier.lean`: Section 2 — control filtration $U_k$,
  orthogonal projection $pr_l$, constraint resolution $F_k$, constrained subspaces $V_k$,
  discrete Pontryagin maximum principle / Lemma 1,
  symplecticity of $M_k(s)$ and $\Phi_k(s)$, Remark 2, and the repaired eigenvalue sign
  characterization together with `lemma1_eigenvalue_sign_counterexample`.
- `Papers/arxiv_2212_07642/MaslovIndex.lean`: Section 3 general quadratic-form and symplectic
  ingredients — Lemma 2 orthogonal negative-index decomposition
  (`sigNeg_eq_add_orthogonal`), standard symplectic form (`stdSymplecticBilin`), vertical subspace
  $\Pi$ (`verticalSubspace`), Lagrangian subspaces (`IsLagrangianSubspace`), and the Maslov form
  $m(\Lambda_1, \Lambda_2, \Lambda_3)$ (`maslovBilin`, `maslovForm`).
- `Papers/arxiv_2212_07642/IndexFormula.lean`: Section 3, Theorem 1,
  Corollary 1 (index part), and Remark 1 — Lemma 3 kernel identifications, Lemma 4 Maslov-form
  index equality, explicit parametrization of $V_{k-1}^\perp$, Theorem 1 (`LQRSystem.thm_index`,
  `LQRSystem.sigNeg_jacobiMatrix_eq_sum`), Corollary 1 (`cor_index_blockJacobiMatrix`), and
  Remark 1 eigenvalue-threshold counts (`LQRSystem.card_eigenvalues_lt_jacobiMatrix`,
  `card_eigenvalues_lt_blockJacobiMatrix`).
- `Papers/arxiv_2212_07642/DeterminantFormula.lean`: Section 4, Theorem 2,
  and Corollary 1 (determinant part) — factorization $T = L^T (I + F_N^T F_N) L$, Sylvester's
  determinant identity, $\Phi(0)$ formula, polynomial master identity $\det(T - sQ) =
  \det(\Phi_3(s)) \det(P_0^{N+1}) \prod_{k=0}^N \det \Gamma_k^{-1}$ (`LQRSystem.det_jacobiMatrix`),
  Theorem 2 (`LQRSystem.thm_det`), and Corollary 1 (`cor_det_blockJacobiMatrix`).
- `Papers/arxiv_2212_07642/CharPoly.lean`: Section 4, Lemma 5 —
  positive-definite square root $T^{1/2}$, eigenvalue product factorization of $\det(T - sQ)$,
  degree formula `LQRSystem.natDegree_flow3Poly` ($nN - \sum_{k=1}^N \dim \ker Q_k$),
  characterization of $\tau = 1/2$ (`LQRSystem.half_not_eigenvalue_iff_all_Q_invertible`), and a
  non-vacuity witness on a genuine $n = 2, N = 2$ block Jacobi system
  (`nonvacuity_blockJacobi_n2_N2`).
- `Papers/arxiv_2212_07642/Toeplitz.lean`: Section 5.1 — symmetric tridiagonal Toeplitz matrices
  $T_N(s, r)$, discrete sine eigenvectors and eigenvalue determinant product `(23)`
  (`det_tridiagonalToeplitz_eigenvalues`), control-theoretic Binet and sum formulas `(25)`
  (`det_tridiagonalToeplitz_binet`, `det_tridiagonalToeplitz_sum`), repaired degenerate formula
  `det_tridiagonalToeplitz_degenerate_repaired`, and `toeplitz_degenerate_formula_counterexample`.
- `Papers/arxiv_2212_07642/EulerIdentity.lean`: Section 5.2 and Equation `(2)` — discretized LQR
  Toeplitz matrices $\hat{T}_\varepsilon(a, b, N)$, Binet determinant ratio limit
  (`tendsto_eulerToeplitz_det_ratio_binet`), eigenvalue product ratio
  (`eulerToeplitz_det_ratio_eq_prod`), repaired tail inequality (`eulerToeplitz_sin_sq_upper_bound`)
  and counterexample (`eulerToeplitz_sin_sq_printed_bound_counterexample`), Equation `(26)`
  (`eulerToeplitz_tail_estimate`), generalized Euler--Agrachev identity `(2)`
  (`generalized_euler_identity`, `tprod_generalized_euler_identity`), and the classical Euler
  sine product (`classical_euler_sine_product`, `tprod_classical_euler_sine_product`).

## Paper-to-Lean Correspondence

| Paper Item (`jacobi_matrices.tex`) | Lean Declaration (`Papers.arxiv_2212_07642.*`) |
| --- | --- |
| Assumption 1 (`L176-179`) | `LQRSystem.InvertibilityAssumption` |
| Theorem 1 (`L209-220`) | `LQRSystem.thm_index`, `LQRSystem.sigNeg_jacobiMatrix_eq_sum` |
| Theorem 2 (`L224-231`) | `LQRSystem.thm_det`, `LQRSystem.det_jacobiMatrix` |
| Corollary 1 (`L247-254`) | `cor_index_blockJacobiMatrix`, `cor_det_blockJacobiMatrix` |
| Remark 1 (`L256-258`) | `LQRSystem.card_eigenvalues_lt_jacobiMatrix`, `card_eigenvalues_lt_blockJacobiMatrix` |
| Lemma 1 (`L329-345`) | `LQRSystem.restrictedQuad_degenerate_iff_exists_jacobiSolution`, `LQRSystem.finrank_radical_restrictedQuad_eq_finrank_ker_flow3`, `LQRSystem.radical_ne_bot_iff_eigenvalue_repaired`, `lemma1_eigenvalue_sign_counterexample` |
| Remark 2 (`L448-453`) | `LQRSystem.restrictedQuad_degenerate_iff_det_flow3_eq_zero` |
| Lemma 2 (`L488-498`) | `sigNeg_eq_add_orthogonal` |
| Lemma 3 (`L527-539`) | `LQRSystem.interOrthoEquivRadical`, `LQRSystem.interOrthoEquivFlowVertical`, `LQRSystem.interOrtho_inf_radical_eq_bot`, `LQRSystem.interOrthoRadicalEquivFlowStepVertical` |
| Lemma 4 (`L587-589`) | `LQRSystem.sigNeg_restrict_orthoConstrainedSubspace_eq_maslovForm`, `LQRSystem.sigNeg_restrict_orthoConstrainedSubspace_eq_QPerpMatrix` |
| Lemma 5 (`L738-741`) | `LQRSystem.natDegree_flow3Poly`, `LQRSystem.associated_flow3Poly_det_jacobiMatrixPoly` |
| Section 5.1 (`L841-927`, eqs. `(22)`--`(25)`) | `det_tridiagonalToeplitz_eigenvalues`, `det_tridiagonalToeplitz_binet`, `det_tridiagonalToeplitz_sum`, `det_tridiagonalToeplitz_degenerate_repaired`, `toeplitz_degenerate_formula_counterexample` |
| Section 5.2 & Eq. `(2)` (`L136-139`, `L932-1052`) | `eulerToeplitz_tail_estimate`, `tendsto_eulerToeplitz_det_ratio_binet`, `tendsto_eulerToeplitz_det_ratio_prod`, `generalized_euler_identity`, `tprod_generalized_euler_identity`, `classical_euler_sine_product` |

## Formalization Notes

Source checked: `jacobi_matrices.tex` (Stefano Baranzini and
Ivan Beschastnyi, *Morse index and determinant of block Jacobi matrices via optimal control*,
`arXiv:2212.07642v1`, submitted 2022-12-15).

All discrepancies below are local, repairable slips (none obstructs the main theorems or their
downstream applications). Each discrepancy is accompanied by a verified counterexample to the
literal printed statement and a proved repaired theorem in `namespace Papers.arxiv_2212_07642`.

### 1. Sign of the eigenvalue in Lemma 1 (`jacobi_matrices.tex:341-344`)

- **Compiled text**: The second sentence of Lemma 1
  (`jacobi_matrices.tex:341-344`) states that $\mathcal{J}_s$ is degenerate on $\ker E^{N+1}$ if
  and only if $(1 - s)/s$ is an eigenvalue of the restriction to $\ker dE^{N+1}$ of
  $2\mathcal{J}(v) = \sum_{i=0}^N |v_i|^2 - \sum_{i=1}^N (E^i(v))^t Q_i E^i(v)$.
- **Discrepancy**: From $\mathcal{J}_s(u) = s\mathcal{J}(u) - \frac{s-1}{2}|u|^2$
  (`jacobi_matrices.tex:322-323`), dividing by $s \neq 0$ gives
  $\frac{2}{s}\mathcal{J}_s(u) = 2\mathcal{J}(u) - \frac{s - 1}{s}|u|^2$. Hence degeneracy occurs
  precisely when $(s - 1)/s$ — not $(1 - s)/s$ — is an eigenvalue of $2\mathcal{J}|_{\ker E^{N+1}}$.
- **Formalized counterexample**: `Papers.arxiv_2212_07642.lemma1_eigenvalue_sign_counterexample`
  in `Papers/arxiv_2212_07642/LagrangeMultiplier.lean` exhibits an explicit 1-dimensional LQR
  system ($n = 1, N = 1, A_k = 0, B_k = 1, Q_k = 1$) at $s = 2$ satisfying Assumption 1 and
  symmetric $Q_k$, where $\mathcal{J}_2|_{\ker E^2}$ is degenerate (corresponding to eigenvalue
  $(2 - 1)/2 = 1/2$) while $(1 - 2)/2 = -1/2$ is not an eigenvalue of $2\mathcal{J}|_{\ker E^2}$.
- **Formalized repair**: `Papers.arxiv_2212_07642.LQRSystem.mem_radical_restrictedQuad_iff_eigenvalue_repaired`
  and `Papers.arxiv_2212_07642.LQRSystem.radical_ne_bot_iff_eigenvalue_repaired` prove the exact
  equivalence with eigenvalue $(s - 1)/s$ for all $s \neq 0$.

### 2. Missing `+ 1` factor in the degenerate Toeplitz determinant formula (`jacobi_matrices.tex:924-927`)

- **Compiled text**: Section 5.1 (`jacobi_matrices.tex:924-927`) states that when
  $\mu_+ = \mu_- = \mu$, the formula $\det T_N(s, r) = (-r)^N \sum_{j=0}^N \mu_+^j \mu_-^{N-j}$
  reduces to $\det T_N(s, r) = N(-r\mu)^N$.
- **Discrepancy**: The sum $\sum_{j=0}^N \mu^N$ has $N + 1$ terms, not $N$, so the exact limit is
  $\det T_N(s, r) = (N + 1)(-r\mu)^N$.
- **Formalized counterexample**: `Papers.arxiv_2212_07642.toeplitz_degenerate_formula_counterexample`
  in `Papers/arxiv_2212_07642/Toeplitz.lean` proves that at $N = 1, s = 2, r = 1$ (where
  $\mu_+ = \mu_- = -1$), $\det T_1(2, 1) = 2 \neq 1 = 1 \cdot (-1 \cdot (-1))^1$.
- **Formalized repair**: `Papers.arxiv_2212_07642.det_tridiagonalToeplitz_degenerate_repaired`
  proves $\det T_N(s, r) = (N + 1)(-r\mu)^N$ for all $N \in \mathbb{N}$ and $s, r \in \mathbb{R}$
  with $r \neq 0$ and $\mu_+ = \mu_- = \mu$.

### 3. Extraneous factor of `4` in the intermediate tail inequality (`jacobi_matrices.tex:1031`)

- **Compiled text**: Section 5.2 (`jacobi_matrices.tex:1031`) displays the intermediate bound
  $$\frac{4(N^2 + aN)}{(\pi j)^2} \sin^2 \frac{\pi j}{2(N+1)} \le 1 + \frac{(a - 2)N - 1}{4(N+1)^2}.$$
- **Discrepancy**: Substituting $|\sin y| \le |y|$ with $y = \frac{\pi j}{2(N+1)}$ cancels the
  factor of $4$, yielding
  $$\frac{4(N^2 + aN)}{(\pi j)^2} \sin^2 \frac{\pi j}{2(N+1)} \le \frac{N^2 + aN}{(N+1)^2}
  = 1 + \frac{(a - 2)N - 1}{(N+1)^2},$$
  without the factor of $4$ in the denominator on the right-hand side. For $a > 2$, the extraneous
  factor of $4$ makes the literal printed bound false (though the downstream asymptotic estimate
  `(26)` at `jacobi_matrices.tex:1036` and the generalized Euler identity `(2)` remain completely
  valid because $((a - 2)N - 1)/(N + 1)^2 \to 0$ as $N \to \infty$).
- **Formalized counterexample**: `Papers.arxiv_2212_07642.eulerToeplitz_sin_sq_printed_bound_counterexample`
  in `Papers/arxiv_2212_07642/EulerIdentity.lean` proves that at $a = 20, N = 1, j = 1$, the
  left-hand side equals $42 / \pi^2 > 42 / 16$ while the literal printed right-hand side is
  $33 / 16$.
- **Formalized repair**: `Papers.arxiv_2212_07642.eulerToeplitz_sin_sq_upper_bound` proves the
  sharp inequality with right-hand side $1 + \frac{(a - 2)N - 1}{(N+1)^2}$, which immediately yields
  Equation `(26)` (`Papers.arxiv_2212_07642.eulerToeplitz_tail_estimate`) and the generalized
  Euler--Agrachev identity (`Papers.arxiv_2212_07642.generalized_euler_identity`).

### 4. Minor typographical slips in intermediate proof displays

The following typographical slips in intermediate proof lines do not affect any stated lemma or
theorem and are handled directly in the formal proofs:

- `jacobi_matrices.tex:815`: states $\dim \ker F_N = N(n - 1)$ instead of $n(N - 1)$.
- `jacobi_matrices.tex:826-827`: writes $\Gamma_j^{-1}$ instead of $\Gamma_j$ inside the sum
  for $F_N F_N^*$; the proved expansion `Papers.arxiv_2212_07642.LQRSystem.one_add_resolveMatrix_mul_transpose`
  has $\Gamma_j$ (matching $\Phi_3(0)$ in line 782).
- `jacobi_matrices.tex:973`: writes $\Delta_\varepsilon = s_\varepsilon^2 - r^2$ instead of
  $s_\varepsilon^2 - 4r^2$ (consistent with line 898 and the asymptotic expansion at line 985).
- `jacobi_matrices.tex:1045-1050`: writes lower product index $j = 0$ instead of $j = 1$ (consistent
  with lines 138 and 1026).

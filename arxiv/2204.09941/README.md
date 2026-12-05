# Singularity-Avoiding Multi-Dimensional Root-Finder (`arXiv:2204.09941v1`)

This directory contains an AI-generated Lean 4 formalization of the mathematical definitions,
lemmas, propositions, benchmark problem formulations, and source discrepancy / refutation analyses
in Sections 2–3 and Appendix A of Hirotada Okawa, Kotaro Fujisawa, Yu Yamamoto, Nobutoshi Yasutake,
Misa Ogata, and Shoichi Yamada, *Singularity-Avoiding Multi-Dimensional Root-Finder*
(`arXiv:2204.09941v1`, compiled source `draft_W4SV_v5.tex`). All sound mathematical results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); empirical
numerical benchmark runs in Tables 1–2 and Figures 1–4 are outside the scope of deductive proof.
**Important scope notice**: the singular-root local convergence claim of **Theorem 1**
(`draft_W4SV_v5.tex:614–646`) is refuted by compiling Case-2 counterexamples
(`Papers.arxiv_2204_09941.not_w4sv_singular_root_local_convergence` and
`Papers.arxiv_2204_09941.thm1_singular_root_convergence_counterexample`; see
[Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes) below),
while Eq. (13), Lemma 3, Lemma 4's intermediate determinant formula, and Proposition 1 carry explicit
counterexamples and sharp repaired statements documented in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Singularity-Avoiding Multi-Dimensional Root-Finder*
- **Author(s)**: Hirotada Okawa, Kotaro Fujisawa, Yu Yamamoto, Nobutoshi Yasutake, Misa Ogata,
  Shoichi Yamada
- **Copyright**: Copyright © 2022 Hirotada Okawa, Kotaro Fujisawa, Yu Yamamoto, Nobutoshi
  Yasutake, Misa Ogata, Shoichi Yamada (retained under CC BY 4.0).
- **e-Print**: [`arXiv:2204.09941`](https://arxiv.org/abs/2204.09941) (formalized version:
  `arXiv:2204.09941v1`, compiled source `draft_W4SV_v5.tex`, arXiv math.NA, 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International
  ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications & Non-Endorsement**: This is an AI-generated Lean 4 translation and formalization
  of the mathematical statements and proofs in the source preprint, including the source discrepancy
  refinements and counterexamples recorded under [Refuted Key Results](#refuted-key-results) and
  [Formalization Notes](#formalization-notes) below. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 1** (`draft_W4SV_v5.tex:614–646`, `arXiv:2204.09941v1`): Claims that any two-dimensional nonlinear system whose Jacobian has at least one nonzero singular value converges under the W4SV iteration with step size 1/2 from initial conditions sufficiently close to a solution unless the singular alignment condition holds; refuted under all standing and local paper hypotheses by `Papers.arxiv_2204_09941.not_w4sv_singular_root_local_convergence` and `Papers.arxiv_2204_09941.thm1_singular_root_convergence_counterexample` (standard Lean axioms only; see [Formalization Notes](#formalization-notes) §5 for the explicit counterexample construction, standing-hypothesis non-vacuity witness, and sound nonsingular / two-step escape regimes). No downstream results depend on this refuted claim.

## Formalization Notes

1. **Off-Diagonal Sign Convention in Linearized Error Equations (`draft_W4SV_v5.tex:360–391`, Eqs. (13)–(14), `arXiv:2204.09941v1`)**:
   - Defining $\bm{e}_x^{(n)} := \bm{x}^* - \bm{x}^{(n)}$ and $\bm{e}_p^{(n)} := \bm{0} - \bm{p}^{(n)}$ (lines 363–364), the source writes $\bm{e}_x^{(n+1)} = \bm{e}_x^{(n)} - X \Delta\tau \bm{e}_p^{(n)}$ and $\bm{e}_p^{(n+1)} = (1 - 2\Delta\tau)\bm{e}_p^{(n)} + Y J \Delta\tau \bm{e}_x^{(n)}$ (block matrix $W$ in Eq. (14)), whereas substituting $\bm{e}_p^{(n)} = -\bm{p}^{(n)}$ into Eq. (12) gives opposite off-diagonal signs $+\Delta\tau X \bm{e}_p^{(n)}$ and $-\Delta\tau Y J \bm{e}_x^{(n)}$. The matrix $W$ is the exact linearization in sign-flipped error coordinates $(\bm{x}^* - \bm{x}^{(n)}, +\bm{p}^{(n)})$, conjugate to the true Jacobian via $\mathrm{diag}(I, -I)$ with identical characteristic polynomial.
   - Formalized in `W4Method.lean`: `Papers.arxiv_2204_09941.eq13_sign_discrepancy_counterexample`, `Papers.arxiv_2204_09941.fderiv_w4Step_eq`, `Papers.arxiv_2204_09941.hasFDerivAt_w4Step_error_flipped`, and `Papers.arxiv_2204_09941.charpoly_signFlip_w4LinearMatrix`.

2. **Orthogonal Diagonalization Hypothesis in Lemma 3 (`draft_W4SV_v5.tex:392–424`, `arXiv:2204.09941v1`)**:
   - Lemma 3 states that if $W = Q^{-1} D Q$ is real-diagonalizable with all eigenvalues $|d_i| < 1$, then the Euclidean error norm strictly decreases in every step ($|\bm{e}_z^{(n+1)}| < |\bm{e}_z^{(n)}|$), using $Q^T = Q^{-1}$ at line 423. Because $W$ is generically non-symmetric, $Q$ need not be orthogonal and the Euclidean norm can strictly increase in a single step ($|W \bm{e}_0| > |\bm{e}_0|$), whereas single-step strict decrease holds for orthogonal $Q$ and in the $Q$-induced norm ($|Q W \bm{e}| < |Q \bm{e}|$), and multi-step iterates decay exponentially ($\|W^n \bm{e}\| \le C \, r^n \|\bm{e}\| \to 0$).
   - Formalized in `W4Method.lean`: `Papers.arxiv_2204_09941.lem3_counterexample` (exhibiting the $4 \times 4$ `w4LinearMatrix` for $N = 2$, $\Delta\tau = 1/2$, $X = J = I_2$, $Y = \frac{3}{4} I_2$, distinct eigenvalues $3/4, 1/4 \in (-1, 1)$, and nonzero $\bm{e}_0 = ((1, 0)^T, (-1, 0)^T)$ with $\|\bm{e}_0\|^2 = 2 < 153/64 = \|W \bm{e}_0\|^2$), together with repaired theorems `Papers.arxiv_2204_09941.norm_mulVec_lt_of_orthogonal_diag`, `Papers.arxiv_2204_09941.norm_diag_mulVec_lt_of_eigbasis`, `Papers.arxiv_2204_09941.exists_norm_pow_mulVec_le_of_eigenvalues_norm_lt_one`, and `Papers.arxiv_2204_09941.tendsto_pow_mulVec_zero_of_eigenvalues_norm_lt_one`.

3. **Intermediate Characteristic Polynomial Factor in the Proof of Lemma 4 (`draft_W4SV_v5.tex:540–550`, `arXiv:2204.09941v1`)**:
   - In the singular case $\sigma_- = 0$ ($\sigma_+ > 0$), substituting $Y J X = \mathrm{diag}(1, 0)$ into Eq. (17) yields the lower-right entry $(1 - d_W)(1 - 2\Delta\tau - d_W)$ rather than $(1 - d_W)(1 - \Delta\tau - d_W)$, so $\det(W - d_W I) = (1 - d_W)(1 - 2\Delta\tau - d_W)(1 - \Delta\tau - d_W)^2$ (with eigenvalues $d_W = 1$, $d_W = 1 - 2\Delta\tau$, and $d_W = 1 - \Delta\tau$ of multiplicity $2$) rather than $(1 - d_W)(1 - \Delta\tau - d_W)^3$. Lemma 4's conclusion that $d_W = 1$ is an eigenvalue of $W$ remains valid.
   - Formalized in `W4SV.lean`: `Papers.arxiv_2204_09941.lem4_proof_formula_counterexample` (at $\Delta\tau = 1/2$, $d_W = 0$: $0 \ne 1/8$), `Papers.arxiv_2204_09941.charpoly_w4svLinearMatrix_of_det_eq_zero`, `Papers.arxiv_2204_09941.isRoot_charpoly_one_of_det_eq_zero`, and `Papers.arxiv_2204_09941.w4svLinearMatrix_mulVec_one_eigenvector`.

4. **Continuous SVD Frame and Distinct Singular Values in Proposition 1 (`draft_W4SV_v5.tex:454–483`, `arXiv:2204.09941v1`)**:
   - In the W4SV iteration, $X_n = V_n$ and $Y_n = \hat{\Sigma}_n^{-1} U_n^T$ depend on the SVD selector $J(\bm{x}_n) = U_n \Sigma_n V_n^T$. If $V(\bm{x})$ is discontinuous at $\bm{x}^*$, local convergence can fail even when $0 < \sigma_-(J(\bm{x}^*)) < \sigma_+(J(\bm{x}^*))$, and when $\sigma_-(J(\bm{x}^*)) = \sigma_+(J(\bm{x}^*)) > 0$, no ordered full SVD selector can have continuous $V$ at $\bm{x}^*$. Whenever $0 < \sigma_-(J(\bm{x}^*)) < \sigma_+(J(\bm{x}^*))$, a locally continuous full SVD selector exists and local convergence holds for every continuous SVD selector.
   - Formalized in `W4SVCounterexamples.lean`, `W4SVConvergence.lean`, and `SVD2x2.lean`: `Papers.arxiv_2204_09941.prop1_discontinuous_svd_counterexample` (exhibiting the smooth system $F(x_1, x_2) = (3x_1, x_2 + x_2^3)$ with unique root $\bm{x}^* = \bm{0}$, $\sigma_-(J(\bm{0})) = 1 < 3 = \sigma_+(J(\bm{0}))$, and a `Matrix.FullSVD 2 2` selector flipping sign along a strictly decreasing $x_2$-orbit so iterates at $\Delta\tau = 1/2$ fail to converge from arbitrarily small neighborhoods), `Papers.arxiv_2204_09941.prop1_equal_singular_values_no_continuous_svd` (proving on $F(x_1, x_2) = (x_1 + \frac{1}{2}(x_1^2 - x_2^2), x_2 - x_1 x_2)$ with $J(\bm{0}) = I_2$ and $\sigma_-(J(\bm{0})) = \sigma_+(J(\bm{0})) = 1 > 0$ that no `Matrix.FullSVD 2 2` selector has continuous $V$ at $\bm{0}$), `Papers.arxiv_2204_09941.exists_continuousAt_fullSVD2x2`, `Papers.arxiv_2204_09941.prop_w4sv_nonsingular_convergence`, and `Papers.arxiv_2204_09941.exists_svd_tendsto_w4svIter_of_nonsingular`.

5. **Singular-Root Convergence Claim in Theorem 1 (`draft_W4SV_v5.tex:614–646`, `arXiv:2204.09941v1`)**:
   - In the proof of Theorem 1 (lines 633–645), failing Eq. (26) at a singular iterate ($\det J(\bm{x}^{(n)}) = 0$, $\sigma_+ > 0$) produces a nonzero two-step increment along $\bm{v}_-^{(n)}$, escaping the singular direction in two steps. Near a singular *root* ($\det J(\bm{x}^*) = 0$, $\sigma_+(J(\bm{x}^*)) > 0$), however, $W(\bm{x}^*)$ has eigenvalue $1$ (Lemma 4) rather than spectral radius $< 1$, and local convergence from arbitrarily close initial states fails for every `Matrix.FullSVD 2 2` selector even when $F \in C^1$, $\bm{x}^*$ is the unique root, $\sigma_+(J(\bm{x})) \ge 1 > 0$ everywhere, and Eq. (26) never holds along the orbit (witnessed explicitly on $F(x_1, x_2) = (x_1, g(x_2))$ with $g(y) = y^5 (2 + \cos(20/y))$, $g(0) = 0$, which admits arbitrarily small non-convergent period-2 cycles at $\Delta\tau = 1/2$ with $\det J(\bm{x}^{(n)}) \neq 0$ and coordinate-free non-alignment at every step).
   - Formalized in `W4SVCounterexamples.lean` and `W4SVConvergence.lean`: `Papers.arxiv_2204_09941.not_w4sv_singular_root_local_convergence` (Case-2 direct negation disproof), `Papers.arxiv_2204_09941.thm1_singular_root_convergence_counterexample` (Case-2 constructive counterexample), `Papers.arxiv_2204_09941.singular_root_quad_model_w4sv_convergence` (standing-hypothesis non-vacuity witness and explicit exponential convergence on $F(x, y) = (x^2, y)$), `Papers.arxiv_2204_09941.thm1_w4sv_singular_escape_o2`, `Papers.arxiv_2204_09941.thm1_w4sv_singular_escape`, and `Papers.arxiv_2204_09941.thm1_w4sv_synthesis`.

## Canonical Carriers & Scope

- All definitions and theorems live in `namespace Papers.arxiv_2204_09941` and are exported via
  `Papers/arxiv_2204_09941.lean`.
- Statements use canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
  `EuclideanSpace ℝ (Fin N)`, `Matrix.toEuclideanLin`, `HasFDerivAt`, `fderiv`,
  `Matrix.orthogonalGroup (Fin 2) ℝ`, `LinearMap.singularValues`, and `Matrix.FullSVD 2 2` from
  `PaperLib.Analysis.Matrix.CompactSVD`.

## Module Map

| Module | Source Sections | Key Declarations |
| :--- | :--- | :--- |
| `SVD2x2.lean` | Sections 2.1–2.2 (Eqs. (4), (11), Lemmas 1–2, lines 233–339) | `eigenvaluePlus`, `eigenvalueMinus`, `sigmaPlus`, `sigmaMinus`, `sigmaMinus_eq_zero_of_det_eq_zero` (Lemma 1), `eq_sigmaPlus_smul_vecMulVec_of_det_eq_zero` (Lemma 2), `orientedFullSVD2x2`, `exists_continuousAt_fullSVD2x2`, `sigmaPlus_sigmaMinus_of_isSymm` |
| `W4Method.lean` | Section 2.3 (Eqs. (12)–(14), (17), Lemma 3, lines 344–432) | `w4Step`, `w4Iter`, `w4LinearMatrix`, `fderiv_w4Step_eq`, `hasFDerivAt_w4Step_error_flipped`, `eq13_sign_discrepancy_counterexample`, `det_w4LinearMatrix_sub_smul_one` (Eq. (17)), `lem3_counterexample`, `norm_mulVec_lt_of_orthogonal_diag`, `norm_diag_mulVec_lt_of_eigbasis`, `tendsto_pow_mulVec_zero_of_eigenvalues_norm_lt_one` |
| `TestProblems.lean` | Section 3 & Appendix A (Eqs. (A.1)–(A.7), lines 651–1155) | `rosenbrockF`, `freudensteinF`, `powellF`, `brownF`, `bealeF`, `huesoMonteiroF`, `fujisawaF`, together with Jacobians, Fréchet derivatives, determinants, singular loci, roots, and initial guesses |
| `W4SV.lean` | Section 2.3 (Eqs. (18), (26), Lemma 4, Proposition 2, lines 434–613) | `hatSigmaInv` (Eq. (18)), `w4svX`, `w4svY`, `w4svLinearMatrix`, `w4svStep`, `w4svIter`, `charpoly_w4svLinearMatrix_of_det_ne_zero`, `isRoot_charpoly_one_of_det_eq_zero` (Lemma 4), `lem4_proof_formula_counterexample`, `w4svIter_two_step_increment_inner_ne_zero`, `exists_angles_of_isFullSVD_of_det_eq`, `w4svIter_two_step_increment_trig` (Proposition 2), `w4sv_singular_alignment_iff`, `w4sv_singular_alignment_arctan_iff` (Eq. (26)) |
| `W4SVConvergence.lean` | Sections 2.3 & 3 (Proposition 1, Theorem 1, lines 454–483, 614–646) | `prop_w4sv_nonsingular_convergence` (Proposition 1), `exists_svd_tendsto_w4svIter_of_nonsingular`, `thm1_w4sv_singular_escape_o2`, `thm1_w4sv_singular_escape`, `thm1_w4sv_synthesis`, `hasFDerivAt_quadSingularF`, `continuous_quadSingularJ`, `singular_root_quad_model_w4sv_convergence`, `beale_init1_w4sv_singular_escape`, `rosenbrock_w4sv_local_convergence`, `beale_w4sv_local_convergence`, `fujisawa_w4sv_local_convergence` |
| `W4SVCounterexamples.lean` | Section 2.3 (Proposition 1, Theorem 1, lines 454–483, 614–646) | `prop1_discontinuous_svd_counterexample`, `prop1_equal_singular_values_no_continuous_svd`, `thm1_singular_root_convergence_counterexample`, `not_w4sv_singular_root_local_convergence` |

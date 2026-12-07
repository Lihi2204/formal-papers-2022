# Applications of Lax–Milgram Theorem to Problems in Frame Theory (`arXiv:2212.01102v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Laura De Carli and Pierluigi Vellucci, *Applications of Lax-Milgram theorem to problems in frame theory* (`arXiv:2212.01102v1`, 2022), proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2212.01102v1`) of Laura De Carli and Pierluigi Vellucci, *Applications of Lax-Milgram theorem to problems in frame theory*, together with compiling Lean 4 counterexamples on genuine carriers and sharp amended formulations. Note that `main.tex` uses two separate LaTeX theorem counters (`Thm` and `theorem`), so in Section 2 Lax–Milgram and Stampacchia compile as Theorems 2.3 and 2.4, and in Section 4 both the projected-frame approximation theorem and Vigier's theorem compile as Theorem 4.1 (followed by Corollary 4.2 and Lemma 4.3).

1. **Missing coercivity and self-adjointness hypotheses in Corollary 2.3 (Section 2.3, lines 479–508)**
   - **Source statement**: Corollary 2.3 assumes only that `A : H → H` is linear, bounded, and invertible, and concludes that for every closed subspace `K ⊆ H` and `f ∈ H` there is a unique `v ∈ K` with `⟪A v, u⟫ = ⟪f, u⟫` for all `u ∈ K`, that `P A P` is invertible on `K`, and that `v = (P A P)⁻¹ P f` minimizes `J(u) = (1/2)⟪A u, u⟫ - ⟪f, u⟫` on `K`.
   - **Note**: Invertibility on the ambient space `H` does not imply invertibility of the compression `P A P` on a closed subspace `K` without coercivity (`⟪A u, u⟫ ≥ c ‖u‖²` for some `c > 0`), and `(P A P)⁻¹ P f` does not minimize `J` on `K` unless `A` is also self-adjoint.
   - **Formalized counterexamples & repair (`Papers/arxiv_2212_01102/LaxMilgramStampacchia.lean`)**:
     - `exists_selfAdjoint_equiv_not_subspace_invertible` constructs the self-adjoint continuous linear equivalence `A(x₀, x₁) = (x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)` and the nontrivial closed subspace `K = ℝ ∙ e₀`, where `P A P = 0`, `f = e₀` admits no solution in `K` (and `J` is unbounded below on `K`), and `f = 0` has non-unique solutions.
     - `exists_coercive_equiv_not_min_operatorEnergy` constructs the coercive non-self-adjoint continuous linear equivalence `A(x₀, x₁) = (x₀ - x₁, x₀ + x₁)` on `EuclideanSpace ℝ (Fin 2)`, where `J(e₀) = -1/2 < -1/4 = J(A⁻¹ e₀)`.
     - Sharp amended results are proved under coercivity (and self-adjointness for minimization) in `existsUnique_subspace_inner_eq`, `compressedOperatorEquiv`, `subspace_min_operatorEnergy_iff`, and `compressedOperatorEquiv_symm_min_iff` (and automatically for frame operators `S` in `compressedFrameEquiv` and `compressedFrameEquiv_symm_min_iff`).

2. **Origin-radius omission and sphere attainment in Lemma 2.4 (Section 2.3, lines 514–525)**
   - **Source statement**: Lemma 2.4 states that if `F : H → ℝ` attains its global minimum at `x₀ ∈ H`, then `F(x₀) = inf_{r > 0} min_{‖y‖ = r} F(y)`.
   - **Note**: Two edge cases require care: (i) taking the infimum strictly over `r > 0` omits the radius-`0` sphere `{y | ‖y‖ = 0} = {0}`, which fails when `x₀ = 0` and `F` is discontinuous at `0`; (ii) in infinite-dimensional Hilbert spaces, a continuous frame-type quadratic functional need not attain its infimum on `{y | ‖y‖ = r}`, so the inner operation must be an infimum rather than a minimum.
   - **Formalized counterexamples & repair (`Papers/arxiv_2212_01102/LaxMilgramStampacchia.lean`)**:
     - `exists_min_ne_sInf_pos_sphereInf` exhibits `F(x) = 0` if `x = 0` else `1` on `EuclideanSpace ℝ (Fin 2)`, which attains its global minimum `0` at `0` while `inf_{r > 0} min_{‖y‖ = r} F(y) = 1`.
     - `exists_frame_quadratic_sphere_no_min` exhibits the continuous frame-type quadratic functional `F(y) = (1/2) ∑_{n=0}^∞ (1 + 1/(n + 1)) y_n²` on `lp (fun _ : ℕ ↦ ℝ) 2`, whose unit-sphere infimum is `1/2` yet no unit vector `y` satisfies `F(y) ≤ 1/2`.
     - Sharp amended identities using `sphereInf` are proved in `min_eq_sInf_pos_sphereInf` (under `ContinuousAt F 0 ∨ x₀ ≠ 0`), `min_eq_sInf_pos_sphereInf_of_continuous`, and `min_eq_sInf_nonneg_sphereInf` (over `r ≥ 0` without continuity).

3. **Unused quantifier variable in Corollary 3.3(a) (Section 3, line 691)**
   - **Source statement**: Corollary 3.3(a) quantifies over `"every u, w, f ∈ H"`, whereas `w` does not appear in equation (3.7).
   - **Formalized statement (`Papers/arxiv_2212_01102/ScalableCharacterization.lean`)**: `isScalableFrame_iff_forall_sandwich_ineq` quantifies over `u, f ∈ H`, omitting the unused variable `w`.

4. **Strong operator topology vs. uniform operator-norm convergence and dense union of ranges in Theorem 4.1 (Vigier's theorem) and Corollary 4.2 (Section 4.1, lines 783–799)**
   - **Source statement**: Line 788 defines strong convergence of a sequence of bounded operators `A_n : H → H` to `A` by `lim_{n → ∞} sup_{‖u‖ = 1} ‖A_n u - A u‖ = 0`. Corollary 4.2 repeats this uniform operator-norm formula (`lim_{n → ∞} sup_{‖u‖ = 1} ‖P_n u - u‖ = 0`) and assumes a literal union of ranges `⋃_{N=1}^∞ P_N(H) = H`.
   - **Note**: The condition `lim_{n → ∞} sup_{‖u‖ = 1} ‖A_n u - A u‖ = 0` is uniform operator-norm convergence (`‖A_n - A‖ → 0`), whereas strong operator topology convergence is pointwise convergence `lim_{n → ∞} ‖A_n u - A u‖ = 0` for every `u ∈ H`. Vigier's theorem and Corollary 4.2 hold in the strong operator topology, not in the operator-norm topology. In addition, a literal union of closed subspaces `⋃_{N=1}^∞ P_N(H) = H` collapses by the Baire category theorem to `P_N = I` eventually, whereas Section 5, Example 1 applies Corollary 4.2 to the finite-rank coordinate projections `Π_N` on `ℓ²(ℕ)`, whose ranges have a dense union rather than a literal union. Replacing the literal union with a dense union of ranges yields the intended strong convergence `P_N u → u`.
   - **Formalized counterexample & repair (`Papers/arxiv_2212_01102/InverseApproximation.lean`)**:
     - `exists_monotone_projection_not_norm_tendsto` proves that on `lp (fun _ : ℕ ↦ ℝ) 2`, the finite-rank orthogonal projections `coordProjL2 n` are self-adjoint, monotone increasing, bounded above by `I`, and converge strongly to `I`, yet `u = lp.single 2 n 1` satisfies `‖u‖ = 1` and `‖coordProjL2 n u - u‖ = 1` for every `n`.
     - Sharp amended statements in the strong operator topology are proved in `vigier_tendsto_of_monotone_bddAbove`, `vigier_tendsto_of_antitone_bddBelow`, and `starProjection_tendsto_id_of_iSup_range_eq_top` (for a dense union of ranges, along with the literal-union specialization `starProjection_tendsto_id_of_iUnion_range_eq_univ`).

5. **Matrix-entry and symbol-reuse slips in Section 5 (lines 874–875 and 982–990)**
   - **Diagonal entries in Section 5, Example 1 (lines 874–875)**: For Christensen's frame `f_1 = e_1`, `f_k = e_{k-1} + (1/k) e_k` (`k ≥ 2`) on `ℓ²(ℕ)`, line 875 writes `m_{j,j} = 1 + 1 / (j + 1)^2` and `m_{j,j+1} = m_{j+1,j} = 1 / (j + 1)`. While the off-diagonal formula `1 / (j + 1)` holds for every `j ≥ 1`, the true diagonal entries of the frame operator `S` are `m_{1,1} = 2` (receiving unit contributions from both `f_1` and `f_2`) and `m_{j,j} = 1 + 1 / j^2` for `j ≥ 2` (receiving `1 / j^2` from `f_j` and `1` from `f_{j+1}`).
     - **Formalized witness & exact entries (`Papers/arxiv_2212_01102/ChristensenExample.lean`)**: `christensen_diag_erratum` proves that `⟪S e_{j-1}, e_{j-1}⟫ ≠ 1 + 1 / (j + 1)^2` for every `j ≥ 1`, while `inner_christensenFrameCLM_single_zero`, `inner_christensenFrameCLM_single_succ_diag`, and `inner_christensenFrameCLM_single_offdiag` establish the exact tridiagonal entries.
   - **Symbol reuse `S` vs. `R` in Section 5.2 (lines 982–990)**: After defining the upper-triangular Gram–Schmidt change-of-basis matrix `A` from `{v_1, …, v_n}` to `{e_1, …, e_n}` (satisfying `S = A Aᵀ` in line 946), lines 982–990 print `S` instead of the upper-triangular factor `R` on the left-hand side of `S = D Q`.
     - **Formalized witness & exact factorization (`Papers/arxiv_2212_01102/MatrixFrameInversion.lean`)**: `exists_frameMatrix_ne_gsUpperFactor` constructs a 2-element frame on `EuclideanSpace ℝ (Fin 2)` whose frame matrix `M_S` is symmetric while `gsUpperFactor` is non-symmetric, and `frameMatrix_eq_gsUnit_mul_gsUpperFactor` establishes `M_S = E R Rᵀ Eᵀ` with `R = D(I + N)`.

## Source & Attribution

- **Title**: *Applications of Lax-Milgram theorem to problems in frame theory*
- **Author(s)**: Laura De Carli, Pierluigi Vellucci
- **Copyright**: Copyright © 2022 Laura De Carli, Pierluigi Vellucci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01102 (`arXiv:2212.01102v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

The formalization covers all compiled definitions, propositions, lemmas, theorems, corollaries, and worked examples of `main.tex` (Sections 1–5, lines 169–1005) over arbitrary real Hilbert spaces (without separability or countability restrictions where not intrinsic to `ℓ²(ℕ, ℝ)` or `ℝⁿ`):

1. **Frame preliminaries, projections, and scalability (Sections 1, 2.1, 2.2)**:
   - Unconditional frame reconstruction `x = ∑' j, ⟪x, S⁻¹ x_j⟫ x_j`, Parseval frame characterizations (`S = I` and `‖T^* x‖² = ‖x‖²`), finite-dimensional frame matrices `M_S = M_T M_Tᵀ`, positive definiteness, and positive diagonal entries.
   - Orthogonal projections of frames (`P(ℱ)` is an `(A, B)`-frame on `P(H)` with compressed frame operator `P S P`, Proposition 2.1) and coordinate projections `Π_k` on `ℓ²(ℕ, ℝ)` corresponding to leading principal submatrices.
   - Scalable (`IsScalableFrame`, `IsStrictlyScalableFrame`) and piecewise scalable (`IsPiecewiseScalableWith`, `IsPiecewiseScalableFrame`) frames, diagonal scaling operators `D_c`, the cross-term decomposition `S_{a,b} = P S_a P + (I - P) S_b (I - P) + (R + R^*)`, and the orthogonality/norm-squared characterization (Lemma 2.2), instantiated on the real Mercedes-Benz frame in `ℝ²`.

2. **Lax–Milgram, Stampacchia, and frame variational principles (Sections 2.3, 2.4, 3)**:
   - Continuity from one-sided bilinear bounds, Fréchet–Riesz representation, Lax–Milgram existence/uniqueness and symmetric Dirichlet energy minimization (Theorem 2.3), Stampacchia's variational inequality on nonempty closed convex sets (Theorem 2.4), compressed-operator `P A P` invertibility and subspace minimization for coercive operators (Corollary 2.3), and radial-sphere infimum decompositions (Lemma 2.4).
   - Specialization to the frame bilinear form `s(u, v) = ⟪S u, v⟫` and quadratic frame energy `J_f(u) = (1/2)⟪S u, u⟫ - ⟪f, u⟫ = (1/2)‖T^* u‖² - ⟪f, u⟫` (Theorem 2.5).
   - Frame-constant bounds `-(‖f‖² / (2 A)) ≤ inf_{u ∈ H} J_f(u) ≤ -(‖f‖² / (2 B))` and the variational characterization of Parseval frames (Theorem 3.1), energy-minimization characterizations of scalable and piecewise scalable frames (Corollary 3.2), and two-sided sandwich-inequality characterizations (Corollary 3.3).

3. **Inverse frame operator approximation via projections (Section 4.1)**:
   - Generalized Cauchy–Schwarz for positive self-adjoint operators and Vigier's theorem in the strong operator topology for monotone bounded sequences of self-adjoint operators (Theorem 4.1, Vigier's theorem), together with strong convergence of nested sequences of orthogonal projections with dense union of ranges (Corollary 4.2).
   - Céa's quasi-optimality estimate `‖v - v_N‖ ≤ (B / A) * inf_{y ∈ H_N} ‖v - y‖` (Lemma 4.3) and strong convergence `v_N = (P_N S P_N)⁻¹ P_N f → S⁻¹ f` and `⟪v_N, x_j⟫ → ⟪S⁻¹ f, x_j⟫` (Theorem 4.1, projected frame approximation).

4. **Matrix inversion and worked examples (Section 5)**:
   - General `ℓ²(ℕ, ℝ)` leading principal submatrix inverse convergence `M_N⁻¹ (Π_N f) → S⁻¹ f` (Section 5.1) and Christensen's frame `f_1 = e_1`, `f_k = e_{k-1} + (1/k) e_k` on `ℓ²(ℕ, ℝ)` with symmetric tridiagonal principal submatrices (Section 5, Example 1).
   - Factored Sherman–Morrison rank-one inverse formula (Lemma 5.2) and recursive symmetric bordered block-matrix inversion (Theorem 5.1) in Section 5.1.
   - Change-of-basis identities `S = A S_A Aᵀ` and `S⁻¹ = (A⁻¹)ᵀ A⁻¹`, linear independence of `n`-element frames in `ℝⁿ`, and Gram–Schmidt upper-triangular decomposition `V = E R`, `R = D(I + N)`, `Nⁿ = 0`, `R⁻¹ = (∑_{k=0}^{n-1} (-1)^k N^k) D⁻¹` in Section 5.2.

5. **Source discrepancies (`## Formalization Notes`)**:
   - Compiling counterexamples on `EuclideanSpace ℝ (Fin 2)` and `ℓ²(ℕ, ℝ)` and amended formulations are included for Corollary 2.3, Lemma 2.4, Corollary 3.3(a), Theorem 4.1 (Vigier's theorem), Corollary 4.2, Section 5 Example 1, and Section 5.2.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2212_01102.lean` | Umbrella | Re-exports all six formalization modules |
| `Papers/arxiv_2212_01102/FramePreliminaries.lean` | Sec. 1, 2.1, 2.2 | `frameCoeff`, `hasSum_frameCoeff_smul`, `isParsevalFrame_iff_frameCLM_eq_id`, `frameMatrix`, `isHilbertFrame_projectedFamily`, `coordProjL2`, `IsScalableFrame`, `IsPiecewiseScalableWith`, `isPiecewiseScalableWith_iff_ortho_and_norm_sq`, `realMercedesBenzFrame` |
| `Papers/arxiv_2212_01102/LaxMilgramStampacchia.lean` | Sec. 2.3 | `laxMilgram_existsUnique`, `laxMilgram_isLeast_dirichletEnergy`, `stampacchia_existsUnique`, `stampacchia_min_iff_vi`, `compressedOperatorEquiv`, `subspaceCompressedEquiv`, `sphereInf`, `min_eq_sInf_pos_sphereInf`, `min_eq_sInf_nonneg_sphereInf` |
| `Papers/arxiv_2212_01102/ScalableCharacterization.lean` | Sec. 2.4, 3 | `frameBilin`, `frameEnergy`, `laxMilgram_frame_existsUnique`, `compressedFrameEquiv`, `frameEnergy_min_bounds`, `isParsevalFrame_iff_forall_min_frameEnergy`, `isScalableFrame_iff_forall_isLeast_scaledEnergy`, `isPiecewiseScalableWith_iff_forall_isLeast_energy`, `isScalableFrame_iff_forall_sandwich_ineq`, `isPiecewiseScalableWith_iff_forall_sandwich_ineq` |
| `Papers/arxiv_2212_01102/InverseApproximation.lean` | Sec. 4.1 | `vigier_tendsto_of_monotone_bddAbove`, `vigier_tendsto_of_antitone_bddBelow`, `starProjection_tendsto_id_of_iSup_range_eq_top`, `projFrameApprox`, `cea_frame_error_le`, `projFrameApprox_tendsto`, `projFrameApprox_frameCoeff_tendsto` |
| `Papers/arxiv_2212_01102/MatrixFrameInversion.lean` | Sec. 5.1, 5.2 | `shermanMorrison_inv_factored`, `shermanMorrison_sub_rankOne_inv`, `symmBorderedMatrix_inv`, `symmSuccMatrix_inv`, `frameMatrix_eq_mul_transpose_of_orthonormal`, `gsUpperFactor_eq_diag_mul_one_add`, `gsStrictUpper_pow_eq_zero`, `one_add_gsStrictUpper_inv`, `frameMatrix_inv_eq_gsUnit_mul_gsUpperFactor` |
| `Papers/arxiv_2212_01102/ChristensenExample.lean` | Sec. 5, 5.1 | `leadingFrameSubmatrix`, `l2SubmatrixInvApprox`, `tendsto_l2SubmatrixInvApprox`, `christensenVec`, `isHilbertFrame_christensenVec`, `christensenSubmatrix`, `tendsto_l2SubmatrixInvApprox_christensenVec`, `christensen_diag_erratum` |

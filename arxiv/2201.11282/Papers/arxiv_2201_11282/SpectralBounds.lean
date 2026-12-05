module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Aslani, Davod Khojasteh Salkuyeh, "A
   block triangular preconditioner for a class of three-by-three block saddle point problems",
   arXiv:2201.11282 (v1), https://arxiv.org/abs/2201.11282. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral

/-!
# Spectral Bounds, Quadratic Root Criteria, and Parameter Selection for 3×3 Saddle-Point Systems

This module establishes the complex quadratic root modulus criterion, rectangular singular-value and
Gram-eigenvalue identities, Courant–Fischer complex Hermitian quadratic-form bounds, asymptotic and
explicit quadratic parameter selection, and the spectral-norm averaging heuristic from Section 2 of
Hamed Aslani and Davod Khojasteh Salkuyeh, *A block triangular preconditioner for a class of
three-by-three block saddle point problems* (`arXiv:2201.11282v1`), proved in Lean with standard
axioms.

## Main declarations

- **Quadratic root modulus criteria**:
  - `Papers.arxiv_2201_11282.isRoot_monicQuadratic_iff`,
    `Papers.arxiv_2201_11282.exists_monicQuadratic_roots`,
    `Papers.arxiv_2201_11282.forall_isRoot_monicQuadratic_norm_lt_one_iff`,
    `Papers.arxiv_2201_11282.monicQuadratic_roots_norm_lt_one_iff`: Jury–Schur–Cohn modulus
    criterion $|c| < 1 \land |b| < 1 + c$ for $z^2 - b z + c = 0$.
  - `Papers.arxiv_2201_11282.norm_lt_one_of_saddle_quadratic`: exact quadratic eigenvalue bound
    $|\lambda| < 1$ for $\lambda \ne 1$ satisfying $\lambda^2 - (b/a)\lambda + (c/a) = 0$ with $c =
    a - p_S$ and $b = 2a - p_C - p_S$, covering both $p_C > 0$ and the degenerate case $p_C = 0$.
- **Singular-value / Gram-eigenvalue bridges & complex Rayleigh bounds**:
  - `Papers.arxiv_2201_11282.isSymm_outerGram`, `Papers.arxiv_2201_11282.isSymm_innerGram`:
    symmetry of rectangular Gram matrices $M M^T$ and $M^T M$.
  - `Papers.arxiv_2201_11282.minSingularValue_transpose_pos_of_hasFullRowRank`,
    `Papers.arxiv_2201_11282.maxSingularValue_pos_of_hasFullRowRank`: strict positivity of
    $\sigma_{\min}(B^T)$ and $\sigma_{\max}(B)$ under full row rank.
  - `Papers.arxiv_2201_11282.sq_minSingularValue_transpose_eq_outerGram`,
    `Papers.arxiv_2201_11282.sq_maxSingularValue_eq_maxEigenvalue_innerGram`,
    `Papers.arxiv_2201_11282.sq_maxSingularValue_transpose_eq_maxEigenvalue_outerGram`: identities
    equating $\sigma_{\min}(B^T)^2 = \lambda_{\min}(B B^T)$, $\sigma_{\max}(C)^2 =
    \lambda_{\max}(C^T C)$, and $\sigma_{\max}(B^T)^2 = \lambda_{\max}(B B^T)$.
  - `Papers.arxiv_2201_11282.posDef_shiftedOuterGram`,
    `Papers.arxiv_2201_11282.minEigenvalue_shiftedOuterGram`,
    `Papers.arxiv_2201_11282.maxEigenvalue_inv_shiftedOuterGram`: shifted-Gram positive
    definiteness and extremal eigenvalue formulas $\lambda_{\max}((\alpha I + \beta C C^T)^{-1}) =
    (\alpha + \beta \sigma_{\min}(C^T)^2)^{-1}$.
  - `Papers.arxiv_2201_11282.complexQuadForm_conj_inv_shiftedOuterGram_le`,
    `Papers.arxiv_2201_11282.complexQuadForm_schurBlock_le`,
    `Papers.arxiv_2201_11282.le_complexQuadForm_shiftedOuterGram`,
    `Papers.arxiv_2201_11282.complexQuadForm_saddle_lt_four_mul`: Courant–Fischer complex
    quadratic-form bounds valid unconditionally for all $y \in \mathbb{C}^m$ (including $C y = 0$).
- **Asymptotic feasibility & quadratic parameter threshold $\tilde{\alpha}$**:
  - `Papers.arxiv_2201_11282.saddleParamP`, `Papers.arxiv_2201_11282.saddleParamPoly`,
    `Papers.arxiv_2201_11282.saddleParamDiscriminant`,
    `Papers.arxiv_2201_11282.saddleParamAlphaTilde` (with `_def` and `@[simp]` evaluation lemmas).
  - `Papers.arxiv_2201_11282.saddleParamPoly_zero_pos`,
    `Papers.arxiv_2201_11282.saddleParamDiscriminant_pos`,
    `Papers.arxiv_2201_11282.saddleParamAlphaTilde_pos`,
    `Papers.arxiv_2201_11282.saddleParamPoly_alphaTilde_eq_zero`,
    `Papers.arxiv_2201_11282.exists_neg_root_saddleParamPoly`,
    `Papers.arxiv_2201_11282.saddleParamPoly_lt_zero_iff_of_pos`,
    `Papers.arxiv_2201_11282.saddle_convergence_bound_of_alphaTilde_lt`,
    `Papers.arxiv_2201_11282.exists_alpha_saddle_convergence_bound`,
    `Papers.arxiv_2201_11282.exists_beta_saddle_convergence_bound`.
- **Norm-averaging parameter heuristic & concrete witnesses**:
  - `Papers.arxiv_2201_11282.averageBetaHeuristic`,
    `Papers.arxiv_2201_11282.averageBetaHeuristic_def`,
    `Papers.arxiv_2201_11282.averageBetaHeuristic_eq_mean`,
    `Papers.arxiv_2201_11282.averageBetaHeuristic_eq_maxSingularValue`,
    `Papers.arxiv_2201_11282.averageBetaHeuristic_pos`.
  - `Papers.arxiv_2201_11282.monicQuadratic_roots_benchmark`,
    `Papers.arxiv_2201_11282.exists_saddleParam_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.11282v1`), Section 2:
-  (lines 189–192): `Papers.arxiv_2201_11282.monicQuadratic_roots_norm_lt_one_iff`,
  `Papers.arxiv_2201_11282.forall_isRoot_monicQuadratic_norm_lt_one_iff`,
  `Papers.arxiv_2201_11282.exists_monicQuadratic_roots`.
-  quadratic & Rayleigh estimates (–, lines 227–256):
  `Papers.arxiv_2201_11282.norm_lt_one_of_saddle_quadratic`,
  `Papers.arxiv_2201_11282.sq_minSingularValue_transpose_eq_outerGram`,
  `Papers.arxiv_2201_11282.sq_maxSingularValue_eq_maxEigenvalue_innerGram`,
  `Papers.arxiv_2201_11282.sq_maxSingularValue_transpose_eq_maxEigenvalue_outerGram`,
  `Papers.arxiv_2201_11282.posDef_shiftedOuterGram`,
  `Papers.arxiv_2201_11282.minEigenvalue_shiftedOuterGram`,
  `Papers.arxiv_2201_11282.maxEigenvalue_inv_shiftedOuterGram`,
  `Papers.arxiv_2201_11282.complexQuadForm_conj_inv_shiftedOuterGram_le`,
  `Papers.arxiv_2201_11282.complexQuadForm_schurBlock_le`,
  `Papers.arxiv_2201_11282.le_complexQuadForm_shiftedOuterGram`,
  `Papers.arxiv_2201_11282.complexQuadForm_saddle_lt_four_mul`.
- Asymptotic feasibility & quadratic threshold `\tilde{\alpha}` (,
  –, lines 260–287):
  `Papers.arxiv_2201_11282.minSingularValue_transpose_pos_of_hasFullRowRank`,
  `Papers.arxiv_2201_11282.maxSingularValue_pos_of_hasFullRowRank`,
  `Papers.arxiv_2201_11282.exists_alpha_saddle_convergence_bound`,
  `Papers.arxiv_2201_11282.exists_beta_saddle_convergence_bound`,
  `Papers.arxiv_2201_11282.saddleParamP`, `Papers.arxiv_2201_11282.saddleParamPoly`,
  `Papers.arxiv_2201_11282.saddleParamDiscriminant`,
  `Papers.arxiv_2201_11282.saddleParamAlphaTilde`,
  `Papers.arxiv_2201_11282.saddleParamPoly_zero_pos`,
  `Papers.arxiv_2201_11282.saddleParamDiscriminant_pos`,
  `Papers.arxiv_2201_11282.saddleParamAlphaTilde_pos`,
  `Papers.arxiv_2201_11282.saddleParamPoly_alphaTilde_eq_zero`,
  `Papers.arxiv_2201_11282.exists_neg_root_saddleParamPoly`,
  `Papers.arxiv_2201_11282.saddleParamPoly_lt_zero_iff_of_pos`,
  `Papers.arxiv_2201_11282.saddle_convergence_bound_of_alphaTilde_lt`.
- Norm-averaging heuristic (, lines 306–317):
  `Papers.arxiv_2201_11282.averageBetaHeuristic`,
  `Papers.arxiv_2201_11282.averageBetaHeuristic_def`,
  `Papers.arxiv_2201_11282.averageBetaHeuristic_eq_mean`,
  `Papers.arxiv_2201_11282.averageBetaHeuristic_eq_maxSingularValue`,
  `Papers.arxiv_2201_11282.averageBetaHeuristic_pos`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2201_11282

/-! ### 1. Quadratic Root Modulus Criterion -/

section MonicQuadratic

open Polynomial

/-- Polynomial `IsRoot` characterization for `X ^ 2 - C (b : ℂ) * X + C (c : ℂ)`. -/
theorem isRoot_monicQuadratic_iff {b c : ℝ} {z : ℂ} :
    (X ^ 2 - C (b : ℂ) * X + C (c : ℂ)).IsRoot z ↔ z ^ 2 - (b : ℂ) * z + (c : ℂ) = 0 := by
  simp only [Polynomial.IsRoot.def, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]

/-- Every real-coefficient monic quadratic polynomial `X ^ 2 - C (b : ℂ) * X + C (c : ℂ)` factors
over `ℂ` into linear factors `(X - C z₁) * (X - C z₂)` whose roots `z₁, z₂` both satisfy `‖z‖ < 1`
if and only if `|c| < 1` and `|b| < 1 + c`. -/
theorem exists_monicQuadratic_roots (b c : ℝ) :
    ∃ z₁ z₂ : ℂ,
      X ^ 2 - C (b : ℂ) * X + C (c : ℂ) = (X - C z₁) * (X - C z₂) ∧
        ((‖z₁‖ < 1 ∧ ‖z₂‖ < 1) ↔ |c| < 1 ∧ |b| < 1 + c) := by
  rcases lt_or_ge (b ^ 2 - 4 * c) 0 with hΔ | hΔ
  · set s : ℝ := Real.sqrt (4 * c - b ^ 2)
    have hs_sq : s ^ 2 = 4 * c - b ^ 2 := Real.sq_sqrt (by linarith)
    have hc_pos : 0 < c := by nlinarith [sq_nonneg b]
    let z₁ : ℂ := ((b / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I
    let z₂ : ℂ := ((b / 2 : ℝ) : ℂ) - ((s / 2 : ℝ) : ℂ) * Complex.I
    have hz_add : z₁ + z₂ = (b : ℂ) := by
      dsimp only [z₁, z₂]; push_cast; ring
    have hz_mul : z₁ * z₂ = (c : ℂ) := by
      have hrc : (b / 2) ^ 2 + (s / 2) ^ 2 = c := by linear_combination hs_sq / 4
      calc z₁ * z₂
          = ((b / 2 : ℝ) : ℂ) ^ 2 - ((s / 2 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := by
              dsimp only [z₁, z₂]; ring
        _ = (((b / 2) ^ 2 + (s / 2) ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
        _ = (c : ℂ) := by rw [hrc]
    refine ⟨z₁, z₂, ?_, ?_⟩
    · rw [← hz_add, ← hz_mul]; simp only [map_add, map_mul]; ring
    · have hstar : star z₁ = z₂ := by
        simp only [z₁, z₂, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
          Complex.conj_I, mul_neg, ← sub_eq_add_neg]
      have hnorm_eq : ‖z₂‖ = ‖z₁‖ := by rw [← hstar, norm_star]
      have hnorm_sq : ‖z₁‖ ^ 2 = c := by
        calc ‖z₁‖ ^ 2 = ‖z₁‖ * ‖z₂‖ := by rw [sq, hnorm_eq]
          _ = ‖z₁ * z₂‖ := (norm_mul z₁ z₂).symm
          _ = |c| := by rw [hz_mul, Complex.norm_real, Real.norm_eq_abs]
          _ = c := abs_of_pos hc_pos
      have hb_auto : |b| < 1 + c := abs_lt.mpr
        ⟨by nlinarith [sq_nonneg (2 + b)], by nlinarith [sq_nonneg (2 - b)]⟩
      rw [hnorm_eq, and_self, ← sq_lt_sq₀ (norm_nonneg z₁) zero_le_one, one_pow, hnorm_sq,
        abs_of_pos hc_pos, and_iff_left hb_auto]
  · set s : ℝ := Real.sqrt (b ^ 2 - 4 * c)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hΔ
    let r₁ : ℝ := (b + s) / 2
    let r₂ : ℝ := (b - s) / 2
    have hr_add : r₁ + r₂ = b := by dsimp only [r₁, r₂]; ring
    have hr_mul : r₁ * r₂ = c := by dsimp only [r₁, r₂]; linear_combination -hs_sq / 4
    refine ⟨(r₁ : ℂ), (r₂ : ℂ), ?_, ?_⟩
    · rw [← hr_add, ← hr_mul]; push_cast; simp only [map_add, map_mul]; ring
    · simp only [Complex.norm_real, Real.norm_eq_abs]
      refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨hc, hb⟩ ↦ ?_⟩
      · obtain ⟨h₁_lo, h₁_hi⟩ := abs_lt.mp h₁
        obtain ⟨h₂_lo, h₂_hi⟩ := abs_lt.mp h₂
        refine ⟨?_, abs_lt.mpr ⟨?_, ?_⟩⟩
        · rw [← hr_mul, abs_mul]
          nlinarith [abs_nonneg r₁]
        · have hpos : 0 < (1 + r₁) * (1 + r₂) := mul_pos (by linarith) (by linarith)
          nlinarith
        · have hpos : 0 < (1 - r₁) * (1 - r₂) := mul_pos (by linarith) (by linarith)
          nlinarith
      · obtain ⟨hc_lo, hc_hi⟩ := abs_lt.mp hc
        obtain ⟨hb_lo, hb_hi⟩ := abs_lt.mp hb
        have hs_lt₁ : s < 2 - b := by
          have hsq : s ^ 2 < (2 - b) ^ 2 := by nlinarith
          nlinarith
        have hs_lt₂ : s < 2 + b := by
          have hsq : s ^ 2 < (2 + b) ^ 2 := by nlinarith
          nlinarith
        exact ⟨abs_lt.mpr ⟨by dsimp only [r₁]; linarith, by dsimp only [r₁]; linarith⟩,
          abs_lt.mpr ⟨by dsimp only [r₂]; linarith, by dsimp only [r₂]; linarith⟩⟩

/-- **Quadratic root modulus criterion**: for real coefficients `b, c : ℝ`, every complex root `z`
of `z ^ 2 - b * z + c = 0` has modulus strictly less than `1` if and only if `|c| < 1` and
`|b| < 1 + c`. -/
theorem monicQuadratic_roots_norm_lt_one_iff {b c : ℝ} :
    (∀ z : ℂ, z ^ 2 - (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ < 1) ↔ |c| < 1 ∧ |b| < 1 + c := by
  obtain ⟨z₁, z₂, hfac, hiff⟩ := exists_monicQuadratic_roots b c
  have hroot : ∀ z : ℂ, z ^ 2 - (b : ℂ) * z + (c : ℂ) = 0 ↔ z = z₁ ∨ z = z₂ := fun z ↦ by
    have heval := congr_arg (Polynomial.eval z) hfac
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C] at heval
    rw [heval, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rw [← hiff]
  exact ⟨fun h ↦ ⟨h z₁ ((hroot z₁).mpr (Or.inl rfl)), h z₂ ((hroot z₂).mpr (Or.inr rfl))⟩,
    fun ⟨h₁, h₂⟩ z hz ↦ ((hroot z).mp hz).elim (fun e ↦ e ▸ h₁) (fun e ↦ e ▸ h₂)⟩

/-- Polynomial `IsRoot` form of the quadratic root modulus criterion: every complex root of
`X ^ 2 - C (b : ℂ) * X + C (c : ℂ)` satisfies `‖z‖ < 1` if and only if `|c| < 1` and
`|b| < 1 + c`. -/
theorem forall_isRoot_monicQuadratic_norm_lt_one_iff {b c : ℝ} :
    (∀ z : ℂ, (X ^ 2 - C (b : ℂ) * X + C (c : ℂ)).IsRoot z → ‖z‖ < 1) ↔
      |c| < 1 ∧ |b| < 1 + c := by
  simp_rw [isRoot_monicQuadratic_iff]
  exact monicQuadratic_roots_norm_lt_one_iff

end MonicQuadratic

/-- Quadratic eigenvalue bound for saddle-point iterations: given `0 < a`, `0 < pS`, `0 ≤ pC`, and
`pC + 2 * pS < 4 * a`, let `c := a - pS` and `b := 2 * a - pC - pS`; any complex number `lam ≠ 1`
satisfying `lam ^ 2 - (b / a) * lam + (c / a) = 0` has `‖lam‖ < 1`. -/
theorem norm_lt_one_of_saddle_quadratic {a pS pC : ℝ} (ha : 0 < a) (hpS : 0 < pS)
    (hpC : 0 ≤ pC) (hsum : pC + 2 * pS < 4 * a) {lam : ℂ} (hlam_ne : lam ≠ 1)
    (hquad :
      let c := a - pS
      let b := 2 * a - pC - pS
      lam ^ 2 - ((b / a : ℝ) : ℂ) * lam + ((c / a : ℝ) : ℂ) = 0) :
    ‖lam‖ < 1 := by
  dsimp only at hquad
  set c : ℝ := a - pS
  set b : ℝ := 2 * a - pC - pS
  have hc_lt : |c / a| < 1 := by
    rw [abs_div, abs_of_pos ha, div_lt_one ha, abs_lt]
    exact ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩
  rcases hpC.eq_or_lt with hpC_zero | hpC_pos
  · have hb_eq : b / a = 1 + c / a := by
      subst hpC_zero
      dsimp only [b, c]
      field_simp [ha.ne']
      ring
    have hfac : (lam - 1) * (lam - ((c / a : ℝ) : ℂ)) = 0 := by
      have h1 : (lam - 1) * (lam - ((c / a : ℝ) : ℂ)) =
          lam ^ 2 - ((b / a : ℝ) : ℂ) * lam + ((c / a : ℝ) : ℂ) := by
        rw [hb_eq]; push_cast; ring
      rw [h1, hquad]
    rcases mul_eq_zero.mp hfac with h1 | hc_root
    · exact absurd (sub_eq_zero.mp h1) hlam_ne
    · rw [sub_eq_zero.mp hc_root, Complex.norm_real, Real.norm_eq_abs]
      exact hc_lt
  · refine monicQuadratic_roots_norm_lt_one_iff.mpr ⟨hc_lt, ?_⟩ lam hquad
    have h1 : 1 + c / a = (2 * a - pS) / a := by
      dsimp only [c]; field_simp [ha.ne']; ring
    rw [h1, abs_div, abs_of_pos ha, div_lt_div_iff_of_pos_right ha, abs_lt]
    exact ⟨by dsimp only [b]; linarith, by dsimp only [b]; linarith⟩

/-- Concrete positive and negative benchmark checks for
`Papers.arxiv_2201_11282.monicQuadratic_roots_norm_lt_one_iff`: `(b, c) = (1 / 2, 1 / 2)` has all
complex roots strictly inside the unit disk, whereas `(b, c) = (2, 1 / 2)` fails the modulus
criterion. -/
theorem monicQuadratic_roots_benchmark :
    (∀ z : ℂ, z ^ 2 - ((1 / 2 : ℝ) : ℂ) * z + ((1 / 2 : ℝ) : ℂ) = 0 → ‖z‖ < 1) ∧
      ¬ (∀ z : ℂ, z ^ 2 - ((2 : ℝ) : ℂ) * z + ((1 / 2 : ℝ) : ℂ) = 0 → ‖z‖ < 1) := by
  rw [monicQuadratic_roots_norm_lt_one_iff, monicQuadratic_roots_norm_lt_one_iff]
  exact ⟨⟨by norm_num, by norm_num⟩, fun ⟨_, hb⟩ ↦ by norm_num at hb⟩

/-! ### 2. Singular-Value / Gram-Eigenvalue Bridges and Complex Rayleigh Bounds -/

open Matrix PaperLib.Matrix

noncomputable abbrev _root_.Matrix.maxSingularValue := @PaperLib.Matrix.maxSingularValue

/-- For any rectangular real matrix `M : Matrix m n ℝ`, the outer Gram matrix `M * Mᵀ` is
symmetric. -/
theorem isSymm_outerGram {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    (M * Mᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

/-- For any rectangular real matrix `M : Matrix m n ℝ`, the inner Gram matrix `Mᵀ * M` is
symmetric. -/
theorem isSymm_innerGram {m n : Type*} [Fintype m] (M : Matrix m n ℝ) :
    (Mᵀ * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

/-- If `B : Matrix m n ℝ` has full row rank on a nonempty row index type `m`, then
`0 < (Bᵀ).minSingularValue`. -/
theorem minSingularValue_transpose_pos_of_hasFullRowRank {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [Nonempty m] {B : Matrix m n ℝ}
    (hB : B.HasFullRowRank) : 0 < (Bᵀ).minSingularValue := by
  rw [minSingularValue_pos_iff]
  refine ⟨‹Nonempty m›, fun x y hxy ↦ ?_⟩
  apply WithLp.ofLp_injective 2
  exact hB.transpose_mulVec_injective (congr_arg WithLp.ofLp hxy)

/-- If `B : Matrix m n ℝ` has full row rank on a nonempty row index type `m`, then
`0 < B.maxSingularValue`. -/
theorem maxSingularValue_pos_of_hasFullRowRank {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Nonempty m] {B : Matrix m n ℝ}
    (hB : B.HasFullRowRank) : 0 < B.maxSingularValue := by
  rw [maxSingularValue_pos_iff]
  intro h0
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨x, hx⟩ := hB.surjective_mulVec (fun _ ↦ (1 : ℝ))
  have hi := congr_fun hx i₀
  rw [h0, zero_mulVec, Pi.zero_apply] at hi
  exact zero_ne_one hi

private lemma dotProduct_transpose_mul_self {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (M : Matrix p q ℝ) (c : q → ℝ) :
    c ⬝ᵥ ((Mᵀ * M) *ᵥ c) = ‖M.toEuclideanLin (WithLp.toLp 2 c)‖ ^ 2 ∧
      c ⬝ᵥ c = ‖(WithLp.toLp 2 c : EuclideanSpace ℝ q)‖ ^ 2 := by
  have h1 : c ⬝ᵥ ((Mᵀ * M) *ᵥ c) = (M *ᵥ c) ⬝ᵥ (M *ᵥ c) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  refine ⟨?_, ?_⟩
  · rw [h1, EuclideanSpace.real_norm_sq_eq, Matrix.toLpLin_apply]
    simp only [dotProduct, sq]
  · rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, sq]

private lemma sq_minSingularValue_eq_minEigenvalue_innerGram {p q : Type*}
    [Fintype p] [Fintype q] [DecidableEq q] [Nonempty q] (M : Matrix p q ℝ) :
    M.minSingularValue ^ 2 = (isSymm_innerGram M).minEigenvalue := by
  refine le_antisymm ?_ ?_
  · refine (isSymm_innerGram M).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    obtain ⟨hMc, hc⟩ := dotProduct_transpose_mul_self M c
    rw [hMc, hc]
    exact M.sq_minSingularValue_mul_norm_sq_le (WithLp.toLp 2 c)
  · have hlt : Fintype.card q - 1 < Module.finrank ℝ (EuclideanSpace ℝ q) := by
      rw [finrank_euclideanSpace]
      exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ q)) := ⟨Fintype.card q - 1, hlt⟩
    let v : EuclideanSpace ℝ q := M.toEuclideanLin.rightSingularBasis idx
    have hv_norm : ‖v‖ = 1 := M.toEuclideanLin.rightSingularBasis.norm_eq_one idx
    have hMv_norm : ‖M.toEuclideanLin v‖ = M.minSingularValue := by
      simpa only [v, idx, minSingularValue_def] using
        M.toEuclideanLin.norm_apply_rightSingularBasis idx
    obtain ⟨hMv, hv⟩ := dotProduct_transpose_mul_self M v.ofLp
    have hle := (isSymm_innerGram M).minEigenvalue_mul_dotProduct_le v.ofLp
    rw [hMv, hv, WithLp.toLp_ofLp, hv_norm, hMv_norm, one_pow, mul_one] at hle
    exact hle

/-- The squared minimum singular value `(Bᵀ).minSingularValue ^ 2` equals the smallest eigenvalue
of the Gram matrix `B * Bᵀ`. -/
theorem sq_minSingularValue_transpose_eq_outerGram {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [Nonempty m] (B : Matrix m n ℝ) :
    (Bᵀ).minSingularValue ^ 2 = (isSymm_outerGram B).minEigenvalue :=
  sq_minSingularValue_eq_minEigenvalue_innerGram Bᵀ

/-- The squared maximum singular value `C.maxSingularValue ^ 2` equals the largest eigenvalue of
the Gram matrix `Cᵀ * C`. -/
theorem sq_maxSingularValue_eq_maxEigenvalue_innerGram {l m : Type*}
    [Fintype l] [Fintype m] [DecidableEq m] [Nonempty m] (C : Matrix l m ℝ) :
    C.maxSingularValue ^ 2 = (isSymm_innerGram C).maxEigenvalue := by
  refine le_antisymm ?_ ?_
  · have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ m) := by
      rw [finrank_euclideanSpace]; exact Fintype.card_pos
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ m)) := ⟨0, hpos⟩
    let v : EuclideanSpace ℝ m := C.toEuclideanLin.rightSingularBasis idx
    have hv_norm : ‖v‖ = 1 := C.toEuclideanLin.rightSingularBasis.norm_eq_one idx
    have hCv_norm : ‖C.toEuclideanLin v‖ = C.maxSingularValue := by
      simpa only [v, idx, maxSingularValue_def] using
        C.toEuclideanLin.norm_apply_rightSingularBasis idx
    obtain ⟨hCv, hv⟩ := dotProduct_transpose_mul_self C v.ofLp
    have hle := (isSymm_innerGram C).dotProduct_mulVec_le_maxEigenvalue_mul v.ofLp
    rw [hCv, hv, WithLp.toLp_ofLp, hv_norm, hCv_norm, one_pow, mul_one] at hle
    exact hle
  · refine (isSymm_innerGram C).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    obtain ⟨hCc, hc⟩ := dotProduct_transpose_mul_self C c
    rw [hCc, hc, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_toEuclideanLin_le_maxSingularValue C (WithLp.toLp 2 c)) 2

/-- The squared maximum singular value `(Bᵀ).maxSingularValue ^ 2` equals the largest eigenvalue of
the Gram matrix `B * Bᵀ`. -/
theorem sq_maxSingularValue_transpose_eq_maxEigenvalue_outerGram {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [Nonempty m] (B : Matrix m n ℝ) :
    (Bᵀ).maxSingularValue ^ 2 = (isSymm_outerGram B).maxEigenvalue :=
  sq_maxSingularValue_eq_maxEigenvalue_innerGram Bᵀ

private lemma posDef_real_maxEigenvalue_inv {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    hA.inv.isHermitian.isSymm.maxEigenvalue = (hA.isHermitian.isSymm.minEigenvalue)⁻¹ := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hmin_pos : 0 < hA.isHermitian.isSymm.minEigenvalue := hA.isSymm_minEigenvalue_pos
  have hmax_inv_pos : 0 < hA.inv.isHermitian.isSymm.maxEigenvalue := hA.inv.maxEigenvalue_pos
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw1, heig⟩ := hA.inv.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hw1; exact zero_ne_one hw1
    have hAw : A *ᵥ w = (hA.inv.isHermitian.isSymm.maxEigenvalue)⁻¹ • w := by
      have h1 := congr_arg (A *ᵥ ·) heig
      rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec, mulVec_smul] at h1
      have h2 := congr_arg ((hA.inv.isHermitian.isSymm.maxEigenvalue)⁻¹ • ·) h1.symm
      rwa [smul_smul, inv_mul_cancel₀ hmax_inv_pos.ne', one_smul] at h2
    have hge := (hA.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne hAw).1
    exact (le_inv_comm₀ hmin_pos hmax_inv_pos).mp hge
  · obtain ⟨v, hv1, heig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hv1; exact zero_ne_one hv1
    have hAinv_v : A⁻¹ *ᵥ v = (hA.isHermitian.isSymm.minEigenvalue)⁻¹ • v := by
      have h1 := congr_arg (A⁻¹ *ᵥ ·) heig
      rw [mulVec_mulVec, nonsing_inv_mul A hdet, one_mulVec, mulVec_smul] at h1
      have h2 := congr_arg ((hA.isHermitian.isSymm.minEigenvalue)⁻¹ • ·) h1.symm
      rwa [smul_smul, inv_mul_cancel₀ hmin_pos.ne', one_smul] at h2
    exact (hA.inv.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne hAinv_v).2

private lemma isSymm_smul_one_add_smul_outerGram {l m : Type*}
    [Fintype m] [DecidableEq l] (α β : ℝ) (C : Matrix l m ℝ) :
    (α • (1 : Matrix l l ℝ) + β • (C * Cᵀ)).IsSymm :=
  (isSymm_one.smul α).add ((isSymm_outerGram C).smul β)

private lemma minEigenvalue_isSymm_shiftedOuterGram {l m : Type*}
    [Fintype l] [Fintype m] [DecidableEq l] [Nonempty l] (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (C : Matrix l m ℝ) :
    (isSymm_smul_one_add_smul_outerGram α β C).minEigenvalue =
      α + β * (Cᵀ).minSingularValue ^ 2 := by
  rw [sq_minSingularValue_transpose_eq_outerGram]
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := (isSymm_outerGram C).exists_unit_eigenvector_minEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hv1; exact zero_ne_one hv1
    have heig' : (α • (1 : Matrix l l ℝ) + β • (C * Cᵀ)) *ᵥ v =
        (α + β * (isSymm_outerGram C).minEigenvalue) • v := by
      rw [add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, heig, smul_smul, add_smul]
    exact ((isSymm_smul_one_add_smul_outerGram α β C).eigenvalue_mem_Icc_of_mulVec_eq_smul
      hv_ne heig').1
  · refine (isSymm_smul_one_add_smul_outerGram α β C).le_minEigenvalue_of_forall_dotProduct_le
      fun c ↦ ?_
    rw [add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, add_mul, mul_assoc]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left ((isSymm_outerGram C).minEigenvalue_mul_dotProduct_le c) hβ) _

/-- For `0 < α` and `0 ≤ β`, the shifted Gram matrix `α • 1 + β • (C * Cᵀ)` is symmetric positive
definite. -/
theorem posDef_shiftedOuterGram {l m : Type*}
    [Finite l] [Fintype m] [DecidableEq l] {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (C : Matrix l m ℝ) : (α • (1 : Matrix l l ℝ) + β • (C * Cᵀ)).PosDef := by
  have := Fintype.ofFinite l
  have hCC : (C * Cᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose C
  exact (PosDef.one.smul hα).add_posSemidef (hCC.smul hβ)

/-- On a nonempty finite row index type `l`, the smallest eigenvalue of `α • 1 + β • (C * Cᵀ)`
(`0 < α`, `0 ≤ β`) equals `α + β * (Cᵀ).minSingularValue ^ 2`. -/
theorem minEigenvalue_shiftedOuterGram {l m : Type*}
    [Fintype l] [Fintype m] [DecidableEq l] [Nonempty l] {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (C : Matrix l m ℝ) :
    (posDef_shiftedOuterGram hα hβ C).isHermitian.isSymm.minEigenvalue =
      α + β * (Cᵀ).minSingularValue ^ 2 :=
  minEigenvalue_isSymm_shiftedOuterGram α hβ C

/-- On a nonempty finite row index type `l`, the largest eigenvalue of
`(α • 1 + β • (C * Cᵀ))⁻¹` (`0 < α`, `0 ≤ β`) equals `(α + β * (Cᵀ).minSingularValue ^ 2)⁻¹`. -/
theorem maxEigenvalue_inv_shiftedOuterGram {l m : Type*}
    [Fintype l] [Fintype m] [DecidableEq l] [Nonempty l] {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (C : Matrix l m ℝ) :
    (posDef_shiftedOuterGram hα hβ C).inv.isHermitian.isSymm.maxEigenvalue =
      (α + β * (Cᵀ).minSingularValue ^ 2)⁻¹ := by
  rw [posDef_real_maxEigenvalue_inv (posDef_shiftedOuterGram hα hβ C),
    minEigenvalue_shiftedOuterGram hα hβ C]

private lemma map_ofReal_mul_matrix {I J L : Type*} [Fintype J]
    (M : Matrix I J ℝ) (N : Matrix J L ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i l
  simp only [map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma conjTranspose_map_ofReal_eq {I J : Type*} (M : Matrix I J ℝ) :
    (M.map Complex.ofReal)ᴴ = Mᵀ.map Complex.ofReal := by
  ext i j
  simp only [conjTranspose_apply, transpose_apply, map_apply, Complex.star_def, Complex.conj_ofReal]

private lemma complexQuadForm_transpose_mul_mul {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (K : Matrix p p ℝ) (y : q → ℂ) :
    complexQuadForm (Mᵀ * K * M) y = complexQuadForm K ((M.map Complex.ofReal) *ᵥ y) := by
  rw [complexQuadForm_def, complexQuadForm_def]
  congr 1
  have hmap : (Mᵀ * K * M).map Complex.ofReal =
      (M.map Complex.ofReal)ᴴ * (K.map Complex.ofReal) * (M.map Complex.ofReal) := by
    rw [map_ofReal_mul_matrix, map_ofReal_mul_matrix, conjTranspose_map_ofReal_eq]
  rw [hmap, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

private lemma complexNormSq_map_ofReal_mulVec {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (y : q → ℂ) :
    complexNormSq ((M.map Complex.ofReal) *ᵥ y) = complexQuadForm (Mᵀ * M) y := by
  classical
  have h := complexQuadForm_transpose_mul_mul M (1 : Matrix p p ℝ) y
  rw [Matrix.mul_one, complexQuadForm_one] at h
  exact h.symm

/-- Courant–Fischer complex quadratic-form upper bound for `Cᵀ * (α • 1 + β • (C * Cᵀ))⁻¹ * C`,
valid for every `y : m → ℂ` (including when `C *ᵥ y = 0`). -/
theorem complexQuadForm_conj_inv_shiftedOuterGram_le {l m : Type*}
    [Fintype l] [Fintype m] [DecidableEq l] [DecidableEq m] [Nonempty l] [Nonempty m]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (C : Matrix l m ℝ) (y : m → ℂ) :
    complexQuadForm (Cᵀ * (α • (1 : Matrix l l ℝ) + β • (C * Cᵀ))⁻¹ * C) y ≤
      (C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2)) * complexNormSq y := by
  let hM := posDef_shiftedOuterGram hα hβ C
  rw [complexQuadForm_transpose_mul_mul]
  calc complexQuadForm (α • (1 : Matrix l l ℝ) + β • (C * Cᵀ))⁻¹ ((C.map Complex.ofReal) *ᵥ y)
      ≤ hM.inv.isHermitian.isSymm.maxEigenvalue *
          complexNormSq ((C.map Complex.ofReal) *ᵥ y) :=
        hM.inv.isHermitian.isSymm.complexQuadForm_le_maxEigenvalue_mul_complexNormSq _
    _ ≤ hM.inv.isHermitian.isSymm.maxEigenvalue *
          ((isSymm_innerGram C).maxEigenvalue * complexNormSq y) := by
        rw [complexNormSq_map_ofReal_mulVec]
        exact mul_le_mul_of_nonneg_left
          ((isSymm_innerGram C).complexQuadForm_le_maxEigenvalue_mul_complexNormSq y)
          hM.inv.maxEigenvalue_pos.le
    _ = (C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2)) * complexNormSq y := by
        rw [maxEigenvalue_inv_shiftedOuterGram hα hβ C,
          ← sq_maxSingularValue_eq_maxEigenvalue_innerGram C, div_eq_inv_mul, mul_assoc]

/-- Courant–Fischer complex quadratic-form upper bound for the Schur block `B * A⁻¹ * Bᵀ`,
valid for every `y : m → ℂ`. -/
theorem complexQuadForm_schurBlock_le {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (y : m → ℂ) :
    complexQuadForm (B * A⁻¹ * Bᵀ) y ≤
      ((Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue) * complexNormSq y := by
  change complexQuadForm ((Bᵀ)ᵀ * A⁻¹ * Bᵀ) y ≤ _
  rw [complexQuadForm_transpose_mul_mul]
  calc complexQuadForm A⁻¹ (((Bᵀ).map Complex.ofReal) *ᵥ y)
      ≤ hA.inv.isHermitian.isSymm.maxEigenvalue *
          complexNormSq (((Bᵀ).map Complex.ofReal) *ᵥ y) :=
        hA.inv.isHermitian.isSymm.complexQuadForm_le_maxEigenvalue_mul_complexNormSq _
    _ ≤ hA.inv.isHermitian.isSymm.maxEigenvalue *
          ((isSymm_outerGram B).maxEigenvalue * complexNormSq y) := by
        rw [complexNormSq_map_ofReal_mulVec]
        exact mul_le_mul_of_nonneg_left
          ((isSymm_outerGram B).complexQuadForm_le_maxEigenvalue_mul_complexNormSq y)
          hA.inv.maxEigenvalue_pos.le
    _ = ((Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue) * complexNormSq y := by
        rw [posDef_real_maxEigenvalue_inv hA,
          ← sq_maxSingularValue_transpose_eq_maxEigenvalue_outerGram B, div_eq_inv_mul, mul_assoc]

/-- Complex Rayleigh lower bound for `α • 1 + β • (B * Bᵀ)` when `0 ≤ β` and `m` is nonempty. -/
theorem le_complexQuadForm_shiftedOuterGram {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [Nonempty m]
    (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) (B : Matrix m n ℝ) (y : m → ℂ) :
    (α + β * (Bᵀ).minSingularValue ^ 2) * complexNormSq y ≤
      complexQuadForm (α • (1 : Matrix m m ℝ) + β • (B * Bᵀ)) y := by
  rw [← minEigenvalue_isSymm_shiftedOuterGram α hβ B]
  let hS := isSymm_smul_one_add_smul_outerGram α β B
  exact hS.minEigenvalue_mul_complexNormSq_le_complexQuadForm y

/-- Combined complex quadratic-form inequality `P_{α,β}(y) < 4 Q_{α,β}(y)` deduced from the
singular-value convergence bound for every nonzero `y : m → ℂ`. -/
theorem complexQuadForm_saddle_lt_four_mul {n m l : Type*}
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m] [DecidableEq l]
    [Nonempty n] [Nonempty m] [Nonempty l]
    {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hbound : C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2) +
      2 * (Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue <
        4 * (α + β * (Bᵀ).minSingularValue ^ 2))
    {y : m → ℂ} (hy : y ≠ 0) :
    complexQuadForm (Cᵀ * (α • (1 : Matrix l l ℝ) + β • (C * Cᵀ))⁻¹ * C) y +
      2 * complexQuadForm (B * A⁻¹ * Bᵀ) y <
        4 * complexQuadForm (α • (1 : Matrix m m ℝ) + β • (B * Bᵀ)) y := by
  have hy_pos : 0 < complexNormSq y := complexNormSq_pos_iff.mpr hy
  have h1 := complexQuadForm_conj_inv_shiftedOuterGram_le hα hβ C y
  have h2 := complexQuadForm_schurBlock_le hA B y
  have h3 := le_complexQuadForm_shiftedOuterGram α hβ B y
  have hmul := mul_lt_mul_of_pos_right hbound hy_pos
  calc complexQuadForm (Cᵀ * (α • (1 : Matrix l l ℝ) + β • (C * Cᵀ))⁻¹ * C) y +
        2 * complexQuadForm (B * A⁻¹ * Bᵀ) y
      ≤ (C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2)) * complexNormSq y +
          2 * (((Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue) *
            complexNormSq y) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 zero_le_two)
    _ = (C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2) +
          2 * (Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue) *
          complexNormSq y := by ring
    _ < 4 * (α + β * (Bᵀ).minSingularValue ^ 2) * complexNormSq y := hmul
    _ = 4 * ((α + β * (Bᵀ).minSingularValue ^ 2) * complexNormSq y) := by ring
    _ ≤ 4 * complexQuadForm (α • (1 : Matrix m m ℝ) + β • (B * Bᵀ)) y :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)

/-! ### 3. Asymptotic Feasibility and Quadratic Parameter Selection `\tilde{\alpha}` -/

section SaddleParameters

variable {n m l : Type*} [Fintype n] [Fintype m] [Fintype l] [DecidableEq m]

/-- Auxiliary parameter `P = 2 * σ_max(Bᵀ)^2 / λ_min(A)` in the saddle-point convergence bound. -/
noncomputable def saddleParamP {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) : ℝ :=
  2 * (Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue

/-- Definitional expansion of `Papers.arxiv_2201_11282.saddleParamP`. -/
theorem saddleParamP_def {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) :
    saddleParamP hA B = 2 * (Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue := by
  rfl

/-- On a nonempty primal index type `n`, `Papers.arxiv_2201_11282.saddleParamP hA B` is
nonnegative. -/
theorem saddleParamP_nonneg [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) : 0 ≤ saddleParamP hA B :=
  div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hA.isSymm_minEigenvalue_pos.le

section WithConstraintC

variable [DecidableEq l]

/-- Quadratic polynomial `q(α)` governing the sufficient parameter selection `α > α̃` when
`β ≥ α`. -/
noncomputable def saddleParamPoly {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) (α : ℝ) : ℝ :=
  -4 * (1 + (Bᵀ).minSingularValue ^ 2) * (1 + (Cᵀ).minSingularValue ^ 2) * α ^ 2 +
    saddleParamP hA B * (1 + (Cᵀ).minSingularValue ^ 2) * α +
    C.maxSingularValue ^ 2

/-- Definitional expansion of `Papers.arxiv_2201_11282.saddleParamPoly`. -/
theorem saddleParamPoly_def {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) (α : ℝ) :
    saddleParamPoly hA B C α =
      -4 * (1 + (Bᵀ).minSingularValue ^ 2) * (1 + (Cᵀ).minSingularValue ^ 2) * α ^ 2 +
        saddleParamP hA B * (1 + (Cᵀ).minSingularValue ^ 2) * α +
        C.maxSingularValue ^ 2 := by
  rfl

/-- Evaluating `Papers.arxiv_2201_11282.saddleParamPoly` at `α = 0` yields `C.maxSingularValue ^
2`. -/
@[simp, grind =]
theorem saddleParamPoly_zero {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) :
    saddleParamPoly hA B C 0 = C.maxSingularValue ^ 2 := by
  rw [saddleParamPoly_def]; ring

/-- Discriminant `Δ` of the quadratic parameter polynomial
`Papers.arxiv_2201_11282.saddleParamPoly`. -/
noncomputable def saddleParamDiscriminant {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) : ℝ :=
  saddleParamP hA B ^ 2 * (1 + (Cᵀ).minSingularValue ^ 2) ^ 2 +
    16 * (1 + (Bᵀ).minSingularValue ^ 2) * (1 + (Cᵀ).minSingularValue ^ 2) *
      C.maxSingularValue ^ 2

/-- Definitional expansion of `Papers.arxiv_2201_11282.saddleParamDiscriminant`. -/
theorem saddleParamDiscriminant_def {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) :
    saddleParamDiscriminant hA B C =
      saddleParamP hA B ^ 2 * (1 + (Cᵀ).minSingularValue ^ 2) ^ 2 +
        16 * (1 + (Bᵀ).minSingularValue ^ 2) * (1 + (Cᵀ).minSingularValue ^ 2) *
          C.maxSingularValue ^ 2 := by
  rfl

/-- Positive root `α̃` of the quadratic parameter polynomial
`Papers.arxiv_2201_11282.saddleParamPoly`. -/
noncomputable def saddleParamAlphaTilde {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) : ℝ :=
  (saddleParamP hA B * (1 + (Cᵀ).minSingularValue ^ 2) +
    Real.sqrt (saddleParamDiscriminant hA B C)) /
    (8 * (1 + (Bᵀ).minSingularValue ^ 2) * (1 + (Cᵀ).minSingularValue ^ 2))

/-- Definitional expansion of `Papers.arxiv_2201_11282.saddleParamAlphaTilde`. -/
theorem saddleParamAlphaTilde_def {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) :
    saddleParamAlphaTilde hA B C =
      (saddleParamP hA B * (1 + (Cᵀ).minSingularValue ^ 2) +
        Real.sqrt (saddleParamDiscriminant hA B C)) /
        (8 * (1 + (Bᵀ).minSingularValue ^ 2) * (1 + (Cᵀ).minSingularValue ^ 2)) := by
  rfl

private lemma saddleParamDiscriminant_nonneg {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) :
    0 ≤ saddleParamDiscriminant hA B C := by
  rw [saddleParamDiscriminant_def]
  positivity

private lemma saddleParamPoly_factorization {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) (α : ℝ) :
    let uB := 1 + (Bᵀ).minSingularValue ^ 2
    let uC := 1 + (Cᵀ).minSingularValue ^ 2
    let α_neg := (saddleParamP hA B * uC - Real.sqrt (saddleParamDiscriminant hA B C)) /
      (8 * uB * uC)
    saddleParamPoly hA B C α =
      -4 * uB * uC * (α - saddleParamAlphaTilde hA B C) * (α - α_neg) := by
  dsimp only
  set uB : ℝ := 1 + (Bᵀ).minSingularValue ^ 2
  set uC : ℝ := 1 + (Cᵀ).minSingularValue ^ 2
  set P : ℝ := saddleParamP hA B
  set s : ℝ := Real.sqrt (saddleParamDiscriminant hA B C)
  have huB : uB ≠ 0 := by positivity
  have huC : uC ≠ 0 := by positivity
  have hs_sq : s ^ 2 = P ^ 2 * uC ^ 2 + 16 * uB * uC * C.maxSingularValue ^ 2 := by
    dsimp only [s, P, uB, uC]
    rw [Real.sq_sqrt (saddleParamDiscriminant_nonneg hA B C), saddleParamDiscriminant_def]
  rw [saddleParamPoly_def, saddleParamAlphaTilde_def]
  calc -4 * uB * uC * α ^ 2 + P * uC * α + C.maxSingularValue ^ 2
      = -4 * uB * uC * α ^ 2 + P * uC * α +
          (s ^ 2 - P ^ 2 * uC ^ 2) / (16 * uB * uC) := by
        rw [hs_sq]; field_simp [huB, huC]; ring
    _ = -4 * uB * uC * (α - (P * uC + s) / (8 * uB * uC)) *
          (α - (P * uC - s) / (8 * uB * uC)) := by
        field_simp [huB, huC]; ring

/-- If `C` has full row rank on a nonempty row index type `l`, then `q(0) = σ_max(C)^2 > 0`. -/
theorem saddleParamPoly_zero_pos [Nonempty l] {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) {C : Matrix l m ℝ} (hC : C.HasFullRowRank) :
    0 < saddleParamPoly hA B C 0 := by
  rw [saddleParamPoly_zero]
  exact pow_pos (maxSingularValue_pos_of_hasFullRowRank hC) 2

/-- If `C` has full row rank on a nonempty row index type `l`, the discriminant
`saddleParamDiscriminant hA B C` is strictly positive. -/
theorem saddleParamDiscriminant_pos [Nonempty l] {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) {C : Matrix l m ℝ} (hC : C.HasFullRowRank) :
    0 < saddleParamDiscriminant hA B C := by
  rw [saddleParamDiscriminant_def]
  have hC_pos : 0 < C.maxSingularValue ^ 2 := pow_pos (maxSingularValue_pos_of_hasFullRowRank hC) 2
  positivity

/-- Under `[Nonempty n] [Nonempty l]` and full row rank of `C`, the threshold
`saddleParamAlphaTilde hA B C` is strictly positive. -/
theorem saddleParamAlphaTilde_pos [Nonempty n] [Nonempty l] {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) {C : Matrix l m ℝ} (hC : C.HasFullRowRank) :
    0 < saddleParamAlphaTilde hA B C := by
  rw [saddleParamAlphaTilde_def]
  have hP : 0 ≤ saddleParamP hA B := saddleParamP_nonneg hA B
  have hΔ : 0 < Real.sqrt (saddleParamDiscriminant hA B C) :=
    Real.sqrt_pos.mpr (saddleParamDiscriminant_pos hA B hC)
  positivity

/-- `saddleParamAlphaTilde hA B C` is a root of `saddleParamPoly hA B C`. -/
theorem saddleParamPoly_alphaTilde_eq_zero {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) :
    saddleParamPoly hA B C (saddleParamAlphaTilde hA B C) = 0 := by
  rw [saddleParamPoly_factorization hA B C (saddleParamAlphaTilde hA B C), sub_self, mul_zero,
     zero_mul]

/-- If `C` has full row rank on a nonempty row index type `l`, then `saddleParamPoly hA B C` also
admits a strictly negative real root. -/
theorem exists_neg_root_saddleParamPoly [Nonempty l] {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) {C : Matrix l m ℝ} (hC : C.HasFullRowRank) :
    ∃ α_neg < 0, saddleParamPoly hA B C α_neg = 0 := by
  let uB := 1 + (Bᵀ).minSingularValue ^ 2
  let uC := 1 + (Cᵀ).minSingularValue ^ 2
  let α_neg := (saddleParamP hA B * uC - Real.sqrt (saddleParamDiscriminant hA B C)) /
    (8 * uB * uC)
  refine ⟨α_neg, ?_, ?_⟩
  · have hC_pos : 0 < C.maxSingularValue ^ 2 :=
      pow_pos (maxSingularValue_pos_of_hasFullRowRank hC) 2
    have hlt_sq : (saddleParamP hA B * uC) ^ 2 < saddleParamDiscriminant hA B C := by
      rw [saddleParamDiscriminant_def]
      have hterm : 0 < 16 * uB * uC * C.maxSingularValue ^ 2 := by positivity
      linarith [show (saddleParamP hA B * uC) ^ 2 = saddleParamP hA B ^ 2 * uC ^ 2 by ring]
    have hlt_sqrt : saddleParamP hA B * uC < Real.sqrt (saddleParamDiscriminant hA B C) := by
      calc saddleParamP hA B * uC
          ≤ |saddleParamP hA B * uC| := le_abs_self _
        _ = Real.sqrt ((saddleParamP hA B * uC) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ < Real.sqrt (saddleParamDiscriminant hA B C) :=
            Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlt_sqrt) (by positivity)
  · have hfac := saddleParamPoly_factorization hA B C α_neg
    dsimp only at hfac
    rw [hfac, sub_self, mul_zero]

/-- For `0 < α`, `saddleParamPoly hA B C α < 0` holds if and only if
`saddleParamAlphaTilde hA B C < α`. -/
theorem saddleParamPoly_lt_zero_iff_of_pos {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) {α : ℝ} (hα : 0 < α) :
    saddleParamPoly hA B C α < 0 ↔ saddleParamAlphaTilde hA B C < α := by
  let uB := 1 + (Bᵀ).minSingularValue ^ 2
  let uC := 1 + (Cᵀ).minSingularValue ^ 2
  let α_neg := (saddleParamP hA B * uC - Real.sqrt (saddleParamDiscriminant hA B C)) /
    (8 * uB * uC)
  have hle_sq : (saddleParamP hA B * uC) ^ 2 ≤ saddleParamDiscriminant hA B C := by
    rw [saddleParamDiscriminant_def]
    have hterm : 0 ≤ 16 * uB * uC * C.maxSingularValue ^ 2 := by positivity
    linarith [show (saddleParamP hA B * uC) ^ 2 = saddleParamP hA B ^ 2 * uC ^ 2 by ring]
  have hle_sqrt : saddleParamP hA B * uC ≤ Real.sqrt (saddleParamDiscriminant hA B C) := by
    calc saddleParamP hA B * uC
        ≤ |saddleParamP hA B * uC| := le_abs_self _
      _ = Real.sqrt ((saddleParamP hA B * uC) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (saddleParamDiscriminant hA B C) := Real.sqrt_le_sqrt hle_sq
  have hα_neg_nonpos : α_neg ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_sqrt) (by positivity)
  have hfac_pos : 0 < 4 * uB * uC * (α - α_neg) :=
    mul_pos (by positivity) (by linarith)
  have hpoly : saddleParamPoly hA B C α =
      -(4 * uB * uC * (α - α_neg)) * (α - saddleParamAlphaTilde hA B C) := by
    have hf := saddleParamPoly_factorization hA B C α
    dsimp only at hf
    rw [hf]; ring
  rw [hpoly, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left hfac_pos, sub_pos]

/-- **Quadratic parameter selection (`α > α̃`, `β ≥ α`)**: if `saddleParamAlphaTilde hA B C < α`
and `α ≤ β` (under `[Nonempty n] [Nonempty l]` and `hC : C.HasFullRowRank`), then `0 < α`,
`0 < β`, `saddleParamPoly hA B C α < 0`, the intermediate bound
`σ_max(C)^2 / (α (1 + σ_min(Cᵀ)^2)) + P < 4 α (1 + σ_min(Bᵀ)^2)` holds, and the convergence
assumption holds for `(α, β)`. -/
theorem saddle_convergence_bound_of_alphaTilde_lt [Nonempty n] [Nonempty l]
    {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) {C : Matrix l m ℝ}
    (hC : C.HasFullRowRank) {α β : ℝ}
    (hα_gt : saddleParamAlphaTilde hA B C < α) (hαβ : α ≤ β) :
    0 < α ∧ 0 < β ∧ saddleParamPoly hA B C α < 0 ∧
      C.maxSingularValue ^ 2 / (α * (1 + (Cᵀ).minSingularValue ^ 2)) + saddleParamP hA B <
        4 * α * (1 + (Bᵀ).minSingularValue ^ 2) ∧
      C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2) +
        2 * (Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue <
          4 * (α + β * (Bᵀ).minSingularValue ^ 2) := by
  have hα_pos : 0 < α := (saddleParamAlphaTilde_pos hA B hC).trans hα_gt
  have hβ_pos : 0 < β := hα_pos.trans_le hαβ
  have hq_neg : saddleParamPoly hA B C α < 0 :=
    (saddleParamPoly_lt_zero_iff_of_pos hA B C hα_pos).mpr hα_gt
  set uB : ℝ := 1 + (Bᵀ).minSingularValue ^ 2
  set uC : ℝ := 1 + (Cᵀ).minSingularValue ^ 2
  have huC_pos : 0 < α * uC := by positivity
  have heq34 : C.maxSingularValue ^ 2 / (α * uC) + saddleParamP hA B < 4 * α * uB := by
    rw [div_add' _ _ _ huC_pos.ne', div_lt_iff₀ huC_pos]
    have hq' := hq_neg
    rw [saddleParamPoly_def] at hq'
    linarith [show 4 * α * uB * (α * uC) = 4 * uB * uC * α ^ 2 by ring,
      show saddleParamP hA B * (α * uC) = saddleParamP hA B * uC * α by ring]
  have hden_le : α * uC ≤ α + β * (Cᵀ).minSingularValue ^ 2 := by
    have hmul : α * (Cᵀ).minSingularValue ^ 2 ≤ β * (Cᵀ).minSingularValue ^ 2 :=
      mul_le_mul_of_nonneg_right hαβ (sq_nonneg _)
    dsimp only [uC]; linarith
  have hdiv_le : C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2) ≤
      C.maxSingularValue ^ 2 / (α * uC) :=
    div_le_div_of_nonneg_left (sq_nonneg _) huC_pos hden_le
  have hrhs_le : 4 * α * uB ≤ 4 * (α + β * (Bᵀ).minSingularValue ^ 2) := by
    have hmul : α * (Bᵀ).minSingularValue ^ 2 ≤ β * (Bᵀ).minSingularValue ^ 2 :=
      mul_le_mul_of_nonneg_right hαβ (sq_nonneg _)
    dsimp only [uB]; linarith
  have hassump : C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2) +
      2 * (Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue <
        4 * (α + β * (Bᵀ).minSingularValue ^ 2) := by
    rw [← saddleParamP_def hA B]
    exact (add_le_add_left hdiv_le _).trans_lt (heq34.trans_le hrhs_le)
  exact ⟨hα_pos, hβ_pos, hq_neg, heq34, hassump⟩

/-- **Asymptotic feasibility in `α`**: for any fixed `β > 0`, there exists `α₀ > 0` such that the
singular-value convergence inequality holds for every `α ≥ α₀`. -/
theorem exists_alpha_saddle_convergence_bound {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ α₀ > 0, ∀ α ≥ α₀,
      C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2) +
        2 * (Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue <
          4 * (α + β * (Bᵀ).minSingularValue ^ 2) := by
  let K : ℝ := C.maxSingularValue ^ 2 + saddleParamP hA B
  let α₀ : ℝ := max 1 ((K + 1) / 4)
  refine ⟨α₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun α hα ↦ ?_⟩
  have hα_ge_one : 1 ≤ α := (le_max_left _ _).trans hα
  have hα_ge_K : (K + 1) / 4 ≤ α := (le_max_right _ _).trans hα
  have h4α : K + 1 ≤ 4 * α := by
    have hmul := (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hα_ge_K
    linarith
  have hβC_nn : 0 ≤ β * (Cᵀ).minSingularValue ^ 2 := mul_nonneg hβ.le (sq_nonneg _)
  have hβB_nn : 0 ≤ β * (Bᵀ).minSingularValue ^ 2 := mul_nonneg hβ.le (sq_nonneg _)
  have hdiv_le : C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2) ≤
      C.maxSingularValue ^ 2 := by
    have h1 : 1 ≤ α + β * (Cᵀ).minSingularValue ^ 2 := by linarith
    simpa only [div_one] using
      div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one h1
  rw [← saddleParamP_def hA B]
  calc C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2) + saddleParamP hA B
      ≤ K := add_le_add_left hdiv_le _
    _ < K + 1 := lt_add_one K
    _ ≤ 4 * α := h4α
    _ ≤ 4 * (α + β * (Bᵀ).minSingularValue ^ 2) := by linarith

/-- **Asymptotic feasibility in `β`**: when `B` has full row rank on a nonempty row index type `m`,
for any fixed `α > 0` there exists `β₀ > 0` such that the singular-value convergence inequality
holds for every `β ≥ β₀`. -/
theorem exists_beta_saddle_convergence_bound [Nonempty m] {A : Matrix n n ℝ} (hA : A.PosDef)
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) (C : Matrix l m ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ β₀ > 0, ∀ β ≥ β₀,
      C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2) +
        2 * (Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue <
          4 * (α + β * (Bᵀ).minSingularValue ^ 2) := by
  have hσB : 0 < (Bᵀ).minSingularValue ^ 2 :=
    pow_pos (minSingularValue_transpose_pos_of_hasFullRowRank hB) 2
  let K : ℝ := C.maxSingularValue ^ 2 / α + saddleParamP hA B
  let β₀ : ℝ := max 1 ((K + 1) / (4 * (Bᵀ).minSingularValue ^ 2))
  refine ⟨β₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun β hβ ↦ ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hβ)
  have hβ_ge_K : (K + 1) / (4 * (Bᵀ).minSingularValue ^ 2) ≤ β := (le_max_right _ _).trans hβ
  have h4β : K + 1 ≤ 4 * (β * (Bᵀ).minSingularValue ^ 2) := by
    have hmul := (div_le_iff₀ (by positivity : 0 < 4 * (Bᵀ).minSingularValue ^ 2)).mp hβ_ge_K
    linarith
  have hdiv_le : C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2) ≤
      C.maxSingularValue ^ 2 / α :=
    div_le_div_of_nonneg_left (sq_nonneg _) hα
      (le_add_of_nonneg_right (mul_nonneg hβ_pos.le (sq_nonneg _)))
  rw [← saddleParamP_def hA B]
  calc C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2) + saddleParamP hA B
      ≤ K := add_le_add_left hdiv_le _
    _ < K + 1 := lt_add_one K
    _ ≤ 4 * (β * (Bᵀ).minSingularValue ^ 2) := h4β
    _ < 4 * (α + β * (Bᵀ).minSingularValue ^ 2) := by linarith

end WithConstraintC

end SaddleParameters

/-! ### 4. Norm-Averaging Parameter Heuristic -/

section AverageBetaHeuristic

open scoped Matrix.Norms.L2Operator

variable {n m l : Type*} [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m]

/-- Practical parameter choice `β = (α / 2) * (1 / ‖C‖₂² + 1 / ‖B‖₂²)` averaging the two subsystem
spectral-norm scalings `α / ‖C‖₂²` and `α / ‖B‖₂²`. -/
noncomputable def averageBetaHeuristic (B : Matrix m n ℝ) (C : Matrix l m ℝ) (α : ℝ) : ℝ :=
  (α / 2) * (1 / ‖C‖ ^ 2 + 1 / ‖B‖ ^ 2)

/-- Definitional expansion of `Papers.arxiv_2201_11282.averageBetaHeuristic`. -/
theorem averageBetaHeuristic_def (B : Matrix m n ℝ) (C : Matrix l m ℝ) (α : ℝ) :
    averageBetaHeuristic B C α = (α / 2) * (1 / ‖C‖ ^ 2 + 1 / ‖B‖ ^ 2) := by
  rfl

/-- `Papers.arxiv_2201_11282.averageBetaHeuristic B C α` equals the arithmetic mean of `α * (1 /
‖C‖₂²)` and `α * (1 / ‖B‖₂²)`. -/
theorem averageBetaHeuristic_eq_mean (B : Matrix m n ℝ) (C : Matrix l m ℝ) (α : ℝ) :
    averageBetaHeuristic B C α = (α * (1 / ‖C‖ ^ 2) + α * (1 / ‖B‖ ^ 2)) / 2 := by
  rw [averageBetaHeuristic_def]; ring

/-- Representation of `Papers.arxiv_2201_11282.averageBetaHeuristic` in terms of
`Matrix.maxSingularValue`. -/
theorem averageBetaHeuristic_eq_maxSingularValue (B : Matrix m n ℝ) (C : Matrix l m ℝ) (α : ℝ) :
    averageBetaHeuristic B C α =
      (α / 2) * (1 / C.maxSingularValue ^ 2 + 1 / B.maxSingularValue ^ 2) := by
  rw [averageBetaHeuristic_def, ← maxSingularValue_eq_l2OpNorm C,
    ← maxSingularValue_eq_l2OpNorm B]

/-- When `B` and `C` have full row rank on nonempty row index types `m` and `l` and `0 < α`,
`Papers.arxiv_2201_11282.averageBetaHeuristic B C α` is strictly positive. -/
theorem averageBetaHeuristic_pos [Nonempty m] [Nonempty l]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) {C : Matrix l m ℝ} (hC : C.HasFullRowRank)
    {α : ℝ} (hα : 0 < α) :
    0 < averageBetaHeuristic B C α := by
  rw [averageBetaHeuristic_eq_maxSingularValue]
  have hB_pos : 0 < B.maxSingularValue ^ 2 := pow_pos (maxSingularValue_pos_of_hasFullRowRank hB) 2
  have hC_pos : 0 < C.maxSingularValue ^ 2 := pow_pos (maxSingularValue_pos_of_hasFullRowRank hC) 2
  positivity

end AverageBetaHeuristic

/-! ### 5. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete `Fin 2` / `Fin 1` / `Fin 1` witness instantiating `A.PosDef`, `B.HasFullRowRank`,
`C.HasFullRowRank`, `saddleParamAlphaTilde`, `saddle_convergence_bound_of_alphaTilde_lt`, and
`averageBetaHeuristic`. -/
theorem exists_saddleParam_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ) (hA : A.PosDef),
      B.HasFullRowRank ∧ C.HasFullRowRank ∧
        0 < saddleParamAlphaTilde hA B C ∧
        saddleParamPoly hA B C (saddleParamAlphaTilde hA B C + 1) < 0 ∧
        0 < averageBetaHeuristic B C (saddleParamAlphaTilde hA B C + 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hA : A.PosDef := PosDef.one
  have hB : B.HasFullRowRank := hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨![y 0, 0], by
    ext i; fin_cases i
    simp only [B, mulVec, dotProduct, Fin.sum_univ_two, of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, cons_val_zero, cons_val_one, one_mul, mul_zero, add_zero]
    rfl⟩
  have hC : C.HasFullRowRank := hasFullRowRank_iff_surjective_mulVec.mpr fun z ↦ ⟨z, by
    change (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ z = z
    rw [one_mulVec]⟩
  have hα_pos : 0 < saddleParamAlphaTilde hA B C := saddleParamAlphaTilde_pos hA B hC
  let α : ℝ := saddleParamAlphaTilde hA B C + 1
  have hconv := saddle_convergence_bound_of_alphaTilde_lt hA B hC (α := α) (β := α)
    (by dsimp only [α]; linarith) le_rfl
  exact ⟨A, B, C, hA, hB, hC, hα_pos, hconv.2.2.1,
    averageBetaHeuristic_pos hB hC hconv.1⟩

end Witness

end Papers.arxiv_2201_11282

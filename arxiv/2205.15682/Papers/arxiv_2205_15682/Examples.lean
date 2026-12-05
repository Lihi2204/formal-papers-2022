module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilbert Groenewald, Dawie Janse van
   Rensburg, Andre Ran, Madelein van Straaten, Frieda Theron, "Solutions of the matrix equation
   $p(X)=A$, with polynomial function $p(\lambda)$ over field extensions of $\mathbb{Q}$",
   arXiv:2205.15682, https://arxiv.org/abs/2205.15682. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15682.NonderogatorySolver

/-!
# Special Case $X^\ell = A$ and Worked Examples (Sections 1, 8, and 9)

This module formalizes the worked examples and special-case analyses of Groenewald, Janse van
Rensburg, Ran, Theron, and van Straaten (`arXiv:2205.15682v1`):

- **Section 1 Example (`example_intro_sqrt_jordan`, lines 98–99)**: $A = \begin{bmatrix} 4 & 1
\\ 0 & 4 \end{bmatrix}$ and $p(\lambda) = \lambda^2$ over $\mathbb{Q}$, showing that the
  only upper-triangular Toeplitz rational square roots are $\pm \begin{bmatrix} 2 & 1/4 \\ 0 & 2
  \end{bmatrix}$.
- **Section 8 (, lines 1003–1018)**: Special case $p(\lambda) = \lambda^\ell$:
  - $\ell = 2$ unique Sylvester solvability (`special_case_sqrt_unique_of_disjoint_spectrum`) when
    `X₁` and `-X₁` share no eigenvalues (`X₁ * X₂ + X₂ * X₁ = I_k`);
  - Failure of the second step for nonderogatory $A = J_2(0)$
  (`special_case_sqrt_J2_zero_unsolvable`);
  - Derogatory $A = J_2(0) \oplus (0)$ having $J_3(0)$ as a square root that is not block-diagonal
    (`special_case_sqrt_J2_oplus_zero_derogatory`);
  - General $\ell > 2$ eigenvalue condition $\sum_{i=0}^{\ell-1} \mu_1^i \mu_2^{\ell-1-i} \ne 0$
    (`special_case_lth_root_eigenvalue_condition`).
- **Section 9 (, lines 1020–1340)**:
  - **Example 1 (`example1_rational_sqrt_6x6`)**: $6 \times 6$ companion matrix with
    $p_A(\lambda) = (\lambda^2 + 4)^3$, similarity $T^{-1} A T = B = \mathrm{diag}(A_1, A_1,
    A_1) + N$,
    Drazin blocks $X_1 = \pm \begin{bmatrix} 1 & 1/2 \\ -2 & 1 \end{bmatrix}$, Toeplitz blocks
    $X_2, X_3$, and final rational square root $X = T Z T^{-1}$ with $X^2 = A$.
  - **Example 2 (`example2_rational_cbrt_4x4`)**: $4 \times 4$ real Jordan matrix with
    $p(\lambda) = \lambda^3$, companion-Jordan reduction $T A T^{-1} = B$, Drazin cube root
    $X_1 = \begin{bmatrix} 2 & 1/2 \\ -4 & 0 \end{bmatrix}$, Toeplitz block $X_2$, and rational
    cube root $X = T^{-1} Y T$ with $X^3 = A$.
  - **Example 3 (`example3_rational_cubic_6x6`)**: $6 \times 6$ companion matrix with
    $p_A(\lambda) = (\lambda^3 + 2)^2$ and $p(\lambda) = \lambda^3 - 4\lambda^2 + 1$, similarity
    $T^{-1} A T = B$, Drazin block $X_1$, Toeplitz block $X_2$, and rational solution $X = T Y
    T^{-1}$
    with $X^3 - 4 X^2 + I_6 = A$.
  - **Example 4 (`example4_jordan_5x5_cubic`)**: $5 \times 5$ Jordan block $J_5(3)$ and
    $p(\lambda) = \lambda^3 - 4\lambda^2 + 5\lambda + 1$, showing $p(1) = p(2) = 3$, $p'(1) = 0$
    (where $X_1 = 1$ fails `IsUnit (kronDivDiffMat p X_1)` and admits no Toeplitz lift), whereas
    $p'(2) = 1 \ne 0$ yields the unique upper-triangular Toeplitz rational solution with first row
    $[2, 1, -2, 7, -30]$.

## Main declarations

- `example_intro_sqrt_jordan`: Section 1 worked example.
- `special_case_sqrt_unique_of_disjoint_spectrum`, `special_case_sqrt_J2_zero_unsolvable`,
  `special_case_sqrt_J2_oplus_zero_derogatory`, `special_case_lth_root_eigenvalue_condition`:
  Section 8 results.
- `example1_rational_sqrt_6x6`, `example2_rational_cbrt_4x4`, `example3_rational_cubic_6x6`,
  `example4_jordan_5x5_cubic`: Section 9 Examples 1–4.

## Source correspondence

- `arXiv:2205.15682v1`:
  - Section 1 Example (lines 98–99): `example_intro_sqrt_jordan`.
  - Section 8 (, lines 1003–1018): `special_case_*`.
  - Section 9 (, lines 1020–1340): `example1_rational_sqrt_6x6` through
    `example4_jordan_5x5_cubic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15682

open Matrix Polynomial

/-! ### Section 1 Example -/

section IntroExample

/-- **Section 1 Example (lines 98–99):** For `A = !![4, 1; 0, 4]` and `p(λ) = λ^2` over `ℚ`,
the upper-triangular Toeplitz solutions `X = !![x₁, x₂; 0, x₁]` to `X^2 = A` are precisely
`X = !![2, 1/4; 0, 2]` and `X = !![-2, -1/4; 0, -2]`. -/
theorem example_intro_sqrt_jordan :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![4, 1; 0, 4]
    ∀ x₁ x₂ : ℚ,
      let M : Matrix (Fin 2) (Fin 2) ℚ := !![x₁, x₂; 0, x₁]
      (aeval M (X ^ 2 : ℚ[X]) = A ↔ (x₁ = 2 ∧ x₂ = 1 / 4) ∨ (x₁ = -2 ∧ x₂ = -1 / 4)) := by
  intro A x₁ x₂ M
  rw [aeval_X_pow]
  constructor
  · intro hM
    have h00 : x₁ * x₁ = 4 := by
      have h := congr_fun₂ hM 0 0
      simpa [A, M, pow_two, Matrix.mul_apply] using h
    have h01 : x₁ * x₂ + x₂ * x₁ = 1 := by
      have h := congr_fun₂ hM 0 1
      simpa [A, M, pow_two, Matrix.mul_apply] using h
    have hx1 : x₁ = 2 ∨ x₁ = -2 := by
      have hfac : (x₁ - 2) * (x₁ + 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; linarith
      · right; linarith
    rcases hx1 with rfl | rfl
    · left; refine ⟨rfl, by linarith⟩
    · right; refine ⟨rfl, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, M, pow_two, Matrix.mul_apply] <;> norm_num

end IntroExample

/-! ### Section 8: Special case $X^\ell = A$ -/

section SpecialCaseLthRoot

/-- **Section 8, `ℓ = 2` Sylvester uniqueness (lines 1007–1010):**
For `p(λ) = λ^2`, `deltaPoly (X^2) X₁ X₁ X₂ = X₁ * X₂ + X₂ * X₁`, and over any field `K` where
`X₁.charpoly` splits, `Z ↦ X₁ * Z + Z * X₁` is bijective (giving a unique solution `X₂` to
`X₁ * X₂ + X₂ * X₁ = 1`) if and only if `X₁` and `-X₁` share no eigenvalues. -/
theorem special_case_sqrt_unique_of_disjoint_spectrum {k : ℕ} {K : Type*} [Field K]
    {X₁ : Matrix (Fin k) (Fin k) K} (hsplit : X₁.charpoly.Splits) :
    (∀ μ ∈ X₁.charpoly.roots, -μ ∉ X₁.charpoly.roots) →
      ∃! X₂ : Matrix (Fin k) (Fin k) K, deltaPoly (X ^ 2) X₁ X₁ X₂ = 1 := by
  intro hdisj
  have hbij := (bijective_deltaPoly_X_sq_iff_of_splits hsplit hsplit).mpr hdisj
  exact hbij.existsUnique 1

/-- **Section 8, nonderogatory failure at step 2 (lines 1013–1014):**
For `A = J_2(0) = !![0, 1; 0, 0]` and `p(λ) = λ^2` over any field `F`, the unique root `X₁ = 0` of
`X₁^2 = 0` fails the second-step equation `X₁ * X₂ + X₂ * X₁ = 1`, and `X^2 = J_2(0)` has no
solution `X : Matrix (Fin 2) (Fin 2) F`. -/
theorem special_case_sqrt_J2_zero_unsolvable {F : Type*} [Field F] :
    let J₂ : Matrix (Fin 2) (Fin 2) F := !![0, 1; 0, 0]
    (∀ X₂ : Matrix (Fin 1) (Fin 1) F,
      deltaPoly (Polynomial.X ^ 2) (0 : Matrix (Fin 1) (Fin 1) F) 0 X₂ ≠ 1) ∧
    ¬ ∃ X : Matrix (Fin 2) (Fin 2) F, aeval X (Polynomial.X ^ 2 : F[X]) = J₂ := by
  dsimp only
  refine ⟨fun X₂ ↦ ?_, ?_⟩
  · rw [deltaPoly_X_sq, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    exact zero_ne_one
  · rintro ⟨X, hX⟩
    rw [aeval_X_pow] at hX
    have hcomm : Commute X (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) F) := by
      rw [← hX]; exact (Commute.refl X).pow_right 2
    have h10 : X 1 0 = 0 := by
      have h00 := congr_fun₂ hcomm.eq 0 0
      simp [Matrix.mul_apply] at h00
      exact h00.symm
    have hdiag : X 0 0 = X 1 1 := by
      have h01 := congr_fun₂ hcomm.eq 0 1
      simpa [Matrix.mul_apply] using h01
    have h00_zero : X 0 0 = 0 := by
      have h00 := congr_fun₂ hX 0 0
      simpa [pow_two, Matrix.mul_apply, h10] using h00
    have h01 := congr_fun₂ hX 0 1
    simp [pow_two, Matrix.mul_apply, ← hdiag, h00_zero] at h01

/-- **Section 8, derogatory non-block solution (lines 1015–1016):**
For the derogatory matrix `A = J_2(0) ⊕ (0) = !![0, 1, 0; 0, 0, 0; 0, 0, 0]` over any field `F`,
the non-block-diagonal matrix `X_nb = !![0, 0, 1; 0, 0, 0; 0, 1, 0]` (conjugate to `J_3(0)` via
the `(2, 3)` swap) satisfies `X_nb^2 = A`, whereas no block-diagonal matrix
`diag(Y₁, Y₂)` (`Y₁ : Matrix (Fin 2) (Fin 2) F`, `Y₂ : Matrix (Fin 1) (Fin 1) F`) can
square to `A`. -/
theorem special_case_sqrt_J2_oplus_zero_derogatory {F : Type*} [Field F] :
    let A : Matrix (Fin 3) (Fin 3) F := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    let X_nb : Matrix (Fin 3) (Fin 3) F := !![0, 0, 1; 0, 0, 0; 0, 1, 0]
    aeval X_nb (X ^ 2 : F[X]) = A ∧
    ¬ ∃ (Y₁ : Matrix (Fin 2) (Fin 2) F) (Y₂ : Matrix (Fin 1) (Fin 1) F),
      aeval (Matrix.of fun i j : Fin 3 ↦
        if hi : i.val < 2 then
          if hj : j.val < 2 then Y₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else if _hj : j.val < 2 then 0 else Y₂ 0 0) (X ^ 2 : F[X]) = A := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [aeval_X_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  · rintro ⟨Y₁, Y₂, hY⟩
    rw [aeval_X_pow] at hY
    have h00 : Y₁ 0 0 * Y₁ 0 0 + Y₁ 0 1 * Y₁ 1 0 = 0 := by
      have h := congr_fun₂ hY 0 0
      simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_three] using h
    have h11' : Y₁ 1 0 * Y₁ 0 1 + Y₁ 1 1 * Y₁ 1 1 = 0 := by
      have h := congr_fun₂ hY 1 1
      simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_three] using h
    have h01 : Y₁ 0 0 * Y₁ 0 1 + Y₁ 0 1 * Y₁ 1 1 = 1 := by
      have h := congr_fun₂ hY 0 1
      simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_three] using h
    have h10 : Y₁ 1 0 * Y₁ 0 0 + Y₁ 1 1 * Y₁ 1 0 = 0 := by
      have h := congr_fun₂ hY 1 0
      simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_three] using h
    have h11 : Y₁ 1 1 = 0 := by
      have hprod : (Y₁ 0 0 + Y₁ 1 1) * Y₁ 1 0 = 0 := by
        calc (Y₁ 0 0 + Y₁ 1 1) * Y₁ 1 0
            = Y₁ 1 0 * Y₁ 0 0 + Y₁ 1 1 * Y₁ 1 0 := by ring
          _ = 0 := h10
      rcases mul_eq_zero.mp hprod with hsum | h10z
      · have h01' : (Y₁ 0 0 + Y₁ 1 1) * Y₁ 0 1 = 1 := by
          calc (Y₁ 0 0 + Y₁ 1 1) * Y₁ 0 1
              = Y₁ 0 0 * Y₁ 0 1 + Y₁ 0 1 * Y₁ 1 1 := by ring
            _ = 1 := h01
        rw [hsum, zero_mul] at h01'
        exact absurd h01' zero_ne_one
      · rw [h10z, zero_mul, zero_add] at h11'
        exact mul_self_eq_zero.mp h11'
    have h10_zero : Y₁ 1 0 = 0 := by
      by_contra h10ne
      have hsum : Y₁ 0 0 + Y₁ 1 1 = 0 := by
        have hprod : (Y₁ 0 0 + Y₁ 1 1) * Y₁ 1 0 = 0 := by
          calc (Y₁ 0 0 + Y₁ 1 1) * Y₁ 1 0
              = Y₁ 1 0 * Y₁ 0 0 + Y₁ 1 1 * Y₁ 1 0 := by ring
            _ = 0 := h10
        exact (mul_eq_zero.mp hprod).resolve_right h10ne
      have h01' : (Y₁ 0 0 + Y₁ 1 1) * Y₁ 0 1 = 1 := by
        calc (Y₁ 0 0 + Y₁ 1 1) * Y₁ 0 1
            = Y₁ 0 0 * Y₁ 0 1 + Y₁ 0 1 * Y₁ 1 1 := by ring
          _ = 1 := h01
      rw [hsum, zero_mul] at h01'
      exact absurd h01' zero_ne_one
    rw [h10_zero, mul_zero, add_zero] at h00
    rw [h11, mul_zero, add_zero] at h01
    have h00z : Y₁ 0 0 = 0 := mul_self_eq_zero.mp h00
    rw [h00z, zero_mul] at h01
    exact absurd h01 zero_ne_one

/-- **Section 8, general `ℓ > 2` eigenvalue condition (lines 1017–1018):**
For `p(λ) = λ^ℓ` (`1 ≤ ℓ`), `IsUnit (kronDivDiffMat (X ^ ℓ) X₁)` holds if and only if for every
pair of eigenvalues `μ₁, μ₂` of `X₁` in `AlgebraicClosure F`,
`∑ i ∈ Finset.range ℓ, μ₁ ^ i * μ₂ ^ (ℓ - 1 - i) ≠ 0`. -/
theorem special_case_lth_root_eigenvalue_condition {k : ℕ} {F : Type*} [Field F]
    {ℓ : ℕ} (_ : 1 ≤ ℓ) (X₁ : Matrix (Fin k) (Fin k) F) :
    IsUnit (kronDivDiffMat (X ^ ℓ) X₁) ↔
      ∀ μ₁ ∈ (X₁.charpoly.map (algebraMap F (AlgebraicClosure F))).roots,
        ∀ μ₂ ∈ (X₁.charpoly.map (algebraMap F (AlgebraicClosure F))).roots,
          ∑ i ∈ Finset.range ℓ, μ₁ ^ i * μ₂ ^ (ℓ - 1 - i) ≠ 0 := by
  rw [isUnit_kronDivDiffMat_iff_bivariateDivDiff_ne_zero]
  simp only [Polynomial.map_pow, Polynomial.map_X, Matrix.bivariateDivDiff_X_pow]
  exact ⟨fun h μ₁ h₁ μ₂ h₂ ↦ h μ₂ h₂ μ₁ h₁, fun h μ₁ h₁ μ₂ h₂ ↦ h μ₂ h₂ μ₁ h₁⟩

end SpecialCaseLthRoot

/-! ### Section 9: Worked Examples 1–4 -/

section WorkedExamples

private lemma mat4_mul_apply (M N : Matrix (Fin 4) (Fin 4) ℚ) (i j : Fin 4) :
    (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j + M i 3 * N 3 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma mat5_mul_apply (M N : Matrix (Fin 5) (Fin 5) ℚ) (i j : Fin 5) :
    (M * N) i j =
      M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j + M i 3 * N 3 j + M i 4 * N 4 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_five]

private lemma mat6_mul_apply (M N : Matrix (Fin 6) (Fin 6) ℚ) (i j : Fin 6) :
    (M * N) i j =
      M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j +
      M i 3 * N 3 j + M i 4 * N 4 j + M i 5 * N 5 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_six]

private lemma mat_sq_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    (M ^ 2) i j = (M * M) i j := by
  rw [pow_two]

private lemma mat_cube_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    (M ^ 3) i j = (M * (M * M)) i j := by
  rw [pow_three]

private lemma aeval_eq_of_intertwine {n : ℕ} (A T T_inv B Y X_sol : Matrix (Fin n) (Fin n) ℚ)
    (p : ℚ[X]) (hTT : T * T_inv = 1) (hAT : A * T = T * B) (hYp : aeval Y p = B)
    (hXT : X_sol * T = T * Y) :
    aeval X_sol p = A := by
  have hpow : ∀ k : ℕ, X_sol ^ k * T = T * Y ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc X_sol ^ (k + 1) * T
          = X_sol * (X_sol ^ k * T) := by rw [pow_succ', Matrix.mul_assoc]
        _ = X_sol * (T * Y ^ k) := by rw [ih]
        _ = (X_sol * T) * Y ^ k := by rw [Matrix.mul_assoc]
        _ = (T * Y) * Y ^ k := by rw [hXT]
        _ = T * Y ^ (k + 1) := by rw [Matrix.mul_assoc, ← pow_succ']
  have haev : aeval X_sol p * T = T * aeval Y p := by
    clear hYp hAT hTT
    induction p using Polynomial.induction_on' with
    | add f g hf hg =>
      simp only [map_add, Matrix.add_mul, Matrix.mul_add, hf, hg]
    | monomial k r =>
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, hpow k]
  calc aeval X_sol p
      = aeval X_sol p * (T * T_inv) := by rw [hTT, Matrix.mul_one]
    _ = (aeval X_sol p * T) * T_inv := by rw [Matrix.mul_assoc]
    _ = (T * aeval Y p) * T_inv := by rw [haev]
    _ = (T * B) * T_inv := by rw [hYp]
    _ = (A * T) * T_inv := by rw [hAT]
    _ = A * (T * T_inv) := by rw [Matrix.mul_assoc]
    _ = A := by rw [hTT, Matrix.mul_one]

private lemma ex1_hAT :
    (!![  0, 1,   0, 0,   0, 0;
          0, 0,   1, 0,   0, 0;
          0, 0,   0, 1,   0, 0;
          0, 0,   0, 0,   1, 0;
          0, 0,   0, 0,   0, 1;
        -64, 0, -48, 0, -12, 0] : Matrix (Fin 6) (Fin 6) ℚ) *
    !![ 1,  0,  0,   0,   0,   0;
        0,  1,  1,   0,   0,   0;
       -4,  0,  0,   2,   1,   0;
        0, -4, -12,  0,   0,   3;
       16,  0,  0, -16, -24,   0;
        0, 16, 80,   0,   0, -40] =
    !![ 1,  0,  0,   0,   0,   0;
        0,  1,  1,   0,   0,   0;
       -4,  0,  0,   2,   1,   0;
        0, -4, -12,  0,   0,   3;
       16,  0,  0, -16, -24,   0;
        0, 16, 80,   0,   0, -40] *
    !![ 0, 1,  1, 0,  0, 0;
       -4, 0,  0, 1,  0, 0;
        0, 0,  0, 1,  1, 0;
        0, 0, -4, 0,  0, 1;
        0, 0,  0, 0,  0, 1;
        0, 0,  0, 0, -4, 0] := by
  ext i j
  simp only [mat6_mul_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero]; norm_num)

private lemma ex1_hZ2 :
    (!![ 1, 1 / 2, 1 / 4, -1 / 8,  1 / 32, 1 / 64;
        -2,     1, 1 / 2,  1 / 4, -1 / 16, 1 / 32;
         0,     0,     1,  1 / 2,   1 / 4, -1 / 8;
         0,     0,    -2,      1,   1 / 2,  1 / 4;
         0,     0,     0,      0,       1,  1 / 2;
         0,     0,     0,      0,      -2,      1] : Matrix (Fin 6) (Fin 6) ℚ) ^ 2 =
    !![ 0, 1,  1, 0,  0, 0;
       -4, 0,  0, 1,  0, 0;
        0, 0,  0, 1,  1, 0;
        0, 0, -4, 0,  0, 1;
        0, 0,  0, 0,  0, 1;
        0, 0,  0, 0, -4, 0] := by
  ext i j
  simp only [mat_sq_apply, mat6_mul_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero]; norm_num)

private lemma ex1_hXT :
    ((1 / 1024 : ℚ) •
      (!![    672,   720,   -112,    72,    -6,    5;
            -320,   672,    480,  -112,    12,   -6;
             384,  -320,    960,   480,   -40,   12;
            -768,   384,   -896,   960,   336,  -40;
            2560,  -768,   2304,  -896,  1440,  336;
          -21504,  2560, -16896,  2304, -4928, 1440] : Matrix (Fin 6) (Fin 6) ℚ)) *
    !![ 1,  0,  0,   0,   0,   0;
        0,  1,  1,   0,   0,   0;
       -4,  0,  0,   2,   1,   0;
        0, -4, -12,  0,   0,   3;
       16,  0,  0, -16, -24,   0;
        0, 16, 80,   0,   0, -40] =
    !![ 1,  0,  0,   0,   0,   0;
        0,  1,  1,   0,   0,   0;
       -4,  0,  0,   2,   1,   0;
        0, -4, -12,  0,   0,   3;
       16,  0,  0, -16, -24,   0;
        0, 16, 80,   0,   0, -40] *
    !![ 1, 1 / 2, 1 / 4, -1 / 8,  1 / 32, 1 / 64;
       -2,     1, 1 / 2,  1 / 4, -1 / 16, 1 / 32;
        0,     0,     1,  1 / 2,   1 / 4, -1 / 8;
        0,     0,    -2,      1,   1 / 2,  1 / 4;
        0,     0,     0,      0,       1,  1 / 2;
        0,     0,     0,      0,      -2,      1] := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, mat6_mul_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero]; norm_num)

private lemma ex1_hTT :
    (!![ 1,  0,  0,   0,   0,   0;
         0,  1,  1,   0,   0,   0;
        -4,  0,  0,   2,   1,   0;
         0, -4, -12,  0,   0,   3;
        16,  0,  0, -16, -24,   0;
         0, 16, 80,   0,   0, -40] : Matrix (Fin 6) (Fin 6) ℚ) *
    !![     1,       0,      0,       0,       0,        0;
            0,  15 / 8,      0,  5 / 16,       0,  3 / 128;
            0,  -7 / 8,      0, -5 / 16,       0, -3 / 128;
        5 / 2,       0,  3 / 4,       0,  1 / 32,        0;
           -1,       0, -1 / 2,       0, -1 / 16,        0;
            0,      -1,      0,  -1 / 2,       0,  -1 / 16] = 1 := by
  ext i j
  simp only [mat6_mul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte];
     norm_num)

/-- **Section 9, Example 1 (lines 1023–1155):**
For the `6 × 6` companion matrix `A` with characteristic polynomial `(λ^2 + 4)^3` and `p(λ) = λ^2`:
1. `T⁻¹ * A * T = B` is in companion-Jordan form with `A₁ = !![0, 1; -4, 0]`;
2. `X₁ = !![1, 1/2; -2, 1]` solves `X₁^2 = A₁` and `X₁ * X₂ + X₂ * X₁ = I₂` for
   `X₂ = !![1/4, -1/8; 1/2, 1/4]`, while `X₁ * X₃ + X₂^2 + X₃ * X₁ = 0` for
   `X₃ = (1 / 32 : ℚ) • X₁`;
3. `Z` (the `6 × 6` block upper-triangular Toeplitz matrix built from `X₁, X₂, X₃`) satisfies
   `Z^2 = B`, and `X = T * Z * T⁻¹` (the explicit rational matrix on lines 1145–1153) satisfies
   `X^2 = A`. -/
theorem example1_rational_sqrt_6x6 :
    let A : Matrix (Fin 6) (Fin 6) ℚ :=
      !![  0, 1,   0, 0,   0, 0;
           0, 0,   1, 0,   0, 0;
           0, 0,   0, 1,   0, 0;
           0, 0,   0, 0,   1, 0;
           0, 0,   0, 0,   0, 1;
         -64, 0, -48, 0, -12, 0]
    let T : Matrix (Fin 6) (Fin 6) ℚ :=
      !![ 1,  0,  0,   0,   0,   0;
          0,  1,  1,   0,   0,   0;
         -4,  0,  0,   2,   1,   0;
          0, -4, -12,  0,   0,   3;
         16,  0,  0, -16, -24,   0;
          0, 16, 80,   0,   0, -40]
    let B : Matrix (Fin 6) (Fin 6) ℚ :=
      !![ 0, 1,  1, 0,  0, 0;
         -4, 0,  0, 1,  0, 0;
          0, 0,  0, 1,  1, 0;
          0, 0, -4, 0,  0, 1;
          0, 0,  0, 0,  0, 1;
          0, 0,  0, 0, -4, 0]
    let Z : Matrix (Fin 6) (Fin 6) ℚ :=
      !![ 1, 1 / 2, 1 / 4, -1 / 8,  1 / 32, 1 / 64;
         -2,     1, 1 / 2,  1 / 4, -1 / 16, 1 / 32;
          0,     0,     1,  1 / 2,   1 / 4, -1 / 8;
          0,     0,    -2,      1,   1 / 2,  1 / 4;
          0,     0,     0,      0,       1,  1 / 2;
          0,     0,     0,      0,      -2,      1]
    let X_sol : Matrix (Fin 6) (Fin 6) ℚ :=
      (1 / 1024 : ℚ) •
        !![    672,   720,   -112,    72,    -6,    5;
              -320,   672,    480,  -112,    12,   -6;
               384,  -320,    960,   480,   -40,   12;
              -768,   384,   -896,   960,   336,  -40;
              2560,  -768,   2304,  -896,  1440,  336;
            -21504,  2560, -16896,  2304, -4928, 1440]
    A * T = T * B ∧
    Z ^ 2 = B ∧
    X_sol * T = T * Z ∧
    aeval X_sol (X ^ 2 : ℚ[X]) = A := by
  dsimp only
  refine ⟨ex1_hAT, ex1_hZ2, ex1_hXT, aeval_eq_of_intertwine _ _ _ _ _ _ (X ^ 2) ex1_hTT ex1_hAT
    (by rw [aeval_X_pow]; exact ex1_hZ2) ex1_hXT⟩

/-- **Section 9, Example 2 (lines 1160–1229):**
For the `4 × 4` real Jordan matrix `A` and `p(λ) = λ^3`:
1. `T = P ⊕ P` with `P = !![1, 0; -2, 2]` conjugates `A` to companion-Jordan form
   `B = !![0, 1, 1, 0; -8, -4, 0, 1; 0, 0, 0, 1; 0, 0, -8, -4]` (`T * A = B * T`);
2. `X₁ = !![2, 1/2; -4, 0]` solves `X₁^3 = !![0, 1; -8, -4]`, `X₂ = (1/12) • !![-2, -1; 8, 2]`
   solves `X₁^2 * X₂ + X₁ * X₂ * X₁ + X₂ * X₁^2 = I₂`, so `Y` satisfies `Y^3 = B`;
3. `X_sol = !![1, 1, 0, -1/6; -1, 1, 1/6, 0; 0, 0, 1, 1; 0, 0, -1, 1]` (repaired from the
   typographical `-1/16, 1/16` in lines 1226–1227; see `README.md#formalization-notes`) satisfies
   `T * X_sol = Y * T`
   and `X_sol^3 = A`, whereas the printed matrix `X_printed` has `(X_printed^3) 0 2 = 3/8 ≠ 1`. -/
theorem example2_rational_cbrt_4x4 :
    let A : Matrix (Fin 4) (Fin 4) ℚ :=
      !![-2,  2,  1,  0;
         -2, -2,  0,  1;
          0,  0, -2,  2;
          0,  0, -2, -2]
    let T : Matrix (Fin 4) (Fin 4) ℚ :=
      !![ 1, 0,  0, 0;
         -2, 2,  0, 0;
          0, 0,  1, 0;
          0, 0, -2, 2]
    let B : Matrix (Fin 4) (Fin 4) ℚ :=
      !![ 0,  1, 1,  0;
         -8, -4, 0,  1;
          0,  0, 0,  1;
          0,  0, -8, -4]
    let Y : Matrix (Fin 4) (Fin 4) ℚ :=
      !![ 2, 1 / 2, -1 / 6, -1 / 12;
         -4,     0,  2 / 3,   1 / 6;
          0,     0,      2,   1 / 2;
          0,     0,     -4,       0]
    let X_sol : Matrix (Fin 4) (Fin 4) ℚ :=
      !![ 1, 1,     0, -1 / 6;
         -1, 1, 1 / 6,      0;
          0, 0,     1,      1;
          0, 0,    -1,      1]
    let X_printed : Matrix (Fin 4) (Fin 4) ℚ :=
      !![ 1, 1,      0, -1 / 16;
         -1, 1, 1 / 16,       0;
          0, 0,      1,       1;
          0, 0,     -1,       1]
    T * A = B * T ∧
    Y ^ 3 = B ∧
    T * X_sol = Y * T ∧
    aeval X_sol (X ^ 3 : ℚ[X]) = A ∧
    aeval X_printed (X ^ 3 : ℚ[X]) ≠ A := by
  dsimp only
  rw [aeval_X_pow, aeval_X_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [mat4_mul_apply]
    fin_cases i <;> fin_cases j <;>
      (simp only [of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero]; norm_num)
  · ext i j
    simp only [mat_cube_apply, mat4_mul_apply]
    fin_cases i <;> fin_cases j <;>
      (simp only [of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero]; norm_num)
  · ext i j
    simp only [mat4_mul_apply]
    fin_cases i <;> fin_cases j <;>
      (simp only [of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero]; norm_num)
  · ext i j
    simp only [mat_cube_apply, mat4_mul_apply]
    fin_cases i <;> fin_cases j <;>
      (simp only [of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero]; norm_num)
  · intro h_eq
    have h02 := congr_fun₂ h_eq 0 2
    simp only [mat_cube_apply, mat4_mul_apply, of_apply, cons_val', cons_val_one,
      cons_val_fin_one, cons_val_zero] at h02
    norm_num at h02

private lemma ex3_hAT :
    (!![ 0, 1, 0,  0, 0, 0;
         0, 0, 1,  0, 0, 0;
         0, 0, 0,  1, 0, 0;
         0, 0, 0,  0, 1, 0;
         0, 0, 0,  0, 0, 1;
        -4, 0, 0, -4, 0, 0] : Matrix (Fin 6) (Fin 6) ℚ) *
    !![ 1,  0,  0,  0,   0,  0;
        0,  1,  0,  1,   0,  0;
        0,  0,  1,  0,   2,  0;
       -2,  0,  0,  0,   0,  3;
        0, -2,  0, -8,   0,  0;
        0,  0, -2,  0, -10,  0] =
    !![ 1,  0,  0,  0,   0,  0;
        0,  1,  0,  1,   0,  0;
        0,  0,  1,  0,   2,  0;
       -2,  0,  0,  0,   0,  3;
        0, -2,  0, -8,   0,  0;
        0,  0, -2,  0, -10,  0] *
    !![ 0, 1, 0,  1, 0, 0;
        0, 0, 1,  0, 1, 0;
       -2, 0, 0,  0, 0, 1;
        0, 0, 0,  0, 1, 0;
        0, 0, 0,  0, 0, 1;
        0, 0, 0, -2, 0, 0] := by
  ext i j
  simp only [mat6_mul_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero]; norm_num)

private lemma ex3_hYp :
    aeval
      (!![ 1, -1, 1,  41 / 307,  26 / 307,  9 / 307;
          -2,  1, -1, -18 / 307,  41 / 307, 26 / 307;
           2, -2, 1, -52 / 307, -18 / 307, 41 / 307;
           0,  0, 0,         1,        -1,        1;
           0,  0, 0,        -2,         1,       -1;
           0,  0, 0,         2,        -2,        1] : Matrix (Fin 6) (Fin 6) ℚ)
      (X ^ 3 - 4 • X ^ 2 + 1 : ℚ[X]) =
    !![ 0, 1, 0,  1, 0, 0;
        0, 0, 1,  0, 1, 0;
       -2, 0, 0,  0, 0, 1;
        0, 0, 0,  0, 1, 0;
        0, 0, 0,  0, 0, 1;
        0, 0, 0, -2, 0, 0] := by
  simp only [map_add, map_sub, AlgHom.map_smul_of_tower, map_one, aeval_X_pow]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    mat_cube_apply, mat_sq_apply, mat6_mul_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte];
     norm_num)

private lemma ex3_hXT :
    ((1 / (27 * 307 : ℚ)) •
      (!![  8451, -11421,  13581,     81,  -1566,  2646;
         -10584,   8451, -11421,   2997,     81, -1566;
           6264, -10584,   8451,  -5157,   2997,    81;
           -324,   6264, -10584,   8127,  -5157,  2997;
         -11988,   -324,   6264, -22572,   8127, -5157;
          20628, -11988,   -324,  26892, -22572,  8127] : Matrix (Fin 6) (Fin 6) ℚ)) *
    !![ 1,  0,  0,  0,   0,  0;
        0,  1,  0,  1,   0,  0;
        0,  0,  1,  0,   2,  0;
       -2,  0,  0,  0,   0,  3;
        0, -2,  0, -8,   0,  0;
        0,  0, -2,  0, -10,  0] =
    !![ 1,  0,  0,  0,   0,  0;
        0,  1,  0,  1,   0,  0;
        0,  0,  1,  0,   2,  0;
       -2,  0,  0,  0,   0,  3;
        0, -2,  0, -8,   0,  0;
        0,  0, -2,  0, -10,  0] *
    !![ 1, -1, 1,  41 / 307,  26 / 307,  9 / 307;
       -2,  1, -1, -18 / 307,  41 / 307, 26 / 307;
        2, -2, 1, -52 / 307, -18 / 307, 41 / 307;
        0,  0, 0,         1,        -1,        1;
        0,  0, 0,        -2,         1,       -1;
        0,  0, 0,         2,        -2,        1] := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, mat6_mul_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero]; norm_num)

private lemma ex3_hTT :
    (!![ 1,  0,  0,  0,   0,  0;
         0,  1,  0,  1,   0,  0;
         0,  0,  1,  0,   2,  0;
        -2,  0,  0,  0,   0,  3;
         0, -2,  0, -8,   0,  0;
         0,  0, -2,  0, -10,  0] : Matrix (Fin 6) (Fin 6) ℚ) *
    !![     1,      0,      0,     0,      0,     0;
            0,  4 / 3,      0,     0,  1 / 6,     0;
            0,      0,  5 / 3,     0,      0, 1 / 3;
            0, -1 / 3,      0,     0, -1 / 6,     0;
            0,      0, -1 / 3,     0,      0, -1 / 6;
        2 / 3,      0,      0, 1 / 3,      0,     0] = 1 := by
  ext i j
  simp only [mat6_mul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte];
     norm_num)

/-- **Section 9, Example 3 (lines 1234–1291):**
For the `6 × 6` companion matrix `A` with characteristic polynomial `(λ^3 + 2)^2` and
`p(λ) = λ^3 - 4λ^2 + 1`:
1. `T` conjugates `A` to companion-Jordan form `B` (`A * T = T * B`);
2. `X₁ = !![1, -1, 1; -2, 1, -1; 2, -2, 1]` solves `X₁^3 - 4 X₁^2 + I₃ = !![0, 1, 0; 0, 0, 1;
-2, 0, 0]`,
   and `X₂ = (1 / 307 : ℚ) • !![41, 26, 9; -18, 41, 26; -52, -18, 41]` gives `Y` solving
   `Y^3 - 4 Y^2 + I₆ = B`;
3. `X = T * Y * T⁻¹` (lines 1282–1289) satisfies `X^3 - 4 X^2 + I₆ = A`. -/
theorem example3_rational_cubic_6x6 :
    let A : Matrix (Fin 6) (Fin 6) ℚ :=
      !![ 0, 1, 0,  0, 0, 0;
          0, 0, 1,  0, 0, 0;
          0, 0, 0,  1, 0, 0;
          0, 0, 0,  0, 1, 0;
          0, 0, 0,  0, 0, 1;
         -4, 0, 0, -4, 0, 0]
    let T : Matrix (Fin 6) (Fin 6) ℚ :=
      !![ 1,  0,  0,  0,   0,  0;
          0,  1,  0,  1,   0,  0;
          0,  0,  1,  0,   2,  0;
         -2,  0,  0,  0,   0,  3;
          0, -2,  0, -8,   0,  0;
          0,  0, -2,  0, -10,  0]
    let B : Matrix (Fin 6) (Fin 6) ℚ :=
      !![ 0, 1, 0,  1, 0, 0;
          0, 0, 1,  0, 1, 0;
         -2, 0, 0,  0, 0, 1;
          0, 0, 0,  0, 1, 0;
          0, 0, 0,  0, 0, 1;
          0, 0, 0, -2, 0, 0]
    let Y : Matrix (Fin 6) (Fin 6) ℚ :=
      !![ 1, -1, 1,  41 / 307,  26 / 307,  9 / 307;
         -2,  1, -1, -18 / 307,  41 / 307, 26 / 307;
          2, -2, 1, -52 / 307, -18 / 307, 41 / 307;
          0,  0, 0,         1,        -1,        1;
          0,  0, 0,        -2,         1,       -1;
          0,  0, 0,         2,        -2,        1]
    let X_sol : Matrix (Fin 6) (Fin 6) ℚ :=
      (1 / (27 * 307 : ℚ)) •
        !![  8451, -11421,  13581,     81,  -1566,  2646;
           -10584,   8451, -11421,   2997,     81, -1566;
             6264, -10584,   8451,  -5157,   2997,    81;
             -324,   6264, -10584,   8127,  -5157,  2997;
           -11988,   -324,   6264, -22572,   8127, -5157;
            20628, -11988,   -324,  26892, -22572,  8127]
    let p : ℚ[X] := X ^ 3 - 4 • X ^ 2 + 1
    A * T = T * B ∧
    aeval Y p = B ∧
    X_sol * T = T * Y ∧
    aeval X_sol p = A := by
  dsimp only
  refine ⟨ex3_hAT, ex3_hYp, ex3_hXT,
    aeval_eq_of_intertwine _ _ _ _ _ _ _ ex3_hTT ex3_hAT ex3_hYp ex3_hXT⟩

/-- **Section 9, Example 4 (lines 1296–1340):**
For `A = J_5(3)` and `p(λ) = λ^3 - 4λ^2 + 5λ + 1`:
1. `p(1) = 3` and `p(2) = 3`, with `p'(1) = 0` (so `X₁ = 1` fails the determinant condition
   `IsUnit (kronDivDiffMat p (!![1]))` and admits no `2 × 2` Toeplitz lift to `J_2(3)`) while
   `p'(2) = 1 ≠ 0` satisfies `IsUnit (kronDivDiffMat p (!![2]))`;
2. Taking `X₁ = 2`, the recursive equations yield `X₂ = 1`, `X₃ = -2`, `X₄ = 7`, `X₅ = -30`, and
   the resulting `5 × 5` upper-triangular Toeplitz matrix `X` satisfies `p(X) = J_5(3)`. -/
theorem example4_jordan_5x5_cubic :
    let p : ℚ[X] := X ^ 3 - 4 • X ^ 2 + 5 • X + 1
    let J₅ : Matrix (Fin 5) (Fin 5) ℚ :=
      !![3, 1, 0, 0, 0;
         0, 3, 1, 0, 0;
         0, 0, 3, 1, 0;
         0, 0, 0, 3, 1;
         0, 0, 0, 0, 3]
    let X_sol : Matrix (Fin 5) (Fin 5) ℚ :=
      !![2, 1, -2,  7, -30;
         0, 2,  1, -2,   7;
         0, 0,  2,  1,  -2;
         0, 0,  0,  2,   1;
         0, 0,  0,  0,   2]
    p.eval 1 = 3 ∧
    p.eval 2 = 3 ∧
    ¬ IsUnit (kronDivDiffMat p (!![1] : Matrix (Fin 1) (Fin 1) ℚ)) ∧
    IsUnit (kronDivDiffMat p (!![2] : Matrix (Fin 1) (Fin 1) ℚ)) ∧
    aeval X_sol p = J₅ := by
  dsimp only
  have hp1 : (X ^ 3 - 4 • X ^ 2 + 5 • X + 1 : ℚ[X]).eval 1 = 3 := by
    simp; norm_num
  have hp2 : (X ^ 3 - 4 • X ^ 2 + 5 • X + 1 : ℚ[X]).eval 2 = 3 := by
    simp; norm_num
  refine ⟨hp1, hp2, ?_, ?_, ?_⟩
  · rw [isUnit_kronDivDiffMat_finOne_iff]
    simp [Polynomial.derivative_add, Polynomial.derivative_sub]
    norm_num
  · rw [isUnit_kronDivDiffMat_finOne_iff]
    simp [Polynomial.derivative_add, Polynomial.derivative_sub]
    norm_num
  · simp only [map_add, map_sub, AlgHom.map_smul_of_tower, map_one, aeval_X_pow, aeval_X]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      mat_cube_apply, mat_sq_apply, mat5_mul_apply]
    fin_cases i <;> fin_cases j <;>
      (simp only [of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte];
       norm_num)

end WorkedExamples

end Papers.arxiv_2205_15682

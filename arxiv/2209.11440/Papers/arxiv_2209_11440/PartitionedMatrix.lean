module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakshith B. R., B. J. Manjunatha, "Distance
   spectra of some double join of graphs and some new families of distance equienergetic
   graphs", arXiv:2209.11440, https://arxiv.org/abs/2209.11440. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11440.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spectrum of the Partitioned Block Matrix `𝒫[A, B, C, D, M, s, k, l]`

This module formalizes Section 2 of Rakshith B. R. and B. J. Manjunatha (`arXiv:2209.11440`,
`Distance_spectra_of_some_double_join.tex:109-227`):

1. **Symmetry of `𝒫`**: `isSymm_partitionedMatrix` and `isHermitian_partitionedMatrix` (`L124`).
2. **Lemma 2.2 (, `L126-130`)**: Schur complement determinant formulas
   `det_fromBlocks_of_isUnit_fst` and `det_fromBlocks_of_isUnit_snd`.
3. **Remark 2.4 (`L223-227`)**: Characteristic polynomial identity
   `charpoly_partitionedQuotientMatrix_eq_quarticPoly` equating `det(xI - Q)` of the `4 × 4`
   quotient matrix `Q` with the explicit quartic polynomial `f(x)` of Theorem 2.3.
4. **Theorem 2.3 (, `L132-146`)**: Full characteristic polynomial factorization
   `charpoly_partitionedMatrix` (`L221`) and complete eigenvalue multiset description
   `roots_charpoly_partitionedMatrix` (`L133-145`) of `𝒫[A, B, C, D, M, s, k, l]`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2209_11440

private lemma orth_mul_tr {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ}
    (hU : U ∈ Matrix.orthogonalGroup ι ℝ) : U * Uᵀ = 1 := by
  rwa [← Matrix.mem_orthogonalGroup_iff]

private lemma orth_tr_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ}
    (hU : U ∈ Matrix.orthogonalGroup ι ℝ) : Uᵀ * U = 1 := by
  rwa [← Matrix.mem_orthogonalGroup_iff']

private lemma isHermitian_of_isSymm {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    M.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hM

/-! ### 1. Symmetry of `𝒫` and Lemma 2.2 (Schur complement determinant formulas) -/

/-- The block matrix `𝒫[A, B, C, D, M, s, k, l]` is real symmetric whenever `A, B, C, D` are
symmetric (`Distance_spectra_of_some_double_join.tex:124`). -/
theorem isSymm_partitionedMatrix {m n p q : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ} {D : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hC : C.IsSymm) (hD : D.IsSymm)
    (M : Matrix (Fin m) (Fin n) ℝ) (s k l : ℝ) :
    (partitionedMatrix A B C D M s k l).IsSymm := by
  ext x y
  rcases x with (i | j) | (u | v) <;> rcases y with (i' | j') | (u' | v') <;>
    simp [partitionedMatrix_def, hA.apply, hB.apply, hC.apply, hD.apply]

/-- Real Hermitianness of `partitionedMatrix` when `A, B, C, D` are symmetric. -/
theorem isHermitian_partitionedMatrix {m n p q : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ} {D : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hC : C.IsSymm) (hD : D.IsSymm)
    (M : Matrix (Fin m) (Fin n) ℝ) (s k l : ℝ) :
    (partitionedMatrix A B C D M s k l).IsHermitian :=
  isHermitian_of_isSymm (isSymm_partitionedMatrix hA hB hC hD M s k l)

/-- **Lemma 2.2(a)** (`Distance_spectra_of_some_double_join.tex:126-128`, ):
If `P` is invertible (`IsUnit P`), then `det [P Q; R S] = det(P) det(S - R P⁻¹ Q)`. -/
theorem det_fromBlocks_of_isUnit_fst {μ ν R₀ : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] [CommRing R₀]
    (P : Matrix μ μ R₀) (Q : Matrix μ ν R₀) (R : Matrix ν μ R₀) (S : Matrix ν ν R₀)
    (hP : IsUnit P) :
    (Matrix.fromBlocks P Q R S).det = P.det * (S - R * P⁻¹ * Q).det := by
  have hmulP : P * P⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  have hblock :
      Matrix.fromBlocks P Q R S * Matrix.fromBlocks (1 : Matrix μ μ R₀) (-(P⁻¹ * Q)) 0 1 =
        Matrix.fromBlocks P 0 R (S - R * P⁻¹ * Q) := by
    rw [Matrix.fromBlocks_multiply]
    have h12 : P * -(P⁻¹ * Q) + Q = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, hmulP, Matrix.one_mul, neg_add_cancel]
    have h22 : R * -(P⁻¹ * Q) + S = S - R * P⁻¹ * Q := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, sub_eq_add_neg, add_comm]
    simp only [Matrix.mul_one, add_zero, Matrix.mul_zero, h12, h22]
  have hdet1 : (Matrix.fromBlocks (1 : Matrix μ μ R₀) (-(P⁻¹ * Q)) 0 1).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  calc
    (Matrix.fromBlocks P Q R S).det
        = (Matrix.fromBlocks P Q R S).det *
            (Matrix.fromBlocks (1 : Matrix μ μ R₀) (-(P⁻¹ * Q)) 0 1).det := by
          rw [hdet1, mul_one]
    _ = (Matrix.fromBlocks P Q R S *
          Matrix.fromBlocks (1 : Matrix μ μ R₀) (-(P⁻¹ * Q)) 0 1).det :=
        (Matrix.det_mul _ _).symm
    _ = (Matrix.fromBlocks P 0 R (S - R * P⁻¹ * Q)).det := by rw [hblock]
    _ = P.det * (S - R * P⁻¹ * Q).det := Matrix.det_fromBlocks_zero₁₂ P R (S - R * P⁻¹ * Q)

/-- **Lemma 2.2(b)** (`Distance_spectra_of_some_double_join.tex:129`, ):
If `S` is invertible (`IsUnit S`), then `det [P Q; R S] = det(S) det(P - Q S⁻¹ R)`. -/
theorem det_fromBlocks_of_isUnit_snd {μ ν R₀ : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] [CommRing R₀]
    (P : Matrix μ μ R₀) (Q : Matrix μ ν R₀) (R : Matrix ν μ R₀) (S : Matrix ν ν R₀)
    (hS : IsUnit S) :
    (Matrix.fromBlocks P Q R S).det = S.det * (P - Q * S⁻¹ * R).det := by
  have hmulS : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have hblock :
      Matrix.fromBlocks (1 : Matrix μ μ R₀) (-(Q * S⁻¹)) 0 1 * Matrix.fromBlocks P Q R S =
        Matrix.fromBlocks (P - Q * S⁻¹ * R) 0 R S := by
    rw [Matrix.fromBlocks_multiply]
    have h11 : P + -(Q * S⁻¹) * R = P - Q * S⁻¹ * R := by
      rw [Matrix.neg_mul, sub_eq_add_neg]
    have h12 : Q + -(Q * S⁻¹) * S = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc, hmulS, Matrix.mul_one, add_neg_cancel]
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add, h11, h12]
  have hdet1 : (Matrix.fromBlocks (1 : Matrix μ μ R₀) (-(Q * S⁻¹)) 0 1).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  calc
    (Matrix.fromBlocks P Q R S).det
        = (Matrix.fromBlocks (1 : Matrix μ μ R₀) (-(Q * S⁻¹)) 0 1).det *
            (Matrix.fromBlocks P Q R S).det := by
          rw [hdet1, one_mul]
    _ = (Matrix.fromBlocks (1 : Matrix μ μ R₀) (-(Q * S⁻¹)) 0 1 *
          Matrix.fromBlocks P Q R S).det :=
        (Matrix.det_mul _ _).symm
    _ = (Matrix.fromBlocks (P - Q * S⁻¹ * R) 0 R S).det := by rw [hblock]
    _ = (P - Q * S⁻¹ * R).det * S.det := Matrix.det_fromBlocks_zero₁₂ (P - Q * S⁻¹ * R) R S
    _ = S.det * (P - Q * S⁻¹ * R).det := mul_comm _ _

/-! ### 2. Remark 2.4: Characteristic polynomial of the `4 × 4` quotient matrix -/

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
          M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
        M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
          M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
        M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
          M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
        M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
          M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four,
    Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three]
  have hsucc2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  have hcast2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  simp only [Matrix.submatrix_apply, Fin.succAbove, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, hsucc2, Fin.castSucc_zero, Fin.castSucc_one, hcast2,
    Fin.reduceLT, ↓reduceIte]
  norm_num
  ring

/-- **Remark 2.4** (`Distance_spectra_of_some_double_join.tex:223-227`):
Whenever `0 < n` and `m₁ ^ 2 = t ^ 2 * m / n`, the characteristic polynomial of the `4 × 4`
quotient matrix `partitionedQuotientMatrix` equals the explicit quartic polynomial
`partitionedQuarticPoly` of Theorem 2.3. -/
theorem charpoly_partitionedQuotientMatrix_eq_quarticPoly
    (a b c d : ℝ) {m n p q : ℕ} (hn : 0 < n) (s k l t m₁ : ℝ)
    (hm₁ : m₁ ^ 2 = t ^ 2 * (m : ℝ) / (n : ℝ)) :
    (partitionedQuotientMatrix a b c d m n p q s k l t).charpoly =
      partitionedQuarticPoly a b c d m n p q s k l t m₁ := by
  apply Polynomial.funext
  intro x
  rw [Matrix.eval_charpoly, partitionedQuotientMatrix_def, partitionedQuarticPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  rw [det_fin_four]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ (Fin.succ 0) := rfl
  have h3 : (3 : Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) := rfl
  simp only [Fin.isValue, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    ↓reduceIte, Fin.reduceEq]
  simp only [Matrix.of_apply, h1, h2, h3, Matrix.cons_val_succ, Matrix.cons_val_zero]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set r : ℝ := (m : ℝ) / (n : ℝ)
  have htr : t * (m : ℝ) / (n : ℝ) = t * r := mul_div_assoc t (m : ℝ) (n : ℝ)
  have hm₁r : m₁ ^ 2 = t ^ 2 * r := by rw [hm₁, mul_div_assoc]
  have hm_eq : (m : ℝ) = r * (n : ℝ) := (div_mul_cancel₀ (m : ℝ) hn_ne).symm
  rw [htr, hm₁r, hm_eq]
  ring

/-! ### 3. Orthogonal diagonalization of `C ∈ 𝒮_p(c)` with leading vector `(1/√p) 𝟏_p` -/

private lemma quadratic_upper_bound_of_isSymm {p : ℕ} {C : Matrix (Fin p) (Fin p) ℝ}
    (hC : C.IsSymm) :
    ∃ B_max : ℝ, 0 ≤ B_max ∧ ∀ w : Fin p → ℝ, w ⬝ᵥ (C *ᵥ w) ≤ B_max * (w ⬝ᵥ w) := by
  let hH : C.IsHermitian := isHermitian_of_isSymm hC
  let U : Matrix (Fin p) (Fin p) ℝ := (hH.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  let lam : Fin p → ℝ := hH.eigenvalues
  refine ⟨∑ i : Fin p, |lam i|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun w ↦ ?_⟩
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin p) ℝ := hH.eigenvectorUnitary.property
  have hUUt : U * Uᵀ = 1 := orth_mul_tr hU_orth
  have hspec : C = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hH.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  let y : Fin p → ℝ := Uᵀ *ᵥ w
  have hw_norm : w ⬝ᵥ w = y ⬝ᵥ y := by
    calc
      w ⬝ᵥ w = w ⬝ᵥ ((U * Uᵀ) *ᵥ w) := by rw [hUUt, Matrix.one_mulVec]
      _ = w ⬝ᵥ (U *ᵥ y) := by rw [← Matrix.mulVec_mulVec]
      _ = (w ᵥ* U) ⬝ᵥ y := Matrix.dotProduct_mulVec w U y
      _ = y ⬝ᵥ y := by rw [← Matrix.mulVec_transpose]
  have hw_quad : w ⬝ᵥ (C *ᵥ w) = ∑ i : Fin p, lam i * (y i) ^ 2 := by
    calc
      w ⬝ᵥ (C *ᵥ w) = w ⬝ᵥ ((U * Matrix.diagonal lam * Uᵀ) *ᵥ w) := by rw [hspec]
      _ = w ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ y)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (w ᵥ* U) ⬝ᵥ (Matrix.diagonal lam *ᵥ y) := Matrix.dotProduct_mulVec _ _ _
      _ = y ⬝ᵥ (Matrix.diagonal lam *ᵥ y) := by rw [← Matrix.mulVec_transpose]
      _ = ∑ i : Fin p, lam i * (y i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
  rw [hw_quad, hw_norm]
  calc
    ∑ i : Fin p, lam i * y i ^ 2
        ≤ ∑ i : Fin p, |lam i| * y i ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (le_abs_self (lam i)) (sq_nonneg (y i))
    _ ≤ ∑ i : Fin p, (∑ j : Fin p, |lam j|) * y i ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg (y i))
          exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (lam j)) (Finset.mem_univ i)
    _ = (∑ j : Fin p, |lam j|) * (y ⬝ᵥ y) := by
          rw [← Finset.mul_sum]
          simp only [dotProduct, sq]

/-- Every matrix `C ∈ 𝒮_p(c)` (`0 < p`) admits an orthogonal matrix `P` whose first column is
`(1 / √p) 𝟏_p` with eigenvalue `c_1 = c` and diagonalizing `C = P diag(cEig) Pᵀ`
(`Distance_spectra_of_some_double_join.tex:148`). -/
theorem exists_orthogonal_diag_of_isConstRowSumSymm {p : ℕ} (hp : 0 < p) {c : ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ} (hC : IsConstRowSumSymm C c) :
    ∃ (P : Matrix (Fin p) (Fin p) ℝ) (cEig : Fin p → ℝ),
      P ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧
      (fun r ↦ P r ⟨0, hp⟩) = ((1 : ℝ) / Real.sqrt p) • onesVec (Fin p) ∧
      cEig ⟨0, hp⟩ = c ∧
      C = P * Matrix.diagonal cEig * Pᵀ := by
  obtain ⟨B_max, _, hB_bound⟩ := quadratic_upper_bound_of_isSymm hC.1
  let u₀ : Fin p → ℝ := ((1 : ℝ) / Real.sqrt p) • onesVec (Fin p)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hu₀_norm : u₀ ⬝ᵥ u₀ = 1 := by
    simp only [u₀, dotProduct, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [one_div, ← mul_inv, Real.mul_self_sqrt hp_pos.le, mul_inv_cancel₀ hp_pos.ne']
  have hCu₀ : C *ᵥ u₀ = c • u₀ := by
    simp only [u₀, Matrix.mulVec_smul, hC.2, smul_smul, mul_comm]
  let K : ℝ := B_max - c + 1
  let C' : Matrix (Fin p) (Fin p) ℝ := C + K • Matrix.vecMulVec u₀ u₀
  have hC'_symm : C'.IsSymm := by
    ext i j
    simp only [C', Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, hC.1.apply i j, mul_comm (u₀ j) (u₀ i)]
  let hH' : C'.IsHermitian := isHermitian_of_isSymm hC'_symm
  let P₀ : Matrix (Fin p) (Fin p) ℝ := (hH'.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  let μ : Fin p → ℝ := hH'.eigenvalues
  have hP₀_orth : P₀ ∈ Matrix.orthogonalGroup (Fin p) ℝ := hH'.eigenvectorUnitary.property
  have hP₀_mul_tr : P₀ * P₀ᵀ = 1 := orth_mul_tr hP₀_orth
  have hP₀_tr_mul : P₀ᵀ * P₀ = 1 := orth_tr_mul hP₀_orth
  have hC'_spec : C' = P₀ * Matrix.diagonal μ * P₀ᵀ := by
    have hs := hH'.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hC'_mul_P₀ : C' * P₀ = P₀ * Matrix.diagonal μ := by
    rw [hC'_spec, Matrix.mul_assoc, hP₀_tr_mul, Matrix.mul_one]
  let v : Fin p → (Fin p → ℝ) := fun j r ↦ P₀ r j
  have hv_eig : ∀ j : Fin p, C' *ᵥ v j = μ j • v j := by
    intro j
    ext r
    have h1 := congrFun (congrFun hC'_mul_P₀ r) j
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, v, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      mul_comm (μ j)] using h1
  have hv_dot : ∀ i j : Fin p, v i ⬝ᵥ v j = if i = j then 1 else 0 := by
    intro i j
    have h1 := congrFun (congrFun hP₀_tr_mul i) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct, v] using h1
  have hC'u₀ : C' *ᵥ u₀ = (c + K) • u₀ := by
    have hvec : Matrix.vecMulVec u₀ u₀ *ᵥ u₀ = u₀ := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
      change u₀ r * (u₀ ⬝ᵥ u₀) = u₀ r
      rw [hu₀_norm, mul_one]
    simp only [C', Matrix.add_mulVec, Matrix.smul_mulVec, hCu₀, hvec, add_smul]
  have hmu_or_orth : ∀ j : Fin p, u₀ ⬝ᵥ v j = 0 ∨ μ j = c + K := by
    intro j
    have h1 : (C' *ᵥ u₀) ⬝ᵥ v j = u₀ ⬝ᵥ (C' *ᵥ v j) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hC'_symm.eq, dotProduct_comm]
    rw [hC'u₀, hv_eig j, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    by_cases h0 : u₀ ⬝ᵥ v j = 0
    · exact Or.inl h0
    · right
      exact mul_right_cancel₀ h0 h1.symm
  have hsum_sq : ∑ j : Fin p, (u₀ ⬝ᵥ v j) ^ 2 = 1 := by
    have h1 : P₀ᵀ *ᵥ u₀ = fun j ↦ u₀ ⬝ᵥ v j := by
      ext j
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, v, mul_comm]
    have h2 : (P₀ᵀ *ᵥ u₀) ⬝ᵥ (P₀ᵀ *ᵥ u₀) = u₀ ⬝ᵥ u₀ := by
      calc
        (P₀ᵀ *ᵥ u₀) ⬝ᵥ (P₀ᵀ *ᵥ u₀) = ((P₀ᵀ *ᵥ u₀) ᵥ* P₀ᵀ) ⬝ᵥ u₀ := by
          rw [← Matrix.dotProduct_mulVec]
        _ = (P₀ *ᵥ (P₀ᵀ *ᵥ u₀)) ⬝ᵥ u₀ := by
          rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = ((P₀ * P₀ᵀ) *ᵥ u₀) ⬝ᵥ u₀ := by rw [Matrix.mulVec_mulVec]
        _ = u₀ ⬝ᵥ u₀ := by rw [hP₀_mul_tr, Matrix.one_mulVec]
    rw [h1, hu₀_norm] at h2
    simpa only [dotProduct, sq] using h2
  have hex_j₀ : ∃ j₀ : Fin p, u₀ ⬝ᵥ v j₀ ≠ 0 := by
    by_contra h_all
    push Not at h_all
    have : ∑ j : Fin p, (u₀ ⬝ᵥ v j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [h_all j, sq, mul_zero]
    linarith
  obtain ⟨j₀, hj₀⟩ := hex_j₀
  have hmu_j₀ : μ j₀ = c + K := (hmu_or_orth j₀).resolve_left hj₀
  have horth_other : ∀ j : Fin p, j ≠ j₀ → u₀ ⬝ᵥ v j = 0 := by
    intro j hj_ne
    by_contra hj_nz
    have hmu_j : μ j = c + K := (hmu_or_orth j).resolve_left hj_nz
    let a₀ := u₀ ⬝ᵥ v j₀
    let a₁ := u₀ ⬝ᵥ v j
    let w : Fin p → ℝ := a₁ • v j₀ - a₀ • v j
    have huw : u₀ ⬝ᵥ w = 0 := by
      simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, a₀, a₁]
      ring
    have hC'w : C' *ᵥ w = (c + K) • w := by
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hv_eig, hmu_j₀, hmu_j]
      ext r
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hCw : C *ᵥ w = (c + K) • w := by
      have hvec0 : Matrix.vecMulVec u₀ u₀ *ᵥ w = 0 := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum,
          Pi.zero_apply]
        change u₀ r * (u₀ ⬝ᵥ w) = 0
        rw [huw, mul_zero]
      have h1 : C' *ᵥ w = C *ᵥ w := by
        simp only [C', Matrix.add_mulVec, Matrix.smul_mulVec, hvec0, smul_zero, add_zero]
      rw [← h1, hC'w]
    have hwnorm : w ⬝ᵥ w = a₁ ^ 2 + a₀ ^ 2 := by
      simp only [w, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hv_dot j₀ j₀, hv_dot j j, hv_dot j₀ j, hv_dot j j₀, hj_ne, Ne.symm hj_ne, ↓reduceIte]
      ring
    have hw_pos : 0 < w ⬝ᵥ w := by
      rw [hwnorm]
      positivity
    have hq1 : w ⬝ᵥ (C *ᵥ w) = (B_max + 1) * (w ⬝ᵥ w) := by
      rw [hCw, dotProduct_smul, smul_eq_mul]
      simp only [K]
      ring
    have hq2 : w ⬝ᵥ (C *ᵥ w) ≤ B_max * (w ⬝ᵥ w) := hB_bound w
    linarith
  have h_only_j₀ : (u₀ ⬝ᵥ v j₀) ^ 2 = 1 := by
    rw [← hsum_sq, Finset.sum_eq_single j₀]
    · intro j _ hj_ne
      rw [horth_other j hj_ne, sq, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j₀))
  have hu₀_eq : u₀ = (u₀ ⬝ᵥ v j₀) • v j₀ := by
    have hexpand : u₀ = P₀ *ᵥ (P₀ᵀ *ᵥ u₀) := by
      rw [Matrix.mulVec_mulVec, hP₀_mul_tr, Matrix.one_mulVec]
    ext r
    have hr := congrFun hexpand r
    rw [Matrix.mulVec, dotProduct] at hr
    rw [hr, Finset.sum_eq_single j₀]
    · simp only [Matrix.transpose_apply, Matrix.mulVec, dotProduct, v, Pi.smul_apply, smul_eq_mul,
        mul_comm]
    · intro j _ hj_ne
      have h0 : (P₀ᵀ *ᵥ u₀) j = 0 := by
        simpa only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, v, mul_comm] using
          horth_other j hj_ne
      rw [h0, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j₀))
  let s₀ : ℝ := u₀ ⬝ᵥ v j₀
  have hs₀_v : s₀ • v j₀ = u₀ := hu₀_eq.symm
  let z0 : Fin p := ⟨0, hp⟩
  let π : Equiv.Perm (Fin p) := Equiv.swap j₀ z0
  let P : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun r j ↦ (if j = z0 then s₀ else 1) * v (π j) r
  let cEig : Fin p → ℝ := fun j ↦ if j = z0 then c else μ (π j)
  have hP_col0 : (fun r ↦ P r z0) = u₀ := by
    ext r
    have hπ0 : π z0 = j₀ := Equiv.swap_apply_right j₀ z0
    simp only [P, Matrix.of_apply, ↓reduceIte, hπ0]
    exact congrFun hs₀_v r
  have hP_orth : P ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Matrix.one_apply]
    have hsum :
        (∑ x : Fin p, (if i = z0 then s₀ else 1) * v (π i) x *
            ((if j = z0 then s₀ else 1) * v (π j) x)) =
          (if i = z0 then s₀ else 1) * (if j = z0 then s₀ else 1) * (v (π i) ⬝ᵥ v (π j)) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hsum, hv_dot (π i) (π j)]
    simp only [π.injective.eq_iff]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      by_cases hi0 : i = z0
      · simp only [hi0, ↓reduceIte]
        simpa only [sq] using h_only_j₀
      · simp [hi0]
    · simp [hij]
  have hC_mul_P : C * P = P * Matrix.diagonal cEig := by
    ext r j
    by_cases hj0 : j = z0
    · subst hj0
      have hcol : (C *ᵥ fun x ↦ P x z0) r = c * P r z0 := by
        rw [hP_col0]
        have hr0 : P r z0 = u₀ r := congrFun hP_col0 r
        rw [hr0]
        simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hCu₀ r
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, cEig,
        ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, mul_comm c] using hcol
    · have hπ_ne : π j ≠ j₀ := by
        intro h_eq
        apply hj0
        exact π.injective (h_eq.trans (Equiv.swap_apply_right j₀ z0).symm)
      have horth_π : u₀ ⬝ᵥ v (π j) = 0 := horth_other (π j) hπ_ne
      have hCv_π : C *ᵥ v (π j) = μ (π j) • v (π j) := by
        have hvec0 : Matrix.vecMulVec u₀ u₀ *ᵥ v (π j) = 0 := by
          ext x
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc,
            ← Finset.mul_sum, Pi.zero_apply]
          change u₀ x * (u₀ ⬝ᵥ v (π j)) = 0
          rw [horth_π, mul_zero]
        have h1 : C' *ᵥ v (π j) = C *ᵥ v (π j) := by
          simp only [C', Matrix.add_mulVec, Matrix.smul_mulVec, hvec0, smul_zero, add_zero]
        rw [← h1, hv_eig (π j)]
      have hP_colj : (fun x ↦ P x j) = v (π j) := by
        ext x
        simp [P, hj0]
      have hcol : (C *ᵥ fun x ↦ P x j) r = cEig j * P r j := by
        rw [hP_colj]
        have hrj : P r j = v (π j) r := congrFun hP_colj r
        rw [hrj]
        simpa only [cEig, hj0, ↓reduceIte, Pi.smul_apply, smul_eq_mul] using congrFun hCv_π r
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm (cEig j)] using hcol
  have hC_eq : C = P * Matrix.diagonal cEig * Pᵀ := by
    rw [← hC_mul_P, Matrix.mul_assoc, orth_mul_tr hP_orth, Matrix.mul_one]
  exact ⟨P, cEig, hP_orth, hP_col0, by simp [cEig, z0], hC_eq⟩

/-! ### 4. Characteristic polynomial helpers for orthogonal conjugation and block diagonals -/

private lemma charpoly_orth_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M U : Matrix ι ι ℝ) (hU : U ∈ Matrix.orthogonalGroup ι ℝ) :
    (Uᵀ * M * U).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc U Uᵀ M, orth_mul_tr hU, Matrix.one_mul]

private lemma charpoly_fromBlocks_zero {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] (M₁ : Matrix μ μ ℝ) (M₂ : Matrix ν ν ℝ) :
    (Matrix.fromBlocks M₁ 0 0 M₂).charpoly = M₁.charpoly * M₂.charpoly := by
  simp only [Matrix.charpoly]
  have hmap :
      (Matrix.fromBlocks M₁ 0 0 M₂).charmatrix =
        Matrix.fromBlocks M₁.charmatrix 0 0 M₂.charmatrix := by
    ext x y
    rcases x with i | j <;> rcases y with i' | j' <;>
      simp [Matrix.charmatrix, Matrix.fromBlocks, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [hmap, Matrix.det_fromBlocks_zero₁₂]

private lemma charpoly_twoByTwoSymm (ai bi mi : ℝ) :
    (!![ai, mi; mi, bi] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      (Polynomial.X - Polynomial.C ai) * (Polynomial.X - Polynomial.C bi) -
        Polynomial.C (mi ^ 2) := by
  apply Polynomial.funext
  intro x
  rw [Matrix.eval_charpoly, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, Fin.reduceEq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C]
  ring

private lemma roots_twoByTwoQuad (ai bi mi : ℝ) :
    ((Polynomial.X - Polynomial.C ai) * (Polynomial.X - Polynomial.C bi) -
        Polynomial.C (mi ^ 2)).roots =
      {((ai + bi) + Real.sqrt ((ai - bi) ^ 2 + 4 * mi ^ 2)) / 2,
       ((ai + bi) - Real.sqrt ((ai - bi) ^ 2 + 4 * mi ^ 2)) / 2} := by
  let r₁ := ((ai + bi) + Real.sqrt ((ai - bi) ^ 2 + 4 * mi ^ 2)) / 2
  let r₂ := ((ai + bi) - Real.sqrt ((ai - bi) ^ 2 + 4 * mi ^ 2)) / 2
  have hdisc : 0 ≤ (ai - bi) ^ 2 + 4 * mi ^ 2 := by positivity
  have hfac :
      (Polynomial.X - Polynomial.C ai) * (Polynomial.X - Polynomial.C bi) -
          Polynomial.C (mi ^ 2) =
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      r₁, r₂]
    have hsq : Real.sqrt ((ai - bi) ^ 2 + 4 * mi ^ 2) ^ 2 = (ai - bi) ^ 2 + 4 * mi ^ 2 :=
      Real.sq_sqrt hdisc
    have hlin :
        (x - r₁) * (x - r₂) =
          (x - ((ai + bi) + Real.sqrt ((ai - bi) ^ 2 + 4 * mi ^ 2)) / 2) *
            (x - ((ai + bi) - Real.sqrt ((ai - bi) ^ 2 + 4 * mi ^ 2)) / 2) := rfl
    linear_combination hsq / 4
  rw [hfac, Polynomial.roots_mul ((Polynomial.monic_X_sub_C r₁).mul
    (Polynomial.monic_X_sub_C r₂)).ne_zero, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-! ### 5. Structural consequences of `SharedSVDDecomposition` (Proof of Theorem 2.3, L148) -/

private lemma sharedSVD_properties {m n : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    {a b : ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin m) (Fin n) ℝ} (hA : IsConstRowSumSymm A a) (hB : IsConstRowSumSymm B b)
    (svd : SharedSVDDecomposition hn A B M) :
    let hm : 0 < m := lt_of_lt_of_le hn hmn
    svd.bEig ⟨0, hn⟩ = b ∧
    svd.aEig ⟨0, hm⟩ = a ∧
    svd.σ ⟨0, hn⟩ ^ 2 = svd.t ^ 2 * (m : ℝ) / (n : ℝ) ∧
    svd.t ≠ 0 ∧
    (fun r ↦ svd.U r ⟨0, hm⟩) =
      (svd.t / (svd.σ ⟨0, hn⟩ * Real.sqrt n)) • onesVec (Fin m) ∧
    (svd.Uᵀ *ᵥ onesVec (Fin m)) ⟨0, hm⟩ ^ 2 = (m : ℝ) ∧
    (∀ i : Fin m, (i : ℕ) ≠ 0 → (svd.Uᵀ *ᵥ onesVec (Fin m)) i = 0) ∧
    (svd.Vᵀ *ᵥ onesVec (Fin n)) ⟨0, hn⟩ = Real.sqrt n ∧
    (∀ j : Fin n, (j : ℕ) ≠ 0 → (svd.Vᵀ *ᵥ onesVec (Fin n)) j = 0) := by
  intro hm
  let zM : Fin m := ⟨0, hm⟩
  let zN : Fin n := ⟨0, hn⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_n_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hb0 : svd.bEig zN = b := by
    have h1 := svd.b_eigvec zN
    rw [svd.first_col_v, Matrix.mulVec_smul, hB.2] at h1
    have h1_at := congrFun h1 zN
    simp only [Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one] at h1_at
    have hc : (1 : ℝ) / Real.sqrt n ≠ 0 := one_div_ne_zero hsqrt_n_ne
    exact (mul_left_cancel₀ hc (by linarith)).symm
  have hVtV : svd.Vᵀ * svd.V = 1 := orth_tr_mul svd.v_orth
  have hVt_ones :
      ∀ j : Fin n, (svd.Vᵀ *ᵥ onesVec (Fin n)) j = if j = zN then Real.sqrt n else 0 := by
    intro j
    have hones_eq : onesVec (Fin n) = Real.sqrt n • fun r ↦ svd.V r zN := by
      rw [svd.first_col_v, smul_smul, mul_one_div_cancel hsqrt_n_ne, one_smul]
    rw [hones_eq, Matrix.mulVec_smul]
    have hcol : (svd.Vᵀ *ᵥ fun r ↦ svd.V r zN) j = if j = zN then 1 else 0 := by
      have h1 := congrFun (congrFun hVtV j) zN
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mulVec,
        dotProduct] using h1
    simp only [Pi.smul_apply, hcol, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hMY0 : M *ᵥ (fun r ↦ svd.V r zN) = svd.σ zN • fun r ↦ svd.U r zM := by
    have hM_eq : M *ᵥ (fun r ↦ svd.V r zN) =
        (svd.U * rectDiag m n svd.σ * svd.Vᵀ) *ᵥ (fun r ↦ svd.V r zN) :=
      congrArg (fun X ↦ X *ᵥ fun r ↦ svd.V r zN) svd.svd_eq
    rw [hM_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hVtY0 : svd.Vᵀ *ᵥ (fun r ↦ svd.V r zN) = fun j ↦ if j = zN then 1 else 0 := by
      ext j
      have h1 := congrFun (congrFun hVtV j) zN
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mulVec,
        dotProduct] using h1
    rw [hVtY0]
    have hrect : rectDiag m n svd.σ *ᵥ (fun j ↦ if j = zN then 1 else 0) =
        fun i ↦ if i = zM then svd.σ zN else 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single zN]
      · simp [rectDiag_apply, zM, zN, Fin.ext_iff]
      · intro j _ hj_ne
        simp [hj_ne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ zN))
    rw [hrect]
    ext r
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_comm (svd.σ zN)]
  have hMY0' : M *ᵥ (fun r ↦ svd.V r zN) = (svd.t / Real.sqrt n) • onesVec (Fin m) := by
    rw [svd.first_col_v, Matrix.mulVec_smul, svd.mul_ones, smul_smul, one_div_mul_eq_div]
  have hX0_smul : svd.σ zN • (fun r ↦ svd.U r zM) = (svd.t / Real.sqrt n) • onesVec (Fin m) :=
    hMY0.symm.trans hMY0'
  have hσ0_ne : svd.σ zN ≠ 0 := svd.sigma_zero_ne
  have hX0 : (fun r ↦ svd.U r zM) = (svd.t / (svd.σ zN * Real.sqrt n)) • onesVec (Fin m) := by
    ext r
    have hr := congrFun hX0_smul r
    simp only [Pi.smul_apply, smul_eq_mul] at hr ⊢
    calc
      svd.U r zM = (svd.σ zN * svd.U r zM) / svd.σ zN :=
        (mul_div_cancel_left₀ _ hσ0_ne).symm
      _ = (svd.t / Real.sqrt n * onesVec (Fin m) r) / svd.σ zN := by rw [hr]
      _ = svd.t / (svd.σ zN * Real.sqrt n) * onesVec (Fin m) r := by ring
  have hUtU : svd.Uᵀ * svd.U = 1 := orth_tr_mul svd.u_orth
  have hX0_norm : (fun r ↦ svd.U r zM) ⬝ᵥ (fun r ↦ svd.U r zM) = 1 := by
    have h1 := congrFun (congrFun hUtU zM) zM
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
      dotProduct] using h1
  have hσ0_sq : svd.σ zN ^ 2 = svd.t ^ 2 * (m : ℝ) / (n : ℝ) := by
    rw [hX0] at hX0_norm
    simp only [dotProduct, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hX0_norm
    have hden_sq : (svd.σ zN * Real.sqrt n) ^ 2 = svd.σ zN ^ 2 * n := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
    have hden_ne : svd.σ zN ^ 2 * (n : ℝ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hσ0_ne) hn_pos.ne'
    have h2 : (m : ℝ) * svd.t ^ 2 / (svd.σ zN ^ 2 * n) = 1 := by
      calc
        (m : ℝ) * svd.t ^ 2 / (svd.σ zN ^ 2 * n)
            = (m : ℝ) * (svd.t / (svd.σ zN * Real.sqrt n) *
                (svd.t / (svd.σ zN * Real.sqrt n))) := by
              rw [← hden_sq]
              ring
        _ = 1 := hX0_norm
    rw [div_eq_iff hden_ne] at h2
    field_simp [hn_pos.ne']
    linarith
  have ht_ne : svd.t ≠ 0 := by
    intro ht0
    rw [ht0, zero_pow two_ne_zero, zero_mul, zero_div] at hσ0_sq
    exact pow_ne_zero 2 hσ0_ne hσ0_sq
  have ha0 : svd.aEig zM = a := by
    have h1 := svd.a_eigvec zM
    rw [hX0, Matrix.mulVec_smul, hA.2] at h1
    have h1_at := congrFun h1 zM
    simp only [Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one] at h1_at
    have hc : svd.t / (svd.σ zN * Real.sqrt n) ≠ 0 :=
      div_ne_zero ht_ne (mul_ne_zero hσ0_ne hsqrt_n_ne)
    exact (mul_left_cancel₀ hc (by linarith)).symm
  have hUt_ones_zero_sq : (svd.Uᵀ *ᵥ onesVec (Fin m)) zM ^ 2 = (m : ℝ) := by
    have hval : (svd.Uᵀ *ᵥ onesVec (Fin m)) zM = (m : ℝ) * (svd.t / (svd.σ zN * Real.sqrt n)) := by
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, onesVec_apply, mul_one]
      have hcol : ∑ j : Fin m, svd.U j zM =
          ∑ _j : Fin m, svd.t / (svd.σ zN * Real.sqrt n) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := congrFun hX0 j
        simpa only [Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one] using hj
      rw [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hval, mul_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le, hσ0_sq]
    have ht2_ne : svd.t ^ 2 ≠ 0 := pow_ne_zero 2 ht_ne
    field_simp [ht2_ne, hm_pos.ne', hn_pos.ne']
  have hUt_ones_other : ∀ i : Fin m, (i : ℕ) ≠ 0 → (svd.Uᵀ *ᵥ onesVec (Fin m)) i = 0 := by
    intro i hi
    have hi_ne : i ≠ zM := fun h ↦ hi (by simp [h, zM])
    have hc : svd.t / (svd.σ zN * Real.sqrt n) ≠ 0 :=
      div_ne_zero ht_ne (mul_ne_zero hσ0_ne hsqrt_n_ne)
    have hones_eq : onesVec (Fin m) =
        (svd.t / (svd.σ zN * Real.sqrt n))⁻¹ • fun r ↦ svd.U r zM := by
      rw [hX0, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hones_eq, Matrix.mulVec_smul]
    have hcol : (svd.Uᵀ *ᵥ fun r ↦ svd.U r zM) i = 0 := by
      have h1 := congrFun (congrFun hUtU i) zM
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hi_ne, ↓reduceIte,
        Matrix.mulVec, dotProduct] using h1
    simp [hcol]
  exact ⟨hb0, ha0, hσ0_sq, ht_ne, hX0, hUt_ones_zero_sq, hUt_ones_other,
    by simpa [zN] using hVt_ones zN,
    fun j hj ↦ by
      have hj_ne : j ≠ zN := fun h ↦ hj (by simp [h, zN])
      simpa [hj_ne] using hVt_ones j⟩

/-! ### 6. Permutation splitting into `4 × 4`, `(n - 1)` `2 × 2` blocks, and `1 × 1` blocks -/

/-- Index equivalence splitting `(Fin m ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)` (`0 < n ≤ m`, `0 < p`,
`0 < q`) into:
- `Fin 4`: the four leading modes `(0_m, 0_n, 0_p, 0_q)`,
- `Fin (n - 1) × Fin 2`: the `n - 1` coupled `2 × 2` blocks `((i+1)_m, (i+1)_n)`,
- `Fin (m - n) ⊕ (Fin (p - 1) ⊕ Fin (q - 1))`: the uncoupled `1 × 1` eigenvalues. -/
def partitionedIndexEquiv {m n p q : ℕ} (hn : 0 < n) (hmn : n ≤ m) (hp : 0 < p) (hq : 0 < q) :
    Fin 4 ⊕ ((Fin (n - 1) × Fin 2) ⊕ (Fin (m - n) ⊕ (Fin (p - 1) ⊕ Fin (q - 1)))) ≃
      ((Fin m ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) where
  toFun
    | Sum.inl 0 => Sum.inl (Sum.inl ⟨0, lt_of_lt_of_le hn hmn⟩)
    | Sum.inl 1 => Sum.inl (Sum.inr ⟨0, hn⟩)
    | Sum.inl 2 => Sum.inr (Sum.inl ⟨0, hp⟩)
    | Sum.inl 3 => Sum.inr (Sum.inr ⟨0, hq⟩)
    | Sum.inr (Sum.inl (i, 0)) => Sum.inl (Sum.inl ⟨i.1 + 1, by omega⟩)
    | Sum.inr (Sum.inl (i, 1)) => Sum.inl (Sum.inr ⟨i.1 + 1, by omega⟩)
    | Sum.inr (Sum.inr (Sum.inl k)) => Sum.inl (Sum.inl ⟨n + k.1, by omega⟩)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => Sum.inr (Sum.inl ⟨i.1 + 1, by omega⟩)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => Sum.inr (Sum.inr ⟨j.1 + 1, by omega⟩)
  invFun
    | Sum.inl (Sum.inl i) =>
      if _ : i.1 = 0 then Sum.inl 0
      else if hin : i.1 < n then Sum.inr (Sum.inl (⟨i.1 - 1, by omega⟩, 0))
      else Sum.inr (Sum.inr (Sum.inl ⟨i.1 - n, by omega⟩))
    | Sum.inl (Sum.inr j) =>
      if hj0 : j.1 = 0 then Sum.inl 1
      else Sum.inr (Sum.inl (⟨j.1 - 1, by omega⟩, 1))
    | Sum.inr (Sum.inl u) =>
      if hu0 : u.1 = 0 then Sum.inl 2
      else Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨u.1 - 1, by omega⟩)))
    | Sum.inr (Sum.inr v) =>
      if hv0 : v.1 = 0 then Sum.inl 3
      else Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v.1 - 1, by omega⟩)))
  left_inv x := by
    rcases x with f4 | (⟨i, f2⟩ | (k | (u | v)))
    · fin_cases f4 <;> simp
    · fin_cases f2
      · have h2 : i.1 + 1 < n := by omega
        simp [h2]
      · simp
    · have h2 : ¬(n + k.1 < n) := by omega
      simp [hn.ne', h2]
    · simp
    · simp
  right_inv y := by
    rcases y with (i | j) | (u | v)
    · by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceDIte]
        congr 2
        exact Fin.ext hi0.symm
      · by_cases hin : i.1 < n
        · simp only [hi0, ↓reduceDIte, hin]
          congr 2
          ext
          dsimp only
          omega
        · simp only [hi0, ↓reduceDIte, hin]
          congr 2
          ext
          dsimp only
          omega
    · by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceDIte]
        congr 2
        exact Fin.ext hj0.symm
      · simp only [hj0, ↓reduceDIte]
        congr 2
        ext
        dsimp only
        omega
    · by_cases hu0 : u.1 = 0
      · simp only [hu0, ↓reduceDIte]
        congr 2
        exact Fin.ext hu0.symm
      · simp only [hu0, ↓reduceDIte]
        congr 2
        ext
        dsimp only
        omega
    · by_cases hv0 : v.1 = 0
      · simp only [hv0, ↓reduceDIte]
        congr 2
        exact Fin.ext hv0.symm
      · simp only [hv0, ↓reduceDIte]
        congr 2
        ext
        dsimp only
        omega

private lemma charpoly_S4_eq_quarticPoly {m n p q : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hp : 0 < p) (hq : 0 < q) (a b c d s k l t σ0 α : ℝ)
    (hσ0_ne : σ0 ≠ 0) (ht_ne : t ≠ 0)
    (hσ0_sq : σ0 ^ 2 = t ^ 2 * (m : ℝ) / (n : ℝ))
    (hα_val : α = (m : ℝ) * (t / (σ0 * Real.sqrt n)))
    (hα_sq : α ^ 2 = (m : ℝ)) :
    (!![a, σ0, s * α * Real.sqrt p, k * α * Real.sqrt q;
        σ0, b, k * Real.sqrt n * Real.sqrt p, s * Real.sqrt n * Real.sqrt q;
        s * Real.sqrt p * α, k * Real.sqrt p * Real.sqrt n, c, l * Real.sqrt p * Real.sqrt q;
        k * Real.sqrt q * α, s * Real.sqrt q * Real.sqrt n, l * Real.sqrt q * Real.sqrt p, d] :
      Matrix (Fin 4) (Fin 4) ℝ).charpoly =
      partitionedQuarticPoly a b c d m n p q s k l t σ0 := by
  let S₄ : Matrix (Fin 4) (Fin 4) ℝ :=
    !![a, σ0, s * α * Real.sqrt p, k * α * Real.sqrt q;
       σ0, b, k * Real.sqrt n * Real.sqrt p, s * Real.sqrt n * Real.sqrt q;
       s * Real.sqrt p * α, k * Real.sqrt p * Real.sqrt n, c, l * Real.sqrt p * Real.sqrt q;
       k * Real.sqrt q * α, s * Real.sqrt q * Real.sqrt n, l * Real.sqrt q * Real.sqrt p, d]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsp_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hα_sq
    exact hm_pos.ne hα_sq
  let D_scale : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.diagonal ![α, Real.sqrt n, Real.sqrt p, Real.sqrt q]
  let D_inv : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.diagonal ![α⁻¹, (Real.sqrt n)⁻¹, (Real.sqrt p)⁻¹, (Real.sqrt q)⁻¹]
  have hD_mul : D_scale * D_inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D_scale, D_inv, hα_ne, hsn_ne, hsp_ne, hsq_ne]
  have hsn2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
  have hsp2 : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
  have hsq2 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq_pos.le
  have h01 : α⁻¹ * σ0 * Real.sqrt n = t := by
    rw [hα_val]
    have h1 : ((m : ℝ) * (t / (σ0 * Real.sqrt n)))⁻¹ * σ0 * Real.sqrt n =
        σ0 ^ 2 * n / (m * t) := by
      field_simp [hm_pos.ne', ht_ne, hσ0_ne, hsn_ne]
      rw [Real.sq_sqrt hn_pos.le]
    rw [h1, hσ0_sq]
    field_simp [hm_pos.ne', hn_pos.ne', ht_ne]
  have h10 : (Real.sqrt n)⁻¹ * σ0 * α = t * m / n := by
    rw [hα_val]
    field_simp [hσ0_ne, hsn_ne, hn_pos.ne']
    rw [Real.sq_sqrt hn_pos.le]
  have hsim : D_inv * S₄ * D_scale = partitionedQuotientMatrix a b c d m n p q s k l t := by
    have hf1 : (1 : Fin 4) = Fin.succ 0 := rfl
    have hf2 : (2 : Fin 4) = Fin.succ (Fin.succ 0) := rfl
    have hf3 : (3 : Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, D_inv, D_scale, S₄,
        partitionedQuotientMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply,
        hf1, hf2, hf3, Matrix.cons_val_succ, Matrix.cons_val_zero]
    · field_simp [hα_ne]
    · exact h01
    · calc
        α⁻¹ * (s * α * Real.sqrt p) * Real.sqrt p
            = s * (α⁻¹ * α) * (Real.sqrt p * Real.sqrt p) := by ring
        _ = s * p := by rw [inv_mul_cancel₀ hα_ne, mul_one, hsp2]
    · calc
        α⁻¹ * (k * α * Real.sqrt q) * Real.sqrt q
            = k * (α⁻¹ * α) * (Real.sqrt q * Real.sqrt q) := by ring
        _ = k * q := by rw [inv_mul_cancel₀ hα_ne, mul_one, hsq2]
    · exact h10
    · field_simp [hsn_ne]
    · calc
        (Real.sqrt n)⁻¹ * (k * Real.sqrt n * Real.sqrt p) * Real.sqrt p
            = k * ((Real.sqrt n)⁻¹ * Real.sqrt n) * (Real.sqrt p * Real.sqrt p) := by ring
        _ = k * p := by rw [inv_mul_cancel₀ hsn_ne, mul_one, hsp2]
    · calc
        (Real.sqrt n)⁻¹ * (s * Real.sqrt n * Real.sqrt q) * Real.sqrt q
            = s * ((Real.sqrt n)⁻¹ * Real.sqrt n) * (Real.sqrt q * Real.sqrt q) := by ring
        _ = s * q := by rw [inv_mul_cancel₀ hsn_ne, mul_one, hsq2]
    · calc
        (Real.sqrt p)⁻¹ * (s * Real.sqrt p * α) * α
            = s * ((Real.sqrt p)⁻¹ * Real.sqrt p) * α ^ 2 := by ring
        _ = s * m := by rw [inv_mul_cancel₀ hsp_ne, mul_one, hα_sq]
    · calc
        (Real.sqrt p)⁻¹ * (k * Real.sqrt p * Real.sqrt n) * Real.sqrt n
            = k * ((Real.sqrt p)⁻¹ * Real.sqrt p) * (Real.sqrt n * Real.sqrt n) := by ring
        _ = k * n := by rw [inv_mul_cancel₀ hsp_ne, mul_one, hsn2]
    · field_simp [hsp_ne]
    · calc
        (Real.sqrt p)⁻¹ * (l * Real.sqrt p * Real.sqrt q) * Real.sqrt q
            = l * ((Real.sqrt p)⁻¹ * Real.sqrt p) * (Real.sqrt q * Real.sqrt q) := by ring
        _ = l * q := by rw [inv_mul_cancel₀ hsp_ne, mul_one, hsq2]
    · calc
        (Real.sqrt q)⁻¹ * (k * Real.sqrt q * α) * α
            = k * ((Real.sqrt q)⁻¹ * Real.sqrt q) * α ^ 2 := by ring
        _ = k * m := by rw [inv_mul_cancel₀ hsq_ne, mul_one, hα_sq]
    · calc
        (Real.sqrt q)⁻¹ * (s * Real.sqrt q * Real.sqrt n) * Real.sqrt n
            = s * ((Real.sqrt q)⁻¹ * Real.sqrt q) * (Real.sqrt n * Real.sqrt n) := by ring
        _ = s * n := by rw [inv_mul_cancel₀ hsq_ne, mul_one, hsn2]
    · calc
        (Real.sqrt q)⁻¹ * (l * Real.sqrt q * Real.sqrt p) * Real.sqrt p
            = l * ((Real.sqrt q)⁻¹ * Real.sqrt q) * (Real.sqrt p * Real.sqrt p) := by ring
        _ = l * p := by rw [inv_mul_cancel₀ hsq_ne, mul_one, hsp2]
    · field_simp [hsq_ne]
  have hcp_sim : (D_inv * S₄ * D_scale).charpoly = S₄.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc D_scale D_inv S₄, hD_mul, Matrix.one_mul]
  rw [← hcp_sim, hsim, charpoly_partitionedQuotientMatrix_eq_quarticPoly a b c d hn _ _ _ _ _
    hσ0_sq]

/-! ### 7. Theorem 2.3: Characteristic polynomial and spectrum of `𝒫[A, B, C, D, M, s, k, l]` -/

/-- **Theorem 2.3 (characteristic polynomial form)**
(`Distance_spectra_of_some_double_join.tex:132-146, 221`, ):
For `A ∈ 𝒮_m(a)`, `B ∈ 𝒮_n(b)`, `C ∈ 𝒮_p(c)`, `D ∈ 𝒮_q(d)` with `0 < n ≤ m`, `0 < p`, `0 < q`,
shared SVD data `svd : SharedSVDDecomposition hn A B M`, and eigenvalues `cEig`, `dEig` of `C`, `D`
with `cEig 0 = c`, `dEig 0 = d`, the characteristic polynomial `det(xI - 𝒫)` factors as
`f(x) * ∏_{i=2}^n ((x - a_i)(x - b_i) - m_i^2) * ∏_{i=2}^p (x - c_i) * ∏_{j=2}^q (x - d_j) *
∏_{i=n+1}^m (x - a_i)`. -/
theorem charpoly_partitionedMatrix {m n p q : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (hp : 0 < p) (hq : 0 < q) {a b c d : ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ} {D : Matrix (Fin q) (Fin q) ℝ}
    {M : Matrix (Fin m) (Fin n) ℝ} (s k l : ℝ)
    (hA : IsConstRowSumSymm A a) (hB : IsConstRowSumSymm B b)
    (hC : IsConstRowSumSymm C c) (hD : IsConstRowSumSymm D d)
    (svd : SharedSVDDecomposition hn A B M) :
    ∃ (cEig : Fin p → ℝ) (dEig : Fin q → ℝ),
      cEig ⟨0, hp⟩ = c ∧
      C.charpoly = ∏ i : Fin p, (Polynomial.X - Polynomial.C (cEig i)) ∧
      dEig ⟨0, hq⟩ = d ∧
      D.charpoly = ∏ j : Fin q, (Polynomial.X - Polynomial.C (dEig j)) ∧
      (partitionedMatrix A B C D M s k l).charpoly =
        partitionedQuarticPoly a b c d m n p q s k l svd.t (svd.σ ⟨0, hn⟩) *
          (∏ i : Fin (n - 1),
            ((Polynomial.X - Polynomial.C (svd.aEig ⟨i.1 + 1, by omega⟩)) *
              (Polynomial.X - Polynomial.C (svd.bEig ⟨i.1 + 1, by omega⟩)) -
              Polynomial.C (svd.σ ⟨i.1 + 1, by omega⟩ ^ 2))) *
          (∏ i : Fin (p - 1), (Polynomial.X - Polynomial.C (cEig ⟨i.1 + 1, by omega⟩))) *
          (∏ j : Fin (q - 1), (Polynomial.X - Polynomial.C (dEig ⟨j.1 + 1, by omega⟩))) *
          (∏ idx : Fin (m - n),
            (Polynomial.X - Polynomial.C (svd.aEig ⟨n + idx.1, by omega⟩))) := by
  have hm : 0 < m := lt_of_lt_of_le hn hmn
  obtain ⟨P, cEig, hP_orth, hP_col0, hcEig0, hC_eq⟩ :=
    exists_orthogonal_diag_of_isConstRowSumSymm hp hC
  obtain ⟨Q, dEig, hQ_orth, hQ_col0, hdEig0, hD_eq⟩ :=
    exists_orthogonal_diag_of_isConstRowSumSymm hq hD
  have hPtCP : Pᵀ * C * P = Matrix.diagonal cEig := by
    calc
      Pᵀ * C * P = (Pᵀ * P) * Matrix.diagonal cEig * (Pᵀ * P) := by
        rw [hC_eq]
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal cEig := by
        rw [orth_tr_mul hP_orth, Matrix.one_mul, Matrix.mul_one]
  have hQtDQ : Qᵀ * D * Q = Matrix.diagonal dEig := by
    calc
      Qᵀ * D * Q = (Qᵀ * Q) * Matrix.diagonal dEig * (Qᵀ * Q) := by
        rw [hD_eq]
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal dEig := by
        rw [orth_tr_mul hQ_orth, Matrix.one_mul, Matrix.mul_one]
  have hC_cp : C.charpoly = ∏ i : Fin p, (Polynomial.X - Polynomial.C (cEig i)) := by
    rw [← charpoly_orth_conj C P hP_orth, hPtCP, Matrix.charpoly_diagonal]
  have hD_cp : D.charpoly = ∏ j : Fin q, (Polynomial.X - Polynomial.C (dEig j)) := by
    rw [← charpoly_orth_conj D Q hQ_orth, hQtDQ, Matrix.charpoly_diagonal]
  obtain ⟨hb0, ha0, hσ0_sq, ht_ne, hX0, hUt_ones_sq, hUt_ones_other, hVt_ones0, hVt_ones_other⟩ :=
    sharedSVD_properties hn hmn hA hB svd
  let UV : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks svd.U 0 0 svd.V
  let PQ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := Matrix.fromBlocks P 0 0 Q
  let W : Matrix ((Fin m ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ((Fin m ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ℝ :=
    Matrix.fromBlocks UV 0 0 PQ
  have hUV_orth : UV ∈ Matrix.orthogonalGroup (Fin m ⊕ Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp only [UV, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      orth_mul_tr svd.u_orth, orth_mul_tr svd.v_orth, Matrix.fromBlocks_one]
  have hPQ_orth : PQ ∈ Matrix.orthogonalGroup (Fin p ⊕ Fin q) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp only [PQ, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      orth_mul_tr hP_orth, orth_mul_tr hQ_orth, Matrix.fromBlocks_one]
  have hW_orth : W ∈ Matrix.orthogonalGroup ((Fin m ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp only [W, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      orth_mul_tr hUV_orth, orth_mul_tr hPQ_orth, Matrix.fromBlocks_one]
  have hUtAU : svd.Uᵀ * A * svd.U = Matrix.diagonal svd.aEig := by
    have hAU : A * svd.U = svd.U * Matrix.diagonal svd.aEig := by
      ext r i
      have hi := congrFun (svd.a_eigvec i) r
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
        mul_comm (svd.aEig i)] using hi
    rw [Matrix.mul_assoc, hAU, ← Matrix.mul_assoc, orth_tr_mul svd.u_orth, Matrix.one_mul]
  have hVtBV : svd.Vᵀ * B * svd.V = Matrix.diagonal svd.bEig := by
    have hBV : B * svd.V = svd.V * Matrix.diagonal svd.bEig := by
      ext r j
      have hj := congrFun (svd.b_eigvec j) r
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
        mul_comm (svd.bEig j)] using hj
    rw [Matrix.mul_assoc, hBV, ← Matrix.mul_assoc, orth_tr_mul svd.v_orth, Matrix.one_mul]
  have hUtMV : svd.Uᵀ * M * svd.V = rectDiag m n svd.σ := by
    have h1 : svd.Uᵀ * M * svd.V = svd.Uᵀ * (svd.U * rectDiag m n svd.σ * svd.Vᵀ) * svd.V :=
      congrArg (fun X ↦ svd.Uᵀ * X * svd.V) svd.svd_eq
    rw [h1, ← Matrix.mul_assoc svd.Uᵀ, ← Matrix.mul_assoc svd.Uᵀ, orth_tr_mul svd.u_orth,
      Matrix.one_mul, Matrix.mul_assoc, orth_tr_mul svd.v_orth, Matrix.mul_one]
  have hVtMtU : svd.Vᵀ * Mᵀ * svd.U = (rectDiag m n svd.σ)ᵀ := by
    have htr := congrArg Matrix.transpose hUtMV
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using htr
  have hPt_ones : ∀ u : Fin p, (Pᵀ *ᵥ onesVec (Fin p)) u =
      if (u : ℕ) = 0 then Real.sqrt p else 0 := by
    intro u
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hsqrt_p_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    have hones_eq : onesVec (Fin p) = Real.sqrt p • fun r ↦ P r ⟨0, hp⟩ := by
      rw [hP_col0, smul_smul, mul_one_div_cancel hsqrt_p_ne, one_smul]
    rw [hones_eq, Matrix.mulVec_smul]
    have hcol : (Pᵀ *ᵥ fun r ↦ P r ⟨0, hp⟩) u = if u = (⟨0, hp⟩ : Fin p) then 1 else 0 := by
      have h1 := congrFun (congrFun (orth_tr_mul hP_orth) u) (⟨0, hp⟩ : Fin p)
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mulVec,
        dotProduct] using h1
    simp only [Pi.smul_apply, hcol, smul_eq_mul, mul_ite, mul_one, mul_zero, Fin.ext_iff]
  have hQt_ones : ∀ v : Fin q, (Qᵀ *ᵥ onesVec (Fin q)) v =
      if (v : ℕ) = 0 then Real.sqrt q else 0 := by
    intro v
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hsqrt_q_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hones_eq : onesVec (Fin q) = Real.sqrt q • fun r ↦ Q r ⟨0, hq⟩ := by
      rw [hQ_col0, smul_smul, mul_one_div_cancel hsqrt_q_ne, one_smul]
    rw [hones_eq, Matrix.mulVec_smul]
    have hcol : (Qᵀ *ᵥ fun r ↦ Q r ⟨0, hq⟩) v = if v = (⟨0, hq⟩ : Fin q) then 1 else 0 := by
      have h1 := congrFun (congrFun (orth_tr_mul hQ_orth) v) (⟨0, hq⟩ : Fin q)
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mulVec,
        dotProduct] using h1
    simp only [Pi.smul_apply, hcol, smul_eq_mul, mul_ite, mul_one, mul_zero, Fin.ext_iff]
  have hJ_prod {μ ν : ℕ} (X : Matrix (Fin μ) (Fin μ) ℝ) (Y : Matrix (Fin ν) (Fin ν) ℝ) (r : ℝ)
      (i : Fin μ) (j : Fin ν) :
      (Xᵀ * (r • onesMatrix (Fin μ) (Fin ν)) * Y) i j =
        r * (Xᵀ *ᵥ onesVec (Fin μ)) i * (Yᵀ *ᵥ onesVec (Fin ν)) j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, onesMatrix_apply,
      smul_eq_mul, mul_one, Matrix.mulVec, dotProduct, onesVec_apply]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  let α : ℝ := (svd.Uᵀ *ᵥ onesVec (Fin m)) ⟨0, hm⟩
  have hUt_ones_all :
      ∀ i : Fin m, (svd.Uᵀ *ᵥ onesVec (Fin m)) i = if (i : ℕ) = 0 then α else 0 := by
    intro i
    by_cases hi0 : (i : ℕ) = 0
    · have hi_eq : i = ⟨0, hm⟩ := Fin.ext hi0
      simp [hi_eq, α]
    · simp [hi0, hUt_ones_other i hi0]
  have hVt_ones_all : ∀ j : Fin n, (svd.Vᵀ *ᵥ onesVec (Fin n)) j =
      if (j : ℕ) = 0 then Real.sqrt n else 0 := by
    intro j
    by_cases hj0 : (j : ℕ) = 0
    · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
      simp [hj_eq, hVt_ones0]
    · simp [hj0, hVt_ones_other j hj0]
  have hcongr4 {α₁ α₂ α₃ α₄ β : Type} (f : α₁ → α₂ → α₃ → α₄ → β)
      {a₁ a₂ : α₁} {b₁ b₂ : α₂} {c₁ c₂ : α₃} {d₁ d₂ : α₄}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
      f a₁ b₁ c₁ d₁ = f a₂ b₂ c₂ d₂ := by
    subst ha hb hc hd
    rfl
  let P_mat := partitionedMatrix A B C D M s k l
  let P_conj := Wᵀ * P_mat * W
  have hP_conj_blocks :
      P_conj =
        Matrix.fromBlocks
          (Matrix.fromBlocks (Matrix.diagonal svd.aEig) (rectDiag m n svd.σ)
            (rectDiag m n svd.σ)ᵀ (Matrix.diagonal svd.bEig))
          (Matrix.fromBlocks
            ((s * α * Real.sqrt p) • firstCornerMatrix m p)
            ((k * α * Real.sqrt q) • firstCornerMatrix m q)
            ((k * Real.sqrt n * Real.sqrt p) • firstCornerMatrix n p)
            ((s * Real.sqrt n * Real.sqrt q) • firstCornerMatrix n q))
          (Matrix.fromBlocks
            ((s * Real.sqrt p * α) • firstCornerMatrix p m)
            ((k * Real.sqrt p * Real.sqrt n) • firstCornerMatrix p n)
            ((k * Real.sqrt q * α) • firstCornerMatrix q m)
            ((s * Real.sqrt q * Real.sqrt n) • firstCornerMatrix q n))
          (Matrix.fromBlocks
            (Matrix.diagonal cEig)
            ((l * Real.sqrt p * Real.sqrt q) • firstCornerMatrix p q)
            ((l * Real.sqrt q * Real.sqrt p) • firstCornerMatrix q p)
            (Matrix.diagonal dEig)) := by
    simp only [P_conj, P_mat, partitionedMatrix_def, W, UV, PQ, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]
    refine hcongr4 Matrix.fromBlocks ?_ ?_ ?_ ?_
    · exact hcongr4 Matrix.fromBlocks hUtAU hUtMV hVtMtU hVtBV
    · refine hcongr4 Matrix.fromBlocks ?_ ?_ ?_ ?_ <;> ext i j
      · rw [hJ_prod, hUt_ones_all, hPt_ones]
        by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj, mul_assoc]
      · rw [hJ_prod, hUt_ones_all, hQt_ones]
        by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj, mul_assoc]
      · rw [hJ_prod, hVt_ones_all, hPt_ones]
        by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj, mul_assoc]
      · rw [hJ_prod, hVt_ones_all, hQt_ones]
        by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj, mul_assoc]
    · refine hcongr4 Matrix.fromBlocks ?_ ?_ ?_ ?_ <;> ext i j
      · rw [hJ_prod, hPt_ones, hUt_ones_all]
        by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj, mul_assoc]
      · rw [hJ_prod, hPt_ones, hVt_ones_all]
        by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj, mul_assoc]
      · rw [hJ_prod, hQt_ones, hUt_ones_all]
        by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj, mul_assoc]
      · rw [hJ_prod, hQt_ones, hVt_ones_all]
        by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj, mul_assoc]
    · refine hcongr4 Matrix.fromBlocks hPtCP ?_ ?_ hQtDQ
      · ext i j
        rw [hJ_prod, hPt_ones, hQt_ones]
        by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj, mul_assoc]
      · ext i j
        rw [hJ_prod, hQt_ones, hPt_ones]
        by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj, mul_assoc]
  let e := (partitionedIndexEquiv hn hmn hp hq).symm
  let S₄ : Matrix (Fin 4) (Fin 4) ℝ :=
    !![a, svd.σ ⟨0, hn⟩, s * α * Real.sqrt p, k * α * Real.sqrt q;
       svd.σ ⟨0, hn⟩, b, k * Real.sqrt n * Real.sqrt p, s * Real.sqrt n * Real.sqrt q;
       s * Real.sqrt p * α, k * Real.sqrt p * Real.sqrt n, c, l * Real.sqrt p * Real.sqrt q;
       k * Real.sqrt q * α, s * Real.sqrt q * Real.sqrt n, l * Real.sqrt q * Real.sqrt p, d]
  let B₂_mat : Matrix (Fin (n - 1) × Fin 2) (Fin (n - 1) × Fin 2) ℝ :=
    Matrix.of fun ⟨i, r₁⟩ ⟨i', r₂⟩ ↦
      if i = i' then
        (!![svd.aEig ⟨i.1 + 1, by omega⟩, svd.σ ⟨i.1 + 1, by omega⟩;
            svd.σ ⟨i.1 + 1, by omega⟩, svd.bEig ⟨i.1 + 1, by omega⟩] :
          Matrix (Fin 2) (Fin 2) ℝ) r₁ r₂
      else 0
  let tailDiagFn : Fin (m - n) ⊕ (Fin (p - 1) ⊕ Fin (q - 1)) → ℝ
    | Sum.inl idx => svd.aEig ⟨n + idx.1, by omega⟩
    | Sum.inr (Sum.inl u) => cEig ⟨u.1 + 1, by omega⟩
    | Sum.inr (Sum.inr v) => dEig ⟨v.1 + 1, by omega⟩
  have hreindex :
      Matrix.reindex e e P_conj =
        Matrix.fromBlocks S₄ 0 0 (Matrix.fromBlocks B₂_mat 0 0 (Matrix.diagonal tailDiagFn)) := by
    rw [hP_conj_blocks]
    ext x y
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, e]
    rcases x with f4 | (⟨i, r₁⟩ | (idx | (u | v))) <;>
      rcases y with g4 | (⟨i', r₂⟩ | (idx' | (u' | v')))
    · fin_cases f4 <;> fin_cases g4 <;>
        simp [partitionedIndexEquiv, S₄, ha0, hb0, hcEig0, hdEig0, rectDiag_apply]
    · fin_cases f4 <;> fin_cases r₂ <;>
        simp [partitionedIndexEquiv, rectDiag_apply, Fin.ext_iff]
    · have hne0 : (0 : ℕ) ≠ n + idx'.1 := by omega
      fin_cases f4 <;>
        simp [partitionedIndexEquiv, rectDiag_apply, Fin.ext_iff, hne0, hn.ne']
    · fin_cases f4 <;>
        simp [partitionedIndexEquiv, Fin.ext_iff]
    · fin_cases f4 <;>
        simp [partitionedIndexEquiv, Fin.ext_iff]
    · fin_cases r₁ <;> fin_cases g4 <;>
        simp [partitionedIndexEquiv, rectDiag_apply, Fin.ext_iff]
    · fin_cases r₁ <;> fin_cases r₂
      · by_cases h_ii : i = i'
        · subst h_ii
          simp [partitionedIndexEquiv, B₂_mat]
        · have hv : i.1 ≠ i'.1 := Fin.val_ne_of_ne h_ii
          simp [hv, partitionedIndexEquiv, B₂_mat, Fin.ext_iff]
      · by_cases h_ii : i = i'
        · subst h_ii
          simp [partitionedIndexEquiv, B₂_mat, rectDiag_apply]
        · have hv : i.1 ≠ i'.1 := Fin.val_ne_of_ne h_ii
          simp [h_ii, hv, partitionedIndexEquiv, B₂_mat, rectDiag_apply]
      · by_cases h_ii : i = i'
        · subst h_ii
          simp [partitionedIndexEquiv, B₂_mat, rectDiag_apply]
        · have hv : i'.1 ≠ i.1 := Fin.val_ne_of_ne (Ne.symm h_ii)
          simp [h_ii, hv, partitionedIndexEquiv, B₂_mat, rectDiag_apply]
      · by_cases h_ii : i = i'
        · subst h_ii
          simp [partitionedIndexEquiv, B₂_mat]
        · have hv : i.1 ≠ i'.1 := Fin.val_ne_of_ne h_ii
          simp [hv, partitionedIndexEquiv, B₂_mat, Fin.ext_iff]
    · fin_cases r₁
      · have hne : i.1 + 1 ≠ n + idx'.1 := by omega
        simp [partitionedIndexEquiv, Fin.ext_iff, hne]
      · have hne : n + idx'.1 ≠ i.1 + 1 := by omega
        simp [partitionedIndexEquiv, rectDiag_apply, hne]
    · fin_cases r₁ <;>
        simp [partitionedIndexEquiv]
    · fin_cases r₁ <;>
        simp [partitionedIndexEquiv]
    · fin_cases g4 <;>
        simp [partitionedIndexEquiv, rectDiag_apply, Fin.ext_iff, hn.ne']
    · fin_cases r₂
      · have hne : n + idx.1 ≠ i'.1 + 1 := by omega
        simp [partitionedIndexEquiv, Fin.ext_iff, hne]
      · have hne : n + idx.1 ≠ i'.1 + 1 := by omega
        simp [partitionedIndexEquiv, rectDiag_apply, hne]
    · by_cases h_idx : idx = idx'
      · subst h_idx
        simp [partitionedIndexEquiv, tailDiagFn]
      · have hv : idx.1 ≠ idx'.1 := Fin.val_ne_of_ne h_idx
        simp [partitionedIndexEquiv, Fin.ext_iff, h_idx, hv]
    · simp [partitionedIndexEquiv, hn.ne']
    · simp [partitionedIndexEquiv, hn.ne']
    · fin_cases g4 <;>
        simp [partitionedIndexEquiv, Fin.ext_iff]
    · fin_cases r₂ <;>
        simp [partitionedIndexEquiv]
    · simp [partitionedIndexEquiv, hn.ne']
    · by_cases h_u : u = u'
      · subst h_u
        simp [partitionedIndexEquiv, tailDiagFn]
      · have hv : u.1 ≠ u'.1 := Fin.val_ne_of_ne h_u
        simp [partitionedIndexEquiv, Fin.ext_iff, h_u, hv]
    · simp [partitionedIndexEquiv]
    · fin_cases g4 <;>
        simp [partitionedIndexEquiv, Fin.ext_iff]
    · fin_cases r₂ <;>
        simp [partitionedIndexEquiv]
    · simp [partitionedIndexEquiv, hn.ne']
    · simp [partitionedIndexEquiv]
    · by_cases h_v : v = v'
      · subst h_v
        simp [partitionedIndexEquiv, tailDiagFn]
      · have hv : v.1 ≠ v'.1 := Fin.val_ne_of_ne h_v
        simp [partitionedIndexEquiv, Fin.ext_iff, h_v, hv]
  have hα_val : α = (m : ℝ) * (svd.t / (svd.σ ⟨0, hn⟩ * Real.sqrt n)) := by
    simp only [α, Matrix.mulVec, Matrix.transpose_apply, dotProduct, onesVec_apply, mul_one]
    have hcol : ∑ j : Fin m, svd.U j ⟨0, hm⟩ =
        ∑ _j : Fin m, svd.t / (svd.σ ⟨0, hn⟩ * Real.sqrt n) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := congrFun hX0 j
      simpa only [Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one] using hj
    rw [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS₄_cp : S₄.charpoly =
      partitionedQuarticPoly a b c d m n p q s k l svd.t (svd.σ ⟨0, hn⟩) :=
    charpoly_S4_eq_quarticPoly hn hm hp hq a b c d s k l svd.t (svd.σ ⟨0, hn⟩) α
      svd.sigma_zero_ne ht_ne hσ0_sq hα_val hUt_ones_sq
  have hB₂_bt : B₂_mat.BlockTriangular Prod.fst := by
    intro x y hlt
    simp [B₂_mat, ne_of_gt hlt]
  have hB₂_cp :
      B₂_mat.charpoly =
        ∏ i : Fin (n - 1),
          ((Polynomial.X - Polynomial.C (svd.aEig ⟨i.1 + 1, by omega⟩)) *
            (Polynomial.X - Polynomial.C (svd.bEig ⟨i.1 + 1, by omega⟩)) -
            Polynomial.C (svd.σ ⟨i.1 + 1, by omega⟩ ^ 2)) := by
    rw [hB₂_bt.charpoly]
    have himg :
        Finset.image Prod.fst (Finset.univ : Finset (Fin (n - 1) × Fin 2)) = Finset.univ := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨(i, 0), rfl⟩
    rw [himg]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    let eqv2 : { x : Fin (n - 1) × Fin 2 // x.1 = i } ≃ Fin 2 :=
      { toFun := fun x ↦ x.1.2
        invFun := fun r ↦ ⟨(i, r), rfl⟩
        left_inv := fun ⟨⟨i', r⟩, h⟩ ↦ by subst h; rfl
        right_inv := fun _ ↦ rfl }
    have hre :
        Matrix.reindex eqv2 eqv2 (B₂_mat.toSquareBlock Prod.fst i) =
          (!![svd.aEig ⟨i.1 + 1, by omega⟩, svd.σ ⟨i.1 + 1, by omega⟩;
              svd.σ ⟨i.1 + 1, by omega⟩, svd.bEig ⟨i.1 + 1, by omega⟩] :
            Matrix (Fin 2) (Fin 2) ℝ) := by
      ext r₁ r₂
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, eqv2, Matrix.toSquareBlock_def, B₂_mat]
    rw [← Matrix.charpoly_reindex eqv2 (B₂_mat.toSquareBlock Prod.fst i), hre,
      charpoly_twoByTwoSymm]
  have htail_cp :
      (Matrix.diagonal tailDiagFn).charpoly =
        (∏ idx : Fin (m - n), (Polynomial.X - Polynomial.C (svd.aEig ⟨n + idx.1, by omega⟩))) *
          ((∏ u : Fin (p - 1), (Polynomial.X - Polynomial.C (cEig ⟨u.1 + 1, by omega⟩))) *
            (∏ v : Fin (q - 1), (Polynomial.X - Polynomial.C (dEig ⟨v.1 + 1, by omega⟩)))) := by
    rw [Matrix.charpoly_diagonal, Fintype.prod_sum_type, Fintype.prod_sum_type]
  refine ⟨cEig, dEig, hcEig0, hC_cp, hdEig0, hD_cp, ?_⟩
  have h1 : P_mat.charpoly = (Matrix.reindex e e P_conj).charpoly := by
    rw [Matrix.charpoly_reindex, charpoly_orth_conj P_mat W hW_orth]
  rw [h1, hreindex, charpoly_fromBlocks_zero, charpoly_fromBlocks_zero, hS₄_cp, hB₂_cp, htail_cp]
  ring

/-- **Theorem 2.3 (eigenvalue multiset form)**
(`Distance_spectra_of_some_double_join.tex:132-146`, ):
The eigenvalue multiset `(partitionedMatrix A B C D M s k l).charpoly.roots` of
`𝒫[A, B, C, D, M, s, k, l]` consists precisely of:
- `(C.charpoly.roots).erase c` (`c_2, …, c_p`) and `(D.charpoly.roots).erase d` (`d_2, …, d_q`),
- `a_{n+1}, …, a_m`,
- `((a_i + b_i) ± √((a_i - b_i)^2 + 4 m_i^2)) / 2` for `i = 2, …, n`, and
- the four real roots of `f(x) = partitionedQuarticPoly` (with `(f.roots).card = 4`). -/
theorem roots_charpoly_partitionedMatrix {m n p q : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (hp : 0 < p) (hq : 0 < q) {a b c d : ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ} {D : Matrix (Fin q) (Fin q) ℝ}
    {M : Matrix (Fin m) (Fin n) ℝ} (s k l : ℝ)
    (hA : IsConstRowSumSymm A a) (hB : IsConstRowSumSymm B b)
    (hC : IsConstRowSumSymm C c) (hD : IsConstRowSumSymm D d)
    (svd : SharedSVDDecomposition hn A B M) :
    let f := partitionedQuarticPoly a b c d m n p q s k l svd.t (svd.σ ⟨0, hn⟩)
    f.roots.card = 4 ∧
    (partitionedMatrix A B C D M s k l).charpoly.roots =
      (C.charpoly.roots.erase c + D.charpoly.roots.erase d) +
      (Finset.univ.val.map fun idx : Fin (m - n) ↦ svd.aEig ⟨n + idx.1, by omega⟩) +
      (Finset.univ.val.bind fun i : Fin (n - 1) ↦
        {((svd.aEig ⟨i.1 + 1, by omega⟩ + svd.bEig ⟨i.1 + 1, by omega⟩) +
            Real.sqrt ((svd.aEig ⟨i.1 + 1, by omega⟩ - svd.bEig ⟨i.1 + 1, by omega⟩) ^ 2 +
              4 * svd.σ ⟨i.1 + 1, by omega⟩ ^ 2)) / 2,
         ((svd.aEig ⟨i.1 + 1, by omega⟩ + svd.bEig ⟨i.1 + 1, by omega⟩) -
            Real.sqrt ((svd.aEig ⟨i.1 + 1, by omega⟩ - svd.bEig ⟨i.1 + 1, by omega⟩) ^ 2 +
              4 * svd.σ ⟨i.1 + 1, by omega⟩ ^ 2)) / 2}) +
      f.roots := by
  intro f
  obtain ⟨cEig, dEig, hc0, hC_cp, hd0, hD_cp, hP_cp⟩ :=
    charpoly_partitionedMatrix hn hmn hp hq s k l hA hB hC hD svd
  have herase_roots : ∀ {r : ℕ} (hr : 0 < r) (g : Fin r → ℝ),
      (∏ i : Fin r, (Polynomial.X - Polynomial.C (g i))).roots.erase (g ⟨0, hr⟩) =
        Finset.univ.val.map fun i : Fin (r - 1) ↦ g ⟨i.1 + 1, by omega⟩ := by
    intro r hr g
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [Fin.prod_univ_succ]
    have hmon : (∏ i : Fin r', (Polynomial.X - Polynomial.C (g i.succ))).Monic :=
      Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hmul_ne : ((Polynomial.X - Polynomial.C (g 0)) *
        ∏ i : Fin r', (Polynomial.X - Polynomial.C (g i.succ))) ≠ 0 :=
      ((Polynomial.monic_X_sub_C _).mul hmon).ne_zero
    rw [Polynomial.roots_mul hmul_ne, Polynomial.roots_X_sub_C,
      Polynomial.roots_prod _ _ hmon.ne_zero]
    simp only [Fin.zero_eta, Multiset.singleton_add, Multiset.erase_cons_head,
      Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rfl
  have hC_erase : C.charpoly.roots.erase c =
      Finset.univ.val.map fun i : Fin (p - 1) ↦ cEig ⟨i.1 + 1, by omega⟩ := by
    rw [hC_cp, ← hc0, herase_roots hp cEig]
  have hD_erase : D.charpoly.roots.erase d =
      Finset.univ.val.map fun j : Fin (q - 1) ↦ dEig ⟨j.1 + 1, by omega⟩ := by
    rw [hD_cp, ← hd0, herase_roots hq dEig]
  have hf_mon : f.Monic := monic_partitionedQuarticPoly a b c d m n p q s k l svd.t (svd.σ ⟨0, hn⟩)
  let q_quad : ℝ[X] :=
    ∏ i : Fin (n - 1),
      ((Polynomial.X - Polynomial.C (svd.aEig ⟨i.1 + 1, by omega⟩)) *
        (Polynomial.X - Polynomial.C (svd.bEig ⟨i.1 + 1, by omega⟩)) -
        Polynomial.C (svd.σ ⟨i.1 + 1, by omega⟩ ^ 2))
  have hq_quad_mon : q_quad.Monic := by
    refine Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦ ?_
    rw [← charpoly_twoByTwoSymm]
    exact Matrix.charpoly_monic _
  let q_c : ℝ[X] := ∏ i : Fin (p - 1), (Polynomial.X - Polynomial.C (cEig ⟨i.1 + 1, by omega⟩))
  have hq_c_mon : q_c.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  let q_d : ℝ[X] := ∏ j : Fin (q - 1), (Polynomial.X - Polynomial.C (dEig ⟨j.1 + 1, by omega⟩))
  have hq_d_mon : q_d.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  let q_a : ℝ[X] := ∏ idx : Fin (m - n),
    (Polynomial.X - Polynomial.C (svd.aEig ⟨n + idx.1, by omega⟩))
  have hq_a_mon : q_a.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have h5_ne := ((((hf_mon.mul hq_quad_mon).mul hq_c_mon).mul hq_d_mon).mul hq_a_mon).ne_zero
  have hroots_split :
      (partitionedMatrix A B C D M s k l).charpoly.roots =
        f.roots + q_quad.roots + q_c.roots + q_d.roots + q_a.roots := by
    change (partitionedMatrix A B C D M s k l).charpoly = f * q_quad * q_c * q_d * q_a at hP_cp
    rw [hP_cp, Polynomial.roots_mul h5_ne,
      Polynomial.roots_mul (((hf_mon.mul hq_quad_mon).mul hq_c_mon).mul hq_d_mon).ne_zero,
      Polynomial.roots_mul ((hf_mon.mul hq_quad_mon).mul hq_c_mon).ne_zero,
      Polynomial.roots_mul (hf_mon.mul hq_quad_mon).ne_zero]
  have hroots_qc : q_c.roots = C.charpoly.roots.erase c := by
    rw [hC_erase, Polynomial.roots_prod _ _ hq_c_mon.ne_zero]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hroots_qd : q_d.roots = D.charpoly.roots.erase d := by
    rw [hD_erase, Polynomial.roots_prod _ _ hq_d_mon.ne_zero]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hroots_qa : q_a.roots =
      Finset.univ.val.map fun idx : Fin (m - n) ↦ svd.aEig ⟨n + idx.1, by omega⟩ := by
    rw [Polynomial.roots_prod _ _ hq_a_mon.ne_zero]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hroots_quad :
      q_quad.roots =
        Finset.univ.val.bind fun i : Fin (n - 1) ↦
          {((svd.aEig ⟨i.1 + 1, by omega⟩ + svd.bEig ⟨i.1 + 1, by omega⟩) +
              Real.sqrt ((svd.aEig ⟨i.1 + 1, by omega⟩ - svd.bEig ⟨i.1 + 1, by omega⟩) ^ 2 +
                4 * svd.σ ⟨i.1 + 1, by omega⟩ ^ 2)) / 2,
           ((svd.aEig ⟨i.1 + 1, by omega⟩ + svd.bEig ⟨i.1 + 1, by omega⟩) -
              Real.sqrt ((svd.aEig ⟨i.1 + 1, by omega⟩ - svd.bEig ⟨i.1 + 1, by omega⟩) ^ 2 +
                4 * svd.σ ⟨i.1 + 1, by omega⟩ ^ 2)) / 2} := by
    rw [Polynomial.roots_prod _ _ hq_quad_mon.ne_zero]
    congr 1
    funext i
    exact roots_twoByTwoQuad _ _ _
  have hP_herm := isHermitian_partitionedMatrix hA.1 hB.1 hC.1 hD.1 M s k l
  have hcard_total :
      (partitionedMatrix A B C D M s k l).charpoly.roots.card = (m + n) + (p + q) := by
    rw [hP_herm.roots_charpoly_eq_eigenvalues]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin]
  have hcard_quad : q_quad.roots.card = 2 * (n - 1) := by
    rw [hroots_quad, Multiset.card_bind]
    simp only [Function.comp_apply, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton, Multiset.map_const', Finset.card_val, Finset.card_univ,
      Fintype.card_fin, Multiset.sum_replicate, smul_eq_mul]
    omega
  have hcard_qc : q_c.roots.card = p - 1 := by
    rw [hroots_qc, hC_erase, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hcard_qd : q_d.roots.card = q - 1 := by
    rw [hroots_qd, hD_erase, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hcard_qa : q_a.roots.card = m - n := by
    rw [hroots_qa, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hf_card : f.roots.card = 4 := by
    have hc_eq := congrArg Multiset.card hroots_split
    rw [hcard_total, Multiset.card_add, Multiset.card_add, Multiset.card_add, Multiset.card_add,
      hcard_quad, hcard_qc, hcard_qd, hcard_qa] at hc_eq
    omega
  refine ⟨hf_card, ?_⟩
  rw [hroots_split, hroots_qc, hroots_qd, hroots_qa, hroots_quad]
  abel

end Papers.arxiv_2209_11440

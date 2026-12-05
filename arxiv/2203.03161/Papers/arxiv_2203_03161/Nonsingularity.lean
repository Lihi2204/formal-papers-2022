module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Ling, Liqun Qi, Hong Yan, "Minimax
   principle for right eigenvalues of dual quaternion matrices and their generalized inverses"
   (v2 title: "Minimax principle for eigenvalues of dual quaternion Hermitian matrices and
   generalized inverses of dual quaternion matrices"), arXiv:2203.03161 (v2),
   https://arxiv.org/abs/2203.03161. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03161.LinearIndependence

/-!
# Nonsingularity, Quaternion Adjoint Matrix, Nullspace, and Eigenvalues of Units

Formalization of the second half of Section 3 of Chen Ling, Liqun Qi, and
Hong Yan, *Minimax principle for eigenvalues of dual quaternion Hermitian matrices and generalized
inverses of dual quaternion matrices* (`arXiv:2203.03161v2`).

## Main declarations

- **Nonsingularity, linear systems, and rank invariance**:
  `mulVec_eq_iff_eq_ringInverse_mulVec_of_isUnit`, `existsUnique_mulVec_eq_of_isUnit`,
  `mul_eq_one_imp_comm_quatDual`, `isUnit_quatDual_iff_isUnit_quatDualFst`,
  `ringInverse_quatDual_of_isUnit_quatDualFst`, `dualQuatRank_mul_of_isUnit`,
  `mulVec_eq_zero_iff_eq_zero_iff_of_isUnit`, `mulVec_isInfinitesimalVec_iff_of_isUnit`,
  `dualQuatWeakRank_mul_of_isUnit_left`, `dualQuatWeakRank_mul_eq_cols_iff_of_isUnit`.
- **Quaternion adjoint matrix, nullspace, Gram positivity, and eigenvalues of units**:
  `dualQuatAdjoint`, `dualQuatAdjoint_one`, `dualQuatAdjoint_mul`, `dualQuatAdjoint_add`,
  `dualQuatAdjoint_ringInverse`, `dualQuatNullspace`,
  `isUnit_iff_dualQuatNullspace_eq_singleton_zero`, `isUnit_iff_isUnit_dualQuatAdjoint`,
  `isUnit_dualQuatNullspace_dualQuatAdjoint_tfae`, `isUnit_quatDual_iff_dualQuatRank_eq`,
  `gram_quadForm_pos_and_isAppreciable_of_dualQuatRank_eq`,
  `isAppreciable_of_isDualQuatRightEigenvalue_of_isUnit`,
  `IsDualQuatRightEigenpair.ringInverse_of_isUnit`,
  `IsDualQuatRightEigenvalue.ringInverse_of_isUnit`.

## Source correspondence

`main.tex` (, `arXiv:2203.03161v2`):
 (`mul_eq_one_imp_comm_quatDual`),
(`isUnit_quatDual_iff_isUnit_quatDualFst`, `ringInverse_quatDual_of_isUnit_quatDualFst`),
,  (`dualQuatAdjoint`, `dualQuatAdjoint_mul`,
`dualQuatAdjoint_add`, `dualQuatAdjoint_ringInverse`), ,
(Theorem 3.12, `dualQuatNullspace`, `isUnit_dualQuatNullspace_dualQuatAdjoint_tfae`),
 (`isUnit_quatDual_iff_dualQuatRank_eq`),
(`isAppreciable_of_isDualQuatRightEigenvalue_of_isUnit`), and unlabelled Gram positivity and
inverse eigenpair propositions (`gram_quadForm_pos_and_isAppreciable_of_dualQuatRank_eq`,
`IsDualQuatRightEigenpair.ringInverse_of_isUnit`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion Matrix DualNumber DualNumber.Order

namespace Papers.arxiv_2203_03161

/-! ### 1. Nonsingularity, unique linear system solutions, and rank invariance -/

/-- For a nonsingular dual quaternion matrix `A` (`IsUnit A`), `A *ᵥ x = b` holds if and only if
`x = Ring.inverse A *ᵥ b`. -/
theorem mulVec_eq_iff_eq_ringInverse_mulVec_of_isUnit {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : IsUnit A)
    (x b : Fin m → ℍ[ℝ[ε]]) : A *ᵥ x = b ↔ x = Ring.inverse A *ᵥ b :=
  ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, Ring.inverse_mul_cancel A hA, Matrix.one_mulVec],
   fun h ↦ by rw [h, Matrix.mulVec_mulVec, Ring.mul_inverse_cancel A hA, Matrix.one_mulVec]⟩

/-- For a nonsingular dual quaternion matrix `A` (`IsUnit A`) and right-hand side `b`, the linear
system `A *ᵥ x = b` has the unique solution `x = Ring.inverse A *ᵥ b`. -/
theorem existsUnique_mulVec_eq_of_isUnit {m : ℕ} {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]}
    (hA : IsUnit A) (b : Fin m → ℍ[ℝ[ε]]) : ∃! x : Fin m → ℍ[ℝ[ε]], A *ᵥ x = b :=
  ⟨Ring.inverse A *ᵥ b, (mulVec_eq_iff_eq_ringInverse_mulVec_of_isUnit hA _ b).mpr rfl,
    fun _ hy ↦ (mulVec_eq_iff_eq_ringInverse_mulVec_of_isUnit hA _ b).mp hy⟩

/-- For square dual quaternion matrices `A, B : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]`, `A * B = 1`
implies `B * A = 1`. -/
theorem mul_eq_one_imp_comm_quatDual {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]}
    (h : A * B = 1) : B * A = 1 :=
  (mul_eq_one_iff_eq_one_mul_quatDual A B).mp h

private theorem mul_quatDualInv_eq_one {m : ℕ} {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]}
    (hA : IsUnit A.quatDualFst) :
    A * Matrix.quatDualMk (Ring.inverse A.quatDualFst)
        (-(Ring.inverse A.quatDualFst * A.quatDualSnd * Ring.inverse A.quatDualFst)) = 1 := by
  have h1 : A.quatDualFst * Ring.inverse A.quatDualFst = 1 := Ring.mul_inverse_cancel _ hA
  refine Matrix.ext_quatDual
    (by rw [Matrix.quatDualFst_mul, Matrix.quatDualFst_quatDualMk, Matrix.quatDualFst_one, h1]) ?_
  rw [Matrix.quatDualSnd_mul, Matrix.quatDualFst_quatDualMk, Matrix.quatDualSnd_quatDualMk,
    Matrix.quatDualSnd_one, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1,
    Matrix.one_mul, neg_add_cancel]

/-- A square dual quaternion matrix `A` is nonsingular (`IsUnit A`) if and only if its standard
quaternion matrix part `A.quatDualFst` is nonsingular (`IsUnit A.quatDualFst`). -/
theorem isUnit_quatDual_iff_isUnit_quatDualFst {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :
    IsUnit A ↔ IsUnit A.quatDualFst := by
  refine ⟨?_, fun hA ↦
    let hR := mul_quatDualInv_eq_one hA; ⟨⟨A, _, hR, mul_eq_one_imp_comm_quatDual hR⟩, rfl⟩⟩
  rintro ⟨u, rfl⟩
  refine ⟨⟨u.1.quatDualFst, u.2.quatDualFst, ?_, ?_⟩, rfl⟩
  · have h := congrArg Matrix.quatDualFst u.val_inv
    rwa [Matrix.quatDualFst_mul, Matrix.quatDualFst_one] at h
  · have h := congrArg Matrix.quatDualFst u.inv_val
    rwa [Matrix.quatDualFst_mul, Matrix.quatDualFst_one] at h

/-- Explicit inverse formula `A⁻¹ = A_st⁻¹ - (A_st⁻¹ * A_I * A_st⁻¹) ε` for a square dual
quaternion matrix `A` whose standard part `A.quatDualFst` is nonsingular. -/
theorem ringInverse_quatDual_of_isUnit_quatDualFst {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : IsUnit A.quatDualFst) :
    Ring.inverse A = Matrix.quatDualMk (Ring.inverse A.quatDualFst)
      (-(Ring.inverse A.quatDualFst * A.quatDualSnd * Ring.inverse A.quatDualFst)) := by
  have hR := mul_quatDualInv_eq_one hA
  exact Ring.inverse_unit ⟨A, _, hR, mul_eq_one_imp_comm_quatDual hR⟩

/-- Multiplying on the left by a nonsingular dual quaternion matrix preserves `dualQuatRank`. -/
theorem dualQuatRank_mul_of_isUnit_left {m n : ℕ} {B : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]}
    (hB : IsUnit B) (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatRank (B * A) = dualQuatRank A := by
  rw [dualQuatRank_eq_divRingRank_quatDualFst, dualQuatRank_eq_divRingRank_quatDualFst,
    Matrix.quatDualFst_mul]
  exact Matrix.divRingRank_eq_of_isUnit_mul ((isUnit_quatDual_iff_isUnit_quatDualFst B).mp hB) _

/-- Multiplying on the right by a nonsingular dual quaternion matrix preserves `dualQuatRank`. -/
theorem dualQuatRank_mul_of_isUnit_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]])
    {C : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hC : IsUnit C) :
    dualQuatRank (A * C) = dualQuatRank A := by
  rw [dualQuatRank_eq_divRingRank_quatDualFst, dualQuatRank_eq_divRingRank_quatDualFst,
    Matrix.quatDualFst_mul]
  exact Matrix.divRingRank_eq_of_mul_isUnit ((isUnit_quatDual_iff_isUnit_quatDualFst C).mp hC) _

/-- Multiplying on both sides by nonsingular dual quaternion matrices preserves `dualQuatRank`. -/
theorem dualQuatRank_mul_of_isUnit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]])
    {B : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hB : IsUnit B)
    {C : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hC : IsUnit C) :
    dualQuatRank (B * A * C) = dualQuatRank A := by
  rw [dualQuatRank_mul_of_isUnit_right _ hC, dualQuatRank_mul_of_isUnit_left hB]

/-- Multiplying a vector by a nonsingular dual quaternion matrix preserves being infinitesimal. -/
theorem isInfinitesimalVec_mulVec_iff_of_isUnit {n : ℕ} {C : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]}
    (hC : IsUnit C) (x : Fin n → ℍ[ℝ[ε]]) :
    IsInfinitesimalVec (C *ᵥ x) ↔ IsInfinitesimalVec x := by
  rw [isInfinitesimalVec_iff, isInfinitesimalVec_iff, dualVecSt_mulVec]
  have hC₀ : IsUnit C.quatDualFst := (isUnit_quatDual_iff_isUnit_quatDualFst C).mp hC
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mulVec_zero]⟩
  have h1 := congrArg (Ring.inverse C.quatDualFst *ᵥ ·) h
  rwa [Matrix.mulVec_mulVec, Ring.inverse_mul_cancel _ hC₀, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h1

/-- Multiplying on the left and right by nonsingular dual quaternion matrices `B` and `C` preserves
whether the homogeneous system has only the zero solution. -/
theorem mulVec_eq_zero_iff_eq_zero_iff_of_isUnit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]])
    {B : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hB : IsUnit B)
    {C : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hC : IsUnit C) :
    (∀ y : Fin n → ℍ[ℝ[ε]], (B * A * C) *ᵥ y = 0 → y = 0) ↔
      (∀ x : Fin n → ℍ[ℝ[ε]], A *ᵥ x = 0 → x = 0) := by
  rw [← dualQuatRank_eq_cols_iff, ← dualQuatRank_eq_cols_iff, dualQuatRank_mul_of_isUnit A hB hC]

/-- Multiplying on the left and right by nonsingular dual quaternion matrices `B` and `C` preserves
whether every solution of the homogeneous system is infinitesimal. -/
theorem mulVec_isInfinitesimalVec_iff_of_isUnit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]])
    {B : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hB : IsUnit B)
    {C : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hC : IsUnit C) :
    (∀ y : Fin n → ℍ[ℝ[ε]], (B * A * C) *ᵥ y = 0 → IsInfinitesimalVec y) ↔
      (∀ x : Fin n → ℍ[ℝ[ε]], A *ᵥ x = 0 → IsInfinitesimalVec x) := by
  have hB_zero : ∀ v : Fin m → ℍ[ℝ[ε]], B *ᵥ v = 0 ↔ v = 0 := fun v ↦ by
    rw [mulVec_eq_iff_eq_ringInverse_mulVec_of_isUnit hB v 0, Matrix.mulVec_zero]
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have hy : (B * A * C) *ᵥ (Ring.inverse C *ᵥ x) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec x C _, Ring.mul_inverse_cancel C hC, Matrix.one_mulVec, hx,
        Matrix.mulVec_zero]
    have hCinv : x = C *ᵥ (Ring.inverse C *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, Ring.mul_inverse_cancel C hC, Matrix.one_mulVec]
    rw [hCinv, isInfinitesimalVec_mulVec_iff_of_isUnit hC]; exact h (Ring.inverse C *ᵥ x) hy
  · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hB_zero, ← Matrix.mulVec_mulVec] at hy
    exact (isInfinitesimalVec_mulVec_iff_of_isUnit hC y).mp (h (C *ᵥ y) hy)

/-- Multiplying on the left by a nonsingular dual quaternion matrix preserves `dualQuatWeakRank`. -/
theorem dualQuatWeakRank_mul_of_isUnit_left {m n : ℕ} {B : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]}
    (hB : IsUnit B) (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatWeakRank (B * A) = dualQuatWeakRank A := by
  classical
  rw [dualQuatWeakRank_def, dualQuatWeakRank_def]; congr 1; ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsub : (fun k i ↦ (B * A) i (s.orderEmbOfFin rfl k)) = fun k i ↦
      (B * A.submatrix id (s.orderEmbOfFin rfl) *
        (1 : Matrix (Fin s.card) (Fin s.card) ℍ[ℝ[ε]])) i k := by
    rw [Matrix.mul_one]; funext k i; simp [Matrix.mul_apply]
  rw [hsub, isDualQuatWeaklyRightLinIndep_cols_iff_mulVec_isInfinitesimalVec,
    mulVec_isInfinitesimalVec_iff_of_isUnit _ hB isUnit_one,
    ← isDualQuatWeaklyRightLinIndep_cols_iff_mulVec_isInfinitesimalVec]; rfl

/-- Multiplying on both sides by nonsingular dual quaternion matrices preserves full weak column
rank (`dualQuatWeakRank = n`). -/
theorem dualQuatWeakRank_mul_eq_cols_iff_of_isUnit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]])
    {B : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hB : IsUnit B)
    {C : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hC : IsUnit C) :
    dualQuatWeakRank (B * A * C) = n ↔ dualQuatWeakRank A = n := by
  rw [dualQuatWeakRank_eq_cols_iff, dualQuatWeakRank_eq_cols_iff,
    mulVec_isInfinitesimalVec_iff_of_isUnit A hB hC]

/-! ### 2. Quaternion adjoint matrix `χ_A`, nullspace, and nonsingularity characterizations -/

/-- Quaternion adjoint matrix `χ_A = [A_st, 0; A_I, A_st]` in
`Matrix (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) ℍ[ℝ]` associated to `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]`. -/
def dualQuatAdjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    Matrix (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) ℍ[ℝ] :=
  Matrix.fromBlocks A.quatDualFst 0 A.quatDualSnd A.quatDualFst

/-- Definitional block formula for `dualQuatAdjoint`. -/
theorem dualQuatAdjoint_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatAdjoint A = Matrix.fromBlocks A.quatDualFst 0 A.quatDualSnd A.quatDualFst := rfl

/-- The quaternion adjoint of the zero dual quaternion matrix is `0`. -/
@[simp, grind =] theorem dualQuatAdjoint_zero {m n : ℕ} :
    dualQuatAdjoint (0 : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) = 0 := by
  rw [dualQuatAdjoint_def, Matrix.quatDualFst_zero, Matrix.quatDualSnd_zero, Matrix.fromBlocks_zero]

/-- The quaternion adjoint of the identity matrix `I_m` is `I_{2m}`. -/
@[simp, grind =] theorem dualQuatAdjoint_one {m : ℕ} :
    dualQuatAdjoint (1 : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) = 1 := by
  rw [dualQuatAdjoint_def, Matrix.quatDualFst_one, Matrix.quatDualSnd_one, Matrix.fromBlocks_one]

@[simp, grind =] theorem dualQuatAdjoint_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatAdjoint (-A) = -dualQuatAdjoint A := by
  symm
  rw [dualQuatAdjoint_def, dualQuatAdjoint_def, Matrix.fromBlocks_neg, neg_zero,
    Matrix.quatDualFst_neg, Matrix.quatDualSnd_neg]

/-- Multiplicativity of the quaternion adjoint matrix: `χ_{A * B} = χ_A * χ_B`. -/
theorem dualQuatAdjoint_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℍ[ℝ[ε]])
    (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatAdjoint (A * B) = dualQuatAdjoint A * dualQuatAdjoint B := by
  rw [dualQuatAdjoint_def, dualQuatAdjoint_def, dualQuatAdjoint_def, Matrix.fromBlocks_multiply,
    Matrix.quatDualFst_mul, Matrix.quatDualSnd_mul]; simp [add_comm]

/-- Additivity of the quaternion adjoint matrix: `χ_{A + B} = χ_A + χ_B`. -/
theorem dualQuatAdjoint_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatAdjoint (A + B) = dualQuatAdjoint A + dualQuatAdjoint B := by
  rw [dualQuatAdjoint_def, dualQuatAdjoint_def, dualQuatAdjoint_def, Matrix.fromBlocks_add,
    Matrix.quatDualFst_add, Matrix.quatDualSnd_add, add_zero]

/-- Subtraction formula for the quaternion adjoint matrix: `χ_{A - B} = χ_A - χ_B`. -/
theorem dualQuatAdjoint_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatAdjoint (A - B) = dualQuatAdjoint A - dualQuatAdjoint B := by
  rw [sub_eq_add_neg, dualQuatAdjoint_add, dualQuatAdjoint_neg, sub_eq_add_neg]

/-- For a nonsingular square dual quaternion matrix `A`, `χ_{A⁻¹} = (χ_A)⁻¹`. -/
theorem dualQuatAdjoint_ringInverse {m : ℕ} {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]}
    (hA : IsUnit A) : dualQuatAdjoint (Ring.inverse A) = Ring.inverse (dualQuatAdjoint A) := by
  have h1 : dualQuatAdjoint A * dualQuatAdjoint (Ring.inverse A) = 1 := by
    rw [← dualQuatAdjoint_mul, Ring.mul_inverse_cancel A hA, dualQuatAdjoint_one]
  have h2 : dualQuatAdjoint (Ring.inverse A) * dualQuatAdjoint A = 1 := by
    rw [← dualQuatAdjoint_mul, Ring.inverse_mul_cancel A hA, dualQuatAdjoint_one]
  exact (Ring.inverse_unit ⟨dualQuatAdjoint A, dualQuatAdjoint (Ring.inverse A), h1, h2⟩).symm

/-- Block-vector action of `χ_A` on `[x_st; x_I]` equals `[(A *ᵥ x)_st; (A *ᵥ x)_I]`. -/
theorem dualQuatAdjoint_mulVec_sumElim {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]])
    (x : Fin n → ℍ[ℝ[ε]]) :
    dualQuatAdjoint A *ᵥ Sum.elim (dualVecSt x) (dualVecInf x) =
      Sum.elim (dualVecSt (A *ᵥ x)) (dualVecInf (A *ᵥ x)) := by
  rw [dualQuatAdjoint_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.zero_mulVec, add_zero, dualVecSt_mulVec, dualVecInf_mulVec, add_comm]

/-- Right nullspace `N(A) = {x : Fin n → ℍ[ℝ[ε]] | A *ᵥ x = 0}` of a dual quaternion matrix `A`. -/
def dualQuatNullspace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) : Set (Fin n → ℍ[ℝ[ε]]) :=
  {x | A *ᵥ x = 0}

/-- Definitional formula for `dualQuatNullspace`. -/
theorem dualQuatNullspace_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatNullspace A = {x | A *ᵥ x = 0} := rfl

@[simp, grind =] theorem mem_dualQuatNullspace_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) (x : Fin n → ℍ[ℝ[ε]]) :
    x ∈ dualQuatNullspace A ↔ A *ᵥ x = 0 := Iff.rfl

/-- `0` always belongs to `dualQuatNullspace A`. -/
theorem zero_mem_dualQuatNullspace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    (0 : Fin n → ℍ[ℝ[ε]]) ∈ dualQuatNullspace A := Matrix.mulVec_zero A

/-- `dualQuatNullspace A = {0}` iff `A *ᵥ x = 0` implies `x = 0`. -/
theorem dualQuatNullspace_eq_singleton_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatNullspace A = {0} ↔ ∀ x : Fin n → ℍ[ℝ[ε]], A *ᵥ x = 0 → x = 0 := by
  rw [Set.Subset.antisymm_iff]
  refine ⟨fun ⟨hsub, _⟩ x hx ↦ Set.mem_singleton_iff.mp (hsub hx),
    fun h ↦ ⟨fun x hx ↦ Set.mem_singleton_iff.mpr (h x hx), fun _ h0 ↦ h0 ▸ Matrix.mulVec_zero A⟩⟩

/-- A square dual quaternion matrix `A` is nonsingular (`IsUnit A`) if and only if its nullspace
is `{0}`. -/
theorem isUnit_iff_dualQuatNullspace_eq_singleton_zero {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) : IsUnit A ↔ dualQuatNullspace A = {0} := by
  rw [isUnit_quatDual_iff_isUnit_quatDualFst, Matrix.isUnit_iff_divRingRank_eq, Fintype.card_fin,
    ← mulVec_eq_zero_iff_eq_zero_iff_divRingRank_quatDualFst,
    ← dualQuatNullspace_eq_singleton_zero_iff]

/-- A square dual quaternion matrix `A` is nonsingular (`IsUnit A`) if and only if its quaternion
adjoint matrix `dualQuatAdjoint A` is nonsingular (`IsUnit (dualQuatAdjoint A)`). -/
theorem isUnit_iff_isUnit_dualQuatAdjoint {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :
    IsUnit A ↔ IsUnit (dualQuatAdjoint A) := by
  refine ⟨fun hA ↦ ⟨⟨dualQuatAdjoint A, dualQuatAdjoint (Ring.inverse A), ?_, ?_⟩, rfl⟩, ?_⟩
  · rw [← dualQuatAdjoint_mul, Ring.mul_inverse_cancel A hA, dualQuatAdjoint_one]
  · rw [← dualQuatAdjoint_mul, Ring.inverse_mul_cancel A hA, dualQuatAdjoint_one]
  · rintro ⟨u, hu⟩
    rw [isUnit_quatDual_iff_isUnit_quatDualFst, Matrix.isUnit_iff_exists_mul_eq_one]
    refine ⟨u.inv.toBlocks₁₁, ?_⟩
    have hmul : dualQuatAdjoint A * u.inv = 1 := hu ▸ u.val_inv
    rw [dualQuatAdjoint_def, ← Matrix.fromBlocks_toBlocks u.inv, Matrix.fromBlocks_multiply] at hmul
    have h₁₁ := congrArg Matrix.toBlocks₁₁ hmul
    have hone : (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℍ[ℝ]).toBlocks₁₁ = 1 :=
      Matrix.ext fun i j ↦ by simp [Matrix.toBlocks₁₁, Matrix.one_apply]
    simpa [hone] using h₁₁

/-- Equivalence of nonsingularity of `A`, triviality of `dualQuatNullspace A`, and nonsingularity
of `dualQuatAdjoint A`. -/
theorem isUnit_dualQuatNullspace_dualQuatAdjoint_tfae {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :
    [IsUnit A, dualQuatNullspace A = {0}, IsUnit (dualQuatAdjoint A)].TFAE := by
  tfae_have 1 ↔ 2 := isUnit_iff_dualQuatNullspace_eq_singleton_zero A
  tfae_have 1 ↔ 3 := isUnit_iff_isUnit_dualQuatAdjoint A
  tfae_finish

/-- A square dual quaternion matrix `A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]` is nonsingular if and only
if `dualQuatRank A = m`. -/
theorem isUnit_quatDual_iff_dualQuatRank_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :
    IsUnit A ↔ dualQuatRank A = m := by
  rw [isUnit_quatDual_iff_isUnit_quatDualFst, Matrix.isUnit_iff_divRingRank_eq, Fintype.card_fin,
    dualQuatRank_eq_divRingRank_quatDualFst]

/-! ### 3. Gram quadratic form positivity and appreciable eigenvalues of nonsingular matrices -/

/-- If `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]` has full column rank `dualQuatRank A = n`, then for
every appreciable vector `x : Fin n → ℍ[ℝ[ε]]`, the Gram quadratic form `x^* (A^* A) x` is a
positive appreciable dual number. -/
theorem gram_quadForm_pos_and_isAppreciable_of_dualQuatRank_eq {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} (hA : dualQuatRank A = n)
    {x : Fin n → ℍ[ℝ[ε]]} (hx : IsAppreciableVec x) :
    dualQuatInner ((Aᴴ * A) *ᵥ x) x =
        (((dualQuatInner ((Aᴴ * A) *ᵥ x) x).re : ℝ[ε]) : ℍ[ℝ[ε]]) ∧
      0 < (dualQuatInner ((Aᴴ * A) *ᵥ x) x).re ∧
      DualNumber.IsAppreciable (dualQuatInner ((Aᴴ * A) *ᵥ x) x).re := by
  have hquad : dualQuatInner ((Aᴴ * A) *ᵥ x) x =
      dualQuatInner (A *ᵥ x) (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dualQuatInner_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [hquad]
  have hcoe : dualQuatInner (A *ᵥ x) (A *ᵥ x) =
      (((dualQuatInner (A *ᵥ x) (A *ᵥ x)).re : ℝ[ε]) : ℍ[ℝ[ε]]) := by
    nth_rw 1 [dualQuatInner_self_eq_coe_sq_dualQuatVecNorm]
    rw [sq_dualQuatVecNorm_eq_re_dualQuatInner]
  refine ⟨hcoe, fst_pos_iff_pos_and_isAppreciable.mp ?_⟩
  rw [fst_re_eq_re_dualSt, dualSt_dualQuatInner, re_quatVecInner_self]
  have hy : dualVecSt (A *ᵥ x) ≠ 0 := by
    rw [dualVecSt_mulVec]; intro h0
    have hrk : A.quatDualFst.divRingRank = n :=
      (dualQuatRank_eq_divRingRank_quatDualFst A).symm.trans hA
    have hinj := isQuatRightLinIndep_cols_iff_mulVec_eq_zero.mp
      (isQuatRightLinIndep_cols_iff_divRingRank_eq.mpr hrk)
    exact (isAppreciableVec_iff.mp hx) (hinj _ h0)
  exact sq_pos_iff.mpr (mt (quatVecNorm_eq_zero_iff _).mp hy)

/-- Every right eigenvalue of a nonsingular square dual quaternion matrix `A` is appreciable. -/
theorem isAppreciable_of_isDualQuatRightEigenvalue_of_isUnit {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : IsUnit A) {lam : ℍ[ℝ[ε]]}
    (hlam : IsDualQuatRightEigenvalue A lam) : IsAppreciable lam := by
  obtain ⟨x, hx, hAx⟩ := (isDualQuatRightEigenvalue_iff A lam).mp hlam
  rw [isAppreciable_iff]; intro h0
  have hst := congrArg dualVecSt hAx; rw [dualVecSt_mulVec] at hst
  have hrhs : dualVecSt (fun i ↦ x i * lam) = fun i ↦ dualVecSt x i * 0 :=
    funext fun i ↦ by rw [dualVecSt_apply, dualSt_mul, dualVecSt_apply, h0]
  rw [hrhs] at hst
  exact ((isUnit_quat_iff_not_isQuatRightEigenvalue_zero A.quatDualFst).mp
    ((isUnit_quatDual_iff_isUnit_quatDualFst A).mp hA))
    ((isQuatRightEigenvalue_iff A.quatDualFst 0).mpr
      ⟨dualVecSt x, isAppreciableVec_iff.mp hx, hst⟩)

/-- For any right eigenpair `(x, lam)` of a nonsingular dual quaternion matrix `A`, `lam` is
appreciable. -/
theorem IsDualQuatRightEigenpair.isAppreciable_of_isUnit {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} {x : Fin m → ℍ[ℝ[ε]]} {lam : ℍ[ℝ[ε]]}
    (heig : IsDualQuatRightEigenpair A x lam) (hA : IsUnit A) : IsAppreciable lam :=
  isAppreciable_of_isDualQuatRightEigenvalue_of_isUnit hA ⟨x, heig⟩

private theorem mulVec_smul_right_dualQuat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]])
    (v : Fin n → ℍ[ℝ[ε]]) (c : ℍ[ℝ[ε]]) :
    M *ᵥ (fun j ↦ v j * c) = fun i ↦ (M *ᵥ v) i * c := by
  funext i; simp only [Matrix.mulVec, dotProduct, ← mul_assoc, ← Finset.sum_mul]

/-- If `(x, lam)` is a right eigenpair of a nonsingular dual quaternion matrix `A`, then
`(x, Ring.inverse lam)` is a right eigenpair of `Ring.inverse A`. -/
theorem IsDualQuatRightEigenpair.ringInverse_of_isUnit {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} {x : Fin m → ℍ[ℝ[ε]]} {lam : ℍ[ℝ[ε]]}
    (heig : IsDualQuatRightEigenpair A x lam) (hA : IsUnit A) :
    IsDualQuatRightEigenpair (Ring.inverse A) x (Ring.inverse lam) := by
  have hlam : IsAppreciable lam := heig.isAppreciable_of_isUnit hA
  obtain ⟨hx, hAx⟩ := (isDualQuatRightEigenpair_iff A x lam).mp heig
  rw [isDualQuatRightEigenpair_iff]; refine ⟨hx, funext fun i ↦ ?_⟩
  have h1 := congrArg (Ring.inverse A *ᵥ ·) hAx
  rw [Matrix.mulVec_mulVec, Ring.inverse_mul_cancel A hA, Matrix.one_mulVec,
    mulVec_smul_right_dualQuat] at h1
  have hi := congrArg (· * Ring.inverse lam) (congrFun h1 i)
  rw [mul_assoc, mul_ringInverse_dualQuat_of_isAppreciable hlam, mul_one] at hi
  exact hi.symm

/-- If `lam` is a right eigenvalue of a nonsingular dual quaternion matrix `A`, then
`Ring.inverse lam` is a right eigenvalue of `Ring.inverse A`. -/
theorem IsDualQuatRightEigenvalue.ringInverse_of_isUnit {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} {lam : ℍ[ℝ[ε]]}
    (hlam : IsDualQuatRightEigenvalue A lam) (hA : IsUnit A) :
    IsDualQuatRightEigenvalue (Ring.inverse A) (Ring.inverse lam) :=
  let ⟨x, hx⟩ := hlam; ⟨x, hx.ringInverse_of_isUnit hA⟩

end Papers.arxiv_2203_03161

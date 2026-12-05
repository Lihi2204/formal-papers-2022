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

public import Mathlib.Analysis.Matrix.Normed
public import PaperLib.Algebra.DualNumber.Order
public import PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank
public import PaperLib.LinearAlgebra.Quaternion.SingularValue

/-!
# Quaternions, Quaternion Matrices, and Dual Numbers

Formalization of Subsections 2.1 and 2.2 of Chen Ling, Liqun Qi, and Hong Yan,
*Minimax principle for eigenvalues of dual quaternion Hermitian matrices and generalized inverses
of dual quaternion matrices* (`arXiv:2203.03161v2`).

## Main declarations

- **Quaternions & quaternion matrices**: `quatMatNorm`, `quatMatNorm_eq_frobenius_norm`,
  `IsQuatRightLinIndep`, `isQuatRightLinIndep_iff_linearIndependent`,
  `isQuatRightLinIndep_cols_iff_mulVec_eq_zero`, `isQuatRightLinIndep_cols_iff_divRingRank_eq`,
  `IsQuatRightEigenpair`, `IsQuatRightEigenvalue`,
  `isUnit_quat_iff_not_isQuatRightEigenvalue_zero`, `quatVecInner`, `quatVecNorm`,
  `norm_quatVecInner_le`, `AreQuatOrthogonal`, `IsQuatOrthogonalTuple`, `IsQuatOrthonormalTuple`,
  `mem_unitary_quat_iff_isQuatOrthonormalTuple_cols`,
  `mem_unitary_quat_iff_spanning_orthonormal_cols`, `quatRowInner`, `AreQuatRowOrthogonal`,
  `IsQuatRowOrthogonalTuple`, `IsQuatRowOrthonormalTuple`,
  `mem_unitary_quat_iff_isQuatRowOrthonormalTuple_rows`,
  `mem_unitary_quat_iff_spanning_orthonormal_rows`,
  `mem_unitary_quat_iff_isQuatOrthonormalTuple_star_rows`,
  `exists_isQuatOrthogonalTuple_of_unit`.
- **Dual numbers**: `pow_eq_fst_pow_add_snd`, `zpow_unit_eq_fst_zpow_add_snd`,
  `zpow_of_isAppreciable`, `not_isUnit_of_isInfinitesimal`, `not_isUnit_eps`,
  `fst_pos_iff_pos_and_isAppreciable`, `dualSqrt_mul_of_pos_of_isAppreciable`,
  `dualSqrt_sub_nonneg_of_sub_nonneg`.

## Source correspondence

`main.tex` (, `arXiv:2203.03161v2`):
Frobenius norm on `ℚ^{m×n}` (`quatMatNorm`, `quatMatNorm_eq_frobenius_norm`),
(`IsQuatRightLinIndep`),  (`isUnit_quat_iff_not_isQuatRightEigenvalue_zero`),
 (`norm_quatVecInner_le`),
(`IsQuatOrthogonalTuple`, `IsQuatOrthonormalTuple`,
`mem_unitary_quat_iff_spanning_orthonormal_cols`,
`mem_unitary_quat_iff_spanning_orthonormal_rows`, `exists_isQuatOrthogonalTuple_of_unit`),
, ,  (`pow_eq_fst_pow_add_snd`,
`zpow_unit_eq_fst_zpow_add_snd`, `zpow_of_isAppreciable`, `not_isUnit_of_isInfinitesimal`,
`dualSqrt_mul_of_pos_of_isAppreciable`, `dualSqrt_sub_nonneg_of_sub_nonneg`, and
`DualNumber.{mul_nonneg, mul_pos_of_isAppreciable, dualAbs_eq_self, lt_dualAbs_of_neg,
dualSqrt_sq_eq_dualAbs}`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion Matrix DualNumber DualNumber.Order

namespace Papers.arxiv_2203_03161

/-! ### 1. Quaternions and quaternion matrices -/

private def quatPiOpEquiv (n : ℕ) : (Fin n → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin n → ℍ[ℝ]ᵐᵒᵖ) where
  toFun x i := MulOpposite.op (x i); invFun x i := MulOpposite.unop (x i)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
  map_smul' c x := by
    funext i; change MulOpposite.op (x i * MulOpposite.unop c) = c * MulOpposite.op (x i)
    rw [MulOpposite.op_mul, MulOpposite.op_unop]

/-- A finite family `u : Fin n → Fin m → ℍ[ℝ]` is right linearly independent if the only right
`ℍ[ℝ]`-linear combination summing to `0` has all coefficients zero. -/
def IsQuatRightLinIndep {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ]) : Prop :=
  ∀ k : Fin n → ℍ[ℝ], (∑ j, fun i ↦ u j i * k j) = 0 → ∀ j, k j = 0

/-- Definitional characterization of `IsQuatRightLinIndep`. -/
theorem isQuatRightLinIndep_def {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ]) : IsQuatRightLinIndep u ↔
    ∀ k : Fin n → ℍ[ℝ], (∑ j, fun i ↦ u j i * k j) = 0 → ∀ j, k j = 0 := Iff.rfl

/-- Right linear independence of quaternion vectors is equivalent to `LinearIndependent` over
`ℍ[ℝ]ᵐᵒᵖ`. -/
@[simp, grind =] theorem isQuatRightLinIndep_iff_linearIndependent {m n : ℕ}
    (u : Fin n → Fin m → ℍ[ℝ]) : IsQuatRightLinIndep u ↔ LinearIndependent ℍ[ℝ]ᵐᵒᵖ u := by
  rw [isQuatRightLinIndep_def, Fintype.linearIndependent_iff]
  refine ⟨fun h g hg j ↦ MulOpposite.unop_injective (by
    simpa using h (fun i ↦ MulOpposite.unop (g i)) (Eq.trans (by
      funext r; simp [Finset.sum_apply, MulOpposite.smul_eq_mul_unop]) hg) j),
    fun h k hk j ↦ MulOpposite.op_injective (by
    simpa using h (fun i ↦ MulOpposite.op (k i)) (Eq.trans (by
      funext r; simp [Finset.sum_apply, MulOpposite.smul_eq_mul_unop]) hk) j)⟩

/-- Columns of `A : Matrix (Fin m) (Fin n) ℍ[ℝ]` are right linearly independent iff
`A *ᵥ x = 0` has only `x = 0`. -/
theorem isQuatRightLinIndep_cols_iff_mulVec_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℍ[ℝ]} :
    IsQuatRightLinIndep (fun j i ↦ A i j) ↔ ∀ x : Fin n → ℍ[ℝ], A *ᵥ x = 0 → x = 0 := by
  rw [isQuatRightLinIndep_def]
  refine ⟨fun h x hx ↦ funext fun j ↦ h x (Eq.trans ?_ hx) j,
    fun h k hk j ↦ congrFun (h k (Eq.trans ?_ hk)) j⟩ <;>
    · funext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply]

/-- Columns of `A : Matrix (Fin m) (Fin n) ℍ[ℝ]` are right linearly independent iff
`A.divRingRank = n`. -/
theorem isQuatRightLinIndep_cols_iff_divRingRank_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℍ[ℝ]} :
    IsQuatRightLinIndep (fun j i ↦ A i j) ↔ A.divRingRank = n := by
  rw [isQuatRightLinIndep_cols_iff_mulVec_eq_zero]
  have hfin : Module.Finite ℍ[ℝ]ᵐᵒᵖ (Fin n → ℍ[ℝ]) := Module.Finite.equiv (quatPiOpEquiv n).symm
  have hinj : (∀ x : Fin n → ℍ[ℝ], A *ᵥ x = 0 → x = 0) ↔ Function.Injective A.rightMulVecLin := by
    rw [injective_iff_map_eq_zero]; simp only [Matrix.rightMulVecLin_apply]
  rw [hinj, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have hrn := Matrix.finrank_ker_rightMulVecLin_add_divRingRank A
  rw [Fintype.card_fin] at hrn; omega

/-- A vector `x` and `lam : ℍ[ℝ]` form a right eigenpair of `A` if `x ≠ 0` and
`A *ᵥ x = fun i ↦ x i * lam`. -/
def IsQuatRightEigenpair {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ])
    (x : Fin m → ℍ[ℝ]) (lam : ℍ[ℝ]) : Prop := x ≠ 0 ∧ A *ᵥ x = fun i ↦ x i * lam

@[simp, grind =] theorem isQuatRightEigenpair_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ])
    (x : Fin m → ℍ[ℝ]) (lam : ℍ[ℝ]) :
    IsQuatRightEigenpair A x lam ↔ x ≠ 0 ∧ A *ᵥ x = fun i ↦ x i * lam := Iff.rfl

/-- A quaternion `lam : ℍ[ℝ]` is a right eigenvalue of `A` if some `x ≠ 0` satisfies
`A *ᵥ x = fun i ↦ x i * lam`. -/
def IsQuatRightEigenvalue {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ]) (lam : ℍ[ℝ]) : Prop :=
  ∃ x, IsQuatRightEigenpair A x lam

@[simp, grind =] theorem isQuatRightEigenvalue_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ])
    (lam : ℍ[ℝ]) :
    IsQuatRightEigenvalue A lam ↔ ∃ x, x ≠ 0 ∧ A *ᵥ x = fun i ↦ x i * lam := Iff.rfl

/-- A square quaternion matrix `A` is a unit iff `0` is not a right eigenvalue of `A`. -/
theorem isUnit_quat_iff_not_isQuatRightEigenvalue_zero {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℍ[ℝ]) : IsUnit A ↔ ¬ IsQuatRightEigenvalue A 0 := by
  rw [Matrix.isUnit_iff_injective_rightMulVecLin, injective_iff_map_eq_zero,
    isQuatRightEigenvalue_iff]
  simp only [Matrix.rightMulVecLin_apply, mul_zero]
  have hz : (fun _ : Fin m ↦ (0 : ℍ[ℝ])) = 0 := rfl
  rw [hz]
  exact ⟨fun h ⟨x, hx0, hAx⟩ ↦ hx0 (h x hAx), fun h x hAx ↦ by_contra fun hx0 ↦ h ⟨x, hx0, hAx⟩⟩

/-- Quaternion-valued inner product `⟨u, v⟩ = star v ⬝ᵥ u = ∑ i, star (v i) * u i`. -/
def quatVecInner {m : ℕ} (u v : Fin m → ℍ[ℝ]) : ℍ[ℝ] := star v ⬝ᵥ u

/-- Definitional formula for `quatVecInner`. -/
theorem quatVecInner_def {m : ℕ} (u v : Fin m → ℍ[ℝ]) : quatVecInner u v = star v ⬝ᵥ u := rfl

@[grind =] theorem quatVecInner_eq_sum {m : ℕ} (u v : Fin m → ℍ[ℝ]) :
    quatVecInner u v = ∑ i : Fin m, star (v i) * u i := rfl

@[simp, grind =] theorem quatVecInner_zero_left {m : ℕ} (v : Fin m → ℍ[ℝ]) :
    quatVecInner 0 v = 0 := by rw [quatVecInner_def, dotProduct_zero]

@[simp, grind =] theorem quatVecInner_zero_right {m : ℕ} (u : Fin m → ℍ[ℝ]) :
    quatVecInner u 0 = 0 := by rw [quatVecInner_def, star_zero, zero_dotProduct]

@[simp, grind =] theorem quatVecInner_neg_left {m : ℕ} (u v : Fin m → ℍ[ℝ]) :
    quatVecInner (-u) v = -quatVecInner u v := by rw [quatVecInner_def, dotProduct_neg]; rfl

@[simp, grind =] theorem quatVecInner_neg_right {m : ℕ} (u v : Fin m → ℍ[ℝ]) :
    quatVecInner u (-v) = -quatVecInner u v := by
  rw [quatVecInner_def, star_neg, neg_dotProduct]; rfl

theorem quatVecInner_add_left {m : ℕ} (u₁ u₂ v : Fin m → ℍ[ℝ]) :
    quatVecInner (u₁ + u₂) v = quatVecInner u₁ v + quatVecInner u₂ v := by
  rw [quatVecInner_def, dotProduct_add]; rfl

theorem quatVecInner_add_right {m : ℕ} (u v₁ v₂ : Fin m → ℍ[ℝ]) :
    quatVecInner u (v₁ + v₂) = quatVecInner u v₁ + quatVecInner u v₂ := by
  rw [quatVecInner_def, star_add, add_dotProduct]; rfl

theorem quatVecInner_sub_left {m : ℕ} (u₁ u₂ v : Fin m → ℍ[ℝ]) :
    quatVecInner (u₁ - u₂) v = quatVecInner u₁ v - quatVecInner u₂ v := by
  rw [quatVecInner_def, dotProduct_sub]; rfl

theorem quatVecInner_sub_right {m : ℕ} (u v₁ v₂ : Fin m → ℍ[ℝ]) :
    quatVecInner u (v₁ - v₂) = quatVecInner u v₁ - quatVecInner u v₂ := by
  rw [quatVecInner_def, star_sub, sub_dotProduct]; rfl

/-- Right `ℍ[ℝ]`-linearity in the first argument of `quatVecInner`. -/
@[simp] theorem quatVecInner_smul_left_op {m : ℕ} (u v : Fin m → ℍ[ℝ]) (α : ℍ[ℝ]) :
    quatVecInner (fun i ↦ u i * α) v = quatVecInner u v * α := by
  simp only [quatVecInner_eq_sum, ← mul_assoc, ← Finset.sum_mul]

/-- Conjugate right `ℍ[ℝ]`-linearity in the second argument of `quatVecInner`. -/
@[simp] theorem quatVecInner_smul_right_op {m : ℕ} (u v : Fin m → ℍ[ℝ]) (α : ℍ[ℝ]) :
    quatVecInner u (fun i ↦ v i * α) = star α * quatVecInner u v := by
  simp only [quatVecInner_eq_sum, star_mul, mul_assoc, ← Finset.mul_sum]

/-- Sesquilinearity `⟨u, v α + w β⟩ = star α * ⟨u, v⟩ + star β * ⟨u, w⟩`. -/
theorem quatVecInner_add_smul_right_op {m : ℕ} (u v w : Fin m → ℍ[ℝ]) (α β : ℍ[ℝ]) :
    quatVecInner u (fun i ↦ v i * α + w i * β) =
      star α * quatVecInner u v + star β * quatVecInner u w := by
  rw [show (fun i ↦ v i * α + w i * β) = (fun i ↦ v i * α) + (fun i ↦ w i * β) from rfl,
    quatVecInner_add_right, quatVecInner_smul_right_op, quatVecInner_smul_right_op]

@[simp, grind =] theorem quatVecInner_smul_left_real {m : ℕ} (r : ℝ) (u v : Fin m → ℍ[ℝ]) :
    quatVecInner (r • u) v = r • quatVecInner u v := by
  rw [quatVecInner_def, dotProduct_smul, quatVecInner_def]

@[simp, grind =] theorem quatVecInner_smul_right_real {m : ℕ} (r : ℝ) (u v : Fin m → ℍ[ℝ]) :
    quatVecInner u (r • v) = r • quatVecInner u v := by
  have hstar : star (r • v) = r • star v := funext fun i ↦ by simp
  rw [quatVecInner_def, hstar, smul_dotProduct, quatVecInner_def]

/-- Conjugate symmetry of `quatVecInner`: `star ⟨v, u⟩ = ⟨u, v⟩`. -/
theorem star_quatVecInner {m : ℕ} (u v : Fin m → ℍ[ℝ]) :
    star (quatVecInner v u) = quatVecInner u v := by simp [quatVecInner_eq_sum, star_sum]

/-- Adjoint identity for `quatVecInner`: `⟨A *ᵥ x, y⟩ = ⟨x, Aᴴ *ᵥ y⟩`. -/
theorem quatVecInner_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ])
    (x : Fin n → ℍ[ℝ]) (y : Fin m → ℍ[ℝ]) :
    quatVecInner (A *ᵥ x) y = quatVecInner x (Aᴴ *ᵥ y) := by
  rw [quatVecInner_def, quatVecInner_def, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
    Matrix.dotProduct_mulVec]

/-- Unitary invariance of `quatVecInner`. -/
theorem quatVecInner_unitary_mulVec {m : ℕ} {U : Matrix (Fin m) (Fin m) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ])) (x y : Fin m → ℍ[ℝ]) :
    quatVecInner (U *ᵥ x) (U *ᵥ y) = quatVecInner x y := by
  have hUH : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  rw [quatVecInner_mulVec, quatVecInner_def, quatVecInner_def, Matrix.mulVec_mulVec, hUH,
    Matrix.one_mulVec]

/-- Euclidean norm of a quaternion vector `u : Fin m → ℍ[ℝ]`, defined as `√(∑ i, ‖u i‖ ^ 2)`. -/
noncomputable def quatVecNorm {m : ℕ} (u : Fin m → ℍ[ℝ]) : ℝ := √(∑ i : Fin m, ‖u i‖ ^ 2)

/-- Definitional formula for `quatVecNorm`. -/
theorem quatVecNorm_def {m : ℕ} (u : Fin m → ℍ[ℝ]) :
    quatVecNorm u = √(∑ i : Fin m, ‖u i‖ ^ 2) := rfl

/-- Nonnegativity of `quatVecNorm`. -/
theorem quatVecNorm_nonneg {m : ℕ} (u : Fin m → ℍ[ℝ]) : 0 ≤ quatVecNorm u := Real.sqrt_nonneg _

/-- Squared Euclidean norm `quatVecNorm u ^ 2 = ∑ i, ‖u i‖ ^ 2`. -/
theorem sq_quatVecNorm {m : ℕ} (u : Fin m → ℍ[ℝ]) : quatVecNorm u ^ 2 = ∑ i : Fin m, ‖u i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Positivity identity `⟨u, u⟩ = (‖u‖ ^ 2 : ℍ[ℝ])` for `quatVecInner`. -/
theorem quatVecInner_self_eq_coe_sq_quatVecNorm {m : ℕ} (u : Fin m → ℍ[ℝ]) :
    quatVecInner u u = ((quatVecNorm u ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [quatVecInner_eq_sum, sq_quatVecNorm]
  simp_rw [fun i ↦ show star (u i) * u i = ((‖u i‖ ^ 2 : ℝ) : ℍ[ℝ]) by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq],
    ← Quaternion.algebraMap_def, ← map_sum]

/-- Real part of `⟨u, u⟩` equals `quatVecNorm u ^ 2`. -/
theorem re_quatVecInner_self {m : ℕ} (u : Fin m → ℍ[ℝ]) :
    (quatVecInner u u).re = quatVecNorm u ^ 2 := by
  rw [quatVecInner_self_eq_coe_sq_quatVecNorm, Quaternion.re_coe]

@[simp, grind =] theorem quatVecNorm_zero {m : ℕ} : quatVecNorm (0 : Fin m → ℍ[ℝ]) = 0 := by
  simp [quatVecNorm_def]

@[simp, grind =] theorem quatVecNorm_neg {m : ℕ} (u : Fin m → ℍ[ℝ]) :
    quatVecNorm (-u) = quatVecNorm u := by simp [quatVecNorm_def]

/-- Definiteness of `quatVecNorm`: `quatVecNorm u = 0 ↔ u = 0`. -/
theorem quatVecNorm_eq_zero_iff {m : ℕ} (u : Fin m → ℍ[ℝ]) : quatVecNorm u = 0 ↔ u = 0 := by
  rw [quatVecNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp [funext_iff]

/-- Positivity characterization for `quatVecNorm`. -/
theorem quatVecNorm_pos_iff {m : ℕ} (u : Fin m → ℍ[ℝ]) : 0 < quatVecNorm u ↔ u ≠ 0 :=
  ⟨fun h hu ↦ by subst hu; simp at h,
   fun hu ↦ lt_of_le_of_ne (quatVecNorm_nonneg u) (Ne.symm (mt (quatVecNorm_eq_zero_iff u).mp hu))⟩

/-- Right scaling of `quatVecNorm`. -/
theorem quatVecNorm_smul_right_op {m : ℕ} (u : Fin m → ℍ[ℝ]) (α : ℍ[ℝ]) :
    quatVecNorm (fun i ↦ u i * α) = quatVecNorm u * ‖α‖ := by
  rw [quatVecNorm_def, quatVecNorm_def]
  simp_rw [norm_mul, mul_pow, ← Finset.sum_mul,
    Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq (norm_nonneg α)]

/-- Real scaling of `quatVecNorm`. -/
theorem quatVecNorm_smul_real {m : ℕ} (r : ℝ) (u : Fin m → ℍ[ℝ]) :
    quatVecNorm (r • u) = |r| * quatVecNorm u := by
  rw [quatVecNorm_def, quatVecNorm_def]
  simp_rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg r)]

/-- Unitary invariance of `quatVecNorm`. -/
theorem quatVecNorm_unitary_mulVec {m : ℕ} {U : Matrix (Fin m) (Fin m) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ])) (x : Fin m → ℍ[ℝ]) :
    quatVecNorm (U *ᵥ x) = quatVecNorm x := by
  have hsq : quatVecNorm (U *ᵥ x) ^ 2 = quatVecNorm x ^ 2 := by
    rw [← re_quatVecInner_self, quatVecInner_unitary_mulVec hU, re_quatVecInner_self]
  nlinarith [quatVecNorm_nonneg (U *ᵥ x), quatVecNorm_nonneg x]

/-- **Cauchy–Schwarz inequality on `Fin m → ℍ[ℝ]`**: `‖⟨u, v⟩‖ ≤ ‖u‖ * ‖v‖`. -/
theorem norm_quatVecInner_le {m : ℕ} (u v : Fin m → ℍ[ℝ]) :
    ‖quatVecInner u v‖ ≤ quatVecNorm u * quatVecNorm v := by
  have htri : ‖quatVecInner u v‖ ≤ ∑ i : Fin m, ‖u i‖ * ‖v i‖ := by
    rw [quatVecInner_eq_sum]
    calc ‖∑ i : Fin m, star (v i) * u i‖ ≤ ∑ i : Fin m, ‖star (v i) * u i‖ := norm_sum_le _ _
      _ = ∑ i : Fin m, ‖u i‖ * ‖v i‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_mul, Quaternion.norm_star, mul_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)
  rw [← sq_quatVecNorm u, ← sq_quatVecNorm v, ← mul_pow] at hcs
  have hsum : ∑ i : Fin m, ‖u i‖ * ‖v i‖ ≤ quatVecNorm u * quatVecNorm v := by
    nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      mul_nonneg (norm_nonneg (u i)) (norm_nonneg (v i)),
      mul_nonneg (quatVecNorm_nonneg u) (quatVecNorm_nonneg v)]
  exact htri.trans hsum

/-- Two quaternion vectors `u, v` are orthogonal if `u ≠ 0`, `v ≠ 0`, and `quatVecInner u v = 0`. -/
def AreQuatOrthogonal {m : ℕ} (u v : Fin m → ℍ[ℝ]) : Prop := u ≠ 0 ∧ v ≠ 0 ∧ quatVecInner u v = 0

@[simp, grind =] theorem areQuatOrthogonal_iff {m : ℕ} (u v : Fin m → ℍ[ℝ]) :
    AreQuatOrthogonal u v ↔ u ≠ 0 ∧ v ≠ 0 ∧ quatVecInner u v = 0 := Iff.rfl

/-- Symmetry of `AreQuatOrthogonal`. -/
theorem AreQuatOrthogonal.symm {m : ℕ} {u v : Fin m → ℍ[ℝ]} (h : AreQuatOrthogonal u v) :
    AreQuatOrthogonal v u := ⟨h.2.1, h.1, by rw [← star_quatVecInner, h.2.2, star_zero]⟩

/-- An `n`-tuple `u` is orthogonal if all `u i ≠ 0` and distinct vectors have `⟨u i, u j⟩ = 0`. -/
def IsQuatOrthogonalTuple {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ]) : Prop :=
  (∀ i, u i ≠ 0) ∧ Pairwise fun i j ↦ quatVecInner (u i) (u j) = 0

@[simp, grind =] theorem isQuatOrthogonalTuple_iff {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ]) :
    IsQuatOrthogonalTuple u ↔
      (∀ i, u i ≠ 0) ∧ Pairwise fun i j ↦ quatVecInner (u i) (u j) = 0 := Iff.rfl

/-- An `n`-tuple `u` is orthonormal if it is orthogonal and `quatVecInner (u i) (u i) = 1`. -/
def IsQuatOrthonormalTuple {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ]) : Prop :=
  IsQuatOrthogonalTuple u ∧ ∀ i, quatVecInner (u i) (u i) = 1

/-- Definitional characterization of `IsQuatOrthonormalTuple`. -/
theorem isQuatOrthonormalTuple_def {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ]) :
    IsQuatOrthonormalTuple u ↔ IsQuatOrthogonalTuple u ∧ ∀ i, quatVecInner (u i) (u i) = 1 :=
  Iff.rfl

/-- Characterization of `IsQuatOrthonormalTuple` in terms of `if i = j then 1 else 0`. -/
theorem isQuatOrthonormalTuple_iff_inner_eq_ite {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ]) :
    IsQuatOrthonormalTuple u ↔ ∀ i j, quatVecInner (u i) (u j) = if i = j then 1 else 0 := by
  rw [isQuatOrthonormalTuple_def, isQuatOrthogonalTuple_iff]
  refine ⟨fun ⟨⟨_, hpair⟩, hnorm⟩ i j ↦ ?_, fun h ↦ ⟨⟨fun i hz ↦ ?_, fun i j hij ↦ by
    simpa [hij] using h i j⟩, fun i ↦ by simpa using h i i⟩⟩
  · by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]; exact hnorm i
    · rw [ite_eq_right hij]; exact hpair hij
  · have hi := h i i; rw [hz, quatVecInner_zero_left] at hi; simp at hi

@[simp, grind =] theorem isQuatOrthonormalTuple_iff {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ]) :
    IsQuatOrthonormalTuple u ↔ ∀ i j, quatVecInner (u i) (u j) = if i = j then 1 else 0 :=
  isQuatOrthonormalTuple_iff_inner_eq_ite u

/-- Every vector in an orthonormal tuple has Euclidean norm `1`. -/
theorem IsQuatOrthonormalTuple.quatVecNorm_eq_one {m n : ℕ} {u : Fin n → Fin m → ℍ[ℝ]}
    (hu : IsQuatOrthonormalTuple u) (i : Fin n) : quatVecNorm (u i) = 1 := by
  have h1 : quatVecInner (u i) (u i) = 1 := by simpa using (isQuatOrthonormalTuple_iff u).mp hu i i
  have hsq : quatVecNorm (u i) ^ 2 = 1 := by rw [← re_quatVecInner_self, h1, Quaternion.re_one]
  nlinarith [quatVecNorm_nonneg (u i)]

/-- A square quaternion matrix `U : Matrix (Fin m) (Fin m) ℍ[ℝ]` is unitary iff its columns
form an orthonormal `m`-tuple in `Fin m → ℍ[ℝ]`. -/
theorem mem_unitary_quat_iff_isQuatOrthonormalTuple_cols {m : ℕ}
    (U : Matrix (Fin m) (Fin m) ℍ[ℝ]) :
    U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]) ↔
      IsQuatOrthonormalTuple (fun j i ↦ U i j) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.mul_eq_one_iff_eq_one_mul U Uᴴ,
    and_self, isQuatOrthonormalTuple_iff_inner_eq_ite]
  constructor
  · intro hU j₁ j₂; have hij := congr_fun₂ hU j₂ j₁
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      quatVecInner_eq_sum, eq_comm] using hij
  · intro hU; refine Matrix.ext fun j₁ j₂ ↦ ?_; have hij := hU j₂ j₁
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      quatVecInner_eq_sum, eq_comm] using hij

/-- Any orthonormal `m`-tuple `u : Fin m → Fin m → ℍ[ℝ]` spans `Fin m → ℍ[ℝ]`. -/
theorem IsQuatOrthonormalTuple.eq_sum_quatVecInner {m : ℕ} {u : Fin m → Fin m → ℍ[ℝ]}
    (hu : IsQuatOrthonormalTuple u) (x : Fin m → ℍ[ℝ]) :
    x = ∑ j : Fin m, fun i ↦ u j i * quatVecInner x (u j) := by
  let U : Matrix (Fin m) (Fin m) ℍ[ℝ] := Matrix.of fun i j ↦ u j i
  have hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]) :=
    (mem_unitary_quat_iff_isQuatOrthonormalTuple_cols U).mpr hu
  have hUUH : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.2
  have hx : U *ᵥ (Uᴴ *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hUUH, Matrix.one_mulVec]
  refine hx.symm.trans ?_; funext i
  simp [U, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.sum_apply,
    quatVecInner_eq_sum, Finset.mul_sum]

/-- A square quaternion matrix `U : Matrix (Fin m) (Fin m) ℍ[ℝ]` is unitary iff its columns
form an orthonormal basis of `Fin m → ℍ[ℝ]` (both orthonormal and spanning). -/
theorem mem_unitary_quat_iff_spanning_orthonormal_cols {m : ℕ}
    (U : Matrix (Fin m) (Fin m) ℍ[ℝ]) :
    U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]) ↔
      IsQuatOrthonormalTuple (fun j i ↦ U i j) ∧
        ∀ x : Fin m → ℍ[ℝ], ∃ α : Fin m → ℍ[ℝ], x = ∑ j : Fin m, fun i ↦ U i j * α j := by
  refine ⟨fun hU ↦ ?_,
    fun ⟨horth, _⟩ ↦ (mem_unitary_quat_iff_isQuatOrthonormalTuple_cols U).mpr horth⟩
  have horth := (mem_unitary_quat_iff_isQuatOrthonormalTuple_cols U).mp hU
  exact ⟨horth, fun x ↦ ⟨fun j ↦ quatVecInner x (fun i ↦ U i j),
    horth.eq_sum_quatVecInner x⟩⟩

/-- Left-linear quaternion inner product on row vectors: `quatRowInner u v = u ⬝ᵥ star v`. -/
def quatRowInner {m : ℕ} (u v : Fin m → ℍ[ℝ]) : ℍ[ℝ] := u ⬝ᵥ star v

/-- Definitional formula for `quatRowInner`. -/
theorem quatRowInner_def {m : ℕ} (u v : Fin m → ℍ[ℝ]) : quatRowInner u v = u ⬝ᵥ star v := rfl

@[grind =] theorem quatRowInner_eq_sum {m : ℕ} (u v : Fin m → ℍ[ℝ]) :
    quatRowInner u v = ∑ i : Fin m, u i * star (v i) := rfl

@[simp, grind =] theorem quatRowInner_zero_left {m : ℕ} (v : Fin m → ℍ[ℝ]) :
    quatRowInner 0 v = 0 := by rw [quatRowInner_def, zero_dotProduct]

@[simp, grind =] theorem quatRowInner_zero_right {m : ℕ} (u : Fin m → ℍ[ℝ]) :
    quatRowInner u 0 = 0 := by rw [quatRowInner_def, star_zero, dotProduct_zero]

@[simp, grind =] theorem quatRowInner_neg_left {m : ℕ} (u v : Fin m → ℍ[ℝ]) :
    quatRowInner (-u) v = -quatRowInner u v := by rw [quatRowInner_def, neg_dotProduct]; rfl

@[simp, grind =] theorem quatRowInner_neg_right {m : ℕ} (u v : Fin m → ℍ[ℝ]) :
    quatRowInner u (-v) = -quatRowInner u v := by
  rw [quatRowInner_def, star_neg, dotProduct_neg]; rfl

@[simp] theorem quatRowInner_smul_left_op {m : ℕ} (u v : Fin m → ℍ[ℝ]) (α : ℍ[ℝ]) :
    quatRowInner (fun i ↦ α * u i) v = α * quatRowInner u v := by
  simp only [quatRowInner_eq_sum, mul_assoc, ← Finset.mul_sum]

@[simp] theorem quatRowInner_smul_right_op {m : ℕ} (u v : Fin m → ℍ[ℝ]) (α : ℍ[ℝ]) :
    quatRowInner u (fun i ↦ α * v i) = quatRowInner u v * star α := by
  simp only [quatRowInner_eq_sum, star_mul, ← mul_assoc, ← Finset.sum_mul]

/-- Conjugate symmetry of `quatRowInner`: `star (quatRowInner v u) = quatRowInner u v`. -/
theorem star_quatRowInner {m : ℕ} (u v : Fin m → ℍ[ℝ]) :
    star (quatRowInner v u) = quatRowInner u v := by simp [quatRowInner_eq_sum, star_sum]

/-- Two quaternion row vectors `u, v` are row-orthogonal if `u ≠ 0`, `v ≠ 0`, and
`quatRowInner u v = 0`. -/
def AreQuatRowOrthogonal {m : ℕ} (u v : Fin m → ℍ[ℝ]) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ quatRowInner u v = 0

@[simp, grind =] theorem areQuatRowOrthogonal_iff {m : ℕ} (u v : Fin m → ℍ[ℝ]) :
    AreQuatRowOrthogonal u v ↔ u ≠ 0 ∧ v ≠ 0 ∧ quatRowInner u v = 0 := Iff.rfl

/-- An `n`-tuple of row vectors is row-orthogonal if all `u i ≠ 0` and distinct rows have
`quatRowInner (u i) (u j) = 0`. -/
def IsQuatRowOrthogonalTuple {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ]) : Prop :=
  (∀ i, u i ≠ 0) ∧ Pairwise fun i j ↦ quatRowInner (u i) (u j) = 0

@[simp, grind =] theorem isQuatRowOrthogonalTuple_iff {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ]) :
    IsQuatRowOrthogonalTuple u ↔
      (∀ i, u i ≠ 0) ∧ Pairwise fun i j ↦ quatRowInner (u i) (u j) = 0 := Iff.rfl

/-- An `n`-tuple of row vectors is row-orthonormal if it is row-orthogonal and
`quatRowInner (u i) (u i) = 1`. -/
def IsQuatRowOrthonormalTuple {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ]) : Prop :=
  IsQuatRowOrthogonalTuple u ∧ ∀ i, quatRowInner (u i) (u i) = 1

@[simp, grind =] theorem isQuatRowOrthonormalTuple_iff {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ]) :
    IsQuatRowOrthonormalTuple u ↔ ∀ i j, quatRowInner (u i) (u j) = if i = j then 1 else 0 := by
  rw [IsQuatRowOrthonormalTuple, isQuatRowOrthogonalTuple_iff]
  refine ⟨fun ⟨⟨_, hpair⟩, hnorm⟩ i j ↦ ?_, fun h ↦ ⟨⟨fun i hz ↦ ?_, fun i j hij ↦ by
    simpa [hij] using h i j⟩, fun i ↦ by simpa using h i i⟩⟩
  · by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]; exact hnorm i
    · rw [ite_eq_right hij]; exact hpair hij
  · have hi := h i i; rw [hz, quatRowInner_zero_left] at hi; simp at hi

/-- A square quaternion matrix `U : Matrix (Fin m) (Fin m) ℍ[ℝ]` is unitary iff its rows form
a row-orthonormal `m`-tuple (`U * Uᴴ = 1`). -/
theorem mem_unitary_quat_iff_isQuatRowOrthonormalTuple_rows {m : ℕ}
    (U : Matrix (Fin m) (Fin m) ℍ[ℝ]) :
    U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]) ↔ IsQuatRowOrthonormalTuple (fun i j ↦ U i j) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, ← Matrix.mul_eq_one_iff_eq_one_mul U Uᴴ,
    and_self, isQuatRowOrthonormalTuple_iff]
  constructor
  · intro hU i₁ i₂; have hij := congr_fun₂ hU i₁ i₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      quatRowInner_eq_sum] using hij
  · intro hU; refine Matrix.ext fun i₁ i₂ ↦ ?_; have hij := hU i₁ i₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      quatRowInner_eq_sum] using hij

/-- Any row-orthonormal `m`-tuple `u : Fin m → Fin m → ℍ[ℝ]` left-spans `Fin m → ℍ[ℝ]`. -/
theorem IsQuatRowOrthonormalTuple.eq_sum_quatRowInner {m : ℕ} {u : Fin m → Fin m → ℍ[ℝ]}
    (hu : IsQuatRowOrthonormalTuple u) (x : Fin m → ℍ[ℝ]) :
    x = ∑ i : Fin m, fun j ↦ quatRowInner x (u i) * u i j := by
  let U : Matrix (Fin m) (Fin m) ℍ[ℝ] := Matrix.of u
  have hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]) :=
    (mem_unitary_quat_iff_isQuatRowOrthonormalTuple_rows U).mpr hu
  have hUHU : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  have hx : x ᵥ* (Uᴴ * U) = x := by rw [hUHU, Matrix.vecMul_one]
  rw [← Matrix.vecMul_vecMul] at hx
  refine hx.symm.trans ?_; funext j
  simp [U, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Finset.sum_apply,
    quatRowInner_eq_sum, Finset.sum_mul]

/-- A square quaternion matrix `U : Matrix (Fin m) (Fin m) ℍ[ℝ]` is unitary iff its rows form
a row-orthonormal basis of `Fin m → ℍ[ℝ]` (both row-orthonormal and left-spanning). -/
theorem mem_unitary_quat_iff_spanning_orthonormal_rows {m : ℕ}
    (U : Matrix (Fin m) (Fin m) ℍ[ℝ]) :
    U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]) ↔
      IsQuatRowOrthonormalTuple (fun i j ↦ U i j) ∧
        ∀ x : Fin m → ℍ[ℝ], ∃ α : Fin m → ℍ[ℝ], x = ∑ i : Fin m, fun j ↦ α i * U i j := by
  refine ⟨fun hU ↦ ?_,
    fun ⟨horth, _⟩ ↦ (mem_unitary_quat_iff_isQuatRowOrthonormalTuple_rows U).mpr horth⟩
  have horth := (mem_unitary_quat_iff_isQuatRowOrthonormalTuple_rows U).mp hU
  exact ⟨horth, fun x ↦ ⟨fun i ↦ quatRowInner x (fun j ↦ U i j),
    horth.eq_sum_quatRowInner x⟩⟩

/-- Equivalently, `U` is unitary iff the conjugated rows `fun i j ↦ star (U i j)` (columns of
`Uᴴ`) form an `IsQuatOrthonormalTuple`. -/
theorem mem_unitary_quat_iff_isQuatOrthonormalTuple_star_rows {m : ℕ}
    (U : Matrix (Fin m) (Fin m) ℍ[ℝ]) :
    U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]) ↔
      IsQuatOrthonormalTuple (fun i j ↦ star (U i j)) := by
  rw [← Unitary.star_mem_iff, Matrix.star_eq_conjTranspose,
    mem_unitary_quat_iff_isQuatOrthonormalTuple_cols]
  rfl

/-- Frobenius norm of a rectangular quaternion matrix `A : Matrix (Fin m) (Fin n) ℍ[ℝ]`, defined
as `√(∑ i, ∑ j, ‖A i j‖ ^ 2)`. -/
noncomputable def quatMatNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) : ℝ :=
  √(∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2)

/-- Definitional formula for `quatMatNorm`. -/
theorem quatMatNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) :
    quatMatNorm A = √(∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2) := rfl

/-- Nonnegativity of `quatMatNorm`. -/
theorem quatMatNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) : 0 ≤ quatMatNorm A :=
  Real.sqrt_nonneg _

/-- Squared Frobenius norm `quatMatNorm A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2`. -/
theorem sq_quatMatNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) :
    quatMatNorm A ^ 2 = ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =] theorem quatMatNorm_zero {m n : ℕ} :
    quatMatNorm (0 : Matrix (Fin m) (Fin n) ℍ[ℝ]) = 0 := by
  simp [quatMatNorm_def]

@[simp, grind =] theorem quatMatNorm_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) :
    quatMatNorm (-A) = quatMatNorm A := by
  simp [quatMatNorm_def]

/-- Definiteness of `quatMatNorm`: `quatMatNorm A = 0 ↔ A = 0`. -/
theorem quatMatNorm_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) :
    quatMatNorm A = 0 ↔ A = 0 := by
  rw [quatMatNorm_def,
    Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _, Finset.mem_univ,
    true_implies, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ h i j, fun h i j ↦ by simp [h]⟩

/-- Positivity characterization for `quatMatNorm`. -/
theorem quatMatNorm_pos_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) :
    0 < quatMatNorm A ↔ A ≠ 0 :=
  ⟨fun h h0 ↦ by subst h0; simp at h,
   fun h0 ↦ lt_of_le_of_ne (quatMatNorm_nonneg A) (Ne.symm (mt (quatMatNorm_eq_zero_iff A).mp h0))⟩

/-- Conjugate transposition preserves `quatMatNorm`. -/
@[simp, grind =] theorem quatMatNorm_conjTranspose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) : quatMatNorm Aᴴ = quatMatNorm A := by
  rw [quatMatNorm_def, quatMatNorm_def, Finset.sum_comm]
  simp [Matrix.conjTranspose_apply]

/-- Column-vector specialization: the Frobenius norm of a single-column matrix equals
`quatVecNorm`. -/
theorem quatMatNorm_col_eq_quatVecNorm {m : ℕ} (u : Fin m → ℍ[ℝ]) :
    quatMatNorm (Matrix.of fun i (_ : Fin 1) ↦ u i) = quatVecNorm u := by
  simp [quatMatNorm_def, quatVecNorm_def]

open scoped Matrix.Norms.Frobenius in
/-- `quatMatNorm` coincides with Mathlib's Frobenius norm `‖A‖` under `Matrix.Norms.Frobenius`. -/
theorem quatMatNorm_eq_frobenius_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) :
    quatMatNorm A = ‖A‖ := by
  rw [quatMatNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

/-- Every unit quaternion vector `u₁ : Fin m → ℍ[ℝ]` extends to an orthogonal `m`-tuple of unit
vectors with first vector `u₁`. -/
theorem exists_isQuatOrthogonalTuple_of_unit {m : ℕ} {u₁ : Fin m → ℍ[ℝ]}
    (hu₁ : quatVecNorm u₁ = 1) : ∃ u : Fin m → Fin m → ℍ[ℝ],
      (∃ h0 : 0 < m, u ⟨0, h0⟩ = u₁) ∧ (∀ i, quatVecNorm (u i) = 1) ∧ IsQuatOrthogonalTuple u := by
  have hm : 0 < m := by_contra fun h ↦ by
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
    subst hm0; simp [quatVecNorm_def] at hu₁
  have h1 : star u₁ ⬝ᵥ u₁ = 1 := by
    rw [← quatVecInner_def, quatVecInner_self_eq_coe_sq_quatVecNorm, hu₁, one_pow,
      Quaternion.coe_one]
  let v : Fin 1 → Fin m → ℍ[ℝ] := fun _ ↦ u₁
  have hv : ∀ a b : Fin 1, star (v a) ⬝ᵥ v b = if a = b then 1 else 0 := fun a b ↦ by
    cases Subsingleton.elim a b; simpa [v] using h1
  obtain ⟨U, hU⟩ := Matrix.exists_quatUnitary_ext_orthonormal (Nat.succ_le_of_lt hm) v hv
  have horthon : IsQuatOrthonormalTuple (fun j i ↦ U.1 i j) :=
    (mem_unitary_quat_iff_isQuatOrthonormalTuple_cols U.1).mp U.2
  refine ⟨fun j i ↦ U.1 i j, ⟨hm, ?_⟩, fun i ↦ horthon.quatVecNorm_eq_one i, horthon.1⟩
  funext i; have hi := congrFun (hU 0) i
  rw [Matrix.mulVec_single_one, show Fin.castLE (Nat.succ_le_of_lt hm) 0 = ⟨0, hm⟩ from rfl] at hi
  simpa [v] using hi

/-! ### 2. Dual numbers -/

/-- Power formula `q ^ k = ⟨q.fst ^ k, (k : ℝ) * q.fst ^ (k - 1) * q.snd⟩` on `ℝ[ε]` for
natural exponents `k : ℕ`. -/
theorem pow_eq_fst_pow_add_snd {q : ℝ[ε]} (k : ℕ) :
    q ^ k = ⟨q.fst ^ k, (k : ℝ) * q.fst ^ (k - 1) * q.snd⟩ := by
  induction k with
  | zero => apply TrivSqZeroExt.ext <;> simp
  | succ n ih =>
    rw [pow_succ]; apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul, ih, TrivSqZeroExt.fst_mk, TrivSqZeroExt.fst_mk, ← pow_succ]
    · rw [DualNumber.snd_mul, ih, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, TrivSqZeroExt.snd_mk]
      cases n with
      | zero => simp
      | succ m => simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, pow_succ]; ring

/-- Integer power formula for unit (appreciable) dual numbers `u : ℝ[ε]ˣ` and any `k : ℤ`:
`((u ^ k : ℝ[ε]ˣ) : ℝ[ε]) = ⟨u.val.fst ^ k, (k : ℝ) * u.val.fst ^ (k - 1) * u.val.snd⟩`. -/
theorem zpow_unit_eq_fst_zpow_add_snd (u : ℝ[ε]ˣ) (k : ℤ) :
    ((u ^ k : ℝ[ε]ˣ) : ℝ[ε]) = ⟨u.val.fst ^ k, (k : ℝ) * u.val.fst ^ (k - 1) * u.val.snd⟩ := by
  have ha : u.val.fst ≠ 0 := (DualNumber.isUnit_iff_isAppreciable.mp u.isUnit).fst_ne_zero
  have hinv_val : ((u⁻¹ : ℝ[ε]ˣ) : ℝ[ε]) =
      ⟨u.val.fst⁻¹, -(u.val.fst⁻¹ * u.val.snd * u.val.fst⁻¹)⟩ := by
    rw [← Ring.inverse_unit u]
    exact DualNumber.ringInverse_of_isAppreciable (DualNumber.isUnit_iff_isAppreciable.mp u.isUnit)
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      pow_eq_fst_pow_add_snd n, Int.cast_natCast]
    cases n with
    | zero => apply TrivSqZeroExt.ext <;> simp
    | succ m => apply TrivSqZeroExt.ext <;> simp [add_sub_cancel_right]
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, pow_eq_fst_pow_add_snd (n + 1),
      hinv_val]
    apply TrivSqZeroExt.ext
    · simp [zpow_negSucc]
    · simp only [TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, Nat.add_sub_cancel,
        Int.cast_negSucc, inv_pow]
      rw [show (Int.negSucc n : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      have hapow : u.val.fst ^ (n + 2) ≠ 0 := pow_ne_zero (n + 2) ha
      field_simp [ha, hapow]
      ring

/-- Integer power formula for any appreciable dual number `q : ℝ[ε]`: lifting `q` to `ℝ[ε]ˣ` via
`DualNumber.isUnit_iff_isAppreciable`, `(u ^ k : ℝ[ε]ˣ)` equals
`⟨q.fst ^ k, (k : ℝ) * q.fst ^ (k - 1) * q.snd⟩` for all `k : ℤ`. -/
theorem zpow_of_isAppreciable {q : ℝ[ε]} (hq : DualNumber.IsAppreciable q) (k : ℤ) :
    (((DualNumber.isUnit_iff_isAppreciable.mpr hq).unit ^ k : ℝ[ε]ˣ) : ℝ[ε]) =
      ⟨q.fst ^ k, (k : ℝ) * q.fst ^ (k - 1) * q.snd⟩ := by
  simpa using zpow_unit_eq_fst_zpow_add_snd (DualNumber.isUnit_iff_isAppreciable.mpr hq).unit k

/-- Domain guard for negative integer exponents on `ℝ[ε]`: infinitesimal dual numbers (having
`q.fst = 0`) are never units, so negative exponents require `DualNumber.IsAppreciable q`. -/
theorem not_isUnit_of_isInfinitesimal {q : ℝ[ε]} (hq : DualNumber.IsInfinitesimal q) :
    ¬ IsUnit q := by
  rw [DualNumber.isUnit_iff_isAppreciable, DualNumber.isAppreciable_iff]
  exact not_not.mpr (DualNumber.isInfinitesimal_iff.mp hq)

/-- Concrete non-invertibility witness for negative exponents: `ε : ℝ[ε]` is not a unit. -/
theorem not_isUnit_eps : ¬ IsUnit (DualNumber.eps : ℝ[ε]) :=
  not_isUnit_of_isInfinitesimal (DualNumber.isInfinitesimal_iff.mpr DualNumber.fst_eps)

/-- Over a preordered carrier with `0`, `0 < p.fst` is equivalent to
`0 < p ∧ DualNumber.IsAppreciable p`. -/
theorem fst_pos_iff_pos_and_isAppreciable {R : Type*} [Zero R] [Preorder R] {p : R[ε]} :
    0 < p.fst ↔ 0 < p ∧ DualNumber.IsAppreciable p :=
  ⟨fun hp ↦ ⟨DualNumber.lt_of_fst_lt hp, DualNumber.isAppreciable_iff.mpr hp.ne'⟩,
   fun ⟨hp, hpa⟩ ↦ by
    rcases DualNumber.pos_iff.mp hp with h | ⟨h0, _⟩
    · exact h
    · exact False.elim ((DualNumber.isAppreciable_iff.mp hpa) h0)⟩

/-- Multiplicativity of `DualNumber.dualSqrt` for positive appreciable dual numbers. -/
theorem dualSqrt_mul_of_pos_of_isAppreciable {p q : ℝ[ε]} (hp : 0 < p)
    (hpa : DualNumber.IsAppreciable p) (hq : 0 < q) (hqa : DualNumber.IsAppreciable q) :
    DualNumber.dualSqrt (p * q) = DualNumber.dualSqrt p * DualNumber.dualSqrt q :=
  DualNumber.dualSqrt_mul (fst_pos_iff_pos_and_isAppreciable.mpr ⟨hp, hpa⟩)
    (fst_pos_iff_pos_and_isAppreciable.mpr ⟨hq, hqa⟩)

/-- Difference monotonicity of `DualNumber.dualSqrt`: if `q` is positive and appreciable and
`0 ≤ p - q`, then `0 ≤ DualNumber.dualSqrt p - DualNumber.dualSqrt q`. -/
theorem dualSqrt_sub_nonneg_of_sub_nonneg {p q : ℝ[ε]} (hq : 0 < q)
    (hqa : DualNumber.IsAppreciable q) (hqp : 0 ≤ p - q) :
    0 ≤ DualNumber.dualSqrt p - DualNumber.dualSqrt q :=
  sub_nonneg.mpr (DualNumber.dualSqrt_mono (fst_pos_iff_pos_and_isAppreciable.mpr ⟨hq, hqa⟩)
    (sub_nonneg.mp hqp))

end Papers.arxiv_2203_03161

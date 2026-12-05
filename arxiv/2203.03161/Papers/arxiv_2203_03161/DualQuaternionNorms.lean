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

public import Papers.arxiv_2203_03161.DualQuaternions

/-!
# Dual Quaternion Inner Products, Orthogonality, Right Eigenvalues, and Norms

Formalization of the second half of Subsection 2.3 of Chen Ling, Liqun Qi, and Hong Yan, *Minimax
principle for eigenvalues of dual quaternion Hermitian matrices and generalized inverses of dual
quaternion matrices* (`arXiv:2203.03161v2`).

## Main declarations

- **Dual quaternion inner product & orthogonality**: `dualQuatInner`,
  `dualQuatInner_mulVec_self_eq_coe_re_of_isHermitian`, `AreDualQuatOrthogonal`,
  `IsDualQuatOrthogonalTuple`, `IsDualQuatOrthonormalTuple`, `mul_eq_one_iff_eq_one_mul_quatDual`,
  `mem_unitary_quatDual_iff_orthonormal_cols`, `IsDualQuatOrthonormalTuple.eq_sum_dualQuatInner`,
  `mem_unitary_quatDual_iff_spanning_orthonormal_cols`.
- **Right eigenvalues & Frobenius/vector norms**: `IsDualQuatRightEigenpair`,
  `IsDualQuatRightEigenvalue`, `isDualQuatRightEigenpair_coe_iff`, `dualQuatMatNorm`,
  `dualQuatVecNorm`, `sq_dualQuatVecNorm_eq_re_dualQuatInner`,
  `dualQuatInner_self_eq_coe_sq_dualQuatVecNorm`, `dualQuatVecNorm_unitary_mulVec`,
  `dualQuatVecNorm_smul_right_op`, `dualQuatVecNorm_of_isAppreciableVec`,
  `dualQuatMatNorm_col_eq_dualQuatVecNorm`.

## Source correspondence

`main.tex` (Section 2.3, `arXiv:2203.03161v2`):
dual quaternion inner product, orthogonality, and unitary matrices (`dualQuatInner`,
`AreDualQuatOrthogonal`, `IsDualQuatOrthogonalTuple`, `IsDualQuatOrthonormalTuple`,
`mem_unitary_quatDual_iff_orthonormal_cols`, `mem_unitary_quatDual_iff_spanning_orthonormal_cols`),
eq. (6) (`IsDualQuatRightEigenpair`, `IsDualQuatRightEigenvalue`), eq. (7)
(`dualQuatMatNorm`, `dualQuatVecNorm`, `dualQuatMatNorm_col_eq_dualQuatVecNorm`,
`dualQuatVecNorm_unitary_mulVec`), and Proposition 2.8 / eq. (8)
(`dualQuatVecNorm_of_isAppreciableVec`).
-/

@[expose] public section

open scoped Quaternion Matrix DualNumber DualNumber.Order

namespace Papers.arxiv_2203_03161

/-! ### 1. Dual quaternion inner product, orthogonality, and unitary matrices -/

/-- Dual quaternion inner product `⟨u, v⟩ = star v ⬝ᵥ u = ∑ i, star (v i) * u i`. -/
def dualQuatInner {m : ℕ} (u v : Fin m → ℍ[ℝ[ε]]) : ℍ[ℝ[ε]] := star v ⬝ᵥ u

private theorem dq_star_neg (a : ℍ[ℝ[ε]]) : star (-a) = -star a := by ext <;> simp

private theorem dq_neg_mul (a b : ℍ[ℝ[ε]]) : (-a) * b = -(a * b) := by
  apply Quaternion.ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
    Quaternion.imK_neg] <;> ring

private theorem dq_star_add (a b : ℍ[ℝ[ε]]) : star (a + b) = star a + star b := by
  apply Quaternion.ext <;> simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add] <;> ring

private theorem dq_star_sub (a b : ℍ[ℝ[ε]]) : star (a - b) = star a - star b := by
  apply Quaternion.ext <;> simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub] <;> ring

private theorem dq_star_mul (a b : ℍ[ℝ[ε]]) : star (a * b) = star b * star a := by
  apply Quaternion.ext <;> simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> ring

private theorem dq_star_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ[ε]]) :
    star (∑ i ∈ s, f i) = ∑ i ∈ s, star (f i) := by
  classical induction s using Finset.induction_on with
  | empty => ext <;> simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dq_star_add, ih]

/-- Definitional formula for `dualQuatInner`. -/
theorem dualQuatInner_def {m : ℕ} (u v : Fin m → ℍ[ℝ[ε]]) : dualQuatInner u v = star v ⬝ᵥ u := rfl

@[grind =] theorem dualQuatInner_eq_sum {m : ℕ} (u v : Fin m → ℍ[ℝ[ε]]) :
    dualQuatInner u v = ∑ i : Fin m, star (v i) * u i := rfl

@[simp, grind =] theorem dualQuatInner_zero_left {m : ℕ} (v : Fin m → ℍ[ℝ[ε]]) :
    dualQuatInner 0 v = 0 := by rw [dualQuatInner_def, dotProduct_zero]

@[simp, grind =] theorem dualQuatInner_zero_right {m : ℕ} (u : Fin m → ℍ[ℝ[ε]]) :
    dualQuatInner u 0 = 0 := by
  simp [dualQuatInner_eq_sum, show star (0 : ℍ[ℝ[ε]]) = 0 by ext <;> simp]

@[simp, grind =] theorem dualQuatInner_neg_left {m : ℕ} (u v : Fin m → ℍ[ℝ[ε]]) :
    dualQuatInner (-u) v = -dualQuatInner u v := by rw [dualQuatInner_def, dotProduct_neg]; rfl

@[simp, grind =] theorem dualQuatInner_neg_right {m : ℕ} (u v : Fin m → ℍ[ℝ[ε]]) :
    dualQuatInner u (-v) = -dualQuatInner u v := by
  rw [dualQuatInner_eq_sum, dualQuatInner_eq_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.neg_apply, dq_star_neg, dq_neg_mul]

theorem dualQuatInner_add_left {m : ℕ} (u₁ u₂ v : Fin m → ℍ[ℝ[ε]]) :
    dualQuatInner (u₁ + u₂) v = dualQuatInner u₁ v + dualQuatInner u₂ v := by
  rw [dualQuatInner_def, dotProduct_add]; rfl

theorem dualQuatInner_add_right {m : ℕ} (u v₁ v₂ : Fin m → ℍ[ℝ[ε]]) :
    dualQuatInner u (v₁ + v₂) = dualQuatInner u v₁ + dualQuatInner u v₂ := by
  simp only [dualQuatInner_eq_sum, Pi.add_apply, dq_star_add, add_mul, Finset.sum_add_distrib]

theorem dualQuatInner_sub_left {m : ℕ} (u₁ u₂ v : Fin m → ℍ[ℝ[ε]]) :
    dualQuatInner (u₁ - u₂) v = dualQuatInner u₁ v - dualQuatInner u₂ v := by
  rw [dualQuatInner_def, dotProduct_sub]; rfl

theorem dualQuatInner_sub_right {m : ℕ} (u v₁ v₂ : Fin m → ℍ[ℝ[ε]]) :
    dualQuatInner u (v₁ - v₂) = dualQuatInner u v₁ - dualQuatInner u v₂ := by
  simp only [dualQuatInner_eq_sum, Pi.sub_apply, dq_star_sub, sub_mul, Finset.sum_sub_distrib]

/-- Right `ℍ[ℝ[ε]]`-linearity in the first argument of `dualQuatInner`. -/
@[simp] theorem dualQuatInner_smul_left_op {m : ℕ} (u v : Fin m → ℍ[ℝ[ε]]) (α : ℍ[ℝ[ε]]) :
    dualQuatInner (fun i ↦ u i * α) v = dualQuatInner u v * α := by
  simp only [dualQuatInner_eq_sum, ← mul_assoc, ← Finset.sum_mul]

/-- Conjugate right `ℍ[ℝ[ε]]`-linearity in the second argument of `dualQuatInner`. -/
@[simp] theorem dualQuatInner_smul_right_op {m : ℕ} (u v : Fin m → ℍ[ℝ[ε]]) (α : ℍ[ℝ[ε]]) :
    dualQuatInner u (fun i ↦ v i * α) = star α * dualQuatInner u v := by
  simp only [dualQuatInner_eq_sum, dq_star_mul, mul_assoc, ← Finset.mul_sum]

/-- Sesquilinearity of `dualQuatInner` on a right `ℍ[ℝ[ε]]`-linear combination. -/
theorem dualQuatInner_add_smul_right_op {m : ℕ} (u v w : Fin m → ℍ[ℝ[ε]]) (α β : ℍ[ℝ[ε]]) :
    dualQuatInner u (fun i ↦ v i * α + w i * β) =
      star α * dualQuatInner u v + star β * dualQuatInner u w := by
  rw [show (fun i ↦ v i * α + w i * β) = (fun i ↦ v i * α) + (fun i ↦ w i * β) from rfl,
    dualQuatInner_add_right, dualQuatInner_smul_right_op, dualQuatInner_smul_right_op]

@[simp, grind =] theorem dualQuatInner_smul_left_dualNumber {m : ℕ} (d : ℝ[ε])
    (u v : Fin m → ℍ[ℝ[ε]]) : dualQuatInner (d • u) v = d • dualQuatInner u v := by
  simp only [dualQuatInner_eq_sum, Pi.smul_apply, ← Quaternion.coe_mul_eq_smul,
    Quaternion.coe_commutes]; simp_rw [← mul_assoc, ← Finset.sum_mul]

@[simp, grind =] theorem dualQuatInner_smul_right_dualNumber {m : ℕ} (d : ℝ[ε])
    (u v : Fin m → ℍ[ℝ[ε]]) : dualQuatInner u (d • v) = d • dualQuatInner u v := by
  simp only [dualQuatInner_eq_sum, Pi.smul_apply, ← Quaternion.coe_mul_eq_smul, dq_star_mul,
    Quaternion.star_coe, ← Quaternion.coe_commutes]; simp_rw [mul_assoc, ← Finset.mul_sum]

/-- Conjugate symmetry of `dualQuatInner`: `star ⟨v, u⟩ = ⟨u, v⟩`. -/
theorem star_dualQuatInner {m : ℕ} (u v : Fin m → ℍ[ℝ[ε]]) :
    star (dualQuatInner v u) = dualQuatInner u v := by
  simp only [dualQuatInner_eq_sum, dq_star_sum, dq_star_mul, star_star]

/-- Standard part of `dualQuatInner`: `⟨u, v⟩_st = ⟨u_st, v_st⟩`. -/
theorem dualSt_dualQuatInner {m : ℕ} (u v : Fin m → ℍ[ℝ[ε]]) :
    dualSt (dualQuatInner u v) = quatVecInner (dualVecSt u) (dualVecSt v) := by
  rw [dualQuatInner_eq_sum, dualSt_def, map_sum, TrivSqZeroExt.fst_sum, quatVecInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change dualSt (star (v i) * u i) = star (dualVecSt v i) * dualVecSt u i
  rw [dualSt_mul, dualSt_star, dualVecSt_apply, dualVecSt_apply]

/-- Infinitesimal part of `dualQuatInner`: `⟨u, v⟩_I = ⟨u_I, v_st⟩ + ⟨u_st, v_I⟩`. -/
theorem dualInf_dualQuatInner {m : ℕ} (u v : Fin m → ℍ[ℝ[ε]]) : dualInf (dualQuatInner u v) =
    quatVecInner (dualVecInf u) (dualVecSt v) + quatVecInner (dualVecSt u) (dualVecInf v) := by
  rw [dualQuatInner_eq_sum, dualInf_def, map_sum, TrivSqZeroExt.snd_sum]
  simp only [quatVecInner_eq_sum, dualVecInf_apply, dualVecSt_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change dualInf (star (v i) * u i) =
    star (dualSt (v i)) * dualInf (u i) + star (dualInf (v i)) * dualSt (u i)
  rw [dualInf_mul, dualSt_star, dualInf_star]

/-- Adjoint identity for `dualQuatInner`: `⟨A *ᵥ x, y⟩ = ⟨x, Aᴴ *ᵥ y⟩`. -/
theorem dualQuatInner_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]])
    (x : Fin n → ℍ[ℝ[ε]]) (y : Fin m → ℍ[ℝ[ε]]) :
    dualQuatInner (A *ᵥ x) y = dualQuatInner x (Aᴴ *ᵥ y) := by
  rw [dualQuatInner_def, dualQuatInner_def, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
    Matrix.dotProduct_mulVec]

/-- Unitary invariance of `dualQuatInner`. -/
theorem dualQuatInner_unitary_mulVec {m : ℕ} {U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])) (x y : Fin m → ℍ[ℝ[ε]]) :
    dualQuatInner (U *ᵥ x) (U *ᵥ y) = dualQuatInner x y := by
  have hUH : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  rw [dualQuatInner_mulVec, dualQuatInner_def, dualQuatInner_def, Matrix.mulVec_mulVec, hUH,
    Matrix.one_mulVec]

/-- For any dual quaternion Hermitian matrix `A`, `x^* A x` is a coerced dual number equal to
its real part. -/
theorem dualQuatInner_mulVec_self_eq_coe_re_of_isHermitian {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) (x : Fin m → ℍ[ℝ[ε]]) :
    dualQuatInner (A *ᵥ x) x = (((dualQuatInner (A *ᵥ x) x).re : ℝ[ε]) : ℍ[ℝ[ε]]) := by
  rw [eq_coe_re_iff_star_eq, star_dualQuatInner, dualQuatInner_mulVec, hA.eq]

/-- Two dual quaternion vectors `u, v` are orthogonal if both are nonzero and `⟨u, v⟩ = 0`. -/
def AreDualQuatOrthogonal {m : ℕ} (u v : Fin m → ℍ[ℝ[ε]]) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ dualQuatInner u v = 0

@[simp, grind =] theorem areDualQuatOrthogonal_iff {m : ℕ} (u v : Fin m → ℍ[ℝ[ε]]) :
    AreDualQuatOrthogonal u v ↔ u ≠ 0 ∧ v ≠ 0 ∧ dualQuatInner u v = 0 := Iff.rfl

/-- Symmetry of `AreDualQuatOrthogonal`. -/
theorem AreDualQuatOrthogonal.symm {m : ℕ} {u v : Fin m → ℍ[ℝ[ε]]}
    (h : AreDualQuatOrthogonal u v) : AreDualQuatOrthogonal v u :=
  ⟨h.2.1, h.1, by rw [← star_dualQuatInner, h.2.2]; ext <;> simp⟩

/-- An `n`-tuple `u` is orthogonal if all `u i ≠ 0` and distinct vectors have `⟨u i, u j⟩ = 0`. -/
def IsDualQuatOrthogonalTuple {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]]) : Prop :=
  (∀ i, u i ≠ 0) ∧ Pairwise fun i j ↦ dualQuatInner (u i) (u j) = 0

@[simp, grind =] theorem isDualQuatOrthogonalTuple_iff {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]]) :
    IsDualQuatOrthogonalTuple u ↔
      (∀ i, u i ≠ 0) ∧ Pairwise fun i j ↦ dualQuatInner (u i) (u j) = 0 := Iff.rfl

/-- An `n`-tuple `u` is orthonormal if it is orthogonal and `dualQuatInner (u i) (u i) = 1`. -/
def IsDualQuatOrthonormalTuple {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]]) : Prop :=
  IsDualQuatOrthogonalTuple u ∧ ∀ i, dualQuatInner (u i) (u i) = 1

/-- Definitional characterization of `IsDualQuatOrthonormalTuple`. -/
theorem isDualQuatOrthonormalTuple_def {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]]) :
    IsDualQuatOrthonormalTuple u ↔
      IsDualQuatOrthogonalTuple u ∧ ∀ i, dualQuatInner (u i) (u i) = 1 := Iff.rfl

/-- Characterization of `IsDualQuatOrthonormalTuple` in terms of `if i = j then 1 else 0`. -/
theorem isDualQuatOrthonormalTuple_iff_inner_eq_ite {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]]) :
    IsDualQuatOrthonormalTuple u ↔ ∀ i j, dualQuatInner (u i) (u j) = if i = j then 1 else 0 := by
  rw [isDualQuatOrthonormalTuple_def, isDualQuatOrthogonalTuple_iff]
  refine ⟨fun ⟨⟨_, hpair⟩, hnorm⟩ i j ↦ ?_, fun h ↦ ⟨⟨fun i hz ↦ ?_, fun i j hij ↦ by
    simpa [hij] using h i j⟩, fun i ↦ by simpa using h i i⟩⟩
  · by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]; exact hnorm i
    · rw [ite_eq_right hij]; exact hpair hij
  · have hi := h i i; rw [hz, dualQuatInner_zero_left] at hi; simp at hi

@[simp, grind =] theorem isDualQuatOrthonormalTuple_iff {m n : ℕ} (u : Fin n → Fin m → ℍ[ℝ[ε]]) :
    IsDualQuatOrthonormalTuple u ↔ ∀ i j, dualQuatInner (u i) (u j) = if i = j then 1 else 0 :=
  isDualQuatOrthonormalTuple_iff_inner_eq_ite u

/-- Every vector in an orthonormal dual quaternion tuple is appreciable. -/
theorem IsDualQuatOrthonormalTuple.isAppreciableVec {m n : ℕ} {u : Fin n → Fin m → ℍ[ℝ[ε]]}
    (hu : IsDualQuatOrthonormalTuple u) (i : Fin n) : IsAppreciableVec (u i) := by
  intro hzero
  have h1 : dualSt (dualQuatInner (u i) (u i)) = 1 := by
    have hi := (isDualQuatOrthonormalTuple_iff u).mp hu i i; simpa using congrArg dualSt hi
  rw [dualSt_dualQuatInner, hzero, quatVecInner_zero_left] at h1; exact zero_ne_one h1

/-- Dedekind finiteness for square dual quaternion matrices: `A * B = 1 ↔ B * A = 1`. -/
theorem mul_eq_one_iff_eq_one_mul_quatDual {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) : A * B = 1 ↔ B * A = 1 := by
  have hdir : ∀ X Y : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]], X * Y = 1 → Y * X = 1 := fun X Y hXY ↦ by
    have hf : X.quatDualFst * Y.quatDualFst = 1 := by simpa using congrArg Matrix.quatDualFst hXY
    have hf' := (Matrix.mul_eq_one_iff_eq_one_mul X.quatDualFst Y.quatDualFst).mp hf
    have hs : X.quatDualFst * Y.quatDualSnd + X.quatDualSnd * Y.quatDualFst = 0 := by
      simpa using congrArg Matrix.quatDualSnd hXY
    refine Matrix.ext_quatDual (by simpa using hf') (by
      have hs' : Y.quatDualFst * X.quatDualSnd + Y.quatDualSnd * X.quatDualFst = 0 := by
        calc Y.quatDualFst * X.quatDualSnd + Y.quatDualSnd * X.quatDualFst
            = Y.quatDualFst * X.quatDualSnd * (Y.quatDualFst * X.quatDualFst) +
                (Y.quatDualFst * X.quatDualFst) * (Y.quatDualSnd * X.quatDualFst) := by
                  rw [hf', Matrix.mul_one, Matrix.one_mul]
          _ = Y.quatDualFst * (X.quatDualFst * Y.quatDualSnd + X.quatDualSnd * Y.quatDualFst) *
                X.quatDualFst := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
          _ = 0 := by rw [hs, Matrix.mul_zero, Matrix.zero_mul]
      simpa using hs')
  exact ⟨hdir A B, hdir B A⟩

/-- A square dual quaternion matrix `U` is unitary iff its columns form an orthonormal
`m`-tuple in `Fin m → ℍ[ℝ[ε]]`. -/
theorem mem_unitary_quatDual_iff_orthonormal_cols {m : ℕ} (U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :
    U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) ↔
      IsDualQuatOrthonormalTuple (fun j i ↦ U i j) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, mul_eq_one_iff_eq_one_mul_quatDual U Uᴴ,
    and_self, isDualQuatOrthonormalTuple_iff_inner_eq_ite]
  constructor
  · intro hU j₁ j₂; have hij := congr_fun₂ hU j₂ j₁
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      dualQuatInner_eq_sum, eq_comm] using hij
  · intro hU; refine Matrix.ext fun j₁ j₂ ↦ ?_; have hij := hU j₂ j₁
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      dualQuatInner_eq_sum, eq_comm] using hij

/-- Any orthonormal `m`-tuple `u : Fin m → Fin m → ℍ[ℝ[ε]]` spans `Fin m → ℍ[ℝ[ε]]`. -/
theorem IsDualQuatOrthonormalTuple.eq_sum_dualQuatInner {m : ℕ}
    {u : Fin m → Fin m → ℍ[ℝ[ε]]} (hu : IsDualQuatOrthonormalTuple u) (x : Fin m → ℍ[ℝ[ε]]) :
    x = ∑ j : Fin m, fun i ↦ u j i * dualQuatInner x (u j) := by
  let U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]] := Matrix.of fun i j ↦ u j i
  have hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :=
    (mem_unitary_quatDual_iff_orthonormal_cols U).mpr hu
  have hUUH : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.2
  have hx : U *ᵥ (Uᴴ *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hUUH, Matrix.one_mulVec]
  refine hx.symm.trans ?_; funext i
  simp [U, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.sum_apply,
    dualQuatInner_eq_sum, Finset.mul_sum]

/-- A square dual quaternion matrix `U` is unitary iff its columns form an orthonormal basis of
`Fin m → ℍ[ℝ[ε]]` (both orthonormal and spanning). -/
theorem mem_unitary_quatDual_iff_spanning_orthonormal_cols {m : ℕ}
    (U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :
    U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) ↔
      IsDualQuatOrthonormalTuple (fun j i ↦ U i j) ∧
        ∀ x : Fin m → ℍ[ℝ[ε]], ∃ α : Fin m → ℍ[ℝ[ε]], x = ∑ j : Fin m, fun i ↦ U i j * α j := by
  refine ⟨fun hU ↦ ?_, fun ⟨horth, _⟩ ↦ (mem_unitary_quatDual_iff_orthonormal_cols U).mpr horth⟩
  have horth := (mem_unitary_quatDual_iff_orthonormal_cols U).mp hU
  exact ⟨horth, fun x ↦ ⟨fun j ↦ dualQuatInner x (fun i ↦ U i j),
    horth.eq_sum_dualQuatInner x⟩⟩

/-! ### 2. Right eigenvalues, Frobenius norm, and Euclidean vector norm -/

/-- A vector `x` and `lam : ℍ[ℝ[ε]]` form a right eigenpair of `A` if `IsAppreciableVec x` and
`A *ᵥ x = fun i ↦ x i * lam`. -/
def IsDualQuatRightEigenpair {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])
    (x : Fin m → ℍ[ℝ[ε]]) (lam : ℍ[ℝ[ε]]) : Prop :=
  IsAppreciableVec x ∧ A *ᵥ x = fun i ↦ x i * lam

@[simp, grind =] theorem isDualQuatRightEigenpair_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])
    (x : Fin m → ℍ[ℝ[ε]]) (lam : ℍ[ℝ[ε]]) :
    IsDualQuatRightEigenpair A x lam ↔
      IsAppreciableVec x ∧ A *ᵥ x = fun i ↦ x i * lam := Iff.rfl

/-- A dual quaternion `lam` is a right eigenvalue of `A` if some appreciable `x` satisfies
`A *ᵥ x = fun i ↦ x i * lam`. -/
def IsDualQuatRightEigenvalue {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])
    (lam : ℍ[ℝ[ε]]) : Prop := ∃ x, IsDualQuatRightEigenpair A x lam

@[simp, grind =] theorem isDualQuatRightEigenvalue_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])
    (lam : ℍ[ℝ[ε]]) :
    IsDualQuatRightEigenvalue A lam ↔
      ∃ x, IsAppreciableVec x ∧ A *ᵥ x = fun i ↦ x i * lam := Iff.rfl

/-- When the eigenvalue is `(μ : ℍ[ℝ[ε]])`, a right eigenpair agrees with `A *ᵥ x = μ • x`. -/
theorem isDualQuatRightEigenpair_coe_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])
    (x : Fin m → ℍ[ℝ[ε]]) (μ : ℝ[ε]) :
    IsDualQuatRightEigenpair A x (μ : ℍ[ℝ[ε]]) ↔
      IsAppreciableVec x ∧ A *ᵥ x = μ • x := by
  rw [isDualQuatRightEigenpair_iff, show (fun i ↦ x i * (μ : ℍ[ℝ[ε]])) = μ • x from
    funext fun i ↦ Quaternion.mul_coe_eq_smul μ (x i)]

/-- Dual-number Frobenius norm `‖A‖ : ℝ[ε]` of `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]`. -/
noncomputable def dualQuatMatNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) : ℝ[ε] :=
  @ite ℝ[ε] (A.quatDualFst ≠ 0) (Classical.propDecidable _)
    (DualNumber.dualSqrt (∑ i : Fin m, ∑ j : Fin n, dualQuatAbs (A i j) ^ 2))
    (TrivSqZeroExt.inr √(∑ i : Fin m, ∑ j : Fin n, ‖dualInf (A i j)‖ ^ 2))

/-- Definitional formula for `dualQuatMatNorm`. -/
theorem dualQuatMatNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) : dualQuatMatNorm A =
    @ite ℝ[ε] (A.quatDualFst ≠ 0) (Classical.propDecidable _)
      (DualNumber.dualSqrt (∑ i : Fin m, ∑ j : Fin n, dualQuatAbs (A i j) ^ 2))
      (TrivSqZeroExt.inr √(∑ i : Fin m, ∑ j : Fin n, ‖dualInf (A i j)‖ ^ 2)) := rfl

/-- Explicit formula for `dualQuatMatNorm A` when `A` is appreciable. -/
theorem dualQuatMatNorm_of_isAppreciableMat {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]}
    (hA : IsAppreciableMat A) :
    dualQuatMatNorm A =
      DualNumber.dualSqrt (∑ i : Fin m, ∑ j : Fin n, dualQuatAbs (A i j) ^ 2) := by
  rw [dualQuatMatNorm_def, ite_eq_left ((isAppreciableMat_iff A).mp hA)]

/-- Explicit formula for `dualQuatMatNorm A` when `A` is infinitesimal. -/
theorem dualQuatMatNorm_of_isInfinitesimalMat {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]}
    (hA : IsInfinitesimalMat A) :
    dualQuatMatNorm A = ⟨0, √(∑ i : Fin m, ∑ j : Fin n, ‖dualInf (A i j)‖ ^ 2)⟩ := by
  rw [dualQuatMatNorm_def, ite_eq_right (not_not.mpr ((isInfinitesimalMat_iff A).mp hA))]
  apply TrivSqZeroExt.ext <;> simp

@[simp, grind =] theorem dualQuatMatNorm_zero {m n : ℕ} :
    dualQuatMatNorm (0 : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) = 0 := by
  rw [dualQuatMatNorm_of_isInfinitesimalMat (by simp)]; apply TrivSqZeroExt.ext <;> simp

@[simp, grind =] theorem dualQuatMatNorm_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatMatNorm (-A) = dualQuatMatNorm A := by
  by_cases hA : IsAppreciableMat A
  · rw [dualQuatMatNorm_of_isAppreciableMat hA, dualQuatMatNorm_of_isAppreciableMat (by
      rw [isAppreciableMat_iff, Matrix.quatDualFst_neg]; exact neg_ne_zero.mpr hA)]; simp
  · have hA' : IsInfinitesimalMat A := not_not.mp hA
    rw [dualQuatMatNorm_of_isInfinitesimalMat hA', dualQuatMatNorm_of_isInfinitesimalMat (by
      rw [isInfinitesimalMat_iff, Matrix.quatDualFst_neg, (isInfinitesimalMat_iff A).mp hA',
        neg_zero])]
    apply TrivSqZeroExt.ext <;> simp

private theorem fst_sq_dualQuatAbs_eq (q : ℍ[ℝ[ε]]) :
    (dualQuatAbs q ^ 2).fst = ‖dualSt q‖ ^ 2 := by
  rw [TrivSqZeroExt.fst_pow]
  by_cases hq : dualSt q = 0
  · rw [dualQuatAbs_of_isInfinitesimal hq]; simp [hq]
  · rw [dualQuatAbs_of_isAppreciable hq]; simp

private theorem fst_sum_sq_dualQuatAbs_pos_of_appreciable {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} (hA : A.quatDualFst ≠ 0) :
    0 < (∑ i : Fin m, ∑ j : Fin n, dualQuatAbs (A i j) ^ 2).fst := by
  have hex : ∃ i j, dualSt (A i j) ≠ 0 := by
    by_contra h; push Not at h
    exact hA (Matrix.ext fun i j ↦ by rw [quatDualFst_apply_eq_dualSt, h i j]; rfl)
  obtain ⟨i₀, j₀, hij⟩ := hex
  simp only [TrivSqZeroExt.fst_sum, fst_sq_dualQuatAbs_eq]
  exact Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, sq_pos_iff.mpr (norm_ne_zero_iff.mpr hij)⟩⟩

/-- Lexicographic nonnegativity of `dualQuatMatNorm`. -/
theorem dualQuatMatNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    0 ≤ dualQuatMatNorm A := by
  by_cases hA : A.quatDualFst ≠ 0
  · rw [dualQuatMatNorm_of_isAppreciableMat hA]; exact DualNumber.dualSqrt_nonneg _
  · rw [dualQuatMatNorm_of_isInfinitesimalMat (not_not.mp hA)]
    exact DualNumber.nonneg_iff.mpr (Or.inr ⟨rfl, Real.sqrt_nonneg _⟩)

/-- Definiteness of `dualQuatMatNorm`: `dualQuatMatNorm A = 0 ↔ A = 0`. -/
theorem dualQuatMatNorm_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatMatNorm A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, dualQuatMatNorm_zero]⟩
  by_cases hA : A.quatDualFst ≠ 0
  · rw [dualQuatMatNorm_of_isAppreciableMat hA] at h
    have hpos := DualNumber.dualSqrt_pos_of_fst_pos (fst_sum_sq_dualQuatAbs_pos_of_appreciable hA)
    rw [h] at hpos; exact False.elim ((lt_irrefl (0 : ℝ[ε])) hpos)
  · have hA' : A.quatDualFst = 0 := not_not.mp hA
    rw [dualQuatMatNorm_of_isInfinitesimalMat hA'] at h
    have hsnd := congrArg TrivSqZeroExt.snd h
    simp only [TrivSqZeroExt.snd_mk, TrivSqZeroExt.snd_zero,
      Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _] at hsnd
    refine Matrix.ext_quatDual (by simpa using hA') (Matrix.ext fun i j ↦ ?_)
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (hsnd i (Finset.mem_univ i)) j (Finset.mem_univ j)
    rw [sq_eq_zero_iff, norm_eq_zero] at hrow
    rw [quatDualSnd_apply_eq_dualInf, hrow, Matrix.quatDualSnd_zero, Matrix.zero_apply]

/-- Strict positivity characterization of `dualQuatMatNorm`. -/
theorem dualQuatMatNorm_pos_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    0 < dualQuatMatNorm A ↔ A ≠ 0 :=
  ⟨fun h hA ↦ by subst hA; simp at h,
   fun hA ↦ lt_of_le_of_ne (dualQuatMatNorm_nonneg A)
     (Ne.symm (mt (dualQuatMatNorm_eq_zero_iff A).mp hA))⟩

/-- `dualQuatMatNorm A` is appreciable if and only if `A` is appreciable. -/
theorem isAppreciable_dualQuatMatNorm_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    DualNumber.IsAppreciable (dualQuatMatNorm A) ↔ IsAppreciableMat A := by
  rw [DualNumber.isAppreciable_iff, isAppreciableMat_iff]
  by_cases hA : A.quatDualFst = 0
  · rw [dualQuatMatNorm_of_isInfinitesimalMat hA]; simp [hA]
  · rw [dualQuatMatNorm_of_isAppreciableMat hA]
    exact ⟨fun _ ↦ hA, fun _ ↦ DualNumber.isAppreciable_iff.mp
      (DualNumber.isAppreciable_dualSqrt_of_fst_pos (fst_sum_sq_dualQuatAbs_pos_of_appreciable hA))⟩

/-- Squared Frobenius norm `dualQuatMatNorm A ^ 2 = ∑ i, ∑ j, dualQuatAbs (A i j) ^ 2`. -/
theorem sq_dualQuatMatNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatMatNorm A ^ 2 = ∑ i : Fin m, ∑ j : Fin n, dualQuatAbs (A i j) ^ 2 := by
  by_cases hA : A.quatDualFst ≠ 0
  · rw [dualQuatMatNorm_of_isAppreciableMat hA,
      DualNumber.sq_dualSqrt (fst_sum_sq_dualQuatAbs_pos_of_appreciable hA)]
  · have hA' : A.quatDualFst = 0 := not_not.mp hA
    simp_rw [fun i j ↦ show dualQuatAbs (A i j) ^ 2 = 0 by
      rw [dualQuatAbs_def, ite_eq_right (not_not.mpr (by
        rw [← quatDualFst_apply_eq_dualSt, hA', Matrix.zero_apply])), pow_two,
        TrivSqZeroExt.inr_mul_inr], Finset.sum_const_zero]
    rw [dualQuatMatNorm_def, ite_eq_right (not_not.mpr hA'), pow_two, TrivSqZeroExt.inr_mul_inr]

private theorem sq_inr_eq_zero (b : ℝ) : (TrivSqZeroExt.inr b : ℝ[ε]) ^ 2 = 0 := by
  rw [pow_two, TrivSqZeroExt.inr_mul_inr]

private theorem eq_of_sq_eq_of_isAppreciable_vec {a b : ℝ[ε]} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haa : DualNumber.IsAppreciable a) (hba : DualNumber.IsAppreciable b) (hsq : a ^ 2 = b ^ 2) :
    a = b := by
  have hsqrt := congrArg DualNumber.dualSqrt hsq
  rwa [DualNumber.dualSqrt_sq_eq_dualAbs haa, DualNumber.dualSqrt_sq_eq_dualAbs hba,
    DualNumber.dualAbs_eq_self.mp ha, DualNumber.dualAbs_eq_self.mp hb] at hsqrt

/-- Dual-number Euclidean norm `‖x‖ : ℝ[ε]` of `x : Fin m → ℍ[ℝ[ε]]`. -/
noncomputable def dualQuatVecNorm {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) : ℝ[ε] :=
  @ite ℝ[ε] (dualVecSt x ≠ 0) (Classical.propDecidable _)
    (DualNumber.dualSqrt (∑ i : Fin m, dualQuatAbs (x i) ^ 2))
    (TrivSqZeroExt.inr (quatVecNorm (dualVecInf x)))

/-- Definitional formula for `dualQuatVecNorm`. -/
theorem dualQuatVecNorm_def {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) : dualQuatVecNorm x =
    @ite ℝ[ε] (dualVecSt x ≠ 0) (Classical.propDecidable _)
      (DualNumber.dualSqrt (∑ i : Fin m, dualQuatAbs (x i) ^ 2))
      (TrivSqZeroExt.inr (quatVecNorm (dualVecInf x))) := rfl

/-- Explicit formula for `dualQuatVecNorm x` when `x` is infinitesimal. -/
theorem dualQuatVecNorm_of_isInfinitesimalVec {m : ℕ} {x : Fin m → ℍ[ℝ[ε]]}
    (hx : IsInfinitesimalVec x) : dualQuatVecNorm x = ⟨0, quatVecNorm (dualVecInf x)⟩ := by
  rw [dualQuatVecNorm_def, ite_eq_right (not_not.mpr (isInfinitesimalVec_iff.mp hx))]
  apply TrivSqZeroExt.ext <;> simp

@[simp, grind =] theorem dualQuatVecNorm_zero {m : ℕ} :
    dualQuatVecNorm (0 : Fin m → ℍ[ℝ[ε]]) = 0 := by
  rw [dualQuatVecNorm_of_isInfinitesimalVec (by simp)]; apply TrivSqZeroExt.ext <;> simp

@[simp, grind =] theorem dualQuatVecNorm_neg {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) :
    dualQuatVecNorm (-x) = dualQuatVecNorm x := by
  by_cases hx : dualVecSt x = 0
  · rw [dualQuatVecNorm_of_isInfinitesimalVec hx, dualQuatVecNorm_of_isInfinitesimalVec (by
        rw [isInfinitesimalVec_iff, dualVecSt_neg, isInfinitesimalVec_iff.mp hx, neg_zero])]
    apply TrivSqZeroExt.ext <;> simp
  · rw [dualQuatVecNorm_def, ite_eq_left (by simp [hx]), dualQuatVecNorm_def, ite_eq_left hx]; simp

private theorem fst_sum_sq_dualQuatAbs_vec_pos {m : ℕ} {x : Fin m → ℍ[ℝ[ε]]}
    (hx : dualVecSt x ≠ 0) : 0 < (∑ i : Fin m, dualQuatAbs (x i) ^ 2).fst := by
  have hex : ∃ i, dualSt (x i) ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext fun i ↦ by simpa using h i)
  obtain ⟨i₀, hi₀⟩ := hex
  simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_pow]
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, by
    rw [dualQuatAbs_of_isAppreciable hi₀]; exact sq_pos_iff.mpr (norm_ne_zero_iff.mpr hi₀)⟩

/-- Lexicographic nonnegativity of `dualQuatVecNorm`. -/
theorem dualQuatVecNorm_nonneg {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) : 0 ≤ dualQuatVecNorm x := by
  by_cases hx : dualVecSt x ≠ 0
  · rw [dualQuatVecNorm_def, ite_eq_left hx]; exact DualNumber.dualSqrt_nonneg _
  · rw [dualQuatVecNorm_of_isInfinitesimalVec (not_not.mp hx)]
    exact DualNumber.nonneg_iff.mpr (Or.inr ⟨rfl, quatVecNorm_nonneg _⟩)

/-- Definiteness of `dualQuatVecNorm`: `dualQuatVecNorm x = 0 ↔ x = 0`. -/
theorem dualQuatVecNorm_eq_zero_iff {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) :
    dualQuatVecNorm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, dualQuatVecNorm_zero]⟩
  by_cases hx : dualVecSt x ≠ 0
  · rw [dualQuatVecNorm_def, ite_eq_left hx] at h
    have hpos := DualNumber.dualSqrt_pos_of_fst_pos (fst_sum_sq_dualQuatAbs_vec_pos hx)
    rw [h] at hpos; exact False.elim ((lt_irrefl (0 : ℝ[ε])) hpos)
  · have hx' : dualVecSt x = 0 := not_not.mp hx
    rw [dualQuatVecNorm_of_isInfinitesimalVec hx'] at h
    have hsnd := congrArg TrivSqZeroExt.snd h
    simp only [TrivSqZeroExt.snd_mk, TrivSqZeroExt.snd_zero, quatVecNorm_eq_zero_iff] at hsnd
    exact ext_dualVec (by simpa using hx') (by simpa using hsnd)

/-- Strict positivity characterization of `dualQuatVecNorm`. -/
theorem dualQuatVecNorm_pos_iff {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) : 0 < dualQuatVecNorm x ↔ x ≠ 0 :=
  ⟨fun h hx ↦ by subst hx; simp at h,
   fun hx ↦ lt_of_le_of_ne (dualQuatVecNorm_nonneg x)
     (Ne.symm (mt (dualQuatVecNorm_eq_zero_iff x).mp hx))⟩

/-- `dualQuatVecNorm x` is appreciable as a dual number iff `x` is appreciable. -/
theorem isAppreciable_dualQuatVecNorm_iff {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) :
    DualNumber.IsAppreciable (dualQuatVecNorm x) ↔ IsAppreciableVec x := by
  rw [DualNumber.isAppreciable_iff, isAppreciableVec_iff]
  by_cases hx : dualVecSt x = 0
  · rw [dualQuatVecNorm_def, ite_eq_right (not_not.mpr hx), TrivSqZeroExt.fst_inr]; simp [hx]
  · rw [dualQuatVecNorm_def, ite_eq_left hx]
    exact ⟨fun _ ↦ hx, fun _ ↦ DualNumber.isAppreciable_iff.mp
      (DualNumber.isAppreciable_dualSqrt_of_fst_pos (fst_sum_sq_dualQuatAbs_vec_pos hx))⟩

private theorem sum_sq_dualQuatAbs_eq_re_dualQuatInner {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) :
    ∑ i : Fin m, dualQuatAbs (x i) ^ 2 = (dualQuatInner x x).re := by
  have hre : (∑ i : Fin m, star (x i) * x i).re = ∑ i : Fin m, (star (x i) * x i).re :=
    map_sum (AddMonoidHom.mk' (QuaternionAlgebra.re : ℍ[ℝ[ε]] → ℝ[ε]) QuaternionAlgebra.re_add)
      (fun i ↦ star (x i) * x i) Finset.univ
  rw [dualQuatInner_eq_sum, hre]; simp_rw [← sq_dualQuatAbs]

/-- `dualQuatVecNorm x ^ 2 = (dualQuatInner x x).re` for all `x : Fin m → ℍ[ℝ[ε]]`. -/
theorem sq_dualQuatVecNorm_eq_re_dualQuatInner {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) :
    dualQuatVecNorm x ^ 2 = (dualQuatInner x x).re := by
  rw [← sum_sq_dualQuatAbs_eq_re_dualQuatInner]
  by_cases hx : dualVecSt x ≠ 0
  · rw [dualQuatVecNorm_def, ite_eq_left hx,
      DualNumber.sq_dualSqrt (fst_sum_sq_dualQuatAbs_vec_pos hx)]
  · have hx' : dualVecSt x = 0 := not_not.mp hx
    simp_rw [fun i ↦ show dualQuatAbs (x i) ^ 2 = 0 by
      rw [dualQuatAbs_def, ite_eq_right (not_not.mpr (by simpa using congrFun hx' i)),
        sq_inr_eq_zero], Finset.sum_const_zero]
    rw [dualQuatVecNorm_def, ite_eq_right (not_not.mpr hx'), sq_inr_eq_zero]

/-- `dualQuatInner x x = ((dualQuatVecNorm x ^ 2 : ℝ[ε]) : ℍ[ℝ[ε]])` for all `x`. -/
theorem dualQuatInner_self_eq_coe_sq_dualQuatVecNorm {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) :
    dualQuatInner x x = ((dualQuatVecNorm x ^ 2 : ℝ[ε]) : ℍ[ℝ[ε]]) := by
  rw [(eq_coe_re_iff_star_eq (dualQuatInner x x)).mpr (star_dualQuatInner x x),
    sq_dualQuatVecNorm_eq_re_dualQuatInner]

/-- Unitary invariance of `dualQuatVecNorm` for all dual quaternion vectors. -/
theorem dualQuatVecNorm_unitary_mulVec {m : ℕ} {U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])) (x : Fin m → ℍ[ℝ[ε]]) :
    dualQuatVecNorm (U *ᵥ x) = dualQuatVecNorm x := by
  have hUst := ((Matrix.mem_unitary_quatDual_iff U).mp hU).1
  have hUHst : U.quatDualFstᴴ * U.quatDualFst = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using hUst.1
  have hst_iff : dualVecSt (U *ᵥ x) = 0 ↔ dualVecSt x = 0 := by
    rw [dualVecSt_mulVec]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mulVec_zero]⟩
    have h1 := congrArg (U.quatDualFstᴴ *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, hUHst, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  by_cases hx : dualVecSt x = 0
  · rw [dualQuatVecNorm_of_isInfinitesimalVec hx,
      dualQuatVecNorm_of_isInfinitesimalVec (hst_iff.mpr hx),
      dualVecInf_mulVec, hx, Matrix.mulVec_zero, add_zero, quatVecNorm_unitary_mulVec hUst]
  · rw [dualQuatVecNorm_def, ite_eq_left (mt hst_iff.mp hx), dualQuatVecNorm_def, ite_eq_left hx,
      sum_sq_dualQuatAbs_eq_re_dualQuatInner, sum_sq_dualQuatAbs_eq_re_dualQuatInner,
      dualQuatInner_unitary_mulVec hU]

private theorem fst_dualQuatVecNorm_eq {m : ℕ} {x : Fin m → ℍ[ℝ[ε]]} (hx : dualVecSt x ≠ 0) :
    (dualQuatVecNorm x).fst = quatVecNorm (dualVecSt x) := by
  rw [dualQuatVecNorm_def, ite_eq_left hx, sum_sq_dualQuatAbs_eq_re_dualQuatInner,
    DualNumber.dualSqrt_of_fst_pos]
  · simp only [TrivSqZeroExt.fst_mk]; rw [fst_re_eq_re_dualSt, dualSt_dualQuatInner,
      re_quatVecInner_self, Real.sqrt_sq (quatVecNorm_nonneg _)]
  · rw [fst_re_eq_re_dualSt, dualSt_dualQuatInner, re_quatVecInner_self]
    exact sq_pos_iff.mpr (mt (quatVecNorm_eq_zero_iff _).mp hx)

/-- Right scaling of `dualQuatVecNorm`. -/
theorem dualQuatVecNorm_smul_right_op {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) (α : ℍ[ℝ[ε]]) :
    dualQuatVecNorm (fun i ↦ x i * α) = dualQuatVecNorm x * dualQuatAbs α := by
  by_cases hx : dualVecSt x = 0
  · have hxi : ∀ i, dualSt (x i) = 0 := fun i ↦ by simpa using congrFun hx i
    by_cases hα : dualSt α = 0
    · rw [dualQuatVecNorm_def, ite_eq_right (not_not.mpr (by funext i; simp [hxi i, hα])),
        dualQuatVecNorm_def, ite_eq_right (not_not.mpr hx), dualQuatAbs_def,
        ite_eq_right (not_not.mpr hα), TrivSqZeroExt.inr_mul_inr,
        show dualVecInf (fun i ↦ x i * α) = 0 by funext i; simp [hxi i, hα]]; simp
    · rw [dualQuatVecNorm_def, ite_eq_right (not_not.mpr (by funext i; simp [hxi i])),
        dualQuatVecNorm_def, ite_eq_right (not_not.mpr hx), dualQuatAbs_def, ite_eq_left hα,
        show dualVecInf (fun i ↦ x i * α) = fun i ↦ dualVecInf x i * dualSt α by
          funext i; simp [hxi i], quatVecNorm_smul_right_op]
      apply TrivSqZeroExt.ext <;> [simp; (rw [DualNumber.snd_mul]; simp [mul_comm])]
  · by_cases hα : dualSt α = 0
    · rw [dualQuatVecNorm_def, ite_eq_right (not_not.mpr (by funext i; simp [hα])),
        dualQuatAbs_def, ite_eq_right (not_not.mpr hα),
        show dualVecInf (fun i ↦ x i * α) = fun i ↦ dualVecSt x i * dualInf α by
          funext i; simp [hα], quatVecNorm_smul_right_op]
      apply TrivSqZeroExt.ext
      · simp
      · rw [DualNumber.snd_mul]; simp [fst_dualQuatVecNorm_eq hx]
    · have hxα : dualVecSt (fun i ↦ x i * α) ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by
        have hi := congrFun h0 i
        simp only [dualVecSt_apply, dualSt_mul, Pi.zero_apply, mul_eq_zero] at hi
        exact hi.resolve_right hα)
      have h1 : DualNumber.IsAppreciable (dualQuatVecNorm (fun i ↦ x i * α)) :=
        (isAppreciable_dualQuatVecNorm_iff _).mpr hxα
      have h2 : DualNumber.IsAppreciable (dualQuatVecNorm x * dualQuatAbs α) := by
        rw [DualNumber.isAppreciable_iff, TrivSqZeroExt.fst_mul]
        exact mul_ne_zero
          (DualNumber.isAppreciable_iff.mp ((isAppreciable_dualQuatVecNorm_iff _).mpr hx))
          (DualNumber.isAppreciable_iff.mp ((isAppreciable_dualQuatAbs_iff _).mpr hα))
      refine eq_of_sq_eq_of_isAppreciable_vec (dualQuatVecNorm_nonneg _)
        (DualNumber.mul_nonneg (dualQuatVecNorm_nonneg _) (dualQuatAbs_nonneg _)) h1 h2 ?_
      rw [sq_dualQuatVecNorm_eq_re_dualQuatInner, dualQuatInner_smul_left_op,
        dualQuatInner_smul_right_op, dualQuatInner_self_eq_coe_sq_dualQuatVecNorm,
        ← Quaternion.coe_commutes, mul_assoc, Quaternion.star_mul_self,
        ← sq_dualQuatAbs_eq_normSq, ← Quaternion.coe_mul, Quaternion.re_coe, mul_pow]

/-- Scalar scaling of `dualQuatVecNorm` by a dual number `d : ℝ[ε]`. -/
theorem dualQuatVecNorm_smul_dualNumber {m : ℕ} (d : ℝ[ε]) (x : Fin m → ℍ[ℝ[ε]]) :
    dualQuatVecNorm (d • x) = DualNumber.dualAbs d * dualQuatVecNorm x := by
  rw [show d • x = fun i ↦ x i * (d : ℍ[ℝ[ε]]) from
      funext fun i ↦ (Quaternion.mul_coe_eq_smul d (x i)).symm,
    dualQuatVecNorm_smul_right_op, dualQuatAbs_coe_dualNumber, mul_comm]

/-- For an appreciable dual quaternion vector `x = x_st + x_I ε`,
`‖x‖ = ‖x_st‖ + ((⟨x_st, x_I⟩ + ⟨x_I, x_st⟩).re / (2 * ‖x_st‖)) ε`. -/
theorem dualQuatVecNorm_of_isAppreciableVec {m : ℕ} {x : Fin m → ℍ[ℝ[ε]]}
    (hx : IsAppreciableVec x) :
    dualQuatVecNorm x = ⟨quatVecNorm (dualVecSt x), (quatVecInner (dualVecSt x) (dualVecInf x) +
      quatVecInner (dualVecInf x) (dualVecSt x)).re / (2 * quatVecNorm (dualVecSt x))⟩ := by
  have hfst : (dualQuatInner x x).re.fst = quatVecNorm (dualVecSt x) ^ 2 := by
    rw [fst_re_eq_re_dualSt, dualSt_dualQuatInner, re_quatVecInner_self]
  have hsnd : (dualQuatInner x x).re.snd = (quatVecInner (dualVecSt x) (dualVecInf x) +
      quatVecInner (dualVecInf x) (dualVecSt x)).re := by
    rw [snd_re_eq_re_dualInf, dualInf_dualQuatInner, Quaternion.re_add, Quaternion.re_add, add_comm]
  have hpos_norm : 0 < quatVecNorm (dualVecSt x) :=
    (quatVecNorm_pos_iff _).mpr (isAppreciableVec_iff.mp hx)
  rw [dualQuatVecNorm_def, ite_eq_left (isAppreciableVec_iff.mp hx),
    sum_sq_dualQuatAbs_eq_re_dualQuatInner,
    DualNumber.dualSqrt_of_fst_pos (by rw [hfst]; exact sq_pos_iff.mpr hpos_norm.ne'),
    hfst, hsnd, Real.sqrt_sq hpos_norm.le]

/-- Compatibility between the matrix Frobenius norm on a `m × 1` column matrix and the vector
norm: `dualQuatMatNorm (Matrix.replicateCol (Fin 1) x) = dualQuatVecNorm x`. -/
theorem dualQuatMatNorm_col_eq_dualQuatVecNorm {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) :
    dualQuatMatNorm (Matrix.replicateCol (Fin 1) x) = dualQuatVecNorm x := by
  have hfst : (Matrix.replicateCol (Fin 1) x).quatDualFst ≠ 0 ↔ dualVecSt x ≠ 0 := by
    refine not_congr ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
    · have hi := congr_fun₂ h i 0; rw [quatDualFst_apply_eq_dualSt] at hi; exact hi
    · have hi := congrFun h i; rw [quatDualFst_apply_eq_dualSt]; exact hi
  by_cases hx : dualVecSt x = 0
  · rw [dualQuatMatNorm_of_isInfinitesimalMat (by
        rw [isInfinitesimalMat_iff]; exact not_not.mp (hfst.not.mpr (not_not.mpr hx))),
      dualQuatVecNorm_of_isInfinitesimalVec hx, quatVecNorm_def]
    apply TrivSqZeroExt.ext <;> simp
  · rw [dualQuatMatNorm_of_isAppreciableMat (hfst.mpr hx), dualQuatVecNorm_def,
      ite_eq_left hx]; simp

end Papers.arxiv_2203_03161

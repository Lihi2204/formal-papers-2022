module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Chamizo, Jorge Jiménez-Urroz,
   "Extendable orthogonal sets of integral vectors", arXiv:2203.10635,
   https://arxiv.org/abs/2203.10635, DOI: https://doi.org/10.1007/s40687-022-00357-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10635.Defs

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Codimension-One Orthogonal Integral Extensions (`arXiv:2203.10635`, Section 2)

Formalization of Section 2 (`main.tex`, lines 162–307) of
Fernando Chamizo and Jorge Jiménez Urroz, *Extendable orthogonal sets of integral vectors*:
1. Column-deletion index embeddings `deleteColIdx` and column-deleted matrices
   `deleteCol`.
2. Determinant of a column-deleted submatrix of an orthogonal matrix and its rectangular
   corollaries, together with the $d = 3$ Diophantine
   identity.
3. The signed cofactor completion vector `cofactorVec`, the real completion
   `realOrthoCompletion`, and the integral completion `evenOrthoCompletion` in
   even dimension.
4. Complete codimension-one characterization for even dimensions, the
   odd-dimension obstruction for non-squares, and the sharp repaired
   odd-dimension characterization with compiling source-erratum disproof.

## Main declarations

All declarations live in `namespace Papers.arxiv_2203_10635`:
- `deleteColIdx`, `deleteColIdx_def`, `deleteColIdx_apply`,
  `deleteColIdx_ne`
- `deleteCol`, `deleteCol_def`, `deleteCol_apply`, `deleteCol_map`,
  `deleteCol_smul`
- `det_deleteCol_sq_of_mul_transpose_eq_one`,
  `det_deleteCol_zero_sq_of_mul_transpose_eq_one`,
  `det_deleteCol_zero_sq_of_orthogonal`
- `det_deleteCol_sq_of_mem_orthogonalIntSet_real`,
  `det_deleteCol_sq_of_mem_orthogonalIntSet`
- `diophantine_three_det_norm_identity`
- `cofactorVec`, `cofactorVec_def`, `cofactorVec_apply`,
  `dotProduct_cofactorVec`, `dotProduct_row_cofactorVec`,
  `cofactorVec_dotProduct_row`, `dotProduct_self_cofactorVec`,
  `pow_dvd_det_deleteCol_of_even`
- `realOrthoCompletion`, `realOrthoCompletion_def`,
  `realOrthoCompletion_apply`, `inner_intVecToEuclidean_realOrthoCompletion`,
  `norm_realOrthoCompletion`
- `evenOrthoCompletion`, `evenOrthoCompletion_def`,
  `evenOrthoCompletion_apply`, `intVecToEuclidean_evenOrthoCompletion`,
  `dotProduct_row_evenOrthoCompletion`, `evenOrthoCompletion_dotProduct_row`,
  `dotProduct_self_evenOrthoCompletion`, `norm_intVecToEuclidean_evenOrthoCompletion`
- `extendableNormSet_pred_self_of_even`
- `not_extendable_of_odd_not_isSquare`
- `isSquare_subset_extendableNormSet_pred_self_of_odd`,
  `extendableNormSet_pred_self_of_odd`,
  `extendableNormSet_pred_self_of_odd_nonempty`,
  `mem_extendableNormSet_pred_self_of_odd_iff`,
  `extendableNormSet_one_zero_one`
- `erratum_orthogonalIntSet_three_three_two_eq_empty`,
  `erratum_three_mem_extendableNormSet_three_two_three`,
  `erratum_extendableNormSet_pred_self_of_odd_disproof`

## Source correspondence

Specification file: `main.tex` (Section 2, lines 162–307):
-  (lines 166–170): `det_deleteCol_zero_sq_of_mul_transpose_eq_one`,
  `det_deleteCol_zero_sq_of_orthogonal`, `det_deleteCol_sq_of_mul_transpose_eq_one`.
-  (lines 208–213): `det_deleteCol_sq_of_mem_orthogonalIntSet` and
  `det_deleteCol_sq_of_mem_orthogonalIntSet_real`.
- Dimension $d = 3$ Diophantine identity (lines 220–240):
  `diophantine_three_det_norm_identity`.
-  (lines 246–248): `cofactorVec`, `realOrthoCompletion`,
  `evenOrthoCompletion`, `pow_dvd_det_deleteCol_of_even`.
-  (lines 277–279): `extendableNormSet_pred_self_of_even`.
-  (lines 285–290): `not_extendable_of_odd_not_isSquare`.
-  (lines 298–300): repaired by
  `extendableNormSet_pred_self_of_odd` and
  `extendableNormSet_pred_self_of_odd_nonempty`; original unguarded statement
  refuted by `erratum_extendableNormSet_pred_self_of_odd_disproof`.

## Formalization Notes

- **Empty $\mathcal{O}_d(N, d - 1)$ vacuity in  (lines 298–307)**:
  Under the paper's definition of $\mathcal{C}_d(n_1, n_2)$ (`main.tex` lines 109–120;
  `extendableNormSet`), any $N \in \mathbb{Z}^+$ with
  $\mathcal{O}_d(N, d - 1) = \emptyset$ lies vacuously in $\mathcal{C}_d(d - 1, d)$. For odd
  $d = 3$ and $N = 3$ (where $\{(1, 1, 1)\} \in \mathcal{O}_3(3, 1) \neq \emptyset$), every
  vector of norm $\sqrt{3}$ in $\mathbb{Z}^3$ has entries in $\{\pm 1\}$, so two such vectors
  have odd dot product and $\mathcal{O}_3(3, 2) = \emptyset$. Hence
  $3 \in \mathcal{C}_3(2, 3)$ even though $3$ is not a square
  (`erratum_three_mem_extendableNormSet_three_two_three`), refuting the unguarded equality
  $\mathcal{C}_d(d - 1, d) = \{n^2 : n \in \mathbb{Z}^+\}$
  (`erratum_extendableNormSet_pred_self_of_odd_disproof`). The sharp repaired statements are
  `extendableNormSet_pred_self_of_odd` and `extendableNormSet_pred_self_of_odd_nonempty`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2203_10635

open Matrix

/-! ### Column deletion on matrices -/

section DeleteCol

/-- Canonical column-inclusion embedding `Fin (d - 1) ↪ Fin d` omitting column `j`. -/
def deleteColIdx {d : ℕ} (j : Fin d) : Fin (d - 1) ↪ Fin d :=
  match d with
  | 0 => j.elim0
  | _ + 1 => Fin.succAboveEmb j

theorem deleteColIdx_def {d : ℕ} (j : Fin d) :
    deleteColIdx j =
      match d with
      | 0 => j.elim0
      | _ + 1 => Fin.succAboveEmb j := by
  rfl

theorem deleteColIdx_apply {n : ℕ} (j : Fin (n + 1)) (k : Fin n) :
    deleteColIdx j k = j.succAbove k := by
  rfl

@[simp]
theorem deleteColIdx_ne {d : ℕ} (j : Fin d) (k : Fin (d - 1)) : deleteColIdx j k ≠ j := by
  cases d with
  | zero => exact j.elim0
  | succ n => exact Fin.succAbove_ne j k

/-- Delete column `j` from an `m × d` matrix, yielding an `m × (d - 1)` matrix. -/
def deleteCol {m d : ℕ} {α : Type*} (M : Matrix (Fin m) (Fin d) α) (j : Fin d) :
    Matrix (Fin m) (Fin (d - 1)) α :=
  M.submatrix id (deleteColIdx j)

theorem deleteCol_def {m d : ℕ} {α : Type*} (M : Matrix (Fin m) (Fin d) α) (j : Fin d) :
    deleteCol M j = M.submatrix id (deleteColIdx j) := by
  rfl

@[simp, grind =]
theorem deleteCol_apply {m d : ℕ} {α : Type*} (M : Matrix (Fin m) (Fin d) α) (j : Fin d)
    (i : Fin m) (k : Fin (d - 1)) :
    deleteCol M j i k = M i (deleteColIdx j k) := by
  rfl

@[simp]
theorem deleteCol_map {m d : ℕ} {α β : Type*} (M : Matrix (Fin m) (Fin d) α) (f : α → β)
    (j : Fin d) :
    deleteCol (M.map f) j = (deleteCol M j).map f := by
  ext i k
  simp

@[simp]
theorem deleteCol_smul {m d : ℕ} {R α : Type*} [SMul R α] (c : R)
    (M : Matrix (Fin m) (Fin d) α) (j : Fin d) :
    deleteCol (c • M) j = c • deleteCol M j := by
  ext i k
  simp

/-- Split `M * Mᵀ` into the outer product of column `j` and `(deleteCol M j) * (deleteCol M j)ᵀ`. -/
private lemma mul_transpose_eq_replicateCol_mul_add_deleteCol {m n : ℕ} {α : Type*}
    [CommSemiring α] (M : Matrix (Fin m) (Fin (n + 1)) α) (j : Fin (n + 1)) :
    M * Mᵀ =
      replicateCol (Fin 1) (fun i ↦ M i j) * replicateRow (Fin 1) (fun i ↦ M i j) +
        deleteCol M j * (deleteCol M j)ᵀ := by
  ext r s
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, replicateCol_apply, replicateRow_apply,
    deleteCol_apply, deleteColIdx_apply]
  exact Fin.sum_univ_succAbove (fun k ↦ M r k * M s k) j

end DeleteCol

/-! ### Determinants of column-deleted orthogonal matrices -/

section LinAlg

/-- For any `(d - 1) × d` matrix `A` satisfying `A * Aᵀ = 1` over a commutative ring and any
column `j`, the squared determinant of `deleteCol A j` equals `1 - ∑ i, A i j ^ 2`. -/
theorem det_deleteCol_sq_of_mul_transpose_eq_one {d : ℕ} {α : Type*} [CommRing α]
    {A : Matrix (Fin (d - 1)) (Fin d) α} (hA : A * Aᵀ = 1) (j : Fin d) :
    (deleteCol A j).det ^ 2 = 1 - ∑ i : Fin (d - 1), A i j ^ 2 := by
  cases d with
  | zero => exact j.elim0
  | succ n =>
    let c : Fin n → α := fun i ↦ A i j
    have hsplit := mul_transpose_eq_replicateCol_mul_add_deleteCol A j
    rw [hA] at hsplit
    have hBB : deleteCol A j * (deleteCol A j)ᵀ =
        1 - replicateCol (Fin 1) c * replicateRow (Fin 1) c := by
      exact eq_sub_of_add_eq' hsplit.symm
    have hdet := congrArg Matrix.det hBB
    have hdet1 : (1 - replicateCol (Fin 1) c * replicateRow (Fin 1) c).det =
        1 - ∑ i : Fin n, A i j ^ 2 := by
      rw [Matrix.det_one_sub_mul_comm, Matrix.det_unique]
      simp [c, Matrix.mul_apply, sq]
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, hdet1] at hdet
    exact hdet

/-- For `1 ≤ d` and a `(d - 1) × d` real matrix `A` satisfying `A * Aᵀ = 1`, the squared
determinant of `deleteCol A ⟨0, hd⟩` equals `1 - ∑ i, A i ⟨0, hd⟩ ^ 2`. -/
theorem det_deleteCol_zero_sq_of_mul_transpose_eq_one {d : ℕ} (hd : 1 ≤ d)
    {A : Matrix (Fin (d - 1)) (Fin d) ℝ} (hA : A * Aᵀ = 1) :
    (deleteCol A ⟨0, hd⟩).det ^ 2 = 1 - ∑ i : Fin (d - 1), A i ⟨0, hd⟩ ^ 2 :=
  det_deleteCol_sq_of_mul_transpose_eq_one hA ⟨0, hd⟩

/-- If `Q` is a `d × d` real orthogonal matrix (`Q * Qᵀ = 1`) with `1 ≤ d`, and `A` is formed by
its first `d - 1` rows, then the squared determinant of `A` with column `0` deleted equals
`1 - ∑ i, A i ⟨0, hd⟩ ^ 2`. -/
theorem det_deleteCol_zero_sq_of_orthogonal {d : ℕ} (hd : 1 ≤ d)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q * Qᵀ = 1) :
    let A : Matrix (Fin (d - 1)) (Fin d) ℝ := Q.submatrix (Fin.castLE (Nat.sub_le d 1)) id
    (deleteCol A ⟨0, hd⟩).det ^ 2 = 1 - ∑ i : Fin (d - 1), A i ⟨0, hd⟩ ^ 2 := by
  let A : Matrix (Fin (d - 1)) (Fin d) ℝ := Q.submatrix (Fin.castLE (Nat.sub_le d 1)) id
  have hA : A * Aᵀ = 1 := by
    ext i k
    have hEntry : (A * Aᵀ) i k = (Q * Qᵀ) (Fin.castLE (Nat.sub_le d 1) i)
        (Fin.castLE (Nat.sub_le d 1) k) := by
      simp [A, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [hEntry, hQ, Matrix.one_apply, Matrix.one_apply]
    have hinj : Fin.castLE (Nat.sub_le d 1) i = Fin.castLE (Nat.sub_le d 1) k ↔ i = k :=
      (Fin.castLE_injective (Nat.sub_le d 1)).eq_iff
    simp [hinj]
  exact det_deleteCol_zero_sq_of_mul_transpose_eq_one hd hA

end LinAlg

/-! ### Determinants of column-deleted matrices from `orthogonalIntSet` -/

section OrthogonalIntMatrix

/-- If the rows of an `n × d` integral matrix `M` form a set in `orthogonalIntSet d N n`,
then `M` is injective on row indices. -/
theorem injective_of_image_mem_orthogonalIntSet {d N n : ℕ} {M : Matrix (Fin n) (Fin d) ℤ}
    (hM : (Finset.univ.image M : Finset (Fin d → ℤ)) ∈ orthogonalIntSet d N n) :
    Function.Injective M := by
  have hcard : (Finset.univ.image M).card = (Finset.univ : Finset (Fin n)).card := by
    rw [(mem_orthogonalIntSet_iff_dotProduct.mp hM).1, Finset.card_fin]
  have hinjOn : Set.InjOn M ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
    Finset.card_image_iff.mp hcard
  intro i k hik
  exact hinjOn (Finset.mem_coe.mpr (Finset.mem_univ i))
    (Finset.mem_coe.mpr (Finset.mem_univ k)) hik

/-- If the rows of an `n × d` integral matrix `M` form a set in `orthogonalIntSet d N n`,
then `M * Mᵀ = (N : ℤ) • 1`. -/
theorem mul_transpose_of_image_mem_orthogonalIntSet {d N n : ℕ} {M : Matrix (Fin n) (Fin d) ℤ}
    (hM : (Finset.univ.image M : Finset (Fin d → ℤ)) ∈ orthogonalIntSet d N n) :
    M * Mᵀ = (N : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  have hinj := injective_of_image_mem_orthogonalIntSet hM
  have hdot := mem_orthogonalIntSet_iff_dotProduct.mp hM
  ext i k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hsum : (∑ j : Fin d, M i j * Mᵀ j k) = M i ⬝ᵥ M k := by
    simp [dotProduct, Matrix.transpose_apply]
  rw [hsum]
  by_cases hik : i = k
  · subst hik
    simp [hdot.2.1 (M i) (Finset.mem_image_of_mem M (Finset.mem_univ i))]
  · have hne : M i ≠ M k := fun h ↦ hik (hinj h)
    have h0 : M i ⬝ᵥ M k = 0 :=
      hdot.2.2 (Finset.mem_coe.mpr (Finset.mem_image_of_mem M (Finset.mem_univ i)))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem M (Finset.mem_univ k))) hne
    simp [hik, h0]

/-- Real `zpow` version of the column-deleted determinant identity for `1 ≤ d` and `0 < N`. -/
theorem det_deleteCol_sq_of_mem_orthogonalIntSet_real {d N : ℕ} (hd : 1 ≤ d) (hN : 0 < N)
    {M : Matrix (Fin (d - 1)) (Fin d) ℤ}
    (hM : (Finset.univ.image M : Finset (Fin d → ℤ)) ∈
      orthogonalIntSet d N (d - 1))
    (j : Fin d) :
    ((deleteCol M j).det : ℝ) ^ 2 =
      (N : ℝ) ^ ((d : ℤ) - 2) * ((N : ℝ) - ∑ i : Fin (d - 1), (M i j : ℝ) ^ 2) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let A : Matrix (Fin (d - 1)) (Fin d) ℝ := (Real.sqrt N)⁻¹ • M.map Int.cast
  have hMMT := mul_transpose_of_image_mem_orthogonalIntSet hM
  have hA : A * Aᵀ = 1 := by
    have hcast : (M.map (Int.cast : ℤ → ℝ)) * (M.map (Int.cast : ℤ → ℝ))ᵀ =
        (N : ℝ) • (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) := by
      ext i k
      have h := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hMMT i) k)
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    rw [show A = (Real.sqrt N)⁻¹ • M.map (Int.cast : ℤ → ℝ) from rfl, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, hcast, smul_smul, smul_smul]
    have hinv : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ * (N : ℝ) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hNpos.le, inv_mul_cancel₀ hNr]
    rw [hinv, one_smul]
  have hdet := det_deleteCol_sq_of_mul_transpose_eq_one hA j
  have hdetL : (deleteCol A j).det ^ 2 =
      ((N : ℝ) ^ (1 - (d : ℤ))) * ((deleteCol M j).det : ℝ) ^ 2 := by
    have hAdel : deleteCol A j = (Real.sqrt N)⁻¹ • (deleteCol M j).map Int.cast := by simp [A]
    have hsqinv : ((Real.sqrt N)⁻¹) ^ 2 = (N : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hNpos.le]
    have hpowinv : ((N : ℝ) ^ (d - 1))⁻¹ = (N : ℝ) ^ (1 - (d : ℤ)) := by
      rw [← _root_.zpow_natCast (N : ℝ), ← _root_.zpow_neg (N : ℝ), Nat.cast_sub hd,
        Nat.cast_one, neg_sub]
    rw [hAdel, Matrix.det_smul, Fintype.card_fin, ← Int.cast_det, mul_pow,
      ← pow_mul, mul_comm (d - 1) 2, pow_mul, hsqinv, inv_pow, hpowinv, mul_comm]
  have hsumR : ∑ i : Fin (d - 1), A i j ^ 2 =
      (N : ℝ)⁻¹ * ∑ i : Fin (d - 1), (M i j : ℝ) ^ 2 := by
    simp only [A, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
      inv_pow, Real.sq_sqrt hNpos.le]
  rw [hdetL, hsumR] at hdet
  have hmul := congrArg (fun x ↦ (N : ℝ) ^ ((d : ℤ) - 1) * x) hdet
  have hpowL : (N : ℝ) ^ ((d : ℤ) - 1) * ((N : ℝ) ^ (1 - (d : ℤ)) *
      ((deleteCol M j).det : ℝ) ^ 2) = ((deleteCol M j).det : ℝ) ^ 2 := by
    rw [← mul_assoc, ← zpow_add₀ hNr, show ((d : ℤ) - 1) + (1 - (d : ℤ)) = 0 by omega,
      zpow_zero, one_mul]
  have hpowR : (N : ℝ) ^ ((d : ℤ) - 1) * (1 - (N : ℝ)⁻¹ * ∑ i : Fin (d - 1), (M i j : ℝ) ^ 2) =
      (N : ℝ) ^ ((d : ℤ) - 2) * ((N : ℝ) - ∑ i : Fin (d - 1), (M i j : ℝ) ^ 2) := by
    have hNpow : (N : ℝ) ^ ((d : ℤ) - 1) = (N : ℝ) ^ ((d : ℤ) - 2) * (N : ℝ) := by
      rw [← zpow_add_one₀ hNr]; congr 1; omega
    rw [mul_sub, mul_one, hNpow, mul_assoc, ← mul_assoc (N : ℝ) (N : ℝ)⁻¹, mul_inv_cancel₀ hNr,
      one_mul, ← mul_sub]
  rwa [hpowL, hpowR] at hmul

/-- For `2 ≤ d`, if the rows of a `(d - 1) × d` integral matrix `M` form a set in
`orthogonalIntSet d N (d - 1)`, then for every column `j`,
`(deleteCol M j).det ^ 2 = (N : ℤ) ^ (d - 2) * ((N : ℤ) - ∑ i, M i j ^ 2)`. -/
theorem det_deleteCol_sq_of_mem_orthogonalIntSet {d N : ℕ} (hd : 2 ≤ d)
    {M : Matrix (Fin (d - 1)) (Fin d) ℤ}
    (hM : (Finset.univ.image M : Finset (Fin d → ℤ)) ∈
      orthogonalIntSet d N (d - 1))
    (j : Fin d) :
    (deleteCol M j).det ^ 2 = (N : ℤ) ^ (d - 2) * ((N : ℤ) - ∑ i : Fin (d - 1), M i j ^ 2) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hdot := mem_orthogonalIntSet_iff_dotProduct.mp hM
    have hzero : ∀ i : Fin (d - 1), M i = 0 := fun i ↦ by
      have hsq : M i ⬝ᵥ M i = 0 := by
        simpa using hdot.2.1 (M i) (Finset.mem_image_of_mem M (Finset.mem_univ i))
      funext k
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ mul_self_nonneg (M i t)).mp hsq k
        (Finset.mem_univ k)
      exact mul_self_eq_zero.mp hk
    rcases lt_or_eq_of_le hd with hd3 | rfl
    · have hne : (⟨0, by omega⟩ : Fin (d - 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      exact False.elim (hne (injective_of_image_mem_orthogonalIntSet hM (by rw [hzero, hzero])))
    · have hM0 : M = 0 := by ext i k; exact congrFun (hzero i) k
      subst hM0; simp
  · have hreal := det_deleteCol_sq_of_mem_orthogonalIntSet_real (by omega) hN hM j
    rw [show ((d : ℤ) - 2) = ((d - 2 : ℕ) : ℤ) by omega, zpow_natCast] at hreal
    exact_mod_cast hreal

end OrthogonalIntMatrix

/-! ### Signed cofactor vector and integral completion -/

section CofactorCompletion

/-- The signed cofactor vector of a `(d - 1) × d` integral matrix `M`, whose `j`-th coordinate
is `(-1) ^ j * det (deleteCol M j)`. -/
def cofactorVec {d : ℕ} (M : Matrix (Fin (d - 1)) (Fin d) ℤ) : Fin d → ℤ :=
  fun j ↦ (-1 : ℤ) ^ j.1 * (deleteCol M j).det

theorem cofactorVec_def {d : ℕ} (M : Matrix (Fin (d - 1)) (Fin d) ℤ) :
    cofactorVec M = fun j ↦ (-1 : ℤ) ^ j.1 * (deleteCol M j).det := by
  rfl

@[simp, grind =]
theorem cofactorVec_apply {d : ℕ} (M : Matrix (Fin (d - 1)) (Fin d) ℤ) (j : Fin d) :
    cofactorVec M j = (-1 : ℤ) ^ j.1 * (deleteCol M j).det := by
  rfl

/-- Bordered determinant identity: `v ⬝ᵥ cofactorVec M` equals the determinant of `M`
augmented at the top with row `v`. -/
theorem dotProduct_cofactorVec {n : ℕ} (M : Matrix (Fin n) (Fin (n + 1)) ℤ)
    (v : Fin (n + 1) → ℤ) :
    v ⬝ᵥ cofactorVec M = (Matrix.of (Fin.cons v M)).det := by
  rw [Matrix.det_succ_row_zero]
  simp only [dotProduct, cofactorVec_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (Matrix.of (Fin.cons v M)).submatrix Fin.succ j.succAbove = deleteCol M j := by
    ext i k
    rfl
  rw [hsub]
  change v j * ((-1 : ℤ) ^ j.1 * (deleteCol M j).det) =
    (-1 : ℤ) ^ j.1 * v j * (deleteCol M j).det
  ring

/-- `cofactorVec M` is orthogonal to every row of `M`. -/
theorem dotProduct_row_cofactorVec {d : ℕ} (M : Matrix (Fin (d - 1)) (Fin d) ℤ)
    (i : Fin (d - 1)) :
    M i ⬝ᵥ cofactorVec M = 0 := by
  rcases d with _ | n
  · exact i.elim0
  · let M' : Matrix (Fin n) (Fin (n + 1)) ℤ := M
    change M' i ⬝ᵥ cofactorVec M' = 0
    rw [dotProduct_cofactorVec]
    refine Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm ?_
    ext j
    rfl

/-- `cofactorVec M` is orthogonal to every row of `M` (commuted dot product). -/
theorem cofactorVec_dotProduct_row {d : ℕ} (M : Matrix (Fin (d - 1)) (Fin d) ℤ)
    (i : Fin (d - 1)) :
    cofactorVec M ⬝ᵥ M i = 0 := by
  rw [dotProduct_comm, dotProduct_row_cofactorVec]

/-- When `1 ≤ d` and the rows of `M` form a set in `orthogonalIntSet d N (d - 1)`, the squared
Euclidean norm `cofactorVec M ⬝ᵥ cofactorVec M` equals `(N : ℤ) ^ (d - 1)`. -/
theorem dotProduct_self_cofactorVec {d N : ℕ} (hd : 1 ≤ d)
    {M : Matrix (Fin (d - 1)) (Fin d) ℤ}
    (hM : (Finset.univ.image M : Finset (Fin d → ℤ)) ∈
      orthogonalIntSet d N (d - 1)) :
    cofactorVec M ⬝ᵥ cofactorVec M = (N : ℤ) ^ (d - 1) := by
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · simp [dotProduct, cofactorVec_apply]
  · have hsum : cofactorVec M ⬝ᵥ cofactorVec M = ∑ j : Fin d, (deleteCol M j).det ^ 2 := by
      simp only [dotProduct, cofactorVec_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsign : ((-1 : ℤ) ^ j.1) * ((-1 : ℤ) ^ j.1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        ((-1 : ℤ) ^ j.1 * (deleteCol M j).det) * ((-1 : ℤ) ^ j.1 * (deleteCol M j).det) =
            (((-1 : ℤ) ^ j.1) * ((-1 : ℤ) ^ j.1)) * (deleteCol M j).det ^ 2 := by ring
        _ = (deleteCol M j).det ^ 2 := by rw [hsign, one_mul]
    rw [hsum]
    simp_rw [det_deleteCol_sq_of_mem_orthogonalIntSet (by omega) hM, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [Finset.sum_comm]
    have hdot := mem_orthogonalIntSet_iff_dotProduct.mp hM
    have hrow_eq : ∀ i : Fin (d - 1), ∑ j : Fin d, M i j ^ 2 = (N : ℤ) := fun i ↦ by
      simpa [dotProduct, sq] using
        hdot.2.1 (M i) (Finset.mem_image_of_mem M (Finset.mem_univ i))
    have hsub : (d : ℤ) * (N : ℤ) - ((d - 1 : ℕ) : ℤ) * (N : ℤ) = (N : ℤ) := by
      rw [Nat.cast_sub hd, Nat.cast_one]; ring
    simp only [hrow_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsub, ← pow_succ]
    congr 1; omega

/-- In even dimension `2 ≤ d`, `(N : ℤ) ^ ((d - 2) / 2)` divides `(deleteCol M j).det` for
every column `j`. -/
theorem pow_dvd_det_deleteCol_of_even {d N : ℕ} (hd : Even d) (hd2 : 2 ≤ d)
    {M : Matrix (Fin (d - 1)) (Fin d) ℤ}
    (hM : (Finset.univ.image M : Finset (Fin d → ℤ)) ∈
      orthogonalIntSet d N (d - 1))
    (j : Fin d) :
    (N : ℤ) ^ ((d - 2) / 2) ∣ (deleteCol M j).det := by
  have heven : d - 2 = ((d - 2) / 2) * 2 := by obtain ⟨k, rfl⟩ := hd; omega
  have hdvdSq : ((N : ℤ) ^ ((d - 2) / 2)) ^ 2 ∣ (deleteCol M j).det ^ 2 := by
    rw [← pow_mul, ← heven, det_deleteCol_sq_of_mem_orthogonalIntSet hd2 hM j]
    exact dvd_mul_right _ _
  exact (Int.pow_dvd_pow_iff two_ne_zero).mp hdvdSq

/-- In even dimension `2 ≤ d`, `(N : ℤ) ^ ((d - 2) / 2)` divides every entry `cofactorVec M j`. -/
theorem pow_dvd_cofactorVec_of_even {d N : ℕ} (hd : Even d) (hd2 : 2 ≤ d)
    {M : Matrix (Fin (d - 1)) (Fin d) ℤ}
    (hM : (Finset.univ.image M : Finset (Fin d → ℤ)) ∈
      orthogonalIntSet d N (d - 1))
    (j : Fin d) :
    (N : ℤ) ^ ((d - 2) / 2) ∣ cofactorVec M j :=
  dvd_mul_of_dvd_right (pow_dvd_det_deleteCol_of_even hd hd2 hM j) _

/-- The real orthogonal completion vector `(√N) ^ (2 - d) • intVecToEuclidean (cofactorVec M)`
in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def realOrthoCompletion {d : ℕ} (M : Matrix (Fin (d - 1)) (Fin d) ℤ) (N : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt N) ^ ((2 : ℤ) - d) • intVecToEuclidean (cofactorVec M)

theorem realOrthoCompletion_def {d : ℕ} (M : Matrix (Fin (d - 1)) (Fin d) ℤ) (N : ℕ) :
    realOrthoCompletion M N =
      (Real.sqrt N) ^ ((2 : ℤ) - d) • intVecToEuclidean (cofactorVec M) := by
  rfl

@[simp, grind =]
theorem realOrthoCompletion_apply {d : ℕ} (M : Matrix (Fin (d - 1)) (Fin d) ℤ) (N : ℕ)
    (j : Fin d) :
    realOrthoCompletion M N j = (Real.sqrt N) ^ ((2 : ℤ) - d) * (cofactorVec M j : ℝ) := by
  simp [realOrthoCompletion_def]

/-- `realOrthoCompletion M N` is orthogonal to the Euclidean image of every row of `M`. -/
theorem inner_intVecToEuclidean_realOrthoCompletion {d : ℕ}
    (M : Matrix (Fin (d - 1)) (Fin d) ℤ) (N : ℕ) (i : Fin (d - 1)) :
    ⟪intVecToEuclidean (M i), realOrthoCompletion M N⟫_ℝ = 0 := by
  rw [realOrthoCompletion_def, inner_smul_right, inner_intVecToEuclidean,
    dotProduct_row_cofactorVec, Int.cast_zero, mul_zero]

/-- For `1 ≤ d` and `0 < N`, `realOrthoCompletion M N` has Euclidean norm `√N`. -/
theorem norm_realOrthoCompletion {d N : ℕ} (hd : 1 ≤ d) (hN : 0 < N)
    {M : Matrix (Fin (d - 1)) (Fin d) ℤ}
    (hM : (Finset.univ.image M : Finset (Fin d → ℤ)) ∈
      orthogonalIntSet d N (d - 1)) :
    ‖realOrthoCompletion M N‖ = Real.sqrt N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNr : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hNpos.le,
    realOrthoCompletion_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    norm_sq_intVecToEuclidean, dotProduct_self_cofactorVec hd hM,
    Int.cast_pow, Int.cast_natCast]
  have hzpow : ((Real.sqrt N) ^ ((2 : ℤ) - d)) ^ 2 = (N : ℝ) ^ ((2 : ℤ) - d) := by
    calc
      ((Real.sqrt N) ^ (2 - (d : ℤ))) ^ 2 = ((Real.sqrt N) ^ (2 - (d : ℤ))) ^ (2 : ℤ) :=
        (_root_.zpow_natCast _ 2).symm
      _ = ((Real.sqrt N) ^ (2 : ℤ)) ^ (2 - (d : ℤ)) := by
        rw [← _root_.zpow_mul (Real.sqrt N), mul_comm, _root_.zpow_mul (Real.sqrt N)]
      _ = (N : ℝ) ^ (2 - (d : ℤ)) := by
        simp only [_root_.zpow_two, ← sq, Real.sq_sqrt hNpos.le]
  rw [hzpow, ← zpow_natCast (N : ℝ) (d - 1), ← zpow_add₀ hNr, Nat.cast_sub hd, Nat.cast_one,
    show (2 : ℤ) - (d : ℤ) + ((d : ℤ) - 1) = 1 by omega, zpow_one]

/-- For even `d`, the integral orthogonal completion vector in `ℤ^d` with coordinates
`cofactorVec M j / (N : ℤ) ^ ((d - 2) / 2)`. -/
def evenOrthoCompletion {d : ℕ} (M : Matrix (Fin (d - 1)) (Fin d) ℤ) (N : ℕ) : Fin d → ℤ :=
  fun j ↦ cofactorVec M j / (N : ℤ) ^ ((d - 2) / 2)

theorem evenOrthoCompletion_def {d : ℕ} (M : Matrix (Fin (d - 1)) (Fin d) ℤ) (N : ℕ) :
    evenOrthoCompletion M N = fun j ↦ cofactorVec M j / (N : ℤ) ^ ((d - 2) / 2) := by
  rfl

@[simp, grind =]
theorem evenOrthoCompletion_apply {d : ℕ} (M : Matrix (Fin (d - 1)) (Fin d) ℤ) (N : ℕ)
    (j : Fin d) :
    evenOrthoCompletion M N j = cofactorVec M j / (N : ℤ) ^ ((d - 2) / 2) := by
  rfl

/-- Scaling `evenOrthoCompletion M N` by `(N : ℤ) ^ ((d - 2) / 2)` recovers `cofactorVec M`
when `Even d` and `2 ≤ d`. -/
theorem evenOrthoCompletion_mul_pow {d N : ℕ} (hd : Even d) (hd2 : 2 ≤ d)
    {M : Matrix (Fin (d - 1)) (Fin d) ℤ}
    (hM : (Finset.univ.image M : Finset (Fin d → ℤ)) ∈
      orthogonalIntSet d N (d - 1))
    (j : Fin d) :
    evenOrthoCompletion M N j * (N : ℤ) ^ ((d - 2) / 2) = cofactorVec M j := by
  rw [evenOrthoCompletion_apply]
  exact Int.ediv_mul_cancel (pow_dvd_cofactorVec_of_even hd hd2 hM j)

/-- For even `2 ≤ d` and `0 < N`, `evenOrthoCompletion M N` embeds to `realOrthoCompletion M N`. -/
theorem intVecToEuclidean_evenOrthoCompletion {d N : ℕ} (hd : Even d) (hd2 : 2 ≤ d) (hN : 0 < N)
    {M : Matrix (Fin (d - 1)) (Fin d) ℤ}
    (hM : (Finset.univ.image M : Finset (Fin d → ℤ)) ∈
      orthogonalIntSet d N (d - 1)) :
    intVecToEuclidean (evenOrthoCompletion M N) = realOrthoCompletion M N := by
  ext j
  rw [intVecToEuclidean_apply, realOrthoCompletion_apply]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpowne : ((N : ℝ) ^ ((d - 2) / 2)) ≠ 0 := pow_ne_zero _ hNpos.ne'
  have hmul : (evenOrthoCompletion M N j : ℝ) * (N : ℝ) ^ ((d - 2) / 2) =
      (cofactorVec M j : ℝ) := by
    exact_mod_cast evenOrthoCompletion_mul_pow hd hd2 hM j
  have heven : ((d - 2 : ℕ) : ℤ) = 2 * (((d - 2) / 2 : ℕ) : ℤ) := by
    obtain ⟨k, rfl⟩ := hd; omega
  have hsqrt : (Real.sqrt N) ^ ((2 : ℤ) - d) = ((N : ℝ) ^ ((d - 2) / 2))⁻¹ := by
    have hneg : (2 : ℤ) - d = -(2 * (((d - 2) / 2 : ℕ) : ℤ)) := by omega
    calc
      (Real.sqrt N) ^ ((2 : ℤ) - d) =
          (((Real.sqrt N) ^ (2 : ℤ)) ^ (((d - 2) / 2 : ℕ) : ℤ))⁻¹ := by
        rw [hneg, _root_.zpow_neg (Real.sqrt N), _root_.zpow_mul (Real.sqrt N)]
      _ = ((N : ℝ) ^ ((d - 2) / 2))⁻¹ := by
        simp only [_root_.zpow_two, ← sq, _root_.zpow_natCast, Real.sq_sqrt hNpos.le]
  calc
    (evenOrthoCompletion M N j : ℝ) =
        ((evenOrthoCompletion M N j : ℝ) * (N : ℝ) ^ ((d - 2) / 2)) *
          ((N : ℝ) ^ ((d - 2) / 2))⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hpowne, mul_one]
    _ = (Real.sqrt N) ^ ((2 : ℤ) - d) * (cofactorVec M j : ℝ) := by
      rw [hmul, hsqrt, mul_comm]

/-- For even `2 ≤ d` and `0 < N`, `evenOrthoCompletion M N` is orthogonal to every row of `M`. -/
theorem dotProduct_row_evenOrthoCompletion {d N : ℕ} (hd : Even d) (hd2 : 2 ≤ d) (hN : 0 < N)
    {M : Matrix (Fin (d - 1)) (Fin d) ℤ}
    (hM : (Finset.univ.image M : Finset (Fin d → ℤ)) ∈
      orthogonalIntSet d N (d - 1))
    (i : Fin (d - 1)) :
    M i ⬝ᵥ evenOrthoCompletion M N = 0 := by
  have hpow : (N : ℤ) ^ ((d - 2) / 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')
  have hmul : (M i ⬝ᵥ evenOrthoCompletion M N) * (N : ℤ) ^ ((d - 2) / 2) = 0 := by
    calc
      (M i ⬝ᵥ evenOrthoCompletion M N) * (N : ℤ) ^ ((d - 2) / 2) =
          ∑ j : Fin d, M i j * (evenOrthoCompletion M N j * (N : ℤ) ^ ((d - 2) / 2)) := by
        simp [dotProduct, Finset.sum_mul, mul_assoc]
      _ = M i ⬝ᵥ cofactorVec M :=
        Finset.sum_congr rfl fun j _ ↦ by rw [evenOrthoCompletion_mul_pow hd hd2 hM j]
      _ = 0 := dotProduct_row_cofactorVec M i
  exact (mul_eq_zero.mp hmul).resolve_right hpow

/-- Commuted row-orthogonality for `evenOrthoCompletion M N`. -/
theorem evenOrthoCompletion_dotProduct_row {d N : ℕ} (hd : Even d) (hd2 : 2 ≤ d) (hN : 0 < N)
    {M : Matrix (Fin (d - 1)) (Fin d) ℤ}
    (hM : (Finset.univ.image M : Finset (Fin d → ℤ)) ∈
      orthogonalIntSet d N (d - 1))
    (i : Fin (d - 1)) :
    evenOrthoCompletion M N ⬝ᵥ M i = 0 := by
  rw [dotProduct_comm, dotProduct_row_evenOrthoCompletion hd hd2 hN hM i]

/-- For even `2 ≤ d` and `0 < N`, `evenOrthoCompletion M N ⬝ᵥ evenOrthoCompletion M N = N`. -/
theorem dotProduct_self_evenOrthoCompletion {d N : ℕ} (hd : Even d) (hd2 : 2 ≤ d) (hN : 0 < N)
    {M : Matrix (Fin (d - 1)) (Fin d) ℤ}
    (hM : (Finset.univ.image M : Finset (Fin d → ℤ)) ∈
      orthogonalIntSet d N (d - 1)) :
    evenOrthoCompletion M N ⬝ᵥ evenOrthoCompletion M N = (N : ℤ) := by
  have hpow : (N : ℤ) ^ ((d - 2) / 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')
  have heven : ((d - 2) / 2) * 2 = d - 2 := by obtain ⟨k, rfl⟩ := hd; omega
  have hmul : (evenOrthoCompletion M N ⬝ᵥ evenOrthoCompletion M N) *
      ((N : ℤ) ^ ((d - 2) / 2)) ^ 2 = (N : ℤ) * ((N : ℤ) ^ ((d - 2) / 2)) ^ 2 := by
    calc
      (evenOrthoCompletion M N ⬝ᵥ evenOrthoCompletion M N) * ((N : ℤ) ^ ((d - 2) / 2)) ^ 2 =
          ∑ j : Fin d, (evenOrthoCompletion M N j * (N : ℤ) ^ ((d - 2) / 2)) *
            (evenOrthoCompletion M N j * (N : ℤ) ^ ((d - 2) / 2)) := by
        simp only [dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = cofactorVec M ⬝ᵥ cofactorVec M :=
        Finset.sum_congr rfl fun j _ ↦ by rw [evenOrthoCompletion_mul_pow hd hd2 hM j]
      _ = (N : ℤ) ^ (d - 1) := dotProduct_self_cofactorVec (by omega) hM
      _ = (N : ℤ) * (N : ℤ) ^ (d - 2) := by
        rw [mul_comm, ← pow_succ]; congr 1; omega
      _ = (N : ℤ) * ((N : ℤ) ^ ((d - 2) / 2)) ^ 2 := by rw [← pow_mul, heven]
  exact mul_right_cancel₀ (pow_ne_zero 2 hpow) hmul

/-- For even `2 ≤ d` and `0 < N`, the Euclidean norm of `evenOrthoCompletion M N` is `√N`. -/
theorem norm_intVecToEuclidean_evenOrthoCompletion {d N : ℕ} (hd : Even d) (hd2 : 2 ≤ d)
    (hN : 0 < N)
    {M : Matrix (Fin (d - 1)) (Fin d) ℤ}
    (hM : (Finset.univ.image M : Finset (Fin d → ℤ)) ∈
      orthogonalIntSet d N (d - 1)) :
    ‖intVecToEuclidean (evenOrthoCompletion M N)‖ = Real.sqrt N :=
  (norm_intVecToEuclidean_eq_sqrt_iff _ N).mpr
    (dotProduct_self_evenOrthoCompletion hd hd2 hN hM)

end CofactorCompletion


/-! ### Dimension-3 Diophantine algebraic identity (`main.tex` lines 220–240) -/

section DiophantineThree

/-- Direct algebraic identity for `d = 3`: if `a^2 + b^2 + c^2 = N`, `x^2 + y^2 + z^2 = N`,
and `a * x + b * y + c * z = 0`, then `N * (N - a^2 - x^2) = (b * z - c * y)^2`. -/
theorem diophantine_three_det_norm_identity {a b c x y z N : ℤ}
    (ha : a ^ 2 + b ^ 2 + c ^ 2 = N) (hx : x ^ 2 + y ^ 2 + z ^ 2 = N)
    (horth : a * x + b * y + c * z = 0) :
    N * (N - a ^ 2 - x ^ 2) = (b * z - c * y) ^ 2 := by
  have h1 : N - a ^ 2 = b ^ 2 + c ^ 2 := by linarith
  have hlin : a * x = -(b * y + c * z) := by linarith
  calc
    N * (N - a ^ 2 - x ^ 2) = (N - a ^ 2) * N - N * x ^ 2 := by ring
    _ = (b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) - (a ^ 2 + b ^ 2 + c ^ 2) * x ^ 2 := by
      rw [h1, ha, hx]
    _ = -(a * x) ^ 2 + (b ^ 2 + c ^ 2) * (y ^ 2 + z ^ 2) := by ring
    _ = -(b * y + c * z) ^ 2 + (b ^ 2 + c ^ 2) * (y ^ 2 + z ^ 2) := by rw [hlin]; ring
    _ = (b * z - c * y) ^ 2 := by ring

end DiophantineThree

/-! ### Codimension-one extendability -/

section CodimensionOneExtensions

private lemma exists_matrix_of_mem_orthogonalIntSet {d N n : ℕ} {S : Finset (Fin d → ℤ)}
    (hS : S ∈ orthogonalIntSet d N n) :
    ∃ M : Matrix (Fin n) (Fin d) ℤ, Finset.univ.image (M : Fin n → Fin d → ℤ) = S := by
  have hcard : S.card = n := (mem_orthogonalIntSet_iff_dotProduct.mp hS).1
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let M : Matrix (Fin n) (Fin d) ℤ := Matrix.of (fun i ↦ (e i).1)
  refine ⟨M, Finset.ext fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩⟩
  · rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact (e i).2
  · exact Finset.mem_image.mpr ⟨e.symm ⟨v, hv⟩, Finset.mem_univ _, by funext k; simp [M]⟩

private lemma singleton_mem_orthogonalIntSet {d N : ℕ} {w : Fin d → ℤ} (hw : w ⬝ᵥ w = (N : ℤ)) :
    ({w} : Finset (Fin d → ℤ)) ∈ orthogonalIntSet d N 1 := by
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨Finset.card_singleton w, fun v hv ↦ (Finset.mem_singleton.mp hv) ▸ hw, ?_⟩
  intro u hu v hv huv
  rw [Finset.mem_coe, Finset.mem_singleton] at hu hv
  exact False.elim (huv (hu.trans hv.symm))

/-- In any even dimension `d`, every positive norm admits codimension-one extension:
`extendableNormSet d (d - 1) d = Set.Ici 1`. -/
theorem extendableNormSet_pred_self_of_even {d : ℕ} (hd : Even d) :
    extendableNormSet d (d - 1) d = Set.Ici 1 := by
  refine Set.Subset.antisymm (fun N hN ↦ (mem_extendableNormSet_iff.mp hN).1) fun N hN ↦ ?_
  have hNpos : 0 < N := hN
  rw [mem_extendableNormSet_iff]
  refine ⟨hNpos, fun S hS ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · exact ⟨S, hS, Finset.Subset.rfl⟩
  · have hd2 : 2 ≤ d := by obtain ⟨k, rfl⟩ := hd; omega
    obtain ⟨M, hMS⟩ := exists_matrix_of_mem_orthogonalIntSet hS
    have hMmem : (Finset.univ.image M : Finset (Fin d → ℤ)) ∈ orthogonalIntSet d N (d - 1) := by
      rwa [hMS]
    let w : Fin d → ℤ := evenOrthoCompletion M N
    have hwmem := singleton_mem_orthogonalIntSet
      (dotProduct_self_evenOrthoCompletion hd hd2 hNpos hMmem)
    have horth : ∀ u ∈ S, ∀ v ∈ ({w} : Finset (Fin d → ℤ)), u ⬝ᵥ v = 0 := by
      intro u hu v hv
      rw [Finset.mem_singleton.mp hv]
      rw [← hMS] at hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact dotProduct_row_evenOrthoCompletion hd hd2 hNpos hMmem i
    have hU := orthogonalIntSet_disjoint_union_of_pos hNpos hS hwmem horth
    rw [Nat.sub_add_cancel hdpos] at hU
    exact ⟨S ∪ {w}, hU, Finset.subset_union_left⟩

private lemma isSquare_of_isSquare_pow_odd {d N : ℕ} (hd : Odd d) (hsq : IsSquare (N ^ d)) :
    IsSquare N := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact ⟨0, rfl⟩
  · obtain ⟨k, rfl⟩ := hd; obtain ⟨m, hm⟩ := hsq
    have hpow : (N ^ k) ^ 2 * N = m ^ 2 := by rw [← pow_mul, mul_comm k 2, ← pow_succ, hm, sq]
    obtain ⟨r, hr⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨N, hpow.symm⟩
    have hmul : (N ^ k) ^ 2 * N = (N ^ k) ^ 2 * (r * r) := by rw [hpow, hr]; ring
    exact ⟨r, Nat.eq_of_mul_eq_mul_left (pow_pos (pow_pos hNpos k) 2) hmul⟩

/-- If `d` is odd and `N` is not a square, no `S ∈ orthogonalIntSet d N (d - 1)` can be
extended to `S' ∈ orthogonalIntSet d N d`. -/
theorem not_extendable_of_odd_not_isSquare {d N : ℕ} (hd : Odd d) (hN : ¬ IsSquare N) :
    ∀ S ∈ orthogonalIntSet d N (d - 1), ¬∃ S' ∈ orthogonalIntSet d N d, S ⊆ S' := by
  intro S hS ⟨S', hS', hsub⟩
  rcases hd with ⟨k, rfl⟩
  rcases k with _ | k
  · have hS'dot := mem_orthogonalIntSet_iff_dotProduct.mp hS'
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hS'dot.1
    have h0 : w 0 * w 0 = (N : ℤ) := by
      simpa [dotProduct, Fin.sum_univ_one] using hS'dot.2.1 w (Finset.mem_singleton_self w)
    have h0abs : (w 0 * w 0).natAbs = N := by rw [h0, Int.natAbs_natCast]
    rw [Int.natAbs_mul] at h0abs
    exact hN ⟨(w 0).natAbs, h0abs.symm⟩
  · let n : ℕ := 2 * (k + 1)
    have hScard : S.card = n := (mem_orthogonalIntSet_iff_dotProduct.mp hS).1
    have hS'card : S'.card = n + 1 := (mem_orthogonalIntSet_iff_dotProduct.mp hS').1
    have hsdiffPos : 0 < (S' \ S).card := by
      rw [Finset.card_sdiff_of_subset hsub, hS'card, hScard]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hsdiffPos
    rw [Finset.mem_sdiff] at hw
    obtain ⟨M, hMS⟩ := exists_matrix_of_mem_orthogonalIntSet hS
    have hMmem : (Finset.univ.image M : Finset (Fin (n + 1) → ℤ)) ∈
        orthogonalIntSet (n + 1) N n := by simpa [hMS] using hS
    have hS'dot := mem_orthogonalIntSet_iff_dotProduct.mp hS'
    have hwsq : w ⬝ᵥ w = (N : ℤ) := hS'dot.2.1 w hw.1
    have hworth : ∀ i : Fin n, w ⬝ᵥ M i = 0 := fun i ↦ by
      have hiS : M i ∈ S := hMS ▸ Finset.mem_image_of_mem M (Finset.mem_univ i)
      exact hS'dot.2.2 (Finset.mem_coe.mpr hw.1) (Finset.mem_coe.mpr (hsub hiS))
        (fun h ↦ hw.2 (h ▸ hiS))
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      Matrix.of (Fin.cons w (M : Fin n → Fin (n + 1) → ℤ))
    have hBdet : B.det = w ⬝ᵥ cofactorVec M := (dotProduct_cofactorVec M w).symm
    have hMMT := mul_transpose_of_image_mem_orthogonalIntSet hMmem
    have hBBT : B * Bᵀ = Matrix.diagonal (fun _ : Fin (n + 1) ↦ (N : ℤ)) := by
      ext r s
      rw [Matrix.mul_apply, Matrix.diagonal_apply, show (∑ j, B r j * Bᵀ j s) = B r ⬝ᵥ B s from
        by simp [dotProduct, Matrix.transpose_apply]]
      have hB0 : B 0 = w := rfl
      have hBS : ∀ i : Fin n, B i.succ = M i := fun _ ↦ rfl
      refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) s
      · simp [hB0, hwsq]
      · simp [hB0, hBS, hworth j, (Fin.succ_ne_zero j).symm]
      · simp [hB0, hBS, dotProduct_comm, hworth i]
      · have hij := congrFun (congrFun hMMT i) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_boole] at hij
        simpa [hBS, dotProduct, Fin.succ_inj] using hij
    have hdetSq : (cofactorVec M ⬝ᵥ w) ^ 2 = (N : ℤ) ^ (n + 1) := by
      have hdetBBT := congrArg Matrix.det hBBT
      rw [Matrix.det_mul, Matrix.det_transpose, ← sq, hBdet, dotProduct_comm w,
        Matrix.det_diagonal, Finset.prod_const, Finset.card_fin] at hdetBBT
      exact hdetBBT
    have hnatSq : IsSquare (N ^ (n + 1)) := by
      refine ⟨(cofactorVec M ⬝ᵥ w).natAbs, ?_⟩
      have habs : ((cofactorVec M ⬝ᵥ w) ^ 2).natAbs = N ^ (n + 1) := by
        rw [hdetSq, ← Nat.cast_pow, Int.natAbs_natCast]
      rw [sq, Int.natAbs_mul] at habs; exact habs.symm
    exact hN (isSquare_of_isSquare_pow_odd ⟨k + 1, rfl⟩ hnatSq)

/-- For odd `d`, every positive square `N` belongs to `extendableNormSet d (d - 1) d`. -/
theorem isSquare_subset_extendableNormSet_pred_self_of_odd {d : ℕ} (hd : Odd d) :
    {N : ℕ | 0 < N ∧ IsSquare N} ⊆ extendableNormSet d (d - 1) d := by
  intro N ⟨hNpos, m, hm⟩
  rw [mem_extendableNormSet_iff]
  refine ⟨hNpos, fun S hS ↦ ?_⟩
  rcases hd with ⟨k, rfl⟩
  rcases k with _ | k
  · have hm0 : m ≠ 0 := by rintro rfl; omega
    let w : Fin 1 → ℤ := fun _ ↦ (m : ℤ)
    refine ⟨{w}, singleton_mem_orthogonalIntSet (by simp [w, dotProduct, hm]), ?_⟩
    rw [Finset.card_eq_zero.mp (mem_orthogonalIntSet_iff_dotProduct.mp hS).1]
    exact Finset.empty_subset _
  · let d' : ℕ := 2 * (k + 1) + 1
    have hd2 : 2 ≤ d' := by omega
    have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
    obtain ⟨M, hMS⟩ := exists_matrix_of_mem_orthogonalIntSet hS
    have hMmem : (Finset.univ.image M : Finset (Fin d' → ℤ)) ∈
        orthogonalIntSet d' N (d' - 1) := by
      rwa [hMS]
    let c : ℤ := (m : ℤ) ^ (d' - 2)
    have hcne : c ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hmpos.ne')
    have hcsq : c ^ 2 = (N : ℤ) ^ (d' - 2) := by
      have hNcast : (N : ℤ) = (m : ℤ) ^ 2 := by exact_mod_cast (hm.trans (sq m).symm)
      rw [hNcast]
      dsimp [c]
      rw [← pow_mul, ← pow_mul, mul_comm]
    have hdvd : ∀ j : Fin d', c ∣ cofactorVec M j := fun j ↦
      dvd_mul_of_dvd_right ((Int.pow_dvd_pow_iff two_ne_zero).mp (by
        rw [hcsq, det_deleteCol_sq_of_mem_orthogonalIntSet hd2 hMmem j]
        exact dvd_mul_right _ _)) _
    let w : Fin d' → ℤ := fun j ↦ cofactorVec M j / c
    have hwc : ∀ j : Fin d', w j * c = cofactorVec M j :=
      fun j ↦ Int.ediv_mul_cancel (hdvd j)
    have hworth : ∀ u ∈ S, u ⬝ᵥ w = 0 := by
      intro u hu
      rw [← hMS] at hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      have hmul : (M i ⬝ᵥ w) * c = 0 := by
        calc
          (M i ⬝ᵥ w) * c = ∑ j : Fin d', M i j * (w j * c) := by
            simp [dotProduct, Finset.sum_mul, mul_assoc]; rfl
          _ = M i ⬝ᵥ cofactorVec M :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hwc j]
          _ = 0 := dotProduct_row_cofactorVec M i
      exact (mul_eq_zero.mp hmul).resolve_right hcne
    have hwsq : w ⬝ᵥ w = (N : ℤ) := by
      have hmul : (w ⬝ᵥ w) * c ^ 2 = (N : ℤ) * c ^ 2 := by
        calc
          (w ⬝ᵥ w) * c ^ 2 = ∑ j : Fin d', (w j * c) * (w j * c) := by
            simp only [dotProduct, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = cofactorVec M ⬝ᵥ cofactorVec M :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hwc j]
          _ = (N : ℤ) ^ (d' - 1) := dotProduct_self_cofactorVec (by omega) hMmem
          _ = (N : ℤ) * (N : ℤ) ^ (d' - 2) := by rw [mul_comm, ← pow_succ]; congr 1
          _ = (N : ℤ) * c ^ 2 := by rw [hcsq]
      exact mul_right_cancel₀ (pow_ne_zero 2 hcne) hmul
    have horth' : ∀ u ∈ S, ∀ v ∈ ({w} : Finset (Fin d' → ℤ)), u ⬝ᵥ v = 0 := by
      intro u hu v hv
      rw [Finset.mem_singleton.mp hv]
      exact hworth u hu
    have hU := orthogonalIntSet_disjoint_union_of_pos hNpos hS
      (singleton_mem_orthogonalIntSet hwsq) horth'
    rw [show (d' - 1) + 1 = d' by omega] at hU
    exact ⟨S ∪ {w}, hU, Finset.subset_union_left⟩

/-- Sharp repaired odd-dimension characterization: for odd `d`,
`N ∈ extendableNormSet d (d - 1) d` holds if and only if `0 < N` and either `N` is a square
or `orthogonalIntSet d N (d - 1)` is empty. -/
theorem extendableNormSet_pred_self_of_odd {d : ℕ} (hd : Odd d) :
    extendableNormSet d (d - 1) d =
      {N : ℕ | 0 < N ∧ (IsSquare N ∨ orthogonalIntSet d N (d - 1) = ∅)} := by
  ext N
  constructor
  · intro hN
    have hNmem := mem_extendableNormSet_iff.mp hN
    refine ⟨hNmem.1, ?_⟩
    by_cases hsq : IsSquare N
    · exact Or.inl hsq
    · right
      rw [Set.eq_empty_iff_forall_notMem]
      intro S hS
      exact not_extendable_of_odd_not_isSquare hd hsq S hS (hNmem.2 S hS)
  · rintro ⟨hNpos, hsq | hempty⟩
    · exact isSquare_subset_extendableNormSet_pred_self_of_odd hd ⟨hNpos, hsq⟩
    · rw [mem_extendableNormSet_iff]
      refine ⟨hNpos, fun S hS ↦ ?_⟩
      rw [hempty] at hS
      exact False.elim hS

private lemma orthogonalIntSet_pred_nonempty_of_isSquare {d N : ℕ}
    (hN : 0 < N) (hsq : IsSquare N) :
    (orthogonalIntSet d N (d - 1)).Nonempty := by
  obtain ⟨m, hm⟩ := hsq
  have hm0 : m ≠ 0 := by rintro rfl; omega
  let f : Fin (d - 1) → (Fin d → ℤ) :=
    fun i ↦ Pi.single (Fin.castLE (Nat.sub_le d 1) i) (m : ℤ)
  have hfinj : Function.Injective f := fun i j hij ↦ by
    have hi := congrFun hij (Fin.castLE (Nat.sub_le d 1) i)
    simp only [f, Pi.single_eq_same] at hi
    by_contra hne
    have hcast : Fin.castLE (Nat.sub_le d 1) i ≠ Fin.castLE (Nat.sub_le d 1) j :=
      fun h ↦ hne (Fin.castLE_injective (Nat.sub_le d 1) h)
    rw [Pi.single_eq_of_ne hcast] at hi
    exact (Int.natCast_ne_zero.mpr hm0) hi
  refine ⟨Finset.univ.image f, ?_⟩
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨by rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin], ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    simp [f, dotProduct, Pi.single_apply, hm]
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    have hcast : Fin.castLE (Nat.sub_le d 1) i ≠ Fin.castLE (Nat.sub_le d 1) j :=
      fun h ↦ huv (congrArg f (Fin.castLE_injective (Nat.sub_le d 1) h))
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = Fin.castLE (Nat.sub_le d 1) i
    · subst hki; simp [f, Pi.single_eq_of_ne hcast]
    · simp [f, Pi.single_eq_of_ne hki]

/-- Sharp repaired odd-dimension characterization under nonemptiness of `O_d(N, d - 1)`:
for odd `d`, `{N ∈ extendableNormSet d (d - 1) d | (orthogonalIntSet d N (d - 1)).Nonempty}`
equals `{N : ℕ | 0 < N ∧ IsSquare N}`. -/
theorem extendableNormSet_pred_self_of_odd_nonempty {d : ℕ} (hd : Odd d) :
    {N ∈ extendableNormSet d (d - 1) d | (orthogonalIntSet d N (d - 1)).Nonempty} =
      {N : ℕ | 0 < N ∧ IsSquare N} := by
  ext N
  constructor
  · rintro ⟨hN, ⟨S, hS⟩⟩
    rw [extendableNormSet_pred_self_of_odd hd] at hN
    rcases hN with ⟨hNpos, hsq | hempty⟩
    · exact ⟨hNpos, hsq⟩
    · rw [hempty] at hS
      exact False.elim hS
  · rintro ⟨hNpos, hsq⟩
    exact ⟨isSquare_subset_extendableNormSet_pred_self_of_odd hd ⟨hNpos, hsq⟩,
      orthogonalIntSet_pred_nonempty_of_isSquare hNpos hsq⟩

/-- Pointwise nonemptiness-guarded equivalence for odd `d`: when `O_d(N, d - 1)` is nonempty,
`N ∈ extendableNormSet d (d - 1) d` iff `0 < N ∧ IsSquare N`. -/
theorem mem_extendableNormSet_pred_self_of_odd_iff {d N : ℕ} (hd : Odd d)
    (hne : (orthogonalIntSet d N (d - 1)).Nonempty) :
    N ∈ extendableNormSet d (d - 1) d ↔ 0 < N ∧ IsSquare N := by
  have h := congrArg (N ∈ ·) (extendableNormSet_pred_self_of_odd_nonempty hd)
  simpa [hne] using h

/-- For `d = 1`, `orthogonalIntSet 1 N 0` is always nonempty (containing `∅`), so
`extendableNormSet 1 0 1 = {N : ℕ | 0 < N ∧ IsSquare N}` holds unconditionally. -/
theorem extendableNormSet_one_zero_one :
    extendableNormSet 1 0 1 = {N : ℕ | 0 < N ∧ IsSquare N} := by
  ext N
  have hne : (orthogonalIntSet 1 N 0).Nonempty := by
    refine ⟨∅, ?_⟩
    rw [mem_orthogonalIntSet_iff_dotProduct]
    simp
  simpa using mem_extendableNormSet_pred_self_of_odd_iff odd_one hne

/-- Erratum witness: `orthogonalIntSet 3 3 2` is empty, even though
`{![1, 1, 1]} ∈ orthogonalIntSet 3 3 1`. -/
theorem erratum_orthogonalIntSet_three_three_two_eq_empty :
    orthogonalIntSet 3 3 2 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro S hS
  rw [mem_orthogonalIntSet_iff_dotProduct] at hS
  have htwo : 1 < S.card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp htwo
  have hcoord : ∀ w ∈ S, ∀ i : Fin 3, w i = 1 ∨ w i = -1 := by
    intro w hw i
    have hwsq : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 3 := by
      simpa [dotProduct, Fin.sum_univ_three] using hS.2.1 w hw
    have hsq1 : ∀ j : Fin 3, w j = 1 ∨ w j = -1 ∨ w j = 0 := by
      intro j
      have h0 : 0 ≤ w 0 * w 0 := mul_self_nonneg _
      have h1 : 0 ≤ w 1 * w 1 := mul_self_nonneg _
      have h2 : 0 ≤ w 2 * w 2 := mul_self_nonneg _
      have hle : w j * w j ≤ 3 := by fin_cases j <;> dsimp <;> linarith
      have ha : -1 ≤ w j := by nlinarith
      have hb : w j ≤ 1 := by nlinarith
      omega
    have hsq : ∀ j : Fin 3, w j * w j = 0 ∨ w j * w j = 1 := fun j ↦ by
      rcases hsq1 j with h | h | h <;> simp [h]
    have hs0 := hsq 0
    have hs1 := hsq 1
    have hs2 := hsq 2
    have hall : w 0 * w 0 = 1 ∧ w 1 * w 1 = 1 ∧ w 2 * w 2 = 1 := by omega
    rcases hsq1 i with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      fin_cases i <;> simp_all
  have hdot0 : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using
      hS.2.2 (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv
  have hmul : ∀ a b : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → a * b = 1 ∨ a * b = -1 := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> decide
  have hm0 := hmul _ _ (hcoord u hu 0) (hcoord v hv 0)
  have hm1 := hmul _ _ (hcoord u hu 1) (hcoord v hv 1)
  have hm2 := hmul _ _ (hcoord u hu 2) (hcoord v hv 2)
  omega

/-- Erratum witness: `3 ∈ extendableNormSet 3 2 3`, even though `3` is
not a square and `orthogonalIntSet 3 3 1` is nonempty (witnessed by `{(1, 1, 1)}`). -/
theorem erratum_three_mem_extendableNormSet_three_two_three :
    3 ∈ extendableNormSet 3 2 3 ∧ ¬ IsSquare 3 ∧ (orthogonalIntSet 3 3 1).Nonempty := by
  refine ⟨?_, ?_, ?_⟩
  · rw [extendableNormSet_pred_self_of_odd (show Odd 3 from ⟨1, rfl⟩)]
    exact ⟨by omega, Or.inr erratum_orthogonalIntSet_three_three_two_eq_empty⟩
  · rintro ⟨m, hm⟩
    have hmle : m ≤ 1 := by nlinarith
    interval_cases m <;> omega
  · exact ⟨{![1, 1, 1]}, singleton_mem_orthogonalIntSet (by decide)⟩

/-- Compiling Lean disproof of the unguarded source statement of
(`main.tex` lines 298–300): for `d = 3`,
`extendableNormSet 3 2 3 ≠ {N : ℕ | 0 < N ∧ IsSquare N}`. -/
theorem erratum_extendableNormSet_pred_self_of_odd_disproof :
    ¬ (∀ d : ℕ, Odd d → extendableNormSet d (d - 1) d = {N : ℕ | 0 < N ∧ IsSquare N}) := by
  intro h
  have hmem := erratum_three_mem_extendableNormSet_three_two_three
  have h3mem : 3 ∈ ({N : ℕ | 0 < N ∧ IsSquare N} : Set ℕ) := by
    rw [← h 3 ⟨1, rfl⟩]
    exact hmem.1
  exact hmem.2.1 h3mem.2

end CodimensionOneExtensions

end Papers.arxiv_2203_10635

end

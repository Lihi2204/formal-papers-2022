module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perfect Y. Gidisu, Michiel E. Hochstenbach,
   "A Restricted SVD Type CUR Decomposition for Matrix Triplets", arXiv:2204.02113 (v5),
   https://arxiv.org/abs/2204.02113, DOI: https://doi.org/10.1137/22m1500666. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02113.ErrorAnalysis

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Sorensen–Embree Lemma 4.2, Theorem 3.3, and Joint Non-Vacuity Witness

Formalization of the completion of Section 3.2 (Theorem 3.3 and its proof,
`RSVD_CUR.tex` L395–475) of *A Restricted SVD Type CUR Decomposition for Matrix Triplets*
(`arXiv:2204.02113v5`):

1. Symmetric-idempotent spectral-norm bounds (`spectralNorm_le_one_of_symm_idem`,
   `spectralNorm_mul_pinv_le_one`, `spectralNorm_one_sub_mul_pinv_le_one`,
   `spectralNorm_pinv_mul_le_one`, `spectralNorm_one_sub_pinv_mul_le_one`).
2. Mahoney's CUR orthogonal-projector error identity (`cur_pinv_error_split`) and
   Sorensen–Embree Lemma 4.2 (`sorensen_embree_lemma4_2`, `sorensen_embree_lemma4_2_ls`).
3. Main coupled error bound `theorem1` (`RSVD_CUR.tex` L395–406, with sharp repaired first
   bounds for `B` and `G` and verbatim bounds for `A` and the second inequalities), plus the
   full-rank least-squares middle-matrix variant `theorem1_ls`.
4. Explicit joint non-vacuity witness `theorem1_nonvacuous_witness` with non-diagonal `TZ`, `TW`,
   nontrivial orthogonal `U`, `V`, `QZ`, `QW`, and Algorithm 3 (`rsvdCurDeimSelectors`) selectors.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2204_02113

/-! ### 1. Symmetric-Idempotent Orthogonal Projector Spectral Norms (`RSVD_CUR.tex` L476) -/

section SymmIdempotent

/-- Any real symmetric idempotent matrix `Q` (`Qᵀ = Q` and `Q * Q = Q`) has spectral norm
`≤ 1`. -/
theorem spectralNorm_le_one_of_symm_idem {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hT : Qᵀ = Q) (hI : Q * Q = Q) : Matrix.spectralNorm Q ≤ 1 := by
  have hsq : Matrix.spectralNorm Q = Matrix.spectralNorm Q ^ 2 := by
    rw [← Matrix.spectralNorm_transpose_mul_self, hT, hI]
  by_contra hgt
  push Not at hgt
  nlinarith

/-- Any nonzero real symmetric idempotent matrix `Q` satisfies `Matrix.spectralNorm Q = 1`. -/
theorem spectralNorm_eq_one_of_symm_idem {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hT : Qᵀ = Q) (hI : Q * Q = Q) (hne : Q ≠ 0) : Matrix.spectralNorm Q = 1 := by
  have hsq : Matrix.spectralNorm Q = Matrix.spectralNorm Q ^ 2 := by
    rw [← Matrix.spectralNorm_transpose_mul_self, hT, hI]
  have hpos : 0 < Matrix.spectralNorm Q :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg Q) fun h0 ↦
      hne ((Matrix.spectralNorm_eq_zero_iff Q).mp h0.symm)
  nlinarith

private lemma mul_pinv_transpose_eq {m k : ℕ} (C : Matrix (Fin m) (Fin k) ℝ) :
    (C * C.pinv)ᵀ = C * C.pinv := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv C).eq

private lemma mul_pinv_idem {m k : ℕ} (C : Matrix (Fin m) (Fin k) ℝ) :
    (C * C.pinv) * (C * C.pinv) = C * C.pinv := by
  rw [← Matrix.mul_assoc (C * C.pinv) C C.pinv, Matrix.mul_pinv_mul_self]

private lemma pinv_mul_transpose_eq {k n : ℕ} (R : Matrix (Fin k) (Fin n) ℝ) :
    (R.pinv * R)ᵀ = R.pinv * R := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_pinv_mul R).eq

private lemma pinv_mul_idem {k n : ℕ} (R : Matrix (Fin k) (Fin n) ℝ) :
    (R.pinv * R) * (R.pinv * R) = R.pinv * R := by
  rw [Matrix.mul_assoc R.pinv R (R.pinv * R), ← Matrix.mul_assoc R R.pinv R,
    Matrix.mul_pinv_mul_self]

/-- The column-space orthogonal projector `C * C⁺` has spectral norm `≤ 1`. -/
theorem spectralNorm_mul_pinv_le_one {m k : ℕ} (C : Matrix (Fin m) (Fin k) ℝ) :
    Matrix.spectralNorm (C * C.pinv) ≤ 1 :=
  spectralNorm_le_one_of_symm_idem (mul_pinv_transpose_eq C) (mul_pinv_idem C)

/-- When `C ≠ 0`, `C * C⁺` is nonzero and has spectral norm `= 1` (`RSVD_CUR.tex` L476). -/
theorem spectralNorm_mul_pinv_eq_one {m k : ℕ} {C : Matrix (Fin m) (Fin k) ℝ} (hC : C ≠ 0) :
    Matrix.spectralNorm (C * C.pinv) = 1 :=
  spectralNorm_eq_one_of_symm_idem (mul_pinv_transpose_eq C) (mul_pinv_idem C) fun h0 ↦
    hC (by rw [← Matrix.mul_pinv_mul_self C, h0, Matrix.zero_mul])

/-- The complementary orthogonal projector `1 - C * C⁺` has spectral norm `≤ 1`. -/
theorem spectralNorm_one_sub_mul_pinv_le_one {m k : ℕ} (C : Matrix (Fin m) (Fin k) ℝ) :
    Matrix.spectralNorm (1 - C * C.pinv) ≤ 1 := by
  refine spectralNorm_le_one_of_symm_idem ?_ ?_
  · rw [Matrix.transpose_sub, Matrix.transpose_one, mul_pinv_transpose_eq]
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, mul_pinv_idem]
    abel

/-- The row-space orthogonal projector `R⁺ * R` has spectral norm `≤ 1`. -/
theorem spectralNorm_pinv_mul_le_one {k n : ℕ} (R : Matrix (Fin k) (Fin n) ℝ) :
    Matrix.spectralNorm (R.pinv * R) ≤ 1 :=
  spectralNorm_le_one_of_symm_idem (pinv_mul_transpose_eq R) (pinv_mul_idem R)

/-- The complementary orthogonal projector `1 - R⁺ * R` has spectral norm `≤ 1`. -/
theorem spectralNorm_one_sub_pinv_mul_le_one {k n : ℕ} (R : Matrix (Fin k) (Fin n) ℝ) :
    Matrix.spectralNorm (1 - R.pinv * R) ≤ 1 := by
  refine spectralNorm_le_one_of_symm_idem ?_ ?_
  · rw [Matrix.transpose_sub, Matrix.transpose_one, pinv_mul_transpose_eq]
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, pinv_mul_idem]
    abel

end SymmIdempotent

/-! ### 2. Mahoney Split and Sorensen–Embree Lemma 4.2 (`RSVD_CUR.tex` L472–480) -/

section Lemma4_2

/-- Mahoney's orthogonal-projector CUR error identity (`RSVD_CUR.tex` L473):
`A - C * (C⁺ * A * R⁺) * R = (1 - C * C⁺) * A + (C * C⁺) * A * (1 - R⁺ * R)`. -/
theorem cur_pinv_error_split {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin k) (Fin n) ℝ) :
    A - C * curMiddlePinv A C R * R =
      (1 - C * C.pinv) * A + (C * C.pinv) * A * (1 - R.pinv * R) := by
  rw [curMiddlePinv_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  abel

/-- Left Sorensen–Embree Lemma 4.2 inequality (`RSVD_CUR.tex` L478): if `C = A * P`, then for any
`W` and any right oblique projector `projP = P * (Wᵀ * P)⁻¹ * Wᵀ`,
`‖(1 - C * C⁺) * A‖ ≤ ‖A * (1 - projP)‖`. -/
theorem spectralNorm_one_sub_mul_pinv_mul_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (P W : Matrix (Fin n) (Fin k) ℝ) :
    let C := A * P
    let projP := P * (Wᵀ * P)⁻¹ * Wᵀ
    Matrix.spectralNorm ((1 - C * C.pinv) * A) ≤ Matrix.spectralNorm (A * (1 - projP)) := by
  intro C projP
  have hnull : (1 - C * C.pinv) * C = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]
  have hkill : (1 - C * C.pinv) * A * projP = 0 := by
    calc (1 - C * C.pinv) * A * (P * (Wᵀ * P)⁻¹ * Wᵀ)
        = ((1 - C * C.pinv) * C) * ((Wᵀ * P)⁻¹ * Wᵀ) := by
            dsimp [C]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hnull, Matrix.zero_mul]
  have hfact : (1 - C * C.pinv) * A = (1 - C * C.pinv) * (A * (1 - projP)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, ← Matrix.mul_assoc, hkill, sub_zero]
  calc Matrix.spectralNorm ((1 - C * C.pinv) * A)
      = Matrix.spectralNorm ((1 - C * C.pinv) * (A * (1 - projP))) := by rw [hfact]
    _ ≤ Matrix.spectralNorm (1 - C * C.pinv) * Matrix.spectralNorm (A * (1 - projP)) :=
          Matrix.spectralNorm_mul_le _ _
    _ ≤ 1 * Matrix.spectralNorm (A * (1 - projP)) :=
          mul_le_mul_of_nonneg_right (spectralNorm_one_sub_mul_pinv_le_one C)
            (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm (A * (1 - projP)) := one_mul _

/-- Right Sorensen–Embree Lemma 4.2 inequality (`RSVD_CUR.tex` L479): if `R = Sᵀ * A`, then for any
`Z` and any left oblique projector `projS = Z * (Sᵀ * Z)⁻¹ * Sᵀ`,
`‖A * (1 - R⁺ * R)‖ ≤ ‖(1 - projS) * A‖`. -/
theorem spectralNorm_mul_one_sub_pinv_mul_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S Z : Matrix (Fin m) (Fin k) ℝ) :
    let R := Sᵀ * A
    let projS := Z * (Sᵀ * Z)⁻¹ * Sᵀ
    Matrix.spectralNorm (A * (1 - R.pinv * R)) ≤ Matrix.spectralNorm ((1 - projS) * A) := by
  intro R projS
  have hnull : R * (1 - R.pinv * R) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, sub_self]
  have hkill : projS * A * (1 - R.pinv * R) = 0 := by
    calc (Z * (Sᵀ * Z)⁻¹ * Sᵀ) * A * (1 - R.pinv * R)
        = (Z * (Sᵀ * Z)⁻¹) * (R * (1 - R.pinv * R)) := by
            dsimp [R]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hnull, Matrix.mul_zero]
  have hfact : A * (1 - R.pinv * R) = ((1 - projS) * A) * (1 - R.pinv * R) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, hkill, sub_zero]
  calc Matrix.spectralNorm (A * (1 - R.pinv * R))
      = Matrix.spectralNorm (((1 - projS) * A) * (1 - R.pinv * R)) := by rw [hfact]
    _ ≤ Matrix.spectralNorm ((1 - projS) * A) * Matrix.spectralNorm (1 - R.pinv * R) :=
          Matrix.spectralNorm_mul_le _ _
    _ ≤ Matrix.spectralNorm ((1 - projS) * A) * 1 :=
          mul_le_mul_of_nonneg_left (spectralNorm_one_sub_pinv_mul_le_one R)
            (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm ((1 - projS) * A) := mul_one _

/-- **Sorensen–Embree Lemma 4.2** (`RSVD_CUR.tex` L474–480): for `C = A * P`, `R = Sᵀ * A`, and
oblique projectors `projP = P * (Wᵀ * P)⁻¹ * Wᵀ`, `projS = Z * (Sᵀ * Z)⁻¹ * Sᵀ`,
`‖A - C * curMiddlePinv A C R * R‖ ≤ ‖A * (1 - projP)‖ + ‖(1 - projS) * A‖`. -/
theorem sorensen_embree_lemma4_2 {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (P W : Matrix (Fin n) (Fin k) ℝ) (S Z : Matrix (Fin m) (Fin k) ℝ) :
    let C := A * P
    let R := Sᵀ * A
    let projP := P * (Wᵀ * P)⁻¹ * Wᵀ
    let projS := Z * (Sᵀ * Z)⁻¹ * Sᵀ
    Matrix.spectralNorm (A - C * curMiddlePinv A C R * R) ≤
      Matrix.spectralNorm (A * (1 - projP)) + Matrix.spectralNorm ((1 - projS) * A) := by
  intro C R projP projS
  have h1 := spectralNorm_one_sub_mul_pinv_mul_le A P W
  have h2 := spectralNorm_mul_one_sub_pinv_mul_le A S Z
  have h2' : Matrix.spectralNorm ((C * C.pinv) * A * (1 - R.pinv * R)) ≤
      Matrix.spectralNorm ((1 - projS) * A) := by
    calc Matrix.spectralNorm ((C * C.pinv) * A * (1 - R.pinv * R))
        = Matrix.spectralNorm ((C * C.pinv) * (A * (1 - R.pinv * R))) := by
            rw [Matrix.mul_assoc]
      _ ≤ Matrix.spectralNorm (C * C.pinv) * Matrix.spectralNorm (A * (1 - R.pinv * R)) :=
            Matrix.spectralNorm_mul_le _ _
      _ ≤ 1 * Matrix.spectralNorm ((1 - projS) * A) :=
            mul_le_mul (spectralNorm_mul_pinv_le_one C) h2 (Matrix.spectralNorm_nonneg _)
              zero_le_one
      _ = Matrix.spectralNorm ((1 - projS) * A) := one_mul _
  calc Matrix.spectralNorm (A - C * curMiddlePinv A C R * R)
      = Matrix.spectralNorm ((1 - C * C.pinv) * A + (C * C.pinv) * A * (1 - R.pinv * R)) := by
          rw [cur_pinv_error_split]
    _ ≤ Matrix.spectralNorm ((1 - C * C.pinv) * A) +
          Matrix.spectralNorm ((C * C.pinv) * A * (1 - R.pinv * R)) :=
          Matrix.spectralNorm_add_le _ _
    _ ≤ Matrix.spectralNorm (A * (1 - projP)) + Matrix.spectralNorm ((1 - projS) * A) :=
          add_le_add h1 h2'

/-- Full-rank least-squares form of **Sorensen–Embree Lemma 4.2** (`RSVD_CUR.tex` L472–480):
when `C = A * P` and `R = Sᵀ * A` have full rank `k`, the bound holds for `curMiddleLS A C R`. -/
theorem sorensen_embree_lemma4_2_ls {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (P W : Matrix (Fin n) (Fin k) ℝ) (S Z : Matrix (Fin m) (Fin k) ℝ)
    (hC : (A * P).rank = k) (hR : (Sᵀ * A).rank = k) :
    let C := A * P
    let R := Sᵀ * A
    let projP := P * (Wᵀ * P)⁻¹ * Wᵀ
    let projS := Z * (Sᵀ * Z)⁻¹ * Sᵀ
    Matrix.spectralNorm (A - C * curMiddleLS A C R * R) ≤
      Matrix.spectralNorm (A * (1 - projP)) + Matrix.spectralNorm ((1 - projS) * A) := by
  intro C R projP projS
  rw [← curMiddlePinv_eq_curMiddleLS A hC hR]
  exact sorensen_embree_lemma4_2 A P W S Z

end Lemma4_2

/-! ### 3. Main Theorem 3.3 (`RSVD_CUR.tex` L395–406) -/

section MainTheorem1

/-- **Main Theorem 3.3** (`RSVD_CUR.tex` L395–406): coupled spectral-norm
error bounds for the rank-`k` RSVD-CUR approximation `res = rsvdCurOf A B G sel` in terms of the
truncated RSVD singular values `(α_{k+1}, γ_{k+1})`, QR triangular factors `(\widehat{T}_Z,
T_{Z_{22}}, \widehat{T}_W, T_{W_{22}})`, and oblique DEIM constants `(η_p, η_s, η_{p_B},
η_{s_G})`. The bounds on `A` and all three second bounds match Eq. (3.11) verbatim; the
first bounds on `B` and `G` give the sharp repaired forms corresponding to `Errata.lean`
(`errata_L420_B_first_bound_false`, `errata_L421_G_first_bound_false`). -/
theorem theorem1 {m n l d k : ℕ}
    (hk0 : 0 < k) (hkm : k < m) (hkn : k < n) (hkd : k < d) (hkl : k ≤ l)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G)
    (hDA_diag : IsMainDiagonal R.DA)
    (hDA_nn : ∀ t : Fin (min m n),
      0 ≤ R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t))
    (hDA_anti : Antitone fun t : Fin (min m n) ↦
      R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t))
    (hDB_diag : IsMainDiagonal R.DB)
    (hDB_bounds : ∀ (i : Fin m) (j : Fin l),
      (i : ℕ) = (j : ℕ) → 0 ≤ R.DB i j ∧ R.DB i j ≤ 1)
    (hDG_diag : IsMainDiagonal R.DG)
    (hDG_nn : ∀ t : Fin (min d n),
      0 ≤ R.DG (Fin.castLE (min_le_left d n) t) (Fin.castLE (min_le_right d n) t))
    (hDG_anti : Antitone fun t : Fin (min d n) ↦
      R.DG (Fin.castLE (min_le_left d n) t) (Fin.castLE (min_le_right d n) t))
    {QZ TZ : Matrix (Fin m) (Fin m) ℝ} (hQZ : QZ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hZ_qr : R.Z = QZ * TZ) (hTZ_tri : TZ.IsUpperTriangular)
    {QW TW : Matrix (Fin n) (Fin n) ℝ} (hQW : QW ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hW_qr : R.W = QW * TW) (hTW_tri : TW.IsUpperTriangular)
    (sel : RsvdCurSelectors m n l d k)
    (hQWP : IsUnit ((leftCols hkn.le QW)ᵀ * sel.P))
    (hUPB : IsUnit ((leftCols hkl R.U)ᵀ * sel.PB))
    (hSGV : IsUnit (sel.SGᵀ * leftCols hkd.le R.V))
    (hSQZ : IsUnit (sel.Sᵀ * leftCols hkm.le QZ)) :
    let res := rsvdCurOf A B G sel
    let QZk := leftCols hkm.le QZ
    let QWk := leftCols hkn.le QW
    let Uk := leftCols hkl R.U
    let Vk := leftCols hkd.le R.V
    let ThatZ := rightCols hkm.le TZ
    let TZ22 := subBlock22 hkm.le hkm.le TZ
    let ThatW := rightCols hkn.le TW
    let TW22 := subBlock22 hkn.le hkn.le TW
    let ηp := Matrix.spectralNorm (QWkᵀ * sel.P)⁻¹
    let ηs := Matrix.spectralNorm (sel.Sᵀ * QZk)⁻¹
    let ηpB := Matrix.spectralNorm (Ukᵀ * sel.PB)⁻¹
    let ηsG := Matrix.spectralNorm (sel.SGᵀ * Vk)⁻¹
    let αk1 := R.DA ⟨k, hkm⟩ ⟨k, hkn⟩
    let γk1 := R.DG ⟨k, hkd⟩ ⟨k, hkn⟩
    Matrix.spectralNorm (A - res.Ak) ≤
        αk1 * (ηp * Matrix.spectralNorm ThatZ * Matrix.spectralNorm TW22 +
          ηs * Matrix.spectralNorm TZ22 * Matrix.spectralNorm ThatW) ∧
      αk1 * (ηp * Matrix.spectralNorm ThatZ * Matrix.spectralNorm TW22 +
          ηs * Matrix.spectralNorm TZ22 * Matrix.spectralNorm ThatW) ≤
        αk1 * (ηp + ηs) * Matrix.spectralNorm ThatW * Matrix.spectralNorm ThatZ ∧
      Matrix.spectralNorm (B - res.Bk) ≤
        ηpB * Matrix.spectralNorm ThatZ + ηs * Matrix.spectralNorm TZ22 ∧
      ηpB * Matrix.spectralNorm ThatZ + ηs * Matrix.spectralNorm TZ22 ≤
        (ηpB + ηs) * Matrix.spectralNorm ThatZ ∧
      Matrix.spectralNorm (G - res.Gk) ≤
        γk1 * (ηp * Matrix.spectralNorm TW22 + ηsG * Matrix.spectralNorm ThatW) ∧
      γk1 * (ηp * Matrix.spectralNorm TW22 + ηsG * Matrix.spectralNorm ThatW) ≤
        γk1 * (ηp + ηsG) * Matrix.spectralNorm ThatW := by
  intro res QZk QWk Uk Vk ThatZ TZ22 ThatW TW22 ηp ηs ηpB ηsG αk1 γk1
  have hTW_sub : Matrix.spectralNorm TW22 ≤ Matrix.spectralNorm ThatW :=
    spectralNorm_subBlock22_le_rightCols hkn.le hkn.le TW
  have hTZ_sub : Matrix.spectralNorm TZ22 ≤ Matrix.spectralNorm ThatZ :=
    spectralNorm_subBlock22_le_rightCols hkm.le hkm.le TZ
  have hα_nn : 0 ≤ αk1 := hDA_nn ⟨k, lt_min hkm hkn⟩
  have hγ_nn : 0 ≤ γk1 := hDG_nn ⟨k, lt_min hkd hkn⟩
  have hηp_nn : 0 ≤ ηp := Matrix.spectralNorm_nonneg _
  have hηs_nn : 0 ≤ ηs := Matrix.spectralNorm_nonneg _
  have hηpB_nn : 0 ≤ ηpB := Matrix.spectralNorm_nonneg _
  have hηsG_nn : 0 ≤ ηsG := Matrix.spectralNorm_nonneg _
  have hA_bound : Matrix.spectralNorm (A - res.Ak) ≤
      αk1 * (ηp * Matrix.spectralNorm ThatZ * Matrix.spectralNorm TW22 +
        ηs * Matrix.spectralNorm TZ22 * Matrix.spectralNorm ThatW) := by
    have hlem := sorensen_embree_lemma4_2 A sel.P QWk sel.S QZk
    have hright := spectralNorm_A_mul_one_sub_obliqueProj_le hk0 hkm hkn hR hDA_diag hDA_nn
      hDA_anti hQZ hZ_qr hQW hW_qr hTW_tri (by simpa [RsvdCurSelectors.P_def] using hQWP)
    have hleft := spectralNorm_one_sub_obliqueProj_mul_A_le hk0 hkm hkn hR hDA_diag hDA_nn hDA_anti
      hQZ hZ_qr hTZ_tri hQW hW_qr (by simpa [RsvdCurSelectors.S_def] using hSQZ)
    dsimp only at hlem hright hleft
    rw [← RsvdCurSelectors.P_def] at hright
    rw [Matrix.deimProj_def, ← RsvdCurSelectors.S_def] at hleft
    have hAk : res.Ak = (A * sel.P) * curMiddlePinv A (A * sel.P) (sel.Sᵀ * A) * (sel.Sᵀ * A) := by
      simp [res, rsvdCurOf_def]
    rw [hAk]
    have hadd : αk1 * ηp * Matrix.spectralNorm ThatZ * Matrix.spectralNorm TW22 +
        αk1 * ηs * Matrix.spectralNorm TZ22 * Matrix.spectralNorm ThatW =
        αk1 * (ηp * Matrix.spectralNorm ThatZ * Matrix.spectralNorm TW22 +
          ηs * Matrix.spectralNorm TZ22 * Matrix.spectralNorm ThatW) := by ring
    exact (hlem.trans (add_le_add hright hleft)).trans_eq hadd
  have hA_coarse :
      αk1 * (ηp * Matrix.spectralNorm ThatZ * Matrix.spectralNorm TW22 +
          ηs * Matrix.spectralNorm TZ22 * Matrix.spectralNorm ThatW) ≤
        αk1 * (ηp + ηs) * Matrix.spectralNorm ThatW * Matrix.spectralNorm ThatZ := by
    have ht1 : ηp * Matrix.spectralNorm ThatZ * Matrix.spectralNorm TW22 ≤
        ηp * Matrix.spectralNorm ThatZ * Matrix.spectralNorm ThatW :=
      mul_le_mul_of_nonneg_left hTW_sub (mul_nonneg hηp_nn (Matrix.spectralNorm_nonneg _))
    have ht2 : ηs * Matrix.spectralNorm TZ22 * Matrix.spectralNorm ThatW ≤
        ηs * Matrix.spectralNorm ThatZ * Matrix.spectralNorm ThatW :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hTZ_sub hηs_nn) (Matrix.spectralNorm_nonneg _)
    have hsum : ηp * Matrix.spectralNorm ThatZ * Matrix.spectralNorm TW22 +
        ηs * Matrix.spectralNorm TZ22 * Matrix.spectralNorm ThatW ≤
        (ηp + ηs) * Matrix.spectralNorm ThatW * Matrix.spectralNorm ThatZ := by
      calc ηp * Matrix.spectralNorm ThatZ * Matrix.spectralNorm TW22 +
            ηs * Matrix.spectralNorm TZ22 * Matrix.spectralNorm ThatW
          ≤ ηp * Matrix.spectralNorm ThatZ * Matrix.spectralNorm ThatW +
              ηs * Matrix.spectralNorm ThatZ * Matrix.spectralNorm ThatW := add_le_add ht1 ht2
        _ = (ηp + ηs) * Matrix.spectralNorm ThatW * Matrix.spectralNorm ThatZ := by ring
    calc αk1 * (ηp * Matrix.spectralNorm ThatZ * Matrix.spectralNorm TW22 +
            ηs * Matrix.spectralNorm TZ22 * Matrix.spectralNorm ThatW)
        ≤ αk1 * ((ηp + ηs) * Matrix.spectralNorm ThatW * Matrix.spectralNorm ThatZ) :=
            mul_le_mul_of_nonneg_left hsum hα_nn
      _ = αk1 * (ηp + ηs) * Matrix.spectralNorm ThatW * Matrix.spectralNorm ThatZ := by ring
  have hB_bound : Matrix.spectralNorm (B - res.Bk) ≤
      ηpB * Matrix.spectralNorm ThatZ + ηs * Matrix.spectralNorm TZ22 := by
    have hlem := sorensen_embree_lemma4_2 B sel.PB Uk sel.S QZk
    have hright := spectralNorm_B_mul_one_sub_obliqueProj_le hk0 hkm.le hkl hR hDB_diag hDB_bounds
      hQZ hZ_qr (by simpa [RsvdCurSelectors.PB_def] using hUPB)
    have hleft := spectralNorm_one_sub_obliqueProj_mul_B_le hk0 hkm.le hkl hR hDB_diag hDB_bounds
      hQZ hZ_qr hTZ_tri (by simpa [RsvdCurSelectors.S_def] using hSQZ)
    dsimp only at hlem hright hleft
    rw [← RsvdCurSelectors.PB_def] at hright
    rw [Matrix.deimProj_def, ← RsvdCurSelectors.S_def] at hleft
    have hBk : res.Bk =
        (B * sel.PB) * curMiddlePinv B (B * sel.PB) (sel.Sᵀ * B) * (sel.Sᵀ * B) := by
      simp [res, rsvdCurOf_def]
    rw [hBk]
    exact hlem.trans (add_le_add hright hleft)
  have hB_coarse :
      ηpB * Matrix.spectralNorm ThatZ + ηs * Matrix.spectralNorm TZ22 ≤
        (ηpB + ηs) * Matrix.spectralNorm ThatZ := by
    have ht : ηs * Matrix.spectralNorm TZ22 ≤ ηs * Matrix.spectralNorm ThatZ :=
      mul_le_mul_of_nonneg_left hTZ_sub hηs_nn
    linarith
  have hG_bound : Matrix.spectralNorm (G - res.Gk) ≤
      γk1 * (ηp * Matrix.spectralNorm TW22 + ηsG * Matrix.spectralNorm ThatW) := by
    have hlem := sorensen_embree_lemma4_2 G sel.P QWk sel.SG Vk
    have hright := spectralNorm_G_mul_one_sub_obliqueProj_le hk0 hkd hkn hR hDG_diag hDG_nn
      hDG_anti hQW hW_qr hTW_tri (by simpa [RsvdCurSelectors.P_def] using hQWP)
    have hleft := spectralNorm_one_sub_obliqueProj_mul_G_le hk0 hkd hkn hR hDG_diag hDG_nn hDG_anti
      hQW hW_qr (by simpa [RsvdCurSelectors.SG_def] using hSGV)
    dsimp only at hlem hright hleft
    rw [← RsvdCurSelectors.P_def] at hright
    rw [Matrix.deimProj_def, ← RsvdCurSelectors.SG_def] at hleft
    have hGk : res.Gk =
        (G * sel.P) * curMiddlePinv G (G * sel.P) (sel.SGᵀ * G) * (sel.SGᵀ * G) := by
      simp [res, rsvdCurOf_def]
    rw [hGk]
    have hadd : γk1 * ηp * Matrix.spectralNorm TW22 + γk1 * ηsG * Matrix.spectralNorm ThatW =
        γk1 * (ηp * Matrix.spectralNorm TW22 + ηsG * Matrix.spectralNorm ThatW) := by ring
    exact (hlem.trans (add_le_add hright hleft)).trans_eq hadd
  have hG_coarse :
      γk1 * (ηp * Matrix.spectralNorm TW22 + ηsG * Matrix.spectralNorm ThatW) ≤
        γk1 * (ηp + ηsG) * Matrix.spectralNorm ThatW := by
    have ht : ηp * Matrix.spectralNorm TW22 ≤ ηp * Matrix.spectralNorm ThatW :=
      mul_le_mul_of_nonneg_left hTW_sub hηp_nn
    have hsum : ηp * Matrix.spectralNorm TW22 + ηsG * Matrix.spectralNorm ThatW ≤
        (ηp + ηsG) * Matrix.spectralNorm ThatW := by linarith
    calc γk1 * (ηp * Matrix.spectralNorm TW22 + ηsG * Matrix.spectralNorm ThatW)
        ≤ γk1 * ((ηp + ηsG) * Matrix.spectralNorm ThatW) := mul_le_mul_of_nonneg_left hsum hγ_nn
      _ = γk1 * (ηp + ηsG) * Matrix.spectralNorm ThatW := by ring
  exact ⟨hA_bound, hA_coarse, hB_bound, hB_coarse, hG_bound, hG_coarse⟩

/-- Full-rank normal-equation corollary of `theorem1` (`RSVD_CUR.tex` L283, L472): when the six
selected factor matrices `(C_A, R_A, C_B, R_B, C_G, R_G)` all have rank `k`, the pseudoinverse
middle matrices `res.MA, res.MB, res.MG` coincide with the normal-equation formulas `curMiddleLS`
and the coupled approximations `C * curMiddleLS * R` satisfy all six bounds of `theorem1`. -/
theorem theorem1_ls {m n l d k : ℕ}
    (hk0 : 0 < k) (hkm : k < m) (hkn : k < n) (hkd : k < d) (hkl : k ≤ l)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G)
    (hDA_diag : IsMainDiagonal R.DA)
    (hDA_nn : ∀ t : Fin (min m n),
      0 ≤ R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t))
    (hDA_anti : Antitone fun t : Fin (min m n) ↦
      R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t))
    (hDB_diag : IsMainDiagonal R.DB)
    (hDB_bounds : ∀ (i : Fin m) (j : Fin l),
      (i : ℕ) = (j : ℕ) → 0 ≤ R.DB i j ∧ R.DB i j ≤ 1)
    (hDG_diag : IsMainDiagonal R.DG)
    (hDG_nn : ∀ t : Fin (min d n),
      0 ≤ R.DG (Fin.castLE (min_le_left d n) t) (Fin.castLE (min_le_right d n) t))
    (hDG_anti : Antitone fun t : Fin (min d n) ↦
      R.DG (Fin.castLE (min_le_left d n) t) (Fin.castLE (min_le_right d n) t))
    {QZ TZ : Matrix (Fin m) (Fin m) ℝ} (hQZ : QZ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hZ_qr : R.Z = QZ * TZ) (hTZ_tri : TZ.IsUpperTriangular)
    {QW TW : Matrix (Fin n) (Fin n) ℝ} (hQW : QW ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hW_qr : R.W = QW * TW) (hTW_tri : TW.IsUpperTriangular)
    (sel : RsvdCurSelectors m n l d k)
    (hQWP : IsUnit ((leftCols hkn.le QW)ᵀ * sel.P))
    (hUPB : IsUnit ((leftCols hkl R.U)ᵀ * sel.PB))
    (hSGV : IsUnit (sel.SGᵀ * leftCols hkd.le R.V))
    (hSQZ : IsUnit (sel.Sᵀ * leftCols hkm.le QZ))
    (hCA : (rsvdCurOf A B G sel).CA.rank = k)
    (hRA : (rsvdCurOf A B G sel).RA.rank = k)
    (hCB : (rsvdCurOf A B G sel).CB.rank = k)
    (hRB : (rsvdCurOf A B G sel).RB.rank = k)
    (hCG : (rsvdCurOf A B G sel).CG.rank = k)
    (hRG : (rsvdCurOf A B G sel).RG.rank = k) :
    let res := rsvdCurOf A B G sel
    let QZk := leftCols hkm.le QZ
    let QWk := leftCols hkn.le QW
    let Uk := leftCols hkl R.U
    let Vk := leftCols hkd.le R.V
    let ThatZ := rightCols hkm.le TZ
    let TZ22 := subBlock22 hkm.le hkm.le TZ
    let ThatW := rightCols hkn.le TW
    let TW22 := subBlock22 hkn.le hkn.le TW
    let ηp := Matrix.spectralNorm (QWkᵀ * sel.P)⁻¹
    let ηs := Matrix.spectralNorm (sel.Sᵀ * QZk)⁻¹
    let ηpB := Matrix.spectralNorm (Ukᵀ * sel.PB)⁻¹
    let ηsG := Matrix.spectralNorm (sel.SGᵀ * Vk)⁻¹
    let αk1 := R.DA ⟨k, hkm⟩ ⟨k, hkn⟩
    let γk1 := R.DG ⟨k, hkd⟩ ⟨k, hkn⟩
    res.MA = curMiddleLS A res.CA res.RA ∧
      res.MB = curMiddleLS B res.CB res.RB ∧
      res.MG = curMiddleLS G res.CG res.RG ∧
      Matrix.spectralNorm (A - res.CA * curMiddleLS A res.CA res.RA * res.RA) ≤
        αk1 * (ηp * Matrix.spectralNorm ThatZ * Matrix.spectralNorm TW22 +
          ηs * Matrix.spectralNorm TZ22 * Matrix.spectralNorm ThatW) ∧
      Matrix.spectralNorm (B - res.CB * curMiddleLS B res.CB res.RB * res.RB) ≤
        ηpB * Matrix.spectralNorm ThatZ + ηs * Matrix.spectralNorm TZ22 ∧
      Matrix.spectralNorm (G - res.CG * curMiddleLS G res.CG res.RG * res.RG) ≤
        γk1 * (ηp * Matrix.spectralNorm TW22 + ηsG * Matrix.spectralNorm ThatW) := by
  intro res QZk QWk Uk Vk ThatZ TZ22 ThatW TW22 ηp ηs ηpB ηsG αk1 γk1
  have hMA_pinv : res.MA = curMiddlePinv A res.CA res.RA := by simp [res, rsvdCurOf_def]
  have hMB_pinv : res.MB = curMiddlePinv B res.CB res.RB := by simp [res, rsvdCurOf_def]
  have hMG_pinv : res.MG = curMiddlePinv G res.CG res.RG := by simp [res, rsvdCurOf_def]
  have hMA : res.MA = curMiddleLS A res.CA res.RA :=
    hMA_pinv.trans (curMiddlePinv_eq_curMiddleLS A hCA hRA)
  have hMB : res.MB = curMiddleLS B res.CB res.RB :=
    hMB_pinv.trans (curMiddlePinv_eq_curMiddleLS B hCB hRB)
  have hMG : res.MG = curMiddleLS G res.CG res.RG :=
    hMG_pinv.trans (curMiddlePinv_eq_curMiddleLS G hCG hRG)
  have hAk_eq : res.Ak = res.CA * res.MA * res.RA := by simp [res, rsvdCurOf_def]
  have hBk_eq : res.Bk = res.CB * res.MB * res.RB := by simp [res, rsvdCurOf_def]
  have hGk_eq : res.Gk = res.CG * res.MG * res.RG := by simp [res, rsvdCurOf_def]
  have ht := theorem1 hk0 hkm hkn hkd hkl hR hDA_diag hDA_nn hDA_anti hDB_diag hDB_bounds
    hDG_diag hDG_nn hDG_anti hQZ hZ_qr hTZ_tri hQW hW_qr hTW_tri sel hQWP hUPB hSGV hSQZ
  rcases ht with ⟨hA, _, hB, _, hG, _⟩
  refine ⟨hMA, hMB, hMG, ?_, ?_, ?_⟩
  · rw [hAk_eq, hMA] at hA; exact hA
  · rw [hBk_eq, hMB] at hB; exact hB
  · rw [hGk_eq, hMG] at hG; exact hG

end MainTheorem1

/-! ### 4. Joint Non-Vacuity Witness for `theorem1` and `theorem1_ls` -/

section NonVacuity

private lemma detDeimIndices_fin2_one_eq_zero (M : Matrix (Fin 2) (Fin 1) ℝ)
    (hM : |M 1 0| < |M 0 0|) : detDeimIndices M = fun _ ↦ 0 := by
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have hle := (isDeimSelection_iff M (detDeimIndices M)).mp
    (detDeimIndices_isDeimSelection M) 0 0
  dsimp only at hle
  have hr : ∀ x : Fin 2, Matrix.deimResidual
      (Matrix.deimPrefixMatrix M (0 : Fin 1).1 (Nat.le_of_lt (0 : Fin 1).2))
      (fun a ↦ detDeimIndices M (Fin.castLE (Nat.le_of_lt (0 : Fin 1).2) a))
      (fun t ↦ M t 0) x = M x 0 := fun x ↦ by
    simp [Matrix.deimResidual_def]
  rw [hr 0, hr (detDeimIndices M 0)] at hle
  by_contra hne
  have h1 : detDeimIndices M 0 = 1 := by
    apply Fin.ext
    have hlt := (detDeimIndices M 0).isLt
    have hne' : (detDeimIndices M 0).val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
    omega
  rw [h1] at hle
  linarith

private lemma rank_eq_two_of_isUnit_2 {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsUnit M) :
    M.rank = 2 :=
  ((Matrix.rank_eq_card_iff_mulVec_injective M).mpr
    (Matrix.mulVec_injective_iff_isUnit.mpr hM)).trans (Fintype.card_fin 2)

private lemma rank_eq_one_of_fin_one_col_2 {C : Matrix (Fin 2) (Fin 1) ℝ} (hC : C ≠ 0) :
    C.rank = 1 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, C i 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hC (by ext r j; fin_cases j; exact h r)
  refine ((Matrix.rank_eq_card_iff_mulVec_injective C).mpr fun x y hxy ↦ ?_).trans
    (Fintype.card_fin 1)
  have hxy_i := congrFun hxy i
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton] at hxy_i
  ext j; fin_cases j
  exact mul_left_cancel₀ hi hxy_i

private lemma rank_eq_one_of_fin_one_row_2 {R : Matrix (Fin 1) (Fin 2) ℝ} (hR : R ≠ 0) :
    R.rank = 1 := by
  rw [← Matrix.rank_transpose]
  exact rank_eq_one_of_fin_one_col_2 fun h ↦ hR (by simpa using congrArg Matrix.transpose h)

/-- Explicit joint non-vacuity witness for `theorem1` and `theorem1_ls`: a non-degenerate `2 × 2`
full-rank matrix triplet `(A, B, G)` (`k = 1`) with non-identity orthogonal `U, V, QZ, QW`,
non-diagonal upper-triangular `TZ, TW`, strict singular-value ordering, Algorithm 3
(`rsvdCurDeimSelectors`) indices, and full-rank (`1`) CUR column/row factors satisfying every
hypothesis and conclusion of `theorem1` and `theorem1_ls`. -/
theorem theorem1_nonvacuous_witness :
    let hkm : 1 < 2 := Nat.one_lt_two
    let hkn : 1 < 2 := Nat.one_lt_two
    let hkd : 1 < 2 := Nat.one_lt_two
    let hkl : 1 ≤ 2 := Nat.one_lt_two.le
    let Qrot : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 4 / 5 else 3 / 5)
        else (if j = 0 then -3 / 5 else 4 / 5)
    let TZ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 1 / 2)
        else (if j = 0 then 0 else 1 / 4)
    let TW : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 1 / 3)
        else (if j = 0 then 0 else 1 / 5)
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Qrot * TZ
    let W : Matrix (Fin 2) (Fin 2) ℝ := Qrot * TW
    let DA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 3]
    let DB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 10, 9 / 10]
    let DG : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 3]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Z * DA * Wᵀ
    let B : Matrix (Fin 2) (Fin 2) ℝ := Z * DB * Qrotᵀ
    let G : Matrix (Fin 2) (Fin 2) ℝ := Qrot * DG * Wᵀ
    let R : RestrictedSVD 2 2 2 2 := ⟨Qrot, Qrot, Z, W, DA, DB, DG⟩
    let sel := rsvdCurDeimSelectors hkm.le hkn.le hkl hkd.le R
    let res := rsvdCurOf A B G sel
    A.rank = 2 ∧ B.rank = 2 ∧ G.rank = 2 ∧
      R.IsRestrictedSVD A B G ∧
      Qrot ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      Qrot ≠ 1 ∧ TZ 0 1 ≠ 0 ∧ TW 0 1 ≠ 0 ∧
      TZ.IsUpperTriangular ∧ TW.IsUpperTriangular ∧
      (0 < R.DA 1 1 ∧ R.DA 1 1 < R.DA 0 0 ∧ R.DA 0 0 < 1) ∧
      (0 < R.DB 0 0 ∧ R.DB 0 0 < R.DB 1 1 ∧ R.DB 1 1 < 1) ∧
      (0 < R.DG 1 1 ∧ R.DG 1 1 < R.DG 0 0 ∧ R.DG 0 0 < 1) ∧
      IsUnit ((leftCols hkn.le Qrot)ᵀ * sel.P) ∧
      IsUnit ((leftCols hkl R.U)ᵀ * sel.PB) ∧
      IsUnit (sel.SGᵀ * leftCols hkd.le R.V) ∧
      IsUnit (sel.Sᵀ * leftCols hkm.le Qrot) ∧
      res.CA.rank = 1 ∧ res.RA.rank = 1 ∧
      res.CB.rank = 1 ∧ res.RB.rank = 1 ∧
      res.CG.rank = 1 ∧ res.RG.rank = 1 ∧
      res.MA = curMiddleLS A res.CA res.RA ∧
      res.MB = curMiddleLS B res.CB res.RB ∧
      res.MG = curMiddleLS G res.CG res.RG ∧
      Matrix.spectralNorm (A - res.Ak) ≤
        R.DA ⟨1, hkm⟩ ⟨1, hkn⟩ *
          (Matrix.spectralNorm ((leftCols hkn.le Qrot)ᵀ * sel.P)⁻¹ *
            Matrix.spectralNorm (rightCols hkm.le TZ) *
            Matrix.spectralNorm (subBlock22 hkn.le hkn.le TW) +
          Matrix.spectralNorm (sel.Sᵀ * leftCols hkm.le Qrot)⁻¹ *
            Matrix.spectralNorm (subBlock22 hkm.le hkm.le TZ) *
            Matrix.spectralNorm (rightCols hkn.le TW)) ∧
      Matrix.spectralNorm (B - res.Bk) ≤
        Matrix.spectralNorm ((leftCols hkl R.U)ᵀ * sel.PB)⁻¹ *
            Matrix.spectralNorm (rightCols hkm.le TZ) +
          Matrix.spectralNorm (sel.Sᵀ * leftCols hkm.le Qrot)⁻¹ *
            Matrix.spectralNorm (subBlock22 hkm.le hkm.le TZ) ∧
      Matrix.spectralNorm (G - res.Gk) ≤
        R.DG ⟨1, hkd⟩ ⟨1, hkn⟩ *
          (Matrix.spectralNorm ((leftCols hkn.le Qrot)ᵀ * sel.P)⁻¹ *
            Matrix.spectralNorm (subBlock22 hkn.le hkn.le TW) +
          Matrix.spectralNorm (sel.SGᵀ * leftCols hkd.le R.V)⁻¹ *
            Matrix.spectralNorm (rightCols hkn.le TW)) := by
  intro hkm hkn hkd hkl Qrot TZ TW Z W DA DB DG A B G R sel res
  have hk0 : 0 < 1 := Nat.zero_lt_one
  have hQrot_orth : Qrot ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Qrot, Matrix.mul_apply] <;> norm_num
  have hQrot_ne : Qrot ≠ 1 := by
    intro h1
    have h00 := congrFun (congrFun h1 0) 0
    simp [Qrot] at h00
    norm_num at h00
  have hTZ01 : TZ 0 1 ≠ 0 := by simp [TZ]
  have hTW01 : TW 0 1 ≠ 0 := by simp [TW]
  have hTZ_tri : TZ.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [TZ]
  have hTW_tri : TW.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [TW]
  have hZ_unit : IsUnit Z := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    have hdet : Z.det = 1 / 4 := by
      simp [Z, Qrot, TZ, Matrix.det_fin_two]; norm_num
    rw [hdet]; norm_num
  have hW_unit : IsUnit W := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    have hdet : W.det = 1 / 5 := by
      simp [W, Qrot, TW, Matrix.det_fin_two]; norm_num
    rw [hdet]; norm_num
  have hDA_md : IsMainDiagonal DA := isMainDiagonal_diagonal _
  have hDB_md : IsMainDiagonal DB := isMainDiagonal_diagonal _
  have hDG_md : IsMainDiagonal DG := isMainDiagonal_diagonal _
  have hDA_qd : IsQuasiDiagonal DA := hDA_md.isQuasiDiagonal
  have hDB_qd : IsQuasiDiagonal DB := hDB_md.isQuasiDiagonal
  have hDG_qd : IsQuasiDiagonal DG := hDG_md.isQuasiDiagonal
  have hR_valid : R.IsRestrictedSVD A B G :=
    (R.isRestrictedSVD_def A B G).mpr
      ⟨hQrot_orth, hQrot_orth, hZ_unit, hW_unit, hDA_qd, hDB_qd, hDG_qd, rfl, rfl, rfl⟩
  have hQ_unit : IsUnit Qrot := isUnit_of_mem_orthogonalGroup hQrot_orth
  have hQt_unit : IsUnit Qrotᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hQ_unit
  have hWt_unit : IsUnit Wᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hW_unit
  have hDA_unit : IsUnit DA := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    simp [DA, Matrix.det_diagonal]
  have hDB_unit : IsUnit DB := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    simp [DB, Matrix.det_diagonal]
  have hDG_unit : IsUnit DG := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    simp [DG, Matrix.det_diagonal]
  have hA_rank : A.rank = 2 := rank_eq_two_of_isUnit_2 ((hZ_unit.mul hDA_unit).mul hWt_unit)
  have hB_rank : B.rank = 2 := rank_eq_two_of_isUnit_2 ((hZ_unit.mul hDB_unit).mul hQt_unit)
  have hG_rank : G.rank = 2 := rank_eq_two_of_isUnit_2 ((hQ_unit.mul hDG_unit).mul hWt_unit)
  have hs_eq : sel.s = fun _ ↦ 0 := by
    rw [show sel.s = detDeimIndices (leftCols hkm.le R.Z) by simp [sel, rsvdCurDeimSelectors_def]]
    exact detDeimIndices_fin2_one_eq_zero (leftCols hkm.le R.Z) (by
      simp [R, Z, Qrot, TZ, leftCols_apply, Matrix.mul_apply]; norm_num)
  have hsG_eq : sel.sG = fun _ ↦ 0 := by
    rw [show sel.sG = detDeimIndices (leftCols hkd.le R.V) by simp [sel, rsvdCurDeimSelectors_def]]
    exact detDeimIndices_fin2_one_eq_zero (leftCols hkd.le R.V) (by
      simp [R, Qrot, leftCols_apply]; norm_num)
  have hp_eq : sel.p = fun _ ↦ 0 := by
    rw [show sel.p = detDeimIndices (leftCols hkn.le R.W) by simp [sel, rsvdCurDeimSelectors_def]]
    exact detDeimIndices_fin2_one_eq_zero (leftCols hkn.le R.W) (by
      simp [R, W, Qrot, TW, leftCols_apply, Matrix.mul_apply]; norm_num)
  have hpB_eq : sel.pB = fun _ ↦ 0 := by
    rw [show sel.pB = detDeimIndices (leftCols hkl R.U) by simp [sel, rsvdCurDeimSelectors_def]]
    exact detDeimIndices_fin2_one_eq_zero (leftCols hkl R.U) (by
      simp [R, Qrot, leftCols_apply]; norm_num)
  have hmat45_L : ∀ {M : Matrix (Fin 1) (Fin 1) ℝ}, M 0 0 = 4 / 5 → IsUnit M := fun {M} hM ↦ by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_unique, Fin.default_eq_zero, hM]
    norm_num
  have hQWP : IsUnit ((leftCols hkn.le Qrot)ᵀ * sel.P) := hmat45_L (by
    simp [RsvdCurSelectors.P_def, hp_eq, Qrot, Matrix.mul_apply, Function.swap])
  have hUPB : IsUnit ((leftCols hkl R.U)ᵀ * sel.PB) := hmat45_L (by
    simp [R, RsvdCurSelectors.PB_def, hpB_eq, Qrot, Matrix.mul_apply, Function.swap])
  have hSGV : IsUnit (sel.SGᵀ * leftCols hkd.le R.V) := hmat45_L (by
    simp [R, RsvdCurSelectors.SG_def, hsG_eq, Qrot, leftCols_apply,
      Matrix.transpose_deimSelectionMatrix_mul])
  have hSQZ : IsUnit (sel.Sᵀ * leftCols hkm.le Qrot) := hmat45_L (by
    simp [RsvdCurSelectors.S_def, hs_eq, Qrot, leftCols_apply,
      Matrix.transpose_deimSelectionMatrix_mul])
  have hA00 : A 0 0 ≠ 0 := by
    simp [A, Z, W, Qrot, TZ, TW, DA, Matrix.mul_apply]; norm_num
  have hB00 : B 0 0 ≠ 0 := by
    simp [B, Z, Qrot, TZ, DB, Matrix.mul_apply]; norm_num
  have hG00 : G 0 0 ≠ 0 := by
    simp [G, W, Qrot, TW, DG, Matrix.mul_apply]; norm_num
  have hCA_rank : res.CA.rank = 1 := rank_eq_one_of_fin_one_col_2 fun h0 ↦
    hA00 (by simpa [res, rsvdCurOf_def, RsvdCurSelectors.P_def, hp_eq, Matrix.mul_apply] using
      congrFun (congrFun h0 0) 0)
  have hRA_rank : res.RA.rank = 1 := rank_eq_one_of_fin_one_row_2 fun h0 ↦
    hA00 (by simpa [res, rsvdCurOf_def, RsvdCurSelectors.S_def, hs_eq,
      Matrix.transpose_deimSelectionMatrix_mul] using congrFun (congrFun h0 0) 0)
  have hCB_rank : res.CB.rank = 1 := rank_eq_one_of_fin_one_col_2 fun h0 ↦
    hB00 (by simpa [res, rsvdCurOf_def, RsvdCurSelectors.PB_def, hpB_eq, Matrix.mul_apply] using
      congrFun (congrFun h0 0) 0)
  have hRB_rank : res.RB.rank = 1 := rank_eq_one_of_fin_one_row_2 fun h0 ↦
    hB00 (by simpa [res, rsvdCurOf_def, RsvdCurSelectors.S_def, hs_eq,
      Matrix.transpose_deimSelectionMatrix_mul] using congrFun (congrFun h0 0) 0)
  have hCG_rank : res.CG.rank = 1 := rank_eq_one_of_fin_one_col_2 fun h0 ↦
    hG00 (by simpa [res, rsvdCurOf_def, RsvdCurSelectors.P_def, hp_eq, Matrix.mul_apply] using
      congrFun (congrFun h0 0) 0)
  have hRG_rank : res.RG.rank = 1 := rank_eq_one_of_fin_one_row_2 fun h0 ↦
    hG00 (by simpa [res, rsvdCurOf_def, RsvdCurSelectors.SG_def, hsG_eq,
      Matrix.transpose_deimSelectionMatrix_mul] using congrFun (congrFun h0 0) 0)
  have hDA_nn : ∀ t : Fin (min 2 2), 0 ≤ R.DA (Fin.castLE (min_le_left 2 2) t)
      (Fin.castLE (min_le_right 2 2) t) := fun t ↦ by fin_cases t <;> simp [R, DA]
  have hDA_anti : Antitone fun t : Fin (min 2 2) ↦
      R.DA (Fin.castLE (min_le_left 2 2) t) (Fin.castLE (min_le_right 2 2) t) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [R, DA] at hab ⊢; norm_num at hab ⊢
  have hDB_bounds : ∀ (i : Fin 2) (j : Fin 2),
      (i : ℕ) = (j : ℕ) → 0 ≤ R.DB i j ∧ R.DB i j ≤ 1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [R, DB] at hij ⊢ <;> norm_num
  have hDG_nn : ∀ t : Fin (min 2 2), 0 ≤ R.DG (Fin.castLE (min_le_left 2 2) t)
      (Fin.castLE (min_le_right 2 2) t) := fun t ↦ by fin_cases t <;> simp [R, DG]
  have hDG_anti : Antitone fun t : Fin (min 2 2) ↦
      R.DG (Fin.castLE (min_le_left 2 2) t) (Fin.castLE (min_le_right 2 2) t) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [R, DG] at hab ⊢; norm_num at hab ⊢
  have hMA_pinv : res.MA = curMiddlePinv A res.CA res.RA := by simp [res, rsvdCurOf_def]
  have hMB_pinv : res.MB = curMiddlePinv B res.CB res.RB := by simp [res, rsvdCurOf_def]
  have hMG_pinv : res.MG = curMiddlePinv G res.CG res.RG := by simp [res, rsvdCurOf_def]
  have hMA : res.MA = curMiddleLS A res.CA res.RA :=
    hMA_pinv.trans (curMiddlePinv_eq_curMiddleLS A hCA_rank hRA_rank)
  have hMB : res.MB = curMiddleLS B res.CB res.RB :=
    hMB_pinv.trans (curMiddlePinv_eq_curMiddleLS B hCB_rank hRB_rank)
  have hMG : res.MG = curMiddleLS G res.CG res.RG :=
    hMG_pinv.trans (curMiddlePinv_eq_curMiddleLS G hCG_rank hRG_rank)
  have ht := theorem1 hk0 hkm hkn hkd hkl hR_valid hDA_md hDA_nn hDA_anti hDB_md hDB_bounds
    hDG_md hDG_nn hDG_anti hQrot_orth rfl hTZ_tri hQrot_orth rfl hTW_tri sel hQWP hUPB hSGV hSQZ
  rcases ht with ⟨hA_bd, _, hB_bd, _, hG_bd, _⟩
  refine ⟨hA_rank, hB_rank, hG_rank, hR_valid, hQrot_orth, hQrot_ne, hTZ01, hTW01, hTZ_tri,
    hTW_tri, ?_, ?_, ?_, hQWP, hUPB, hSGV, hSQZ, hCA_rank, hRA_rank, hCB_rank, hRB_rank,
    hCG_rank, hRG_rank, hMA, hMB, hMG, hA_bd, hB_bd, hG_bd⟩
  · simp [R, DA]; norm_num
  · simp [R, DB]; norm_num
  · simp [R, DG]; norm_num

end NonVacuity

end Papers.arxiv_2204_02113

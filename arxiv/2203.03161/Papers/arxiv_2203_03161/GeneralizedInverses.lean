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

public import Papers.arxiv_2203_03161.RayleighQuotient

/-!
# Generalized Inverses of Dual Quaternion Matrices

Formalization of Section 5 of Chen Ling, Liqun Qi, and Hong Yan,
*Minimax principle for eigenvalues of dual quaternion Hermitian matrices and generalized inverses
of dual quaternion matrices* (`arXiv:2203.03161v2`).

## Main declarations

- **Penrose conditions, uniqueness, and pure-infinitesimal non-existence**:
  `isMoorePenroseInverse_dualQuat_iff`, `isMoorePenroseInverse_dualQuat_unique`,
  `quatDualFst_isMoorePenroseInverse`, `quatDualFst_eq_quatPinv_of_isMoorePenroseInverse`,
  `quatDualMk_zero_mul_mul_quatDualMk_zero`, `not_exists_isMoorePenroseInverse_quatDualMk_zero`.
- **Candidate generalized inverse `A_st^\dagger - A_st^\dagger A_I A_st^\dagger \epsilon`**:
  `dualQuatNaturalGinv`, `dualQuatNaturalGinv_conjTranspose`,
  `IsUnit.dualQuatNaturalGinv_eq_ringInverse`, `isAppreciableMat_dualQuatNaturalGinv_iff`,
  `dualQuatNaturalGinv_mul_self_mul`, `isOuterInverse_dualQuatNaturalGinv`,
  `IsAppreciableMat.isOuterInverse_dualQuatNaturalGinv`.
- **Characterizations of `{1}`-, `{3}`-, `{4}`-, and `{1,2,3,4}`-inverses**:
  `sub_mul_dualQuatNaturalGinv_mul_eq`, `isInnerInverse_dualQuatNaturalGinv_iff`,
  `isReflexiveInverse_dualQuatNaturalGinv_iff`, `mul_dualQuatNaturalGinv_eq`,
  `isHermitian_mul_dualQuatNaturalGinv_iff_isHermitian`, `isHermitian_mul_dualQuatNaturalGinv_iff`,
  `isLeastSquaresInverse_dualQuatNaturalGinv_iff`, `dualQuatNaturalGinv_mul_eq`,
  `isHermitian_dualQuatNaturalGinv_mul_iff_isHermitian`, `isHermitian_dualQuatNaturalGinv_mul_iff`,
  `isMinNormInverse_dualQuatNaturalGinv_iff`, `isMoorePenroseInverse_dualQuatNaturalGinv_iff`.
- **Full column rank `{1,2,4}`-inverse, witnesses, and DQSVD `A^\dagger` formula**:
  `dualQuatNaturalGinv_of_dualQuatRank_eq_cols`,
  `exists_fin_two_one_dualQuatRank_eq_cols_not_isHermitian`,
  `exists_fin_two_noncomm_singular_moorePenrose`, `isMoorePenroseInverse_rectDiagonal_quatDual_iff`,
  `isMoorePenroseInverse_of_dqsvd_isAppreciable`, `existsUnique_isMoorePenroseInverse_dualQuat_iff`.

## Source correspondence

`main.tex` (, `arXiv:2203.03161v2`):
,  (`isMoorePenroseInverse_dualQuat_iff`,
`isMoorePenroseInverse_dualQuat_unique`, `not_exists_isMoorePenroseInverse_quatDualMk_zero`),
 (`dualQuatNaturalGinv`, `isOuterInverse_dualQuatNaturalGinv`,
`IsAppreciableMat.isOuterInverse_dualQuatNaturalGinv`),
(`isInnerInverse_dualQuatNaturalGinv_iff`, `isReflexiveInverse_dualQuatNaturalGinv_iff`),
 (`isHermitian_mul_dualQuatNaturalGinv_iff`,
`isHermitian_mul_dualQuatNaturalGinv_iff_isHermitian`),
(`isHermitian_dualQuatNaturalGinv_mul_iff`, `isHermitian_dualQuatNaturalGinv_mul_iff_isHermitian`,
`isMoorePenroseInverse_dualQuatNaturalGinv_iff`), full-column-rank `{1,2,4}` remark
(`dualQuatNaturalGinv_of_dualQuatRank_eq_cols`,
`exists_fin_two_one_dualQuatRank_eq_cols_not_isHermitian`), and DQSVD formula for `A^\dagger`
(`isMoorePenroseInverse_of_dqsvd_isAppreciable`,
`existsUnique_isMoorePenroseInverse_dualQuat_iff`).

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix DualNumber DualNumber.Order

namespace Papers.arxiv_2203_03161

/-! ### 1. Penrose equations, uniqueness, and pure-infinitesimal non-existence -/

/-- Four Penrose equations `(1) A * G * A = A`, `(2) G * A * G = G`, `(3) (A * G)ᴴ = A * G`, and
`(4) (G * A)ᴴ = G * A` for dual quaternion matrices. -/
theorem isMoorePenroseInverse_dualQuat_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) (G : Matrix (Fin n) (Fin m) ℍ[ℝ[ε]]) :
    A.IsMoorePenroseInverse G ↔
      A * G * A = A ∧ G * A * G = G ∧ (A * G)ᴴ = A * G ∧ (G * A)ᴴ = G * A :=
  Matrix.isMoorePenroseInverse_iff

/-- Uniqueness of the dual quaternion Moore–Penrose generalized inverse. -/
theorem isMoorePenroseInverse_dualQuat_unique {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} {G₁ G₂ : Matrix (Fin n) (Fin m) ℍ[ℝ[ε]]}
    (h₁ : A.IsMoorePenroseInverse G₁) (h₂ : A.IsMoorePenroseInverse G₂) : G₁ = G₂ :=
  h₁.eq_of_starRing h₂

/-- Standard-part compatibility: if `G` is the Moore–Penrose generalized inverse of `A`, then
`G.quatDualFst` is the quaternionic Moore–Penrose generalized inverse of `A.quatDualFst`. -/
theorem quatDualFst_isMoorePenroseInverse {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} {G : Matrix (Fin n) (Fin m) ℍ[ℝ[ε]]}
    (h : A.IsMoorePenroseInverse G) : A.quatDualFst.IsMoorePenroseInverse G.quatDualFst := by
  rcases (isMoorePenroseInverse_dualQuat_iff A G).mp h with ⟨h1, h2, h3, h4⟩
  exact Matrix.isMoorePenroseInverse_iff.mpr
    ⟨by simpa [Matrix.quatDualFst_mul] using congrArg Matrix.quatDualFst h1,
     by simpa [Matrix.quatDualFst_mul] using congrArg Matrix.quatDualFst h2,
     by simpa [Matrix.quatDualFst_mul] using (Matrix.isHermitian_quatDual_iff.mp h3).1,
     by simpa [Matrix.quatDualFst_mul] using (Matrix.isHermitian_quatDual_iff.mp h4).1⟩

/-- Every Moore–Penrose inverse `G` of `A` has standard part `A.quatDualFst.quatPinv`. -/
theorem quatDualFst_eq_quatPinv_of_isMoorePenroseInverse {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} {G : Matrix (Fin n) (Fin m) ℍ[ℝ[ε]]}
    (h : A.IsMoorePenroseInverse G) : G.quatDualFst = A.quatDualFst.quatPinv :=
  (quatDualFst_isMoorePenroseInverse h).eq_quatPinv

/-- For any pure-infinitesimal matrix `A = Matrix.quatDualMk 0 B`, `A * X * A = 0` for all `X`. -/
theorem quatDualMk_zero_mul_mul_quatDualMk_zero {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℍ[ℝ]) (X : Matrix (Fin n) (Fin m) ℍ[ℝ[ε]]) :
    Matrix.quatDualMk 0 B * X * Matrix.quatDualMk 0 B = 0 := by
  refine Matrix.ext_quatDual ?_ ?_ <;> simp [Matrix.quatDualFst_mul, Matrix.quatDualSnd_mul]

/-- Non-existence of `{1}`-inverses and Moore–Penrose generalized inverses for nonzero
pure-infinitesimal matrices `A = B ε` (`B ≠ 0`). -/
theorem not_exists_isMoorePenroseInverse_quatDualMk_zero {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℍ[ℝ]} (hB : B ≠ 0) :
    (∀ X : Matrix (Fin n) (Fin m) ℍ[ℝ[ε]],
        Matrix.quatDualMk 0 B * X * Matrix.quatDualMk 0 B = 0) ∧
      (¬ ∃ X : Matrix (Fin n) (Fin m) ℍ[ℝ[ε]], (Matrix.quatDualMk 0 B).IsInnerInverse X) ∧
      (¬ ∃ G : Matrix (Fin n) (Fin m) ℍ[ℝ[ε]],
        (Matrix.quatDualMk 0 B).IsMoorePenroseInverse G) := by
  have hno1 : ¬ ∃ X : Matrix (Fin n) (Fin m) ℍ[ℝ[ε]], (Matrix.quatDualMk 0 B).IsInnerInverse X := by
    rintro ⟨X, hX⟩; rw [Matrix.isInnerInverse_iff, quatDualMk_zero_mul_mul_quatDualMk_zero] at hX
    exact hB (by simpa using (congrArg Matrix.quatDualSnd hX).symm)
  exact ⟨quatDualMk_zero_mul_mul_quatDualMk_zero B, hno1, fun ⟨G, hG⟩ ↦ hno1 ⟨G, hG.isInnerInverse⟩⟩

/-! ### 2. Candidate generalized inverse `A_st^\dagger - A_st^\dagger A_I A_st^\dagger \epsilon` -/

/-- Candidate generalized inverse `X = A_st^\dagger - A_st^\dagger A_I A_st^\dagger ε`. -/
noncomputable def dualQuatNaturalGinv {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) : Matrix (Fin n) (Fin m) ℍ[ℝ[ε]] :=
  Matrix.quatDualMk A.quatDualFst.quatPinv
    (-(A.quatDualFst.quatPinv * A.quatDualSnd * A.quatDualFst.quatPinv))

/-- Definitional formula for `dualQuatNaturalGinv`. -/
theorem dualQuatNaturalGinv_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatNaturalGinv A = Matrix.quatDualMk A.quatDualFst.quatPinv
      (-(A.quatDualFst.quatPinv * A.quatDualSnd * A.quatDualFst.quatPinv)) := (rfl)

@[simp, grind =] theorem quatDualFst_dualQuatNaturalGinv {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    (dualQuatNaturalGinv A).quatDualFst = A.quatDualFst.quatPinv := by
  rw [dualQuatNaturalGinv_def, Matrix.quatDualFst_quatDualMk]

@[simp, grind =] theorem quatDualSnd_dualQuatNaturalGinv {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    (dualQuatNaturalGinv A).quatDualSnd =
      -(A.quatDualFst.quatPinv * A.quatDualSnd * A.quatDualFst.quatPinv) := by
  rw [dualQuatNaturalGinv_def, Matrix.quatDualSnd_quatDualMk]

@[simp, grind =] theorem dualQuatNaturalGinv_zero {m n : ℕ} :
    dualQuatNaturalGinv (0 : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) = 0 :=
  Matrix.ext_quatDual (by simp) (by simp)

@[simp, grind =] theorem dualQuatNaturalGinv_one {m : ℕ} :
    dualQuatNaturalGinv (1 : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) = 1 :=
  Matrix.ext_quatDual (by simp) (by simp)

/-- Conjugate-transpose equivariance of `dualQuatNaturalGinv`. -/
theorem dualQuatNaturalGinv_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatNaturalGinv Aᴴ = (dualQuatNaturalGinv A)ᴴ := by
  refine Matrix.ext_quatDual (by simp [Matrix.quatDualFst_conjTranspose,
    Matrix.quatPinv_conjTranspose]) ?_
  simp [Matrix.quatDualSnd_conjTranspose, Matrix.quatDualFst_conjTranspose,
    Matrix.quatPinv_conjTranspose, Matrix.mul_assoc]

/-- On a nonsingular square dual quaternion matrix `A`, `dualQuatNaturalGinv A = Ring.inverse A`. -/
theorem IsUnit.dualQuatNaturalGinv_eq_ringInverse {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : IsUnit A) :
    dualQuatNaturalGinv A = Ring.inverse A := by
  have hA₀ : IsUnit A.quatDualFst := (isUnit_quatDual_iff_isUnit_quatDualFst A).mp hA
  rw [dualQuatNaturalGinv_def, ringInverse_quatDual_of_isUnit_quatDualFst hA₀,
    Matrix.IsUnit.quatPinv_eq_ringInverse hA₀]

/-- `dualQuatNaturalGinv A` is appreciable (`X_st ≠ 0`) iff `A` is appreciable (`A_st ≠ 0`). -/
theorem isAppreciableMat_dualQuatNaturalGinv_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    IsAppreciableMat (dualQuatNaturalGinv A) ↔ IsAppreciableMat A := by
  rw [isAppreciableMat_iff, isAppreciableMat_iff, quatDualFst_dualQuatNaturalGinv]
  refine ⟨fun hP hA0 ↦ hP (by simp [hA0]), fun hA0 hP ↦ hA0 ?_⟩
  rw [← Matrix.mul_quatPinv_mul A.quatDualFst, hP, Matrix.mul_zero, Matrix.zero_mul]

/-- Algebraic outer-inverse identity `X * A * X = X` for `X = dualQuatNaturalGinv A`. -/
theorem dualQuatNaturalGinv_mul_self_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatNaturalGinv A * A * dualQuatNaturalGinv A = dualQuatNaturalGinv A := by
  let A₀ := A.quatDualFst; let A₁ := A.quatDualSnd; let P := A₀.quatPinv
  have hPAP : P * A₀ * P = P := Matrix.quatPinv_mul_self_mul A₀
  have hPAP' : P * (A₀ * P) = P := by rw [← Matrix.mul_assoc, hPAP]
  have h1 : (P * A₀) * (P * A₁ * P) = P * A₁ * P := by
    rw [← Matrix.mul_assoc (P * A₀) (P * A₁) P, ← Matrix.mul_assoc (P * A₀) P A₁, hPAP]
  have h2 : (P * A₁ * P * A₀) * P = P * A₁ * P := by
    rw [Matrix.mul_assoc (P * A₁ * P) A₀ P, Matrix.mul_assoc (P * A₁) P (A₀ * P), hPAP']
  refine Matrix.ext_quatDual (by simp [Matrix.quatDualFst_mul]) ?_
  simp only [Matrix.quatDualSnd_mul, Matrix.quatDualFst_mul, quatDualFst_dualQuatNaturalGinv,
    quatDualSnd_dualQuatNaturalGinv]
  change (P * A₀) * -(P * A₁ * P) + (P * A₁ + -(P * A₁ * P) * A₀) * P = -(P * A₁ * P)
  rw [Matrix.mul_neg, h1, Matrix.add_mul, Matrix.neg_mul, Matrix.neg_mul, h2]; abel

/-- `dualQuatNaturalGinv A` is a `{2}`-dual quaternion generalized inverse of `A`. -/
theorem isOuterInverse_dualQuatNaturalGinv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    A.IsOuterInverse (dualQuatNaturalGinv A) :=
  Matrix.isOuterInverse_iff.mpr (dualQuatNaturalGinv_mul_self_mul A)

/-- For appreciable `A` (`A_st ≠ 0`), `dualQuatNaturalGinv A` is appreciable and is a `{2}`-dual
quaternion generalized inverse of `A`. -/
theorem IsAppreciableMat.isOuterInverse_dualQuatNaturalGinv {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} (hA : IsAppreciableMat A) :
    IsAppreciableMat (dualQuatNaturalGinv A) ∧ A.IsOuterInverse (dualQuatNaturalGinv A) :=
  ⟨(isAppreciableMat_dualQuatNaturalGinv_iff A).mpr hA,
    Papers.arxiv_2203_03161.isOuterInverse_dualQuatNaturalGinv A⟩

/-! ### 3. Characterizations of `{1}`-, `{3}`-, `{4}`-, and `{1,2,3,4}`-inverses -/

/-- Residual formula `A - A * X * A = ((1 - A_st A_st^\dagger) A_I (1 - A_st^\dagger A_st)) ε` for
`X = dualQuatNaturalGinv A`. -/
theorem sub_mul_dualQuatNaturalGinv_mul_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    A - A * dualQuatNaturalGinv A * A = Matrix.quatDualMk 0
      ((1 - A.quatDualFst * A.quatDualFst.quatPinv) * A.quatDualSnd *
        (1 - A.quatDualFst.quatPinv * A.quatDualFst)) := by
  let A₀ := A.quatDualFst; let A₁ := A.quatDualSnd; let P := A₀.quatPinv
  refine Matrix.ext_quatDual ?_ ?_
  · simp only [Matrix.quatDualFst_sub, Matrix.quatDualFst_mul, quatDualFst_dualQuatNaturalGinv,
      Matrix.quatDualFst_quatDualMk]
    exact sub_eq_zero.mpr (Matrix.mul_quatPinv_mul A₀).symm
  · simp only [Matrix.quatDualSnd_sub, Matrix.quatDualSnd_mul, Matrix.quatDualFst_mul,
      quatDualFst_dualQuatNaturalGinv, quatDualSnd_dualQuatNaturalGinv,
      Matrix.quatDualSnd_quatDualMk]
    change A₁ - ((A₀ * P) * A₁ + (A₀ * -(P * A₁ * P) + A₁ * P) * A₀) =
      (1 - A₀ * P) * A₁ * (1 - P * A₀)
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.add_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel

/-- Necessary and sufficient condition for `X = dualQuatNaturalGinv A` to be a `{1}`-dual
quaternion generalized inverse (`Matrix.IsInnerInverse`) of `A`. -/
theorem isInnerInverse_dualQuatNaturalGinv_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    A.IsInnerInverse (dualQuatNaturalGinv A) ↔
      (1 - A.quatDualFst * A.quatDualFst.quatPinv) * A.quatDualSnd *
        (1 - A.quatDualFst.quatPinv * A.quatDualFst) = 0 := by
  rw [Matrix.isInnerInverse_iff, eq_comm (b := A), ← sub_eq_zero,
    sub_mul_dualQuatNaturalGinv_mul_eq, ← Matrix.quatDualMk_zero, Matrix.quatDualMk_inj]; simp

/-- Necessary and sufficient condition for `X = dualQuatNaturalGinv A` to be a `{1,2}`-reflexive
dual quaternion generalized inverse (`Matrix.IsReflexiveInverse`) of `A`. -/
theorem isReflexiveInverse_dualQuatNaturalGinv_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    A.IsReflexiveInverse (dualQuatNaturalGinv A) ↔
      (1 - A.quatDualFst * A.quatDualFst.quatPinv) * A.quatDualSnd *
        (1 - A.quatDualFst.quatPinv * A.quatDualFst) = 0 := by
  rw [Matrix.isReflexiveInverse_iff_inner_and_outer,
    and_iff_left (isOuterInverse_dualQuatNaturalGinv A), isInnerInverse_dualQuatNaturalGinv_iff]

/-- Standard and infinitesimal decomposition of `A * dualQuatNaturalGinv A`. -/
theorem mul_dualQuatNaturalGinv_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    A * dualQuatNaturalGinv A = Matrix.quatDualMk (A.quatDualFst * A.quatDualFst.quatPinv)
      ((1 - A.quatDualFst * A.quatDualFst.quatPinv) * A.quatDualSnd * A.quatDualFst.quatPinv) := by
  refine Matrix.ext_quatDual (by simp [Matrix.quatDualFst_mul]) ?_
  simp only [Matrix.quatDualSnd_mul, quatDualFst_dualQuatNaturalGinv,
    quatDualSnd_dualQuatNaturalGinv, Matrix.quatDualSnd_quatDualMk, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel

/-- Hermitian criterion for `(A * X).IsHermitian` with `X = dualQuatNaturalGinv A`. -/
theorem isHermitian_mul_dualQuatNaturalGinv_iff_isHermitian {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    (A * dualQuatNaturalGinv A).IsHermitian ↔
      ((1 - A.quatDualFst * A.quatDualFst.quatPinv) * A.quatDualSnd *
        A.quatDualFst.quatPinv).IsHermitian := by
  rw [mul_dualQuatNaturalGinv_eq, Matrix.isHermitian_quatDual_iff, Matrix.quatDualFst_quatDualMk,
    Matrix.quatDualSnd_quatDualMk, and_iff_right (Matrix.isHermitian_mul_quatPinv A.quatDualFst)]

/-- Characterization of `(A * X)ᴴ = A * X` for `X = dualQuatNaturalGinv A`:
`(1 - A_st A_st^\dagger) A_I A_st^\dagger = (A_st^*)^\dagger A_I^* (1 - A_st A_st^\dagger)`. -/
theorem isHermitian_mul_dualQuatNaturalGinv_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    (A * dualQuatNaturalGinv A).IsHermitian ↔
      (1 - A.quatDualFst * A.quatDualFst.quatPinv) * A.quatDualSnd * A.quatDualFst.quatPinv =
        A.quatDualFstᴴ.quatPinv * A.quatDualSndᴴ *
          (1 - A.quatDualFst * A.quatDualFst.quatPinv) := by
  rw [isHermitian_mul_dualQuatNaturalGinv_iff_isHermitian, Matrix.IsHermitian, eq_comm,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, (Matrix.isHermitian_mul_quatPinv A.quatDualFst).eq,
    ← Matrix.quatPinv_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- Necessary and sufficient condition for `X = dualQuatNaturalGinv A` to be a `{1,3}`-least-squares
dual quaternion generalized inverse (`Matrix.IsLeastSquaresInverse`) of `A`. -/
theorem isLeastSquaresInverse_dualQuatNaturalGinv_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    A.IsLeastSquaresInverse (dualQuatNaturalGinv A) ↔
      (1 - A.quatDualFst * A.quatDualFst.quatPinv) * A.quatDualSnd *
          (1 - A.quatDualFst.quatPinv * A.quatDualFst) = 0 ∧
        ((1 - A.quatDualFst * A.quatDualFst.quatPinv) * A.quatDualSnd *
          A.quatDualFst.quatPinv).IsHermitian := by
  rw [Matrix.isLeastSquaresInverse_iff_inner_and_isHermitian,
    isInnerInverse_dualQuatNaturalGinv_iff, isHermitian_mul_dualQuatNaturalGinv_iff_isHermitian]

/-- Standard and infinitesimal decomposition of `dualQuatNaturalGinv A * A`. -/
theorem dualQuatNaturalGinv_mul_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    dualQuatNaturalGinv A * A = Matrix.quatDualMk (A.quatDualFst.quatPinv * A.quatDualFst)
      (A.quatDualFst.quatPinv * A.quatDualSnd * (1 - A.quatDualFst.quatPinv * A.quatDualFst)) := by
  refine Matrix.ext_quatDual (by simp [Matrix.quatDualFst_mul]) ?_
  simp only [Matrix.quatDualSnd_mul, quatDualFst_dualQuatNaturalGinv,
    quatDualSnd_dualQuatNaturalGinv, Matrix.quatDualSnd_quatDualMk, Matrix.mul_sub,
    Matrix.mul_one, Matrix.neg_mul, Matrix.mul_assoc]; abel

/-- Hermitian criterion for `(X * A).IsHermitian` with `X = dualQuatNaturalGinv A`. -/
theorem isHermitian_dualQuatNaturalGinv_mul_iff_isHermitian {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    (dualQuatNaturalGinv A * A).IsHermitian ↔
      (A.quatDualFst.quatPinv * A.quatDualSnd *
        (1 - A.quatDualFst.quatPinv * A.quatDualFst)).IsHermitian := by
  rw [dualQuatNaturalGinv_mul_eq, Matrix.isHermitian_quatDual_iff, Matrix.quatDualFst_quatDualMk,
    Matrix.quatDualSnd_quatDualMk, and_iff_right (Matrix.isHermitian_quatPinv_mul A.quatDualFst)]

/-- Characterization of `(X * A)ᴴ = X * A` for `X = dualQuatNaturalGinv A`:
`A_st^\dagger A_I (1 - A_st^\dagger A_st) = (1 - A_st^\dagger A_st) A_I^* (A_st^*)^\dagger`. -/
theorem isHermitian_dualQuatNaturalGinv_mul_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    (dualQuatNaturalGinv A * A).IsHermitian ↔
      A.quatDualFst.quatPinv * A.quatDualSnd * (1 - A.quatDualFst.quatPinv * A.quatDualFst) =
        (1 - A.quatDualFst.quatPinv * A.quatDualFst) * A.quatDualSndᴴ *
          A.quatDualFstᴴ.quatPinv := by
  rw [isHermitian_dualQuatNaturalGinv_mul_iff_isHermitian, Matrix.IsHermitian, eq_comm,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, (Matrix.isHermitian_quatPinv_mul A.quatDualFst).eq,
    ← Matrix.quatPinv_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- Necessary and sufficient condition for `X = dualQuatNaturalGinv A` to be a `{1,4}`-minimum-norm
dual quaternion generalized inverse (`Matrix.IsMinNormInverse`) of `A`. -/
theorem isMinNormInverse_dualQuatNaturalGinv_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    A.IsMinNormInverse (dualQuatNaturalGinv A) ↔
      (1 - A.quatDualFst * A.quatDualFst.quatPinv) * A.quatDualSnd *
          (1 - A.quatDualFst.quatPinv * A.quatDualFst) = 0 ∧
        (A.quatDualFst.quatPinv * A.quatDualSnd *
          (1 - A.quatDualFst.quatPinv * A.quatDualFst)).IsHermitian := by
  rw [Matrix.isMinNormInverse_iff_inner_and_isHermitian,
    isInnerInverse_dualQuatNaturalGinv_iff, isHermitian_dualQuatNaturalGinv_mul_iff_isHermitian]

/-- Combined necessary and sufficient criterion for `X = dualQuatNaturalGinv A` to be the
`{1,2,3,4}` Moore–Penrose generalized inverse of `A`. -/
theorem isMoorePenroseInverse_dualQuatNaturalGinv_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    A.IsMoorePenroseInverse (dualQuatNaturalGinv A) ↔
      (1 - A.quatDualFst * A.quatDualFst.quatPinv) * A.quatDualSnd *
          (1 - A.quatDualFst.quatPinv * A.quatDualFst) = 0 ∧
        ((1 - A.quatDualFst * A.quatDualFst.quatPinv) * A.quatDualSnd *
          A.quatDualFst.quatPinv).IsHermitian ∧
        (A.quatDualFst.quatPinv * A.quatDualSnd *
          (1 - A.quatDualFst.quatPinv * A.quatDualFst)).IsHermitian := by
  rw [Matrix.isMoorePenroseInverse_iff_reflexive_leastSquares_minNorm,
    isReflexiveInverse_dualQuatNaturalGinv_iff, isLeastSquaresInverse_dualQuatNaturalGinv_iff,
    isMinNormInverse_dualQuatNaturalGinv_iff]; tauto

/-! ### 4. Full column rank `{1,2,4}`-inverse and separation witnesses -/

/-- When `dualQuatRank A = n`, `A.quatDualFst.divRingRank = n`,
`A.quatDualFst.quatPinv * A.quatDualFst = 1`, and `dualQuatNaturalGinv A * A = 1`, so
`dualQuatNaturalGinv A` is a `{1,2,4}`-dual quaternion generalized inverse of `A`. -/
theorem dualQuatNaturalGinv_of_dualQuatRank_eq_cols {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]} (h : dualQuatRank A = n) :
    A.quatDualFst.divRingRank = n ∧ A.quatDualFst.quatPinv * A.quatDualFst = 1 ∧
      dualQuatNaturalGinv A * A = 1 ∧ A.IsReflexiveInverse (dualQuatNaturalGinv A) ∧
      A.IsMinNormInverse (dualQuatNaturalGinv A) := by
  have hrank : A.quatDualFst.divRingRank = n := by rwa [← dualQuatRank_eq_divRingRank_quatDualFst]
  have hPA : A.quatDualFst.quatPinv * A.quatDualFst = 1 :=
    Matrix.quatPinv_mul_self_of_divRingRank_eq (by simpa using hrank)
  have hsub : (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) - A.quatDualFst.quatPinv * A.quatDualFst = 0 := by
    rw [hPA, sub_self]
  refine ⟨hrank, hPA, ?_, ?_, ?_⟩
  · rw [dualQuatNaturalGinv_mul_eq, hPA, sub_self, Matrix.mul_zero, Matrix.quatDualMk_one_zero]
  · rw [isReflexiveInverse_dualQuatNaturalGinv_iff, hsub, Matrix.mul_zero]
  · rw [isMinNormInverse_dualQuatNaturalGinv_iff, hsub, Matrix.mul_zero, Matrix.mul_zero]
    exact ⟨rfl, Matrix.isHermitian_zero⟩

/-- Concrete `2 × 1` full-column-rank witness `A = [1; ε]`: `dualQuatRank A = 1` and
`dualQuatNaturalGinv A` satisfies `{1,2,4}`, while `A * dualQuatNaturalGinv A` is not Hermitian
(whereas `Aᴴ = [1, ε]` is the genuine `{1,2,3,4}` Moore–Penrose inverse of `A`). -/
theorem exists_fin_two_one_dualQuatRank_eq_cols_not_isHermitian :
    ∃ A : Matrix (Fin 2) (Fin 1) ℍ[ℝ[ε]],
      A 0 0 = 1 ∧ A 1 0 = dualMk 0 1 ∧ dualQuatRank A = 1 ∧ dualQuatNaturalGinv A * A = 1 ∧
      A.IsReflexiveInverse (dualQuatNaturalGinv A) ∧ A.IsMinNormInverse (dualQuatNaturalGinv A) ∧
      ¬ (A * dualQuatNaturalGinv A).IsHermitian ∧
      ¬ A.IsMoorePenroseInverse (dualQuatNaturalGinv A) ∧ A.IsMoorePenroseInverse Aᴴ := by
  let A₀ : Matrix (Fin 2) (Fin 1) ℍ[ℝ] := Matrix.of fun r _ ↦ if r = 0 then 1 else 0
  let A₁ : Matrix (Fin 2) (Fin 1) ℍ[ℝ] := Matrix.of fun r _ ↦ if r = 0 then 0 else 1
  let P : Matrix (Fin 1) (Fin 2) ℍ[ℝ] := Matrix.of fun _ c ↦ if c = 0 then 1 else 0
  let A : Matrix (Fin 2) (Fin 1) ℍ[ℝ[ε]] := Matrix.quatDualMk A₀ A₁
  have hA00 : A 0 0 = 1 := by dsimp only [A]; rw [quatDualMk_apply_eq_dualMk]; simp [A₀, A₁]
  have hA10 : A 1 0 = dualMk 0 1 := by
    dsimp only [A]; rw [quatDualMk_apply_eq_dualMk]; simp [A₀, A₁]
  have hrank : dualQuatRank A = 1 := by
    rw [dualQuatRank_eq_cols_iff]; intro x hx; funext i; rw [Fin.eq_zero i, Pi.zero_apply]
    simpa [Matrix.mulVec, dotProduct, hA00] using congrFun hx 0
  obtain ⟨_, _, hXA, hrefl, hmin⟩ := dualQuatNaturalGinv_of_dualQuatRank_eq_cols hrank
  have hP : A.quatDualFst.quatPinv = P := by
    rw [Matrix.quatDualFst_quatDualMk, Matrix.quatPinv_eq_iff_isMoorePenroseInverse,
      Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Matrix.ext fun r c ↦ ?_; rw [Fin.eq_zero c]; fin_cases r <;>
        simp [A₀, P, Matrix.mul_apply]
    · refine Matrix.ext fun r c ↦ ?_; rw [Fin.eq_zero r]; fin_cases c <;>
        simp [A₀, P, Matrix.mul_apply]
    · rw [Matrix.IsHermitian]; refine Matrix.ext fun r c ↦ ?_; fin_cases r <;> fin_cases c <;>
        simp [A₀, P, Matrix.mul_apply, Matrix.conjTranspose_apply]
    · rw [Matrix.IsHermitian]; refine Matrix.ext fun r c ↦ ?_; rw [Fin.eq_zero r, Fin.eq_zero c]
      simp [A₀, P, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hnotH : ¬ (A * dualQuatNaturalGinv A).IsHermitian := by
    rw [isHermitian_mul_dualQuatNaturalGinv_iff_isHermitian, hP]; intro hH
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℍ[ℝ] ↦ M 1 0) hH.eq
    simp [A, A₀, A₁, P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hentry
  have hHA : Aᴴ * A = 1 := by
    refine Matrix.ext_quatDual ?_ ?_
    · rw [Matrix.quatDualFst_mul, Matrix.quatDualFst_conjTranspose, Matrix.quatDualFst_quatDualMk,
        Matrix.quatDualFst_one]; refine Matrix.ext fun r c ↦ ?_; rw [Fin.eq_zero r, Fin.eq_zero c]
      simp [A₀, Matrix.mul_apply, Matrix.conjTranspose_apply]
    · rw [Matrix.quatDualSnd_mul, Matrix.quatDualFst_conjTranspose,
        Matrix.quatDualSnd_conjTranspose, Matrix.quatDualFst_quatDualMk,
        Matrix.quatDualSnd_quatDualMk, Matrix.quatDualSnd_one]
      refine Matrix.ext fun r c ↦ ?_; rw [Fin.eq_zero r, Fin.eq_zero c]
      simp [A₀, A₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hMP_AH : A.IsMoorePenroseInverse Aᴴ := Matrix.isMoorePenroseInverse_iff.mpr
    ⟨by rw [Matrix.mul_assoc, hHA, Matrix.mul_one], by rw [hHA, Matrix.one_mul],
     Matrix.isHermitian_mul_conjTranspose_self _, by rw [hHA]; exact Matrix.isHermitian_one⟩
  exact ⟨A, hA00, hA10, hrank, hXA, hrefl, hmin, hnotH,
    fun hMP ↦ hnotH hMP.isHermitian_mul_left, hMP_AH⟩

/-- Concrete `2 × 2` singular noncommutative witness (`i * j ≠ j * i`, `dualQuatRank A = 1`,
`¬ IsUnit A`) for which `dualQuatNaturalGinv A` is the `{1,2,3,4}` Moore–Penrose inverse of `A`. -/
theorem exists_fin_two_noncomm_singular_moorePenrose :
    ∃ A : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]],
      A.quatDualFst 0 0 * A.quatDualSnd 0 0 ≠ A.quatDualSnd 0 0 * A.quatDualFst 0 0 ∧
      dualQuatRank A = 1 ∧ ¬ IsUnit A ∧ A.IsMoorePenroseInverse (dualQuatNaturalGinv A) := by
  let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩; let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let A₀ : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal ![qi, 0]
  let A₁ : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal ![qj, 0]
  let P : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal ![-qi, 0]
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]] := Matrix.quatDualMk A₀ A₁
  have hqi_mul : qi * -qi = 1 := by ext <;> norm_num [qi]
  have hneg_qi_mul : -qi * qi = 1 := by ext <;> norm_num [qi]
  have hnoncomm : A.quatDualFst 0 0 * A.quatDualSnd 0 0 ≠
      A.quatDualSnd 0 0 * A.quatDualFst 0 0 := by
    rw [Matrix.quatDualFst_quatDualMk, Matrix.quatDualSnd_quatDualMk]
    intro h; have hk := congrArg QuaternionAlgebra.imK h; norm_num [A₀, A₁, qi, qj] at hk
  have hnotUnit : ¬ IsUnit A := by
    rw [isUnit_quatDual_iff_isUnit_quatDualFst, Matrix.quatDualFst_quatDualMk]; rintro ⟨u, hu⟩
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℍ[ℝ] ↦ M 1 1) u.val_inv
    rw [hu] at h11; simp [A₀, Matrix.mul_apply, Fin.sum_univ_two] at h11
  have hrank : dualQuatRank A = 1 := by
    have hle : dualQuatRank A ≤ 2 := by simpa using dualQuatRank_le_min A
    have hne2 : dualQuatRank A ≠ 2 := mt (isUnit_quatDual_iff_dualQuatRank_eq A).mpr hnotUnit
    have hne0 : dualQuatRank A ≠ 0 := by
      rw [dualQuatRank_eq_divRingRank_quatDualFst, ne_eq, Matrix.divRingRank_eq_zero_iff,
        Matrix.quatDualFst_quatDualMk]; intro h0
      have hi := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℍ[ℝ] ↦ (M 0 0).imI) h0
      norm_num [A₀, qi] at hi
    omega
  have hAP : A₀ * P = Matrix.diagonal ![1, 0] := by
    simp [A₀, P, Matrix.diagonal_mul_diagonal, hqi_mul]
  have hPA : P * A₀ = Matrix.diagonal ![1, 0] := by
    simp [A₀, P, Matrix.diagonal_mul_diagonal, hneg_qi_mul]
  have hP : A₀.quatPinv = P := by
    rw [Matrix.quatPinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    have hH : (Matrix.diagonal ![(1 : ℍ[ℝ]), 0]).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
      refine congrArg Matrix.diagonal (funext fun i ↦ ?_); fin_cases i <;> simp
    exact ⟨by rw [hAP]; simp [A₀, Matrix.diagonal_mul_diagonal],
      by rw [hPA]; simp [P, Matrix.diagonal_mul_diagonal], hAP ▸ hH, hPA ▸ hH⟩
  have hMP : A.IsMoorePenroseInverse (dualQuatNaturalGinv A) := by
    rw [isMoorePenroseInverse_dualQuatNaturalGinv_iff]
    simp only [A, Matrix.quatDualFst_quatDualMk, Matrix.quatDualSnd_quatDualMk, hP, hAP, hPA]
    have hproj1 : (1 - Matrix.diagonal ![(1 : ℍ[ℝ]), 0]) * A₁ = 0 := by
      refine Matrix.ext fun r c ↦ ?_; fin_cases r <;> fin_cases c <;> simp [A₁]
    have hproj2 : A₁ * (1 - Matrix.diagonal ![(1 : ℍ[ℝ]), 0]) = 0 := by
      refine Matrix.ext fun r c ↦ ?_; fin_cases r <;> fin_cases c <;> simp [A₁]
    rw [hproj1, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_assoc, hproj2, Matrix.mul_zero]
    exact ⟨rfl, Matrix.isHermitian_zero, Matrix.isHermitian_zero⟩
  exact ⟨A, hnoncomm, hrank, hnotUnit, hMP⟩

/-! ### 5. DQSVD formula and existence-uniqueness criterion for `A^\dagger` -/

private theorem rectDiagonal_quatDual_penrose_pair {p q r : ℕ} (a b : Fin r → ℝ[ε])
    (hid : ∀ i : Fin r, a i * b i * a i = a i) :
    Matrix.rectDiagonal p q (fun i ↦ (a i : ℍ[ℝ[ε]])) *
        Matrix.rectDiagonal q p (fun i ↦ (b i : ℍ[ℝ[ε]])) *
        Matrix.rectDiagonal p q (fun i ↦ (a i : ℍ[ℝ[ε]])) =
      Matrix.rectDiagonal p q (fun i ↦ (a i : ℍ[ℝ[ε]])) ∧
    (Matrix.rectDiagonal p q (fun i ↦ (a i : ℍ[ℝ[ε]])) *
      Matrix.rectDiagonal q p (fun i ↦ (b i : ℍ[ℝ[ε]]))).IsHermitian := by
  refine ⟨?_, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_; rw [Matrix.mul_assoc, Matrix.rectDiagonal_mul_apply]
    by_cases hi : (i : ℕ) < q ∧ (i : ℕ) < r
    · rw [dite_eq_left hi, Matrix.rectDiagonal_mul_apply, dite_eq_left ⟨i.2, hi.2⟩]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [Matrix.rectDiagonal_apply_same p q _ i j hij hi.2,
          ← mul_assoc, ← Quaternion.coe_mul, ← Quaternion.coe_mul, hid]
      · rw [Matrix.rectDiagonal_apply_ne p q _ hij, mul_zero, mul_zero]
    · rw [dite_eq_right hi, Matrix.rectDiagonal_def, Matrix.of_apply,
        dite_eq_right (fun h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r ↦ hi ⟨h.1 ▸ j.2, h.2⟩)]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.rectDiagonal_quatDual_conjTranspose,
      Matrix.rectDiagonal_quatDual_conjTranspose]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.rectDiagonal_mul_apply, Matrix.rectDiagonal_mul_apply]
    by_cases hi : (i : ℕ) < q ∧ (i : ℕ) < r
    · rw [dite_eq_left hi, dite_eq_left hi]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [Matrix.rectDiagonal_apply_same q p _ ⟨i, hi.1⟩ j hij hi.2,
          Matrix.rectDiagonal_apply_same q p _ ⟨i, hi.1⟩ j hij hi.2,
          ← Quaternion.coe_mul, ← Quaternion.coe_mul, mul_comm]
      · rw [Matrix.rectDiagonal_apply_ne q p _ hij,
          Matrix.rectDiagonal_apply_ne q p _ hij, mul_zero, mul_zero]
    · rw [dite_eq_right hi, dite_eq_right hi]

/-- Rectangular diagonal Moore–Penrose characterization over `ℍ[ℝ[ε]]`:
`Matrix.rectDiagonal n m (fun i ↦ ((Ring.inverse (σ i) : ℝ[ε]) : ℍ[ℝ[ε]]))` is the Moore–Penrose
inverse of `Matrix.rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ[ε]]))` iff every nonzero `σ i` is
appreciable. -/
theorem isMoorePenroseInverse_rectDiagonal_quatDual_iff {m n : ℕ} (σ : Fin (min m n) → ℝ[ε]) :
    (Matrix.rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ[ε]]))).IsMoorePenroseInverse
        (Matrix.rectDiagonal n m (fun i ↦ ((Ring.inverse (σ i) : ℝ[ε]) : ℍ[ℝ[ε]]))) ↔
      ∀ i : Fin (min m n), σ i ≠ 0 → DualNumber.IsAppreciable (σ i) := by
  let D : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]] := Matrix.rectDiagonal m n fun i ↦ (σ i : ℍ[ℝ[ε]])
  let σ_inv : Fin (min m n) → ℝ[ε] := fun i ↦ Ring.inverse (σ i)
  let G : Matrix (Fin n) (Fin m) ℍ[ℝ[ε]] := Matrix.rectDiagonal n m fun i ↦ (σ_inv i : ℍ[ℝ[ε]])
  change D.IsMoorePenroseInverse G ↔ _
  refine ⟨fun h i hσ_ne ↦ ?_, fun happ ↦ ?_⟩
  · by_contra hnot_app
    have hfst0 : (σ i).fst = 0 := by simpa [DualNumber.isAppreciable_iff] using hnot_app
    let im : Fin m := ⟨i.1, (Nat.lt_min.mp i.2).1⟩; let jn : Fin n := ⟨i.1, (Nat.lt_min.mp i.2).2⟩
    have h1 := congrArg (fun M : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]] ↦ M im jn) h.1
    have hDGD : (D * G * D) im jn = (σ i : ℍ[ℝ[ε]]) * G jn im * (σ i : ℍ[ℝ[ε]]) := by
      dsimp only [D]; rw [Matrix.mul_assoc, Matrix.rectDiagonal_mul_apply, dite_eq_left ⟨jn.2, i.2⟩,
        Matrix.mul_rectDiagonal_apply, dite_eq_left ⟨im.2, i.2⟩, ← mul_assoc]
    have hDim : D im jn = (σ i : ℍ[ℝ[ε]]) := Matrix.rectDiagonal_apply_same m n _ im jn rfl i.2
    rw [hDGD, hDim] at h1
    have hst0 : dualSt (σ i : ℍ[ℝ[ε]]) = 0 := by
      rw [dualSt_coe_dualNumber, hfst0, Quaternion.coe_zero]
    have hinf := congrArg (fun q ↦ (dualInf q).re) h1
    rw [dualInf_mul, dualSt_mul, hst0, zero_mul, zero_mul, mul_zero, add_zero,
      Quaternion.re_zero, dualInf_coe_dualNumber, Quaternion.re_coe] at hinf
    exact hσ_ne (TrivSqZeroExt.ext hfst0 hinf.symm)
  · have h1 : ∀ i : Fin (min m n), σ i * σ_inv i * σ i = σ i := fun i ↦ by
      by_cases h0 : σ i = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [DualNumber.mul_ringInverse_of_isAppreciable (happ i h0), one_mul]
    have h2 : ∀ i : Fin (min m n), σ_inv i * σ i * σ_inv i = σ_inv i := fun i ↦ by
      by_cases h0 : σ i = 0
      · dsimp only [σ_inv]; rw [h0, Ring.inverse_zero, zero_mul, zero_mul]
      · rw [DualNumber.ringInverse_mul_of_isAppreciable (happ i h0), one_mul]
    obtain ⟨ha, hb⟩ := rectDiagonal_quatDual_penrose_pair (p := m) (q := n) σ σ_inv h1
    obtain ⟨hc, hd⟩ := rectDiagonal_quatDual_penrose_pair (p := n) (q := m) σ_inv σ h2
    exact Matrix.isMoorePenroseInverse_iff.mpr ⟨ha, hc, hb, hd⟩

/-- **DQSVD formula for the dual quaternion Moore–Penrose generalized inverse**: if
`A = U * Matrix.rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ[ε]])) * Vᴴ` with `U` and `V` unitary and all
nonzero singular values `σ i` appreciable, then
`G = V * Matrix.rectDiagonal n m (fun i ↦ ((Ring.inverse (σ i) : ℝ[ε]) : ℍ[ℝ[ε]])) * Uᴴ` is the
unique `{1,2,3,4}` Moore–Penrose generalized inverse of `A`. -/
theorem isMoorePenroseInverse_of_dqsvd_isAppreciable {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]}
    {U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} {V : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]}
    {σ : Fin (min m n) → ℝ[ε]}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
    (hV : V ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]))
    (hA : A = U * Matrix.rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ[ε]])) * Vᴴ)
    (hσ : ∀ i : Fin (min m n), σ i ≠ 0 → DualNumber.IsAppreciable (σ i)) :
    A.IsMoorePenroseInverse
        (V * Matrix.rectDiagonal n m (fun i ↦ ((Ring.inverse (σ i) : ℝ[ε]) : ℍ[ℝ[ε]])) * Uᴴ) ∧
      ∀ H : Matrix (Fin n) (Fin m) ℍ[ℝ[ε]],
        A.IsMoorePenroseInverse H ↔
          H = V * Matrix.rectDiagonal n m
            (fun i ↦ ((Ring.inverse (σ i) : ℝ[ε]) : ℍ[ℝ[ε]])) * Uᴴ := by
  have hG : A.IsMoorePenroseInverse
      (V * Matrix.rectDiagonal n m (fun i ↦ ((Ring.inverse (σ i) : ℝ[ε]) : ℍ[ℝ[ε]])) * Uᴴ) := by
    rw [hA]
    exact ((isMoorePenroseInverse_rectDiagonal_quatDual_iff σ).mpr hσ).unitary_mul_mul_conjTranspose
      hU hV
  exact ⟨hG, fun H ↦ ⟨fun hH ↦ hH.eq_of_starRing hG, fun h ↦ h ▸ hG⟩⟩

/-- Existence and uniqueness characterization of the dual quaternion Moore–Penrose generalized
inverse: `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]` admits a unique `{1,2,3,4}` Moore–Penrose generalized
inverse iff every nonzero singular value of `A` is appreciable. -/
theorem existsUnique_isMoorePenroseInverse_dualQuat_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    (∃! G : Matrix (Fin n) (Fin m) ℍ[ℝ[ε]], A.IsMoorePenroseInverse G) ↔
      ∀ i : Fin (min m n),
        A.dualQuatSingularValue i ≠ 0 → DualNumber.IsAppreciable (A.dualQuatSingularValue i) := by
  rw [← Matrix.exists_isMoorePenroseInverse_quatDual_iff]
  exact ⟨fun ⟨G, hG, _⟩ ↦ ⟨G, hG⟩, fun ⟨G, hG⟩ ↦ ⟨G, hG, fun H hH ↦ hH.eq_of_starRing hG⟩⟩

end Papers.arxiv_2203_03161

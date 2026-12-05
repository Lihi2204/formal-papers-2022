module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Joshua Cooper, Erin Hanna, and Hays Whitlatch, "Positive-Definite Matrices over Finite Fields",
arXiv:2202.04012 (v1), https://arxiv.org/abs/2202.04012. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2202_04012.CholeskyPosDef

/-!
# Counterexamples to Classical Positive-Definite Properties over Finite Definite Fields

This module formalizes all counterexamples showing that seven classical properties of Hermitian
positive-definite matrices fail in general over finite definite fields (`ZMod 2`, `ZMod 3`, and
`ZMod 7`):

1. Eigenvalues of a positive-definite matrix need not be positive, and conversely a symmetric
   matrix whose eigenvalues are all positive need not be positive definite.
2. Over any finite definite field and in dimension $n \ge 3$, the quadratic form
   $x \mapsto x^T A x$ associated with any positive-definite matrix $A$ is isotropic.
3. Non-leading principal submatrices of a positive-definite matrix need not be positive definite.
4. The inverse $A^{-1}$ of a positive-definite matrix need not be positive definite.
5. The sum $A + B$ of two positive-definite matrices need not be positive definite.
6. The triple products $A B A$ and $B A B$ of positive-definite matrices need not be positive
   definite.
7. The Hadamard product $A \odot B$ of positive-definite matrices need not be positive definite,
   and their bilinear Frobenius inner product need not be positive.

## Main declarations

- Counterexample matrices over `ZMod 2`, `ZMod 3`, and `ZMod 7`:
  `Matrix.eigCounterexampleZMod7`, `Matrix.eigCounterexampleZMod3`,
  `Matrix.posEigNotPosDefZMod7`, `Matrix.submatrixCounterexampleZMod3`,
  `Matrix.submatrixCounterexampleZMod2`, `Matrix.invCounterexampleZMod2`,
  `Matrix.abaCounterexampleAZMod7`, `Matrix.abaCounterexampleBZMod7`,
  `Matrix.abaCounterexampleAZMod2`, `Matrix.abaCounterexampleBZMod2`,
  `Matrix.hadamardCounterexampleAZMod7`, `Matrix.hadamardCounterexampleBZMod7`,
  `Matrix.hadamardCounterexampleAZMod2`, `Matrix.frobeniusCounterexampleAZMod2`.
- Isotropic quadratic forms for positive-definite matrices in dimension $n \ge 3$:
  `Matrix.IsFieldPosDef.exists_ne_zero_dotProduct_mulVec_eq_zero`.
- Headline summary of all seven counterexamples:
  `Matrix.finite_definite_classical_counterexamples`.

## Source correspondence

Formalizes Section 3 (Theorem 6, items 1–7, countering Theorem 5) of Cooper, Hanna,
and Whitlatch, *Positive-Definite Matrices over Finite Fields* (`arXiv:2202.04012v1`, L373–531):

- Item 1 (eigenvalues, L380–395): `Matrix.eigCounterexampleZMod7`,
  `Matrix.eigCounterexampleZMod7_isFieldPosDef`, `Matrix.hasEigenvalue_eigCounterexampleZMod7_iff`,
  `Matrix.not_isPositive_of_hasEigenvalue_eigCounterexampleZMod7`, `Matrix.eigCounterexampleZMod3`,
  `Matrix.eigCounterexampleZMod3_isFieldPosDef`, `Matrix.eigCounterexampleZMod3_charpoly`,
  `Matrix.hasEigenvalue_eigCounterexampleZMod3_iff`,
  `Matrix.eigCounterexampleZMod3_hasEigenvalue_two_and_not_isPositive`,
  `Matrix.posEigNotPosDefZMod7`, `Matrix.posEigNotPosDefZMod7_isSymm`,
  `Matrix.hasEigenvalue_posEigNotPosDefZMod7_iff`,
  `Matrix.isPositive_of_hasEigenvalue_posEigNotPosDefZMod7`,
  `Matrix.not_isFieldPosDef_posEigNotPosDefZMod7`.
- Item 2 (isotropic quadratic forms, L396):
  `Matrix.IsFieldPosDef.exists_ne_zero_dotProduct_mulVec_eq_zero`.
- Item 3 (principal submatrices, L397–414): `Matrix.submatrixCounterexampleZMod3`,
  `Matrix.submatrixCounterexampleZMod3_isFieldPosDef`,
  `Matrix.submatrixCounterexampleZMod3_submatrix_succ`,
  `Matrix.not_isFieldPosDef_submatrixCounterexampleZMod3_submatrix_succ`,
  `Matrix.submatrixCounterexampleZMod2`, `Matrix.submatrixCounterexampleZMod2_isFieldPosDef`,
  `Matrix.submatrixCounterexampleZMod2_submatrix_succ`,
  `Matrix.not_isFieldPosDef_submatrixCounterexampleZMod2_submatrix_succ`.
- Item 4 (matrix inverse, L416–440): `Matrix.submatrixCounterexampleZMod3_inv`,
  `Matrix.not_isFieldPosDef_submatrixCounterexampleZMod3_inv`,
  `Matrix.invCounterexampleZMod2`, `Matrix.invCounterexampleZMod2_isFieldPosDef`,
  `Matrix.invCounterexampleZMod2_inv`, `Matrix.not_isFieldPosDef_invCounterexampleZMod2_inv`.
- Item 5 (matrix sum, L443–457): `Matrix.sumCounterexample_zmod2`.
- Item 6 (products $ABA$ and $BAB$, L458–489): `Matrix.abaCounterexampleAZMod7`,
  `Matrix.abaCounterexampleBZMod7`, `Matrix.abaCounterexampleAZMod7_isFieldPosDef`,
  `Matrix.abaCounterexampleBZMod7_isFieldPosDef`, `Matrix.abaCounterexampleZMod7_mul`,
  `Matrix.not_isFieldPosDef_abaCounterexampleZMod7_mul`,
  `Matrix.not_isFieldPosDef_babCounterexampleZMod7_mul`, `Matrix.abaCounterexampleAZMod2`,
  `Matrix.abaCounterexampleBZMod2`, `Matrix.abaCounterexampleAZMod2_isFieldPosDef`,
  `Matrix.abaCounterexampleBZMod2_isFieldPosDef`, `Matrix.abaCounterexampleZMod2_mul`,
  `Matrix.not_isFieldPosDef_abaCounterexampleZMod2_mul`.
- Item 7 (Hadamard and Frobenius products, L490–529): `Matrix.hadamardCounterexampleAZMod7`,
  `Matrix.hadamardCounterexampleBZMod7`, `Matrix.hadamardCounterexampleAZMod7_isFieldPosDef`,
  `Matrix.hadamardCounterexampleBZMod7_isFieldPosDef`,
  `Matrix.hadamardCounterexampleZMod7_hadamard`, `Matrix.hadamardCounterexampleZMod7_hadamard_det`,
  `Matrix.not_isFieldPosDef_hadamardCounterexampleZMod7_hadamard`,
  `Matrix.hadamardCounterexampleZMod7_frobeniusInner`,
  `Matrix.not_isPositive_hadamardCounterexampleZMod7_frobeniusInner`,
  `Matrix.hadamardCounterexampleAZMod2`, `Matrix.hadamardCounterexampleAZMod2_isFieldPosDef`,
  `Matrix.hadamardCounterexampleZMod2_hadamard`,
  `Matrix.not_isFieldPosDef_hadamardCounterexampleZMod2_hadamard`,
  `Matrix.frobeniusCounterexampleAZMod2`, `Matrix.frobeniusCounterexampleAZMod2_isFieldPosDef`,
  `Matrix.frobeniusCounterexampleZMod2_frobeniusInner`,
  `Matrix.not_isPositive_frobeniusCounterexampleZMod2_frobeniusInner`.
- Headline summary (Theorem 6, L373–375): `Matrix.finite_definite_classical_counterexamples`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2202_04012

namespace Matrix

open _root_.Matrix

/-! ### Private helpers for finite-field positivity, minors, and eigenvalues -/

section Helpers

private lemma isPositive_zmod_seven_iff (x : ZMod 7) :
    Field.IsPositive x ↔ x = 1 ∨ x = 2 ∨ x = 4 := by
  rw [Field.isPositive_iff]
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    fin_cases μ
    · exact absurd rfl hμ
    all_goals decide
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩

private lemma isFieldPosDef_fin2_of_det {F : Type*} [Field F] [Field.IsDefinite F]
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A.IsSymm) (h0 : Field.IsPositive (A 0 0))
    (hdet : Field.IsPositive A.det) : IsFieldPosDef A := by
  refine isFieldPosDef_of_one_le_leadingPrincipalMinor_isPositive hA fun k hk1 hk2 ↦ ?_
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · rw [leadingPrincipalMinor_one]
    exact h0
  · rw [leadingPrincipalMinor_self]
    exact hdet

private lemma isFieldPosDef_fin3_of_minors {F : Type*} [Field F] [Field.IsDefinite F]
    {A : Matrix (Fin 3) (Fin 3) F} (hA : A.IsSymm) (h1 : A 0 0 = 1)
    (h2 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1) (hdet : A.det = 1) : IsFieldPosDef A := by
  refine isFieldPosDef_of_one_le_leadingPrincipalMinor_isPositive hA fun k hk1 hk3 ↦ ?_
  have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl
  · rw [leadingPrincipalMinor_one, show A ⟨0, _⟩ ⟨0, _⟩ = A 0 0 from rfl, h1]
    exact Field.isPositive_one
  · rw [leadingPrincipalMinor_def, det_fin_two]
    change Field.IsPositive (A 0 0 * A 1 1 - A 0 1 * A 1 0)
    rw [h2]
    exact Field.isPositive_one
  · rw [leadingPrincipalMinor_self, hdet]
    exact Field.isPositive_one

private lemma not_isFieldPosDef_of_not_isPositive_zero_zero
    {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (h0 : ¬Field.IsPositive (A 0 0)) : ¬IsFieldPosDef A := by
  intro hA
  have hmin := hA.leadingPrincipalMinor_isPositive 1 (Nat.succ_le_succ (Nat.zero_le n))
  rw [leadingPrincipalMinor_one] at hmin
  exact h0 hmin

private lemma not_isFieldPosDef_of_zero_zero
    {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (h0 : A 0 0 = 0) : ¬IsFieldPosDef A :=
  not_isFieldPosDef_of_not_isPositive_zero_zero (by rw [h0]; exact Field.not_isPositive_zero)

private lemma not_isFieldPosDef_of_not_isPositive_det
    {n : ℕ} {F : Type*} [Field F] [Field.IsDefinite F]
    {A : Matrix (Fin n) (Fin n) F}
    (hdet : ¬Field.IsPositive A.det) : ¬IsFieldPosDef A :=
  fun hA ↦ hdet hA.det_isPositive

private lemma hasEigenvalue_toLin'_iff {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix (Fin n) (Fin n) R) (μ : R) :
    Module.End.HasEigenvalue (toLin' A) μ ↔ (diagonal (fun _ ↦ μ) - A).det = 0 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin', Polynomial.IsRoot.def,
    eval_charpoly, scalar_apply]

private lemma hasEigenvalue_fin2_iff {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix (Fin 2) (Fin 2) R) (μ : R) :
    Module.End.HasEigenvalue (toLin' A) μ ↔
      (μ - A 0 0) * (μ - A 1 1) - A 0 1 * A 1 0 = 0 := by
  rw [hasEigenvalue_toLin'_iff, det_fin_two]
  simp

end Helpers

/-! ### 1. Eigenvalue counterexamples -/

section Eigenvalues

/-- The `2 × 2` symmetric matrix `[[2, 4], [4, 2]]` over `𝔽₇`, which is positive definite yet has
only non-positive eigenvalues `5` and `6`. -/
def eigCounterexampleZMod7 : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 | 1, 1 => 2 | _, _ => 4

/-- The matrix `eigCounterexampleZMod7` is positive definite over `𝔽₇` (both leading principal
minors equal `2 = 3²`). -/
theorem eigCounterexampleZMod7_isFieldPosDef : IsFieldPosDef eigCounterexampleZMod7 :=
  isFieldPosDef_fin2_of_det (by decide) Field.isPositive_two_zmod_seven
    (by rw [isPositive_zmod_seven_iff]; decide)

/-- The eigenvalues of `eigCounterexampleZMod7` over `𝔽₇` are `5` and `6`. -/
theorem hasEigenvalue_eigCounterexampleZMod7_iff (μ : ZMod 7) :
    Module.End.HasEigenvalue (toLin' eigCounterexampleZMod7) μ ↔ μ = 5 ∨ μ = 6 := by
  rw [hasEigenvalue_fin2_iff]
  change (μ - 2) * (μ - 2) - 4 * 4 = 0 ↔ μ = 5 ∨ μ = 6
  have hfac : (μ - 2) * (μ - 2) - 4 * 4 = (μ - 5) * (μ - 6) := by
    have h7 : (7 : ZMod 7) = 0 := by decide
    calc
      (μ - 2) * (μ - 2) - 4 * 4 = (μ - 5) * (μ - 6) + 7 * (μ - 6) := by ring
      _ = (μ - 5) * (μ - 6) := by rw [h7, zero_mul, add_zero]
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- No eigenvalue of the positive-definite matrix `eigCounterexampleZMod7` is positive in `𝔽₇`. -/
theorem not_isPositive_of_hasEigenvalue_eigCounterexampleZMod7 (μ : ZMod 7)
    (hμ : Module.End.HasEigenvalue (toLin' eigCounterexampleZMod7) μ) :
    ¬Field.IsPositive μ := by
  rw [isPositive_zmod_seven_iff]
  rcases (hasEigenvalue_eigCounterexampleZMod7_iff μ).mp hμ with rfl | rfl <;> decide

/-- The `3 × 3` symmetric matrix `[[1, 0, 2], [0, 1, 1], [2, 1, 0]]` over `𝔽₃`, which is positive
definite yet has eigenvalues `1` (multiplicity `1`) and `2` (multiplicity `2`). -/
def eigCounterexampleZMod3 : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 1 | 1, 2 | 2, 1 => 1
    | 0, 2 | 2, 0 => 2
    | _, _ => 0

/-- The matrix `eigCounterexampleZMod3` is positive definite over `𝔽₃` (all three leading principal
minors equal `1`). -/
theorem eigCounterexampleZMod3_isFieldPosDef : IsFieldPosDef eigCounterexampleZMod3 :=
  isFieldPosDef_fin3_of_minors (by decide) rfl (by decide) (by decide)

/-- The characteristic polynomial of `eigCounterexampleZMod3` over `𝔽₃` factors as
`(X - 1) * (X - 2) ^ 2`, witnessing eigenvalues `1, 2, 2` with algebraic multiplicity. -/
theorem eigCounterexampleZMod3_charpoly :
    eigCounterexampleZMod3.charpoly = (Polynomial.X - 1) * (Polynomial.X - 2) ^ 2 := by
  have h2 : (2 : ZMod 3) = -1 := by decide
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    rw [← Polynomial.C_ofNat, show (3 : ZMod 3) = 0 by decide, map_zero]
  rw [charpoly, det_fin_three]
  simp only [charmatrix_apply_eq, charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1)]
  dsimp only [eigCounterexampleZMod3, of_apply]
  rw [← Polynomial.C_ofNat (n := 2), h2]
  simp only [map_zero, map_one, map_neg]
  rw [← sub_eq_zero]
  trans -(3 : (ZMod 3)[X]) * ((Polynomial.X : (ZMod 3)[X]) ^ 2 - 1)
  · ring
  · rw [h3, neg_zero, zero_mul]

/-- The eigenvalues of `eigCounterexampleZMod3` over `𝔽₃` are `1` and `2`. -/
theorem hasEigenvalue_eigCounterexampleZMod3_iff (μ : ZMod 3) :
    Module.End.HasEigenvalue (toLin' eigCounterexampleZMod3) μ ↔ μ = 1 ∨ μ = 2 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin',
    eigCounterexampleZMod3_charpoly, Polynomial.IsRoot.def]
  simp [sub_eq_zero]

/-- For the positive-definite matrix `eigCounterexampleZMod3` over `𝔽₃`, `2` is an eigenvalue that
is not positive in `𝔽₃`. -/
theorem eigCounterexampleZMod3_hasEigenvalue_two_and_not_isPositive :
    Module.End.HasEigenvalue (toLin' eigCounterexampleZMod3) 2 ∧
      ¬Field.IsPositive (2 : ZMod 3) :=
  ⟨(hasEigenvalue_eigCounterexampleZMod3_iff 2).mpr (Or.inr rfl),
   Field.not_isPositive_two_zmod_three⟩

/-- The `2 × 2` symmetric matrix `[[6, 6], [6, 4]]` over `𝔽₇`, whose eigenvalues `1` and `2` are
all positive in `𝔽₇`, yet which fails to be positive definite. -/
def posEigNotPosDefZMod7 : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  Matrix.of fun i j ↦ match i, j with | 1, 1 => 4 | _, _ => 6

/-- The matrix `posEigNotPosDefZMod7` is symmetric. -/
theorem posEigNotPosDefZMod7_isSymm : posEigNotPosDefZMod7.IsSymm := by decide

/-- The eigenvalues of `posEigNotPosDefZMod7` over `𝔽₇` are `1` and `2`. -/
theorem hasEigenvalue_posEigNotPosDefZMod7_iff (μ : ZMod 7) :
    Module.End.HasEigenvalue (toLin' posEigNotPosDefZMod7) μ ↔ μ = 1 ∨ μ = 2 := by
  rw [hasEigenvalue_fin2_iff]
  change (μ - 6) * (μ - 4) - 6 * 6 = 0 ↔ μ = 1 ∨ μ = 2
  have hfac : (μ - 6) * (μ - 4) - 6 * 6 = (μ - 1) * (μ - 2) := by
    have h7 : (7 : ZMod 7) = 0 := by decide
    calc
      (μ - 6) * (μ - 4) - 6 * 6 = (μ - 1) * (μ - 2) - 7 * (μ + 2) := by ring
      _ = (μ - 1) * (μ - 2) := by rw [h7, zero_mul, sub_zero]
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Every eigenvalue of `posEigNotPosDefZMod7` is positive in `𝔽₇`. -/
theorem isPositive_of_hasEigenvalue_posEigNotPosDefZMod7 (μ : ZMod 7)
    (hμ : Module.End.HasEigenvalue (toLin' posEigNotPosDefZMod7) μ) :
    Field.IsPositive μ := by
  rcases (hasEigenvalue_posEigNotPosDefZMod7_iff μ).mp hμ with rfl | rfl
  · exact Field.isPositive_one
  · exact Field.isPositive_two_zmod_seven

/-- Despite being symmetric and having only positive eigenvalues, `posEigNotPosDefZMod7` is not
positive definite over `𝔽₇` because its first leading principal minor `6` is not positive. -/
theorem not_isFieldPosDef_posEigNotPosDefZMod7 : ¬IsFieldPosDef posEigNotPosDefZMod7 :=
  not_isFieldPosDef_of_not_isPositive_zero_zero (by rw [isPositive_zmod_seven_iff]; decide)

end Eigenvalues

/-! ### 2. Isotropic quadratic forms -/

section IsotropicForm

/-- Over any finite definite field `F` and for any `n ≥ 3`, the quadratic form `x ↦ x ⬝ᵥ (A *ᵥ x)`
associated with any positive-definite matrix `A ∈ M_n(F)` is isotropic: there exists a nonzero
vector `x ∈ F^n` such that `x ⬝ᵥ (A *ᵥ x) = 0` (and hence `x ⬝ᵥ (A *ᵥ x)` is not positive). -/
theorem IsFieldPosDef.exists_ne_zero_dotProduct_mulVec_eq_zero
    {F : Type*} [Field F] [Finite F] [Field.IsDefinite F]
    {n : ℕ} (hn : 3 ≤ n) {A : Matrix (Fin n) (Fin n) F} (hA : IsFieldPosDef A) :
    ∃ x : Fin n → F, x ≠ 0 ∧ x ⬝ᵥ (A *ᵥ x) = 0 ∧ ¬Field.IsPositive (x ⬝ᵥ (A *ᵥ x)) := by
  obtain ⟨L, hL⟩ := hA.hasCholesky
  have hLt : IsUnit Lᵀ := by
    rw [isUnit_transpose]
    exact hL.isUnit_factor
  have hLt_det : IsUnit Lᵀ.det := (isUnit_iff_isUnit_det Lᵀ).mp hLt
  obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_ne_zero_dotProduct_mulVec_eq_zero hn (1 : Matrix _ _ F)
  rw [one_mulVec] at hy0
  let x : Fin n → F := (Lᵀ)⁻¹ *ᵥ y
  have hx : Lᵀ *ᵥ x = y := by
    rw [mulVec_mulVec, mul_nonsing_inv Lᵀ hLt_det, one_mulVec]
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, mulVec_zero] at hx
    exact hy_ne hx.symm
  have hquad : x ⬝ᵥ (A *ᵥ x) = 0 := by
    rw [hL.eq_mul_transpose, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hx, hy0]
  exact ⟨x, hx_ne, hquad, by rw [hquad]; exact Field.not_isPositive_zero⟩

end IsotropicForm

/-! ### 3. Principal submatrix counterexamples -/

section PrincipalSubmatrices

/-- The `3 × 3` symmetric matrix `[[1, 2, 0], [2, 2, 0], [0, 0, 1]]` over `𝔽₃`, which is positive
definite yet has neither all principal submatrices nor its inverse positive definite. -/
def submatrixCounterexampleZMod3 : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 2, 2 => 1
    | 0, 1 | 1, 0 | 1, 1 => 2
    | _, _ => 0

/-- The matrix `submatrixCounterexampleZMod3` is positive definite over `𝔽₃` (all three leading
principal minors equal `1`). -/
theorem submatrixCounterexampleZMod3_isFieldPosDef : IsFieldPosDef submatrixCounterexampleZMod3 :=
  isFieldPosDef_fin3_of_minors (by decide) rfl (by decide) (by decide)

/-- Deleting the first row and column of `submatrixCounterexampleZMod3` yields the `2 × 2`
principal submatrix `[[2, 0], [0, 1]]`. -/
theorem submatrixCounterexampleZMod3_submatrix_succ :
    submatrixCounterexampleZMod3.submatrix Fin.succ Fin.succ =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 1, 1 => 1 | _, _ => 0 := by
  decide

/-- The trailing `2 × 2` principal submatrix of `submatrixCounterexampleZMod3` is not positive
definite over `𝔽₃` because its determinant `2` is not positive in `𝔽₃`. -/
theorem not_isFieldPosDef_submatrixCounterexampleZMod3_submatrix_succ :
    ¬IsFieldPosDef (submatrixCounterexampleZMod3.submatrix Fin.succ Fin.succ) :=
  not_isFieldPosDef_of_not_isPositive_det
    (by rw [show (submatrixCounterexampleZMod3.submatrix Fin.succ Fin.succ).det = 2 by decide]
        exact Field.not_isPositive_two_zmod_three)

/-- The `3 × 3` symmetric matrix `[[1, 1, 0], [1, 0, 0], [0, 0, 1]]` over `𝔽₂`, which is positive
definite yet has a singular trailing `2 × 2` principal submatrix. -/
def submatrixCounterexampleZMod2 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 | 0, 1 | 1, 0 | 2, 2 => 1 | _, _ => 0

/-- The matrix `submatrixCounterexampleZMod2` is positive definite over `𝔽₂` (all three leading
principal minors equal `1`). -/
theorem submatrixCounterexampleZMod2_isFieldPosDef : IsFieldPosDef submatrixCounterexampleZMod2 :=
  isFieldPosDef_fin3_of_minors (by decide) rfl (by decide) (by decide)

/-- Deleting the first row and column of `submatrixCounterexampleZMod2` yields the `2 × 2`
principal submatrix `[[0, 0], [0, 1]]`. -/
theorem submatrixCounterexampleZMod2_submatrix_succ :
    submatrixCounterexampleZMod2.submatrix Fin.succ Fin.succ =
      Matrix.of fun i j ↦ match i, j with | 1, 1 => 1 | _, _ => 0 := by
  decide

/-- The trailing `2 × 2` principal submatrix of `submatrixCounterexampleZMod2` is not positive
definite over `𝔽₂`. -/
theorem not_isFieldPosDef_submatrixCounterexampleZMod2_submatrix_succ :
    ¬IsFieldPosDef (submatrixCounterexampleZMod2.submatrix Fin.succ Fin.succ) :=
  not_isFieldPosDef_of_zero_zero rfl

end PrincipalSubmatrices

/-! ### 4. Matrix inverse counterexamples -/

section MatrixInverse

/-- Over `𝔽₃`, the inverse of `submatrixCounterexampleZMod3` equals
`[[2, 1, 0], [1, 1, 0], [0, 0, 1]]`. -/
theorem submatrixCounterexampleZMod3_inv :
    submatrixCounterexampleZMod3⁻¹ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 2
        | 0, 1 | 1, 0 | 1, 1 | 2, 2 => 1
        | _, _ => 0 :=
  inv_eq_right_inv (by decide)

/-- Over `𝔽₃`, the inverse of the positive-definite matrix `submatrixCounterexampleZMod3` is not
positive definite because its first leading principal minor `2` is not positive in `𝔽₃`. -/
theorem not_isFieldPosDef_submatrixCounterexampleZMod3_inv :
    ¬IsFieldPosDef submatrixCounterexampleZMod3⁻¹ :=
  not_isFieldPosDef_of_not_isPositive_zero_zero
    (by rw [submatrixCounterexampleZMod3_inv]; exact Field.not_isPositive_two_zmod_three)

/-- The `3 × 3` symmetric matrix `[[1, 1, 1], [1, 0, 0], [1, 0, 1]]` over `𝔽₂`, which is positive
definite yet whose inverse is not positive definite. -/
def invCounterexampleZMod2 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ match i, j with | 0, _ | 1, 0 | 2, 0 | 2, 2 => 1 | _, _ => 0

/-- The matrix `invCounterexampleZMod2` is positive definite over `𝔽₂` (all three leading principal
minors equal `1`). -/
theorem invCounterexampleZMod2_isFieldPosDef : IsFieldPosDef invCounterexampleZMod2 :=
  isFieldPosDef_fin3_of_minors (by decide) rfl (by decide) (by decide)

/-- Over `𝔽₂`, the inverse of `invCounterexampleZMod2` equals
`[[0, 1, 0], [1, 0, 1], [0, 1, 1]]`. -/
theorem invCounterexampleZMod2_inv :
    invCounterexampleZMod2⁻¹ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 2 => 1
        | _, _ => 0 :=
  inv_eq_right_inv (by decide)

/-- Over `𝔽₂`, the inverse of the positive-definite matrix `invCounterexampleZMod2` is not positive
definite because its first leading principal minor is `0`. -/
theorem not_isFieldPosDef_invCounterexampleZMod2_inv :
    ¬IsFieldPosDef invCounterexampleZMod2⁻¹ :=
  not_isFieldPosDef_of_zero_zero (by rw [invCounterexampleZMod2_inv]; rfl)

end MatrixInverse

/-! ### 5. Matrix sum counterexample -/

section MatrixSum

/-- Over `𝔽₂`, the `3 × 3` identity matrix is positive definite, yet its sum with itself equals the
zero matrix and is therefore not positive definite. -/
theorem sumCounterexample_zmod2 :
    IsFieldPosDef (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) ∧
      ((1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) + 1) = 0 ∧
      ¬IsFieldPosDef ((1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) + 1) := by
  have hsum : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) + 1 = 0 := by decide
  refine ⟨isFieldPosDef_one, hsum, ?_⟩
  rw [hsum]
  exact not_isFieldPosDef_zero (by decide)

end MatrixSum

/-! ### 6. Triple-product (`A * B * A` and `B * A * B`) counterexamples -/

section TripleProduct

/-- First `2 × 2` positive-definite matrix `[[2, 1], [1, 5]]` over `𝔽₇` for the `ABA`
counterexample. -/
def abaCounterexampleAZMod7 : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 1, 1 => 5 | _, _ => 1

/-- Second `2 × 2` positive-definite matrix `[[4, 3], [3, 6]]` over `𝔽₇` for the `ABA`
counterexample. -/
def abaCounterexampleBZMod7 : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 4 | 1, 1 => 6 | _, _ => 3

/-- The matrix `abaCounterexampleAZMod7` is positive definite over `𝔽₇`. -/
theorem abaCounterexampleAZMod7_isFieldPosDef : IsFieldPosDef abaCounterexampleAZMod7 :=
  isFieldPosDef_fin2_of_det (by decide) Field.isPositive_two_zmod_seven
    (by rw [isPositive_zmod_seven_iff]; decide)

/-- The matrix `abaCounterexampleBZMod7` is positive definite over `𝔽₇`. -/
theorem abaCounterexampleBZMod7_isFieldPosDef : IsFieldPosDef abaCounterexampleBZMod7 :=
  isFieldPosDef_fin2_of_det (by decide) (by rw [isPositive_zmod_seven_iff]; decide)
    (by rw [isPositive_zmod_seven_iff]; decide)

/-- Over `𝔽₇`, the product `abaCounterexampleAZMod7 * abaCounterexampleBZMod7 *
abaCounterexampleAZMod7` equals `[[6, 1], [1, 2]]`. -/
theorem abaCounterexampleZMod7_mul :
    abaCounterexampleAZMod7 * abaCounterexampleBZMod7 * abaCounterexampleAZMod7 =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 6 | 1, 1 => 2 | _, _ => 1 := by
  decide

/-- Over `𝔽₇`, `abaCounterexampleAZMod7 * abaCounterexampleBZMod7 * abaCounterexampleAZMod7` is not
positive definite because its first leading principal minor `6` is not positive in `𝔽₇`. -/
theorem not_isFieldPosDef_abaCounterexampleZMod7_mul :
    ¬IsFieldPosDef (abaCounterexampleAZMod7 * abaCounterexampleBZMod7 * abaCounterexampleAZMod7) :=
  not_isFieldPosDef_of_not_isPositive_zero_zero (by rw [isPositive_zmod_seven_iff]; decide)

/-- Over `𝔽₇`, the reverse triple product `abaCounterexampleBZMod7 * abaCounterexampleAZMod7 *
abaCounterexampleBZMod7` is also not positive definite. -/
theorem not_isFieldPosDef_babCounterexampleZMod7_mul :
    ¬IsFieldPosDef (abaCounterexampleBZMod7 * abaCounterexampleAZMod7 * abaCounterexampleBZMod7) :=
  not_isFieldPosDef_of_not_isPositive_zero_zero (by rw [isPositive_zmod_seven_iff]; decide)

/-- First `3 × 3` positive-definite matrix `[[1, 0, 1], [0, 1, 0], [1, 0, 0]]` over `𝔽₂` for the
`ABA` and Frobenius counterexamples. -/
def abaCounterexampleAZMod2 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 | 0, 2 | 1, 1 | 2, 0 => 1 | _, _ => 0

/-- Second `3 × 3` positive-definite matrix `[[1, 0, 1], [0, 1, 1], [1, 1, 1]]` over `𝔽₂` for the
`ABA` and Hadamard counterexamples. -/
def abaCounterexampleBZMod2 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 | 1, 0 => 0 | _, _ => 1

/-- The matrix `abaCounterexampleAZMod2` is positive definite over `𝔽₂`. -/
theorem abaCounterexampleAZMod2_isFieldPosDef : IsFieldPosDef abaCounterexampleAZMod2 :=
  isFieldPosDef_fin3_of_minors (by decide) rfl (by decide) (by decide)

/-- The matrix `abaCounterexampleBZMod2` is positive definite over `𝔽₂`. -/
theorem abaCounterexampleBZMod2_isFieldPosDef : IsFieldPosDef abaCounterexampleBZMod2 :=
  isFieldPosDef_fin3_of_minors (by decide) rfl (by decide) (by decide)

/-- Over `𝔽₂`, `abaCounterexampleAZMod2 * abaCounterexampleBZMod2 * abaCounterexampleAZMod2` equals
`[[0, 1, 0], [1, 1, 0], [0, 0, 1]]`. -/
theorem abaCounterexampleZMod2_mul :
    abaCounterexampleAZMod2 * abaCounterexampleBZMod2 * abaCounterexampleAZMod2 =
      Matrix.of fun i j ↦ match i, j with | 0, 1 | 1, 0 | 1, 1 | 2, 2 => 1 | _, _ => 0 := by
  decide

/-- Over `𝔽₂`, `abaCounterexampleAZMod2 * abaCounterexampleBZMod2 * abaCounterexampleAZMod2` is not
positive definite because its first leading principal minor is `0`. -/
theorem not_isFieldPosDef_abaCounterexampleZMod2_mul :
    ¬IsFieldPosDef (abaCounterexampleAZMod2 * abaCounterexampleBZMod2 * abaCounterexampleAZMod2) :=
  not_isFieldPosDef_of_zero_zero (by decide)

end TripleProduct

/-! ### 7. Hadamard product and Frobenius inner product counterexamples -/

section HadamardAndFrobenius

/-- First `2 × 2` positive-definite matrix `[[1, 4], [4, 3]]` over `𝔽₇` for the Hadamard and
Frobenius counterexample. -/
def hadamardCounterexampleAZMod7 : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => 3 | _, _ => 4

/-- Second `2 × 2` positive-definite matrix `[[2, 2], [2, 3]]` over `𝔽₇` for the Hadamard and
Frobenius counterexample. -/
def hadamardCounterexampleBZMod7 : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  Matrix.of fun i j ↦ match i, j with | 1, 1 => 3 | _, _ => 2

/-- The matrix `hadamardCounterexampleAZMod7` is positive definite over `𝔽₇`. -/
theorem hadamardCounterexampleAZMod7_isFieldPosDef : IsFieldPosDef hadamardCounterexampleAZMod7 :=
  isFieldPosDef_fin2_of_det (by decide) Field.isPositive_one
    (by rw [isPositive_zmod_seven_iff]; decide)

/-- The matrix `hadamardCounterexampleBZMod7` is positive definite over `𝔽₇`. -/
theorem hadamardCounterexampleBZMod7_isFieldPosDef : IsFieldPosDef hadamardCounterexampleBZMod7 :=
  isFieldPosDef_fin2_of_det (by decide) Field.isPositive_two_zmod_seven
    (by rw [isPositive_zmod_seven_iff]; decide)

/-- Over `𝔽₇`, the Hadamard product `hadamardCounterexampleAZMod7 ⊙ hadamardCounterexampleBZMod7`
equals `[[2, 1], [1, 2]]`. -/
theorem hadamardCounterexampleZMod7_hadamard :
    hadamardCounterexampleAZMod7 ⊙ hadamardCounterexampleBZMod7 =
      Matrix.of fun i j ↦ match i, j with | 0, 0 | 1, 1 => 2 | _, _ => 1 := by
  decide

/-- Over `𝔽₇`, the Hadamard product `hadamardCounterexampleAZMod7 ⊙ hadamardCounterexampleBZMod7`
has determinant `3`. -/
theorem hadamardCounterexampleZMod7_hadamard_det :
    (hadamardCounterexampleAZMod7 ⊙ hadamardCounterexampleBZMod7).det = 3 := by decide

/-- Over `𝔽₇`, `hadamardCounterexampleAZMod7 ⊙ hadamardCounterexampleBZMod7` is not positive
definite because its determinant `3` is not positive in `𝔽₇`. -/
theorem not_isFieldPosDef_hadamardCounterexampleZMod7_hadamard :
    ¬IsFieldPosDef (hadamardCounterexampleAZMod7 ⊙ hadamardCounterexampleBZMod7) :=
  not_isFieldPosDef_of_not_isPositive_det
    (by rw [hadamardCounterexampleZMod7_hadamard_det, isPositive_zmod_seven_iff]; decide)

/-- Over `𝔽₇`, the Frobenius inner product of `hadamardCounterexampleAZMod7` and
`hadamardCounterexampleBZMod7` equals `6`. -/
theorem hadamardCounterexampleZMod7_frobeniusInner :
    frobeniusInner hadamardCounterexampleAZMod7 hadamardCounterexampleBZMod7 = 6 := by
  rw [frobeniusInner_def]
  decide

/-- Over `𝔽₇`, the Frobenius inner product of `hadamardCounterexampleAZMod7` and
`hadamardCounterexampleBZMod7` is not positive. -/
theorem not_isPositive_hadamardCounterexampleZMod7_frobeniusInner :
    ¬Field.IsPositive
      (frobeniusInner hadamardCounterexampleAZMod7 hadamardCounterexampleBZMod7) := by
  rw [hadamardCounterexampleZMod7_frobeniusInner, isPositive_zmod_seven_iff]
  decide

/-- The `3 × 3` positive-definite matrix `[[1, 1, 0], [1, 0, 1], [0, 1, 0]]` over `𝔽₂` for the
characteristic-2 Hadamard product counterexample. -/
def hadamardCounterexampleAZMod2 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 1 => 1 | _, _ => 0

/-- The matrix `hadamardCounterexampleAZMod2` is positive definite over `𝔽₂`. -/
theorem hadamardCounterexampleAZMod2_isFieldPosDef : IsFieldPosDef hadamardCounterexampleAZMod2 :=
  isFieldPosDef_fin3_of_minors (by decide) rfl (by decide) (by decide)

/-- Over `𝔽₂`, the Hadamard product `hadamardCounterexampleAZMod2 ⊙ abaCounterexampleBZMod2` equals
`[[1, 0, 0], [0, 0, 1], [0, 1, 0]]`. -/
theorem hadamardCounterexampleZMod2_hadamard :
    hadamardCounterexampleAZMod2 ⊙ abaCounterexampleBZMod2 =
      Matrix.of fun i j ↦ match i, j with | 0, 0 | 1, 2 | 2, 1 => 1 | _, _ => 0 := by
  decide

/-- Over `𝔽₂`, `hadamardCounterexampleAZMod2 ⊙ abaCounterexampleBZMod2` is not positive definite
because its second leading principal minor vanishes. -/
theorem not_isFieldPosDef_hadamardCounterexampleZMod2_hadamard :
    ¬IsFieldPosDef (hadamardCounterexampleAZMod2 ⊙ abaCounterexampleBZMod2) := by
  intro hpd
  have hmin := hpd.leadingPrincipalMinor_isPositive 2 (by decide)
  have hzero :
      leadingPrincipalMinor (hadamardCounterexampleAZMod2 ⊙ abaCounterexampleBZMod2) 2
        (by decide) = 0 := by
    rw [leadingPrincipalMinor_def, det_fin_two]
    decide
  rw [hzero] at hmin
  exact Field.not_isPositive_zero hmin

/-- The `3 × 3` positive-definite matrix `[[1, 0, 0], [0, 1, 1], [0, 1, 0]]` over `𝔽₂` for the
characteristic-2 Frobenius inner product counterexample. -/
def frobeniusCounterexampleAZMod2 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 | 1, 1 | 1, 2 | 2, 1 => 1 | _, _ => 0

/-- The matrix `frobeniusCounterexampleAZMod2` is positive definite over `𝔽₂`. -/
theorem frobeniusCounterexampleAZMod2_isFieldPosDef :
    IsFieldPosDef frobeniusCounterexampleAZMod2 :=
  isFieldPosDef_fin3_of_minors (by decide) rfl (by decide) (by decide)

/-- Over `𝔽₂`, the Frobenius inner product of `frobeniusCounterexampleAZMod2` and
`abaCounterexampleAZMod2` equals `0`. -/
theorem frobeniusCounterexampleZMod2_frobeniusInner :
    frobeniusInner frobeniusCounterexampleAZMod2 abaCounterexampleAZMod2 = 0 := by
  rw [frobeniusInner_def]
  decide

/-- Over `𝔽₂`, the Frobenius inner product of the positive-definite matrices
`frobeniusCounterexampleAZMod2` and `abaCounterexampleAZMod2` is not positive. -/
theorem not_isPositive_frobeniusCounterexampleZMod2_frobeniusInner :
    ¬Field.IsPositive
      (frobeniusInner frobeniusCounterexampleAZMod2 abaCounterexampleAZMod2) := by
  rw [frobeniusCounterexampleZMod2_frobeniusInner]
  exact Field.not_isPositive_zero

end HadamardAndFrobenius

/-! ### 8. Summary theorem: failure of the seven classical positive-definite properties -/

section Summary

/-- None of the seven classical properties of Hermitian positive-definite matrices holds in general
over finite definite fields (`𝔽₂`, `𝔽₃`, and `𝔽₇`):
1. A positive-definite matrix can fail to have positive eigenvalues (and a symmetric matrix with
   all eigenvalues positive can fail to be positive definite).
2. A positive-definite matrix in dimension `n ≥ 3` over a finite definite field admits a nonzero
   isotropic vector `x` with `x ⬝ᵥ (A *ᵥ x) = 0`.
3. A positive-definite matrix can have a non-positive-definite principal submatrix.
4. The inverse of a positive-definite matrix need not be positive definite.
5. The sum of two positive-definite matrices need not be positive definite.
6. The triple products `A * B * A` and `B * A * B` of positive-definite matrices need not be
   positive definite.
7. The Hadamard product `A ⊙ B` of positive-definite matrices need not be positive definite, and
   their Frobenius inner product need not be positive. -/
theorem finite_definite_classical_counterexamples :
    ((∃ A : Matrix (Fin 2) (Fin 2) (ZMod 7),
        IsFieldPosDef A ∧ (∃ μ, Module.End.HasEigenvalue (toLin' A) μ) ∧
          ∀ μ, Module.End.HasEigenvalue (toLin' A) μ → ¬Field.IsPositive μ) ∧
      ∃ B : Matrix (Fin 2) (Fin 2) (ZMod 7),
        B.IsSymm ∧ (∃ μ, Module.End.HasEigenvalue (toLin' B) μ) ∧
          (∀ μ, Module.End.HasEigenvalue (toLin' B) μ → Field.IsPositive μ) ∧
          ¬IsFieldPosDef B) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) (ZMod 3),
      IsFieldPosDef A ∧
        ∃ x : Fin 3 → ZMod 3, x ≠ 0 ∧ x ⬝ᵥ (A *ᵥ x) = 0 ∧ ¬Field.IsPositive (x ⬝ᵥ (A *ᵥ x))) ∧
    (∃ (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) (f : Fin 2 → Fin 3),
      StrictMono f ∧ IsFieldPosDef A ∧ ¬IsFieldPosDef (A.submatrix f f)) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) (ZMod 3), IsFieldPosDef A ∧ ¬IsFieldPosDef A⁻¹) ∧
    (∃ A B : Matrix (Fin 3) (Fin 3) (ZMod 2),
      IsFieldPosDef A ∧ IsFieldPosDef B ∧ ¬IsFieldPosDef (A + B)) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) (ZMod 7),
      IsFieldPosDef A ∧ IsFieldPosDef B ∧
        ¬IsFieldPosDef (A * B * A) ∧ ¬IsFieldPosDef (B * A * B)) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) (ZMod 7),
      IsFieldPosDef A ∧ IsFieldPosDef B ∧
        ¬IsFieldPosDef (A ⊙ B) ∧ ¬Field.IsPositive (frobeniusInner A B)) :=
  ⟨⟨⟨eigCounterexampleZMod7, eigCounterexampleZMod7_isFieldPosDef,
      ⟨5, (hasEigenvalue_eigCounterexampleZMod7_iff 5).mpr (Or.inl rfl)⟩,
      not_isPositive_of_hasEigenvalue_eigCounterexampleZMod7⟩,
    ⟨posEigNotPosDefZMod7, posEigNotPosDefZMod7_isSymm,
      ⟨1, (hasEigenvalue_posEigNotPosDefZMod7_iff 1).mpr (Or.inl rfl)⟩,
      isPositive_of_hasEigenvalue_posEigNotPosDefZMod7,
      not_isFieldPosDef_posEigNotPosDefZMod7⟩⟩,
   ⟨1, isFieldPosDef_one,
    isFieldPosDef_one.exists_ne_zero_dotProduct_mulVec_eq_zero (by decide)⟩,
   ⟨submatrixCounterexampleZMod3, Fin.succ, Fin.strictMono_succ,
    submatrixCounterexampleZMod3_isFieldPosDef,
    not_isFieldPosDef_submatrixCounterexampleZMod3_submatrix_succ⟩,
   ⟨submatrixCounterexampleZMod3, submatrixCounterexampleZMod3_isFieldPosDef,
    not_isFieldPosDef_submatrixCounterexampleZMod3_inv⟩,
   ⟨1, 1, sumCounterexample_zmod2.1, sumCounterexample_zmod2.1, sumCounterexample_zmod2.2.2⟩,
   ⟨abaCounterexampleAZMod7, abaCounterexampleBZMod7,
    abaCounterexampleAZMod7_isFieldPosDef, abaCounterexampleBZMod7_isFieldPosDef,
    not_isFieldPosDef_abaCounterexampleZMod7_mul,
    not_isFieldPosDef_babCounterexampleZMod7_mul⟩,
   ⟨hadamardCounterexampleAZMod7, hadamardCounterexampleBZMod7,
    hadamardCounterexampleAZMod7_isFieldPosDef, hadamardCounterexampleBZMod7_isFieldPosDef,
    not_isFieldPosDef_hadamardCounterexampleZMod7_hadamard,
    not_isPositive_hadamardCounterexampleZMod7_frobeniusInner⟩⟩

end Summary

end Matrix

end Papers.arxiv_2202_04012

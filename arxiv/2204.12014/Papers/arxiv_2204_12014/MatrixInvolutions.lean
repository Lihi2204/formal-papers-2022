module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Bender, Debraj Chakrabarti,
   "Polarization identities", arXiv:2204.12014, https://arxiv.org/abs/2204.12014, DOI:
   https://doi.org/10.1016/j.laa.2023.02.006. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12014.ScharlauInvolutions
public import Papers.arxiv_2204_12014.Semisimplicity

import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# Classification and Noncompactness of Matrix Algebra Involutions

Formalization of Section 2.1 of Chase Bender and Debraj Chakrabarti,
*Polarization identities* (`arXiv:2204.12014`), proved under standard Lean axioms:

* **Canonical `(n, 0)` involutions**: identification of rows `1_{n,0}`, `3_{n,0}`, and
  `6_{n,0}` with `transposeMatrixStarRing ℝ n` and `Matrix.instStarRing`.
* **Proposition 2.2 (`\ref{prop-involution}`)**: `exists_starAlgEquiv_involutionRow`,
  `not_starAlgEquiv_involutionRow_of_ne`, `starAlgEquiv_involutionRow_iff`,
  `existsUnique_starAlgEquiv_involutionRow`, and `exists_involutionRow_starAlgEquiv_unitary`.
* **Proposition 2.1 (`\ref{prop-noncompact}`)**: `starAlgEquiv_conjTranspose_of_isPolarizable`,
  showing that every polarizable involution on `M_n(𝔻)` (`𝔻 ∈ {ℝ, ℂ, ℍ}`) is
  `$*$-isomorphic` to the standard conjugate-transpose involution.

## Formalization Notes

None.
-/

public section

open Set Topology
open scoped Matrix Quaternion

namespace Papers.arxiv_2204_12014

private def saeSymm {A B : Type*} [Add A] [Add B] [Mul A] [Mul B] [SMul ℝ A] [SMul ℝ B]
    {SA : Star A} {SB : Star B} (e : @StarAlgEquiv ℝ A B _ _ _ _ _ _ SA SB) :
    @StarAlgEquiv ℝ B A _ _ _ _ _ _ SB SA :=
  @StarAlgEquiv.symm ℝ A B _ _ _ _ _ _ SA SB e

private def saeTrans {A B C : Type*} [Add A] [Add B] [Add C] [Mul A] [Mul B] [Mul C]
    [SMul ℝ A] [SMul ℝ B] [SMul ℝ C] {SA : Star A} {SB : Star B} {SC : Star C}
    (e₁ : @StarAlgEquiv ℝ A B _ _ _ _ _ _ SA SB)
    (e₂ : @StarAlgEquiv ℝ B C _ _ _ _ _ _ SB SC) :
    @StarAlgEquiv ℝ A C _ _ _ _ _ _ SA SC :=
  @StarAlgEquiv.trans ℝ A B C _ _ _ _ _ _ SA SB _ _ _ SC e₁ e₂

/-! ### 1. Identification of `(n, 0)` rows with standard conjugate-transpose -/

section CanonicalRows

/-- The signature matrix `I_{n,0}` equals the identity matrix `1`. -/
@[simp]
theorem signatureDiag_zero_eq_one (R : Type*) [Ring R] (n : ℕ) :
    Matrix.signatureDiag R n 0 = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.signatureDiag_apply]
  · simp [Matrix.signatureDiag_apply, hij]

/-- Reindexed signature unit `(signatureReindexUnit R hpq).1` equals `1` when `q = 0`. -/
theorem signatureReindexUnit_zero (R : Type*) [Ring R] {p n : ℕ} (hpq : p + 0 = n) :
    (signatureReindexUnit R hpq).1 = 1 := by
  rw [val_signatureReindexUnit, signatureDiag_zero_eq_one]
  ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]

/-- Row `1_{n,0}` acts on `M_n(ℝ)` as matrix transposition. -/
theorem starRing_realOrthogonal_zero {p n : ℕ} (hpq : p + 0 = n) (hle : 0 ≤ p)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    @Star.star _ (InvolutionRow.realOrthogonal p 0 hpq hle).starRing.toStar A = Aᵀ := by
  rw [InvolutionRow.starRing_realOrthogonal, signatureReindexUnit_zero ℝ hpq, one_mul, mul_one]

/-- On `M_n(ℝ)`, `transposeMatrixStarRing ℝ n` agrees entrywise with `Matrix.instStarRing`. -/
theorem transposeMatrixStarRing_real_eq_star (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    @Star.star _ (transposeMatrixStarRing ℝ n).toStar A =
      @Star.star _ (Matrix.instStarRing : StarRing (Matrix (Fin n) (Fin n) ℝ)).toStar A := by
  rw [transposeMatrixStarRing_star, star_matrix_eq_transpose_map]
  ext i j; simp

/-- Row `1_{n,0}` agrees with `Matrix.instStarRing` on `M_n(ℝ)`. -/
theorem starRing_realOrthogonal_zero_eq_star {p n : ℕ} (hpq : p + 0 = n) (hle : 0 ≤ p)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    @Star.star _ (InvolutionRow.realOrthogonal p 0 hpq hle).starRing.toStar A =
      @Star.star _ (Matrix.instStarRing : StarRing (Matrix (Fin n) (Fin n) ℝ)).toStar A :=
  (starRing_realOrthogonal_zero hpq hle A).trans
    ((transposeMatrixStarRing_star ℝ n A).symm.trans (transposeMatrixStarRing_real_eq_star n A))

/-- Row `3_{n,0}` agrees with `Matrix.instStarRing` (`A ↦ Aᴴ`) on `M_n(ℂ)`. -/
theorem starRing_complexUnitary_zero {p n : ℕ} (hpq : p + 0 = n) (hle : 0 ≤ p)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    @Star.star _ (InvolutionRow.complexUnitary p 0 hpq hle).starRing.toStar A =
      @Star.star _ (Matrix.instStarRing : StarRing (Matrix (Fin n) (Fin n) ℂ)).toStar A := by
  rw [InvolutionRow.starRing_complexUnitary, signatureReindexUnit_zero ℂ hpq, one_mul, mul_one]
  rfl

/-- Row `6_{n,0}` agrees with `Matrix.instStarRing` (`A ↦ Aᴴ`) on `M_n(ℍ)`. -/
theorem starRing_quatSymplectic_zero {p n : ℕ} (hpq : p + 0 = n) (hle : 0 ≤ p)
    (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    @Star.star _ (InvolutionRow.quatSymplectic p 0 hpq hle).starRing.toStar A =
      @Star.star _ (Matrix.instStarRing : StarRing (Matrix (Fin n) (Fin n) ℍ[ℝ])).toStar A := by
  rw [InvolutionRow.starRing_quatSymplectic, signatureReindexUnit_zero ℍ[ℝ] hpq,
    one_mul, mul_one]
  rfl

private def starAlgEquivMatrixId (D : Type*) [Ring D] [Algebra ℝ D] {n : ℕ}
    (R₁ R₂ : StarRing (Matrix (Fin n) (Fin n) D))
    (h : ∀ x : Matrix (Fin n) (Fin n) D,
      @Star.star _ R₁.toStar x = @Star.star _ R₂.toStar x) :
    @StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) D) (Matrix (Fin n) (Fin n) D)
      _ _ _ _ _ _ R₁.toStar R₂.toStar :=
  @StarAlgEquiv.ofAlgEquiv ℝ (Matrix (Fin n) (Fin n) D) (Matrix (Fin n) (Fin n) D)
    _ _ _ _ _ R₁.toStar R₂.toStar AlgEquiv.refl h

/-- Explicit `$*$-isomorphism` identifying row `1_{n,0}` with `transposeMatrixStarRing ℝ n`. -/
noncomputable def starAlgEquivRealOrthogonalZeroTranspose {p n : ℕ} (hpq : p + 0 = n)
    (hle : 0 ≤ p) :
    @StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ) _ _ _ _ _ _
      (InvolutionRow.realOrthogonal p 0 hpq hle).starRing.toStar
      (transposeMatrixStarRing ℝ n).toStar :=
  starAlgEquivMatrixId ℝ _ (transposeMatrixStarRing ℝ n) fun A ↦
    (starRing_realOrthogonal_zero hpq hle A).trans (transposeMatrixStarRing_star ℝ n A).symm

/-- Explicit `$*$-isomorphism` identifying row `1_{n,0}` with `Matrix.instStarRing`. -/
noncomputable def starAlgEquivRealOrthogonalZero {p n : ℕ} (hpq : p + 0 = n) (hle : 0 ≤ p) :
    @StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ) _ _ _ _ _ _
      (InvolutionRow.realOrthogonal p 0 hpq hle).starRing.toStar
      (Matrix.instStarRing : StarRing (Matrix (Fin n) (Fin n) ℝ)).toStar :=
  starAlgEquivMatrixId ℝ _ Matrix.instStarRing (starRing_realOrthogonal_zero_eq_star hpq hle)

/-- Explicit `$*$-isomorphism` identifying row `3_{n,0}` with `Matrix.instStarRing`. -/
noncomputable def starAlgEquivComplexUnitaryZero {p n : ℕ} (hpq : p + 0 = n) (hle : 0 ≤ p) :
    @StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) _ _ _ _ _ _
      (InvolutionRow.complexUnitary p 0 hpq hle).starRing.toStar
      (Matrix.instStarRing : StarRing (Matrix (Fin n) (Fin n) ℂ)).toStar :=
  starAlgEquivMatrixId ℂ _ Matrix.instStarRing (starRing_complexUnitary_zero hpq hle)

/-- Explicit `$*$-isomorphism` identifying row `6_{n,0}` with `Matrix.instStarRing`. -/
noncomputable def starAlgEquivQuatSymplecticZero {p n : ℕ} (hpq : p + 0 = n) (hle : 0 ≤ p) :
    @StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ]) (Matrix (Fin n) (Fin n) ℍ[ℝ]) _ _ _ _ _ _
      (InvolutionRow.quatSymplectic p 0 hpq hle).starRing.toStar
      (Matrix.instStarRing : StarRing (Matrix (Fin n) (Fin n) ℍ[ℝ])).toStar :=
  starAlgEquivMatrixId ℍ[ℝ] _ Matrix.instStarRing (starRing_quatSymplectic_zero hpq hle)

/-- Unitary group of row `1_{n,0}` is `O(n) = {A | Aᵀ * A = 1}`. -/
theorem unitaryMem_realOrthogonal_zero {p n : ℕ} (hpq : p + 0 = n) (hle : 0 ≤ p)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (InvolutionRow.realOrthogonal p 0 hpq hle).UnitaryMem A ↔ Aᵀ * A = 1 := by
  simp [InvolutionRow.unitaryMem_realOrthogonal]

/-- Unitary group of row `3_{n,0}` is `U(n) = {A | Aᴴ * A = 1}`. -/
theorem unitaryMem_complexUnitary_zero {p n : ℕ} (hpq : p + 0 = n) (hle : 0 ≤ p)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (InvolutionRow.complexUnitary p 0 hpq hle).UnitaryMem A ↔ Aᴴ * A = 1 := by
  simp [InvolutionRow.unitaryMem_complexUnitary]

/-- Unitary group of row `6_{n,0}` is `Sp(n) = {A | Aᴴ * A = 1}`. -/
theorem unitaryMem_quatSymplectic_zero {p n : ℕ} (hpq : p + 0 = n) (hle : 0 ≤ p)
    (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (InvolutionRow.quatSymplectic p 0 hpq hle).UnitaryMem A ↔ Aᴴ * A = 1 := by
  simp [InvolutionRow.unitaryMem_quatSymplectic]

end CanonicalRows

/-! ### 2. Classification of matrix involutions (`\ref{prop-involution}`) -/

section Classification

private noncomputable def diagImIUnit (n : ℕ) : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ where
  val := Matrix.diagonal fun _ : Fin n ↦ (⟨0, 1, 0, 0⟩ : ℍ[ℝ])
  inv := Matrix.diagonal fun _ : Fin n ↦ -(⟨0, 1, 0, 0⟩ : ℍ[ℝ])
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]; refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;>
      [ (subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; ext <;> simp);
        simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij] ]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]; refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;>
      [ (subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; ext <;> simp);
        simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij] ]

private lemma val_diagImIUnit (n : ℕ) :
    (diagImIUnit n).1 = Matrix.diagonal fun _ : Fin n ↦ (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) := rfl

private lemma conjTranspose_diagImIUnit (n : ℕ) :
    (diagImIUnit n).1ᴴ = -(diagImIUnit n).1 := by
  rw [val_diagImIUnit]; refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Matrix.neg_apply]
    ext <;> simp
  · simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ (Ne.symm hij),
      Matrix.neg_apply, Matrix.diagonal_apply_ne _ hij, star_zero, neg_zero]

private lemma quat_center_unit_eq_real {lam : ℍ[ℝ]ˣ}
    (hlam : (lam : ℍ[ℝ]) ∈ Subalgebra.center ℝ ℍ[ℝ]) :
    ∃ c : ℝˣ, (lam : ℍ[ℝ]) = algebraMap ℝ ℍ[ℝ] c := by
  have _ : Algebra.IsCentral ℝ ℍ[ℝ] :=
    TauCeti.QuaternionAlgebra.isCentral_of_j_sq_ne_zero_or_discr_ne_zero
      (K := ℝ) (a := -1) (b := 0) (c := -1) (Or.inl (by norm_num))
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.center_eq_bot ℝ ℍ[ℝ] ▸ hlam)
  have hc0 : c ≠ 0 := fun h0 ↦ lam.ne_zero (by rw [← hc, h0, map_zero])
  exact ⟨Units.mk0 c hc0, hc.symm⟩

private lemma skewSymm_congr_altBlock {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0) {n : ℕ}
    {U : (Matrix (Fin n) (Fin n) 𝕜)ˣ} (hU : U.1ᵀ = -U.1) :
    ∃ (m : ℕ) (hm : 2 * m = n) (W : (Matrix (Fin n) (Fin n) 𝕜)ˣ),
      W.1 * U.1 * W.1ᵀ = (altBlockReindexUnit 𝕜 hm).1 := by
  obtain ⟨m, hm⟩ := Matrix.even_of_unit_transpose_eq_neg h2 hU
  have hm' : 2 * m = n := by omega
  let e : Fin n ≃ Fin (2 * m) := finCongr hm'.symm
  obtain ⟨W₀, hW₀⟩ := Matrix.exists_unit_mul_reindex_mul_transpose_eq_altBlockMatrix h2 e hU
  have hrmul (X Y : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜) :
      X.reindex e.symm e.symm * Y.reindex e.symm e.symm = (X * Y).reindex e.symm e.symm := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.mul_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    exact e.sum_comp fun l : Fin (2 * m) ↦ X (e i) l * Y l (e j)
  let W : (Matrix (Fin n) (Fin n) 𝕜)ˣ :=
    ⟨W₀.1.reindex e.symm e.symm, W₀⁻¹.1.reindex e.symm e.symm,
      by rw [hrmul, W₀.mul_inv]; ext i j; simp [Matrix.reindex_apply, Matrix.one_apply],
      by rw [hrmul, W₀.inv_mul]; ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]⟩
  refine ⟨m, hm', W, ?_⟩
  have hr := congrArg (Matrix.reindex e.symm e.symm) hW₀
  have h1 : Matrix.reindex e.symm e.symm (W₀.1 * Matrix.reindex e e U.1 * W₀.1ᵀ) =
      W.1 * U.1 * W.1ᵀ := by
    rw [← hrmul, ← hrmul, ← Matrix.transpose_reindex]
    congr 2
  have h2_eq : (Matrix.altBlockMatrix 𝕜 m).reindex e.symm e.symm =
      (altBlockReindexUnit 𝕜 hm').1 := by
    rw [val_altBlockReindexUnit]; ext i j; simp [e, Matrix.reindex_apply]
  exact h1.symm.trans (hr.trans h2_eq)

/-- Row `4` (`complexOrthogonal`) is of the first kind on `M_n(ℂ)`. -/
theorem isFirstKind_complexOrthogonal (n : ℕ) :
    IsFirstKind (InvolutionRow.complexOrthogonal (n := n)).starRing :=
  (isFirstKind_iff _).mpr fun c ↦ (InvolutionRow.starRing_complexOrthogonal (c • 1)).trans
    (by rw [Matrix.transpose_smul, Matrix.transpose_one])

/-- Row `5` (`complexSymplectic`) is of the first kind on `M_n(ℂ)`. -/
theorem isFirstKind_complexSymplectic {n m : ℕ} (hm : 2 * m = n) (hm_pos : 1 ≤ m) :
    IsFirstKind (InvolutionRow.complexSymplectic m hm hm_pos).starRing :=
  (isFirstKind_iff _).mpr fun c ↦ by
    refine (InvolutionRow.starRing_complexSymplectic hm hm_pos (c • 1)).trans ?_
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
    have hJ : (altBlockReindexUnit ℂ hm).1 * (altBlockReindexUnit ℂ hm).1 = -1 := by
      have hinv : (altBlockReindexUnit ℂ hm)⁻¹.1 = -(altBlockReindexUnit ℂ hm).1 := by
        rw [val_inv_altBlockReindexUnit, val_altBlockReindexUnit]
      rw [← neg_neg ((altBlockReindexUnit ℂ hm).1 * (altBlockReindexUnit ℂ hm).1),
        ← Matrix.mul_neg, ← hinv, Units.mul_inv]
    rw [hJ, smul_neg, neg_neg]

/-- Row `3_{p,q}` (`complexUnitary`) is of the second kind on `M_n(ℂ)`. -/
theorem isSecondKind_complexUnitary {n p q : ℕ} (hpq : p + q = n) (hle : q ≤ p) :
    IsSecondKind (InvolutionRow.complexUnitary p q hpq hle).starRing :=
  (isSecondKind_iff _).mpr fun c ↦ by
    refine (InvolutionRow.starRing_complexUnitary hpq hle (c • 1)).trans ?_
    have h1 : (signatureReindexUnit ℂ hpq).1 * (signatureReindexUnit ℂ hpq).1 = 1 := by
      have hinv : (signatureReindexUnit ℂ hpq)⁻¹.1 = (signatureReindexUnit ℂ hpq).1 := by
        rw [val_inv_signatureReindexUnit, val_signatureReindexUnit]
      calc (signatureReindexUnit ℂ hpq).1 * (signatureReindexUnit ℂ hpq).1
          = (signatureReindexUnit ℂ hpq).1 * (signatureReindexUnit ℂ hpq)⁻¹.1 := by rw [hinv]
        _ = 1 := Units.mul_inv _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, h1]

private lemma starRing_realOrthogonal_unit {n p q : ℕ} (hpq : p + q = n) (hle : q ≤ p)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    @Star.star _ (InvolutionRow.realOrthogonal p q hpq hle).starRing.toStar A =
      (signatureReindexUnit ℝ hpq).1 * Aᵀ * (signatureReindexUnit ℝ hpq)⁻¹.1 := by
  rw [InvolutionRow.starRing_realOrthogonal, val_inv_signatureReindexUnit,
    val_signatureReindexUnit]

private lemma starRing_realSymplectic_unit {n m : ℕ} (hm : 2 * m = n) (hm_pos : 1 ≤ m)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    @Star.star _ (InvolutionRow.realSymplectic m hm hm_pos).starRing.toStar A =
      (altBlockReindexUnit ℝ hm).1 * Aᵀ * (altBlockReindexUnit ℝ hm)⁻¹.1 := by
  rw [InvolutionRow.starRing_realSymplectic, val_inv_altBlockReindexUnit, val_altBlockReindexUnit,
    Matrix.mul_neg]

private lemma starRing_complexUnitary_unit {n p q : ℕ} (hpq : p + q = n) (hle : q ≤ p)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    @Star.star _ (InvolutionRow.complexUnitary p q hpq hle).starRing.toStar A =
      (signatureReindexUnit ℂ hpq).1 * Aᴴ * (signatureReindexUnit ℂ hpq)⁻¹.1 := by
  rw [InvolutionRow.starRing_complexUnitary, val_inv_signatureReindexUnit,
    val_signatureReindexUnit]

private lemma starRing_complexOrthogonal_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    @Star.star _ (InvolutionRow.complexOrthogonal (n := n)).starRing.toStar A =
      (1 : (Matrix (Fin n) (Fin n) ℂ)ˣ).1 * Aᵀ * (1 : (Matrix (Fin n) (Fin n) ℂ)ˣ)⁻¹.1 := by
  rw [InvolutionRow.starRing_complexOrthogonal, Units.val_one, one_mul, inv_one,
    Units.val_one, mul_one]

private lemma starRing_complexSymplectic_unit {n m : ℕ} (hm : 2 * m = n) (hm_pos : 1 ≤ m)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    @Star.star _ (InvolutionRow.complexSymplectic m hm hm_pos).starRing.toStar A =
      (altBlockReindexUnit ℂ hm).1 * Aᵀ * (altBlockReindexUnit ℂ hm)⁻¹.1 := by
  rw [InvolutionRow.starRing_complexSymplectic, val_inv_altBlockReindexUnit,
    val_altBlockReindexUnit, Matrix.mul_neg]

private lemma starRing_quatSymplectic_unit {n p q : ℕ} (hpq : p + q = n) (hle : q ≤ p)
    (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    @Star.star _ (InvolutionRow.quatSymplectic p q hpq hle).starRing.toStar A =
      (signatureReindexUnit ℍ[ℝ] hpq).1 * Aᴴ * (signatureReindexUnit ℍ[ℝ] hpq)⁻¹.1 := by
  rw [InvolutionRow.starRing_quatSymplectic, val_inv_signatureReindexUnit,
    val_signatureReindexUnit]

private lemma starRing_quatNonstandard_unit (n : ℕ) (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    @Star.star _ (InvolutionRow.quatNonstandard (n := n)).starRing.toStar A =
      (diagImIUnit n).1 * Aᴴ * (diagImIUnit n)⁻¹.1 :=
  (InvolutionRow.starRing_quatNonstandard A).trans
    ((nonstandardQuatMatrixStarRing_star n A).symm.trans
      (nonstandardQuatMatrixStarRing_eq_unitConj n A))

private lemma base_real_star {n : ℕ} (R : StarRing (Matrix (Fin n) (Fin n) ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    @Star.star (Matrix (Fin n) (Fin n) ℝ) (involutionBaseStar .real R).toStar A = Aᵀ :=
  (congrArg (fun S : StarRing (Matrix (Fin n) (Fin n) ℝ) ↦ @Star.star _ S.toStar A)
    (involutionBaseStar_real R)).trans (transposeMatrixStarRing_star ℝ n A)

private lemma base_complex_first_star {n : ℕ} {R : StarRing (Matrix (Fin n) (Fin n) ℂ)}
    (h1 : IsFirstKind R) (A : Matrix (Fin n) (Fin n) ℂ) :
    @Star.star (Matrix (Fin n) (Fin n) ℂ) (involutionBaseStar .complex R).toStar A = Aᵀ :=
  (congrArg (fun S : StarRing (Matrix (Fin n) (Fin n) ℂ) ↦ @Star.star _ S.toStar A)
    (involutionBaseStar_complex_of_first h1)).trans (transposeMatrixStarRing_star ℂ n A)

private lemma base_complex_second_star {n : ℕ} [NeZero n]
    {R : StarRing (Matrix (Fin n) (Fin n) ℂ)} (h2 : IsSecondKind R)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    @Star.star (Matrix (Fin n) (Fin n) ℂ) (involutionBaseStar .complex R).toStar A = Aᴴ :=
  (congrArg (fun S : StarRing (Matrix (Fin n) (Fin n) ℂ) ↦ @Star.star _ S.toStar A)
    (involutionBaseStar_complex_of_second h2)).trans (Matrix.star_eq_conjTranspose A)

private lemma base_quat_star {n : ℕ} (R : StarRing (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    @Star.star (Matrix (Fin n) (Fin n) ℍ[ℝ]) (involutionBaseStar .quaternion R).toStar A = Aᴴ :=
  (congrArg (fun S : StarRing (Matrix (Fin n) (Fin n) ℍ[ℝ]) ↦ @Star.star _ S.toStar A)
    (involutionBaseStar_quaternion R)).trans (Matrix.star_eq_conjTranspose A)

private lemma real_multCong_iff {n : ℕ} [NeZero n]
    (R₁ R₂ : StarRing (Matrix (Fin n) (Fin n) ℝ)) {U V : (Matrix (Fin n) (Fin n) ℝ)ˣ}
    (hU_sym : U.1ᵀ = U.1 ∨ U.1ᵀ = -U.1)
    (hU : ∀ A, @Star.star _ R₁.toStar A = U.1 * Aᵀ * U⁻¹.1)
    (hV : ∀ A, @Star.star _ R₂.toStar A = V.1 * Aᵀ * V⁻¹.1) :
    Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)
      _ _ _ _ _ _ R₁.toStar R₂.toStar) ↔
      ∃ (lam : ℝˣ) (W : (Matrix (Fin n) (Fin n) ℝ)ˣ),
        V.1 = (lam : ℝ) • (W.1 * U.1 * W.1ᵀ) := by
  have hU_sym' : @Star.star (Matrix (Fin n) (Fin n) ℝ)
      (involutionBaseStar .real R₁).toStar U.1 = U.1 ∨
      @Star.star (Matrix (Fin n) (Fin n) ℝ)
      (involutionBaseStar .real R₁).toStar U.1 = -U.1 := by
    rw [base_real_star]; exact hU_sym
  have hU' : ∀ A : Matrix (Fin n) (Fin n) ℝ, @Star.star _ R₁.toStar A =
      U.1 * (@Star.star (Matrix (Fin n) (Fin n) ℝ)
        (involutionBaseStar .real R₁).toStar A) * U⁻¹.1 := fun A ↦ by
    rw [base_real_star]; exact hU A
  have hV' : ∀ A : Matrix (Fin n) (Fin n) ℝ, @Star.star _ R₂.toStar A =
      V.1 * (@Star.star (Matrix (Fin n) (Fin n) ℝ)
        (involutionBaseStar .real R₂).toStar A) * V⁻¹.1 := fun A ↦ by
    rw [base_real_star]; exact hV A
  have hmc : Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℝ)
      (Matrix (Fin n) (Fin n) ℝ) _ _ _ _ _ _ R₁.toStar R₂.toStar) ↔
      SameComplexKind .real R₁ R₂ ∧ ∃ (lam : ℝˣ) (W : (Matrix (Fin n) (Fin n) ℝ)ˣ),
        (lam : ℝ) ∈ Subalgebra.center ℝ ℝ ∧ V.1 = (lam : ℝ) • (W.1 * U.1 *
          (@Star.star (Matrix (Fin n) (Fin n) ℝ) (involutionBaseStar .real R₁).toStar W.1)) :=
    @starAlgEquiv_iff_multCong .real n _ R₁ R₂ U V hU_sym' hU' hV'
  simp_rw [base_real_star, sameComplexKind_real] at hmc
  exact hmc.trans ⟨fun ⟨_, lam, W, _, hW⟩ ↦ ⟨lam, W, hW⟩, fun ⟨lam, W, hW⟩ ↦
    ⟨trivial, lam, W, Subalgebra.mem_center_iff.mpr fun _ ↦ mul_comm _ _, hW⟩⟩

private lemma complex_first_multCong_iff {n : ℕ} [NeZero n]
    (R₁ R₂ : StarRing (Matrix (Fin n) (Fin n) ℂ))
    (h1 : IsFirstKind R₁) (h2 : IsFirstKind R₂) {U V : (Matrix (Fin n) (Fin n) ℂ)ˣ}
    (hU_sym : U.1ᵀ = U.1 ∨ U.1ᵀ = -U.1)
    (hU : ∀ A, @Star.star _ R₁.toStar A = U.1 * Aᵀ * U⁻¹.1)
    (hV : ∀ A, @Star.star _ R₂.toStar A = V.1 * Aᵀ * V⁻¹.1) :
    Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ)
      _ _ _ _ _ _ R₁.toStar R₂.toStar) ↔
      ∃ (lam : ℂˣ) (W : (Matrix (Fin n) (Fin n) ℂ)ˣ),
        V.1 = (lam : ℂ) • (W.1 * U.1 * W.1ᵀ) := by
  have hU_sym' : @Star.star (Matrix (Fin n) (Fin n) ℂ)
      (involutionBaseStar .complex R₁).toStar U.1 = U.1 ∨
      @Star.star (Matrix (Fin n) (Fin n) ℂ)
      (involutionBaseStar .complex R₁).toStar U.1 = -U.1 := by
    rw [base_complex_first_star h1]; exact hU_sym
  have hU' : ∀ A : Matrix (Fin n) (Fin n) ℂ, @Star.star _ R₁.toStar A =
      U.1 * (@Star.star (Matrix (Fin n) (Fin n) ℂ)
        (involutionBaseStar .complex R₁).toStar A) * U⁻¹.1 := fun A ↦ by
    rw [base_complex_first_star h1]; exact hU A
  have hV' : ∀ A : Matrix (Fin n) (Fin n) ℂ, @Star.star _ R₂.toStar A =
      V.1 * (@Star.star (Matrix (Fin n) (Fin n) ℂ)
        (involutionBaseStar .complex R₂).toStar A) * V⁻¹.1 := fun A ↦ by
    rw [base_complex_first_star h2]; exact hV A
  have hmc : Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℂ)
      (Matrix (Fin n) (Fin n) ℂ) _ _ _ _ _ _ R₁.toStar R₂.toStar) ↔
      SameComplexKind .complex R₁ R₂ ∧ ∃ (lam : ℂˣ) (W : (Matrix (Fin n) (Fin n) ℂ)ˣ),
        (lam : ℂ) ∈ Subalgebra.center ℝ ℂ ∧ V.1 = (lam : ℂ) • (W.1 * U.1 *
          (@Star.star (Matrix (Fin n) (Fin n) ℂ)
            (involutionBaseStar .complex R₁).toStar W.1)) :=
    @starAlgEquiv_iff_multCong .complex n _ R₁ R₂ U V hU_sym' hU' hV'
  simp_rw [base_complex_first_star h1, sameComplexKind_complex] at hmc
  exact hmc.trans ⟨fun ⟨_, lam, W, _, hW⟩ ↦ ⟨lam, W, hW⟩, fun ⟨lam, W, hW⟩ ↦
    ⟨⟨fun _ ↦ h2, fun _ ↦ h1⟩, lam, W,
      Subalgebra.mem_center_iff.mpr fun _ ↦ mul_comm _ _, hW⟩⟩

private lemma complex_second_multCong_iff {n : ℕ} [NeZero n]
    (R₁ R₂ : StarRing (Matrix (Fin n) (Fin n) ℂ))
    (h1 : IsSecondKind R₁) (h2 : IsSecondKind R₂) {U V : (Matrix (Fin n) (Fin n) ℂ)ˣ}
    (hU_sym : U.1ᴴ = U.1 ∨ U.1ᴴ = -U.1)
    (hU : ∀ A, @Star.star _ R₁.toStar A = U.1 * Aᴴ * U⁻¹.1)
    (hV : ∀ A, @Star.star _ R₂.toStar A = V.1 * Aᴴ * V⁻¹.1) :
    Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ)
      _ _ _ _ _ _ R₁.toStar R₂.toStar) ↔
      ∃ (lam : ℂˣ) (W : (Matrix (Fin n) (Fin n) ℂ)ˣ),
        V.1 = (lam : ℂ) • (W.1 * U.1 * W.1ᴴ) := by
  have hU_sym' : @Star.star (Matrix (Fin n) (Fin n) ℂ)
      (involutionBaseStar .complex R₁).toStar U.1 = U.1 ∨
      @Star.star (Matrix (Fin n) (Fin n) ℂ)
      (involutionBaseStar .complex R₁).toStar U.1 = -U.1 := by
    rw [base_complex_second_star h1]; exact hU_sym
  have hU' : ∀ A : Matrix (Fin n) (Fin n) ℂ, @Star.star _ R₁.toStar A =
      U.1 * (@Star.star (Matrix (Fin n) (Fin n) ℂ)
        (involutionBaseStar .complex R₁).toStar A) * U⁻¹.1 := fun A ↦ by
    rw [base_complex_second_star h1]; exact hU A
  have hV' : ∀ A : Matrix (Fin n) (Fin n) ℂ, @Star.star _ R₂.toStar A =
      V.1 * (@Star.star (Matrix (Fin n) (Fin n) ℂ)
        (involutionBaseStar .complex R₂).toStar A) * V⁻¹.1 := fun A ↦ by
    rw [base_complex_second_star h2]; exact hV A
  have hmc : Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℂ)
      (Matrix (Fin n) (Fin n) ℂ) _ _ _ _ _ _ R₁.toStar R₂.toStar) ↔
      SameComplexKind .complex R₁ R₂ ∧ ∃ (lam : ℂˣ) (W : (Matrix (Fin n) (Fin n) ℂ)ˣ),
        (lam : ℂ) ∈ Subalgebra.center ℝ ℂ ∧ V.1 = (lam : ℂ) • (W.1 * U.1 *
          (@Star.star (Matrix (Fin n) (Fin n) ℂ)
            (involutionBaseStar .complex R₁).toStar W.1)) :=
    @starAlgEquiv_iff_multCong .complex n _ R₁ R₂ U V hU_sym' hU' hV'
  simp_rw [base_complex_second_star h1, sameComplexKind_complex] at hmc
  exact hmc.trans ⟨fun ⟨_, lam, W, _, hW⟩ ↦ ⟨lam, W, hW⟩, fun ⟨lam, W, hW⟩ ↦
    ⟨⟨fun h ↦ absurd ⟨h, h1⟩ (not_isFirstKind_and_isSecondKind R₁),
      fun h ↦ absurd ⟨h, h2⟩ (not_isFirstKind_and_isSecondKind R₂)⟩,
      lam, W, Subalgebra.mem_center_iff.mpr fun _ ↦ mul_comm _ _, hW⟩⟩

private lemma quat_multCong_iff {n : ℕ} [NeZero n]
    (R₁ R₂ : StarRing (Matrix (Fin n) (Fin n) ℍ[ℝ])) {U V : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ}
    (hU_sym : U.1ᴴ = U.1 ∨ U.1ᴴ = -U.1)
    (hU : ∀ A, @Star.star _ R₁.toStar A = U.1 * Aᴴ * U⁻¹.1)
    (hV : ∀ A, @Star.star _ R₂.toStar A = V.1 * Aᴴ * V⁻¹.1) :
    Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ]) (Matrix (Fin n) (Fin n) ℍ[ℝ])
      _ _ _ _ _ _ R₁.toStar R₂.toStar) ↔
      ∃ (c : ℝˣ) (W : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ),
        V.1 = (c : ℝ) • (W.1 * U.1 * W.1ᴴ) := by
  have hU_sym' : @Star.star (Matrix (Fin n) (Fin n) ℍ[ℝ])
      (involutionBaseStar .quaternion R₁).toStar U.1 = U.1 ∨
      @Star.star (Matrix (Fin n) (Fin n) ℍ[ℝ])
      (involutionBaseStar .quaternion R₁).toStar U.1 = -U.1 := by
    rw [base_quat_star]; exact hU_sym
  have hU' : ∀ A : Matrix (Fin n) (Fin n) ℍ[ℝ], @Star.star _ R₁.toStar A =
      U.1 * (@Star.star (Matrix (Fin n) (Fin n) ℍ[ℝ])
        (involutionBaseStar .quaternion R₁).toStar A) * U⁻¹.1 := fun A ↦ by
    rw [base_quat_star]; exact hU A
  have hV' : ∀ A : Matrix (Fin n) (Fin n) ℍ[ℝ], @Star.star _ R₂.toStar A =
      V.1 * (@Star.star (Matrix (Fin n) (Fin n) ℍ[ℝ])
        (involutionBaseStar .quaternion R₂).toStar A) * V⁻¹.1 := fun A ↦ by
    rw [base_quat_star]; exact hV A
  have hmc : Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])
      (Matrix (Fin n) (Fin n) ℍ[ℝ]) _ _ _ _ _ _ R₁.toStar R₂.toStar) ↔
      SameComplexKind .quaternion R₁ R₂ ∧ ∃ (lam : ℍ[ℝ]ˣ) (W : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ),
        (lam : ℍ[ℝ]) ∈ Subalgebra.center ℝ ℍ[ℝ] ∧ V.1 = (lam : ℍ[ℝ]) • (W.1 * U.1 *
          (@Star.star (Matrix (Fin n) (Fin n) ℍ[ℝ])
            (involutionBaseStar .quaternion R₁).toStar W.1)) :=
    @starAlgEquiv_iff_multCong .quaternion n _ R₁ R₂ U V hU_sym' hU' hV'
  simp_rw [base_quat_star, sameComplexKind_quaternion] at hmc
  refine hmc.trans ⟨fun ⟨_, lam, W, hlam, hW⟩ ↦ ?_, fun ⟨c, W, hW⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := quat_center_unit_eq_real hlam
    refine ⟨c, W, ?_⟩
    rw [hW, hc]; refine Matrix.ext fun i j ↦ ?_; simp [Algebra.smul_def]
  · refine ⟨trivial, Units.map (algebraMap ℝ ℍ[ℝ]).toMonoidHom c, W,
      Subalgebra.mem_center_iff.mpr fun y ↦ (Algebra.commutes (c : ℝ) y).symm, ?_⟩
    rw [hW]; refine Matrix.ext fun i j ↦ ?_; simp [Algebra.smul_def]

private lemma exists_starAlgEquiv_involutionRow_real {n : ℕ} [NeZero n]
    (R : StarRing (Matrix (Fin n) (Fin n) ℝ))
    (hM : @StarModule ℝ (Matrix (Fin n) (Fin n) ℝ) _ R.toStar _) :
    ∃ r : InvolutionRow n, r.tag = .real ∧
      Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℝ)
        (Matrix (Fin n) (Fin n) r.tag.Carrier) _ _ _ _ _ _ R.toStar r.starRing.toStar) := by
  obtain ⟨U₀, hU_sym, hU_rep⟩ := exists_unit_conj_involution .real R hM
  let U : (Matrix (Fin n) (Fin n) ℝ)ˣ := ⟨U₀.1, U₀⁻¹.1, U₀.mul_inv, U₀.inv_mul⟩
  have hU_sym' : @Star.star (Matrix (Fin n) (Fin n) ℝ)
      (involutionBaseStar .real R).toStar U.1 = U.1 ∨
      @Star.star (Matrix (Fin n) (Fin n) ℝ)
      (involutionBaseStar .real R).toStar U.1 = -U.1 := hU_sym
  have hU_rep' : ∀ A : Matrix (Fin n) (Fin n) ℝ, @Star.star _ R.toStar A =
      U.1 * (@Star.star (Matrix (Fin n) (Fin n) ℝ)
        (involutionBaseStar .real R).toStar A) * U⁻¹.1 := hU_rep
  simp_rw [base_real_star] at hU_sym' hU_rep'
  rcases hU_sym' with hU | hU
  · obtain ⟨p, q, hpq, c, W, hle, hW⟩ :=
      Matrix.exists_signatureDiag_mul_congr_le_real (U := U) hU
    refine ⟨InvolutionRow.realOrthogonal p q hpq hle, rfl, ?_⟩
    refine (real_multCong_iff R (InvolutionRow.realOrthogonal p q hpq hle).starRing
      (Or.inl hU) hU_rep' (starRing_realOrthogonal_unit hpq hle)).mpr ⟨c⁻¹, W, ?_⟩
    rw [val_signatureReindexUnit, hW, smul_smul, Units.val_inv_eq_inv_val,
      inv_mul_cancel₀ c.ne_zero, one_smul]
  · obtain ⟨m, hm, W, hW⟩ := skewSymm_congr_altBlock (by norm_num : (2 : ℝ) ≠ 0) (U := U) hU
    have hm_pos : 1 ≤ m := by have := NeZero.ne n; omega
    refine ⟨InvolutionRow.realSymplectic m hm hm_pos, rfl, ?_⟩
    refine (real_multCong_iff R (InvolutionRow.realSymplectic m hm hm_pos).starRing
      (Or.inr hU) hU_rep' (starRing_realSymplectic_unit hm hm_pos)).mpr ⟨1, W, ?_⟩
    rw [Units.val_one, one_smul, hW]

private lemma exists_starAlgEquiv_involutionRow_complex {n : ℕ} [NeZero n]
    (R : StarRing (Matrix (Fin n) (Fin n) ℂ))
    (hM : @StarModule ℝ (Matrix (Fin n) (Fin n) ℂ) _ R.toStar _) :
    ∃ r : InvolutionRow n, r.tag = .complex ∧
      Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℂ)
        (Matrix (Fin n) (Fin n) r.tag.Carrier) _ _ _ _ _ _ R.toStar r.starRing.toStar) := by
  obtain ⟨U₀, hU_sym, hU_rep⟩ := exists_unit_conj_involution .complex R hM
  let U : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨U₀.1, U₀⁻¹.1, U₀.mul_inv, U₀.inv_mul⟩
  have hU_sym' : @Star.star (Matrix (Fin n) (Fin n) ℂ)
      (involutionBaseStar .complex R).toStar U.1 = U.1 ∨
      @Star.star (Matrix (Fin n) (Fin n) ℂ)
      (involutionBaseStar .complex R).toStar U.1 = -U.1 := hU_sym
  have hU_rep' : ∀ A : Matrix (Fin n) (Fin n) ℂ, @Star.star _ R.toStar A =
      U.1 * (@Star.star (Matrix (Fin n) (Fin n) ℂ)
        (involutionBaseStar .complex R).toStar A) * U⁻¹.1 := hU_rep
  rcases isFirstKind_or_isSecondKind R hM with h1 | h2
  · simp_rw [base_complex_first_star h1] at hU_sym' hU_rep'
    rcases hU_sym' with hU | hU
    · obtain ⟨W, hW⟩ := Matrix.exists_unit_mul_mul_transpose_eq_one_complex (U := U) hU
      refine ⟨InvolutionRow.complexOrthogonal, rfl, ?_⟩
      refine (complex_first_multCong_iff R InvolutionRow.complexOrthogonal.starRing
        h1 (isFirstKind_complexOrthogonal n) (Or.inl hU) hU_rep'
        starRing_complexOrthogonal_unit).mpr ⟨1, W, ?_⟩
      rw [Units.val_one, Units.val_one, one_smul, hW]
    · obtain ⟨m, hm, W, hW⟩ := skewSymm_congr_altBlock (by norm_num : (2 : ℂ) ≠ 0) (U := U) hU
      have hm_pos : 1 ≤ m := by have := NeZero.ne n; omega
      refine ⟨InvolutionRow.complexSymplectic m hm hm_pos, rfl, ?_⟩
      refine (complex_first_multCong_iff R (InvolutionRow.complexSymplectic m hm hm_pos).starRing
        h1 (isFirstKind_complexSymplectic hm hm_pos) (Or.inr hU) hU_rep'
        (starRing_complexSymplectic_unit hm hm_pos)).mpr ⟨1, W, ?_⟩
      rw [Units.val_one, one_smul, hW]
  · simp_rw [base_complex_second_star h2] at hU_sym' hU_rep'
    rcases hU_sym' with hU | hU
    · obtain ⟨p, q, hpq, c, W, hle, hW⟩ :=
        Matrix.exists_signatureDiag_mul_congr_le_rclike (𝕜 := ℂ) (U := U) hU
      refine ⟨InvolutionRow.complexUnitary p q hpq hle, rfl, ?_⟩
      let lam : ℂˣ := Units.map (algebraMap ℝ ℂ).toMonoidHom c⁻¹
      refine (complex_second_multCong_iff R (InvolutionRow.complexUnitary p q hpq hle).starRing
        h2 (isSecondKind_complexUnitary hpq hle) (Or.inl hU) hU_rep'
        (starRing_complexUnitary_unit hpq hle)).mpr ⟨lam, W, ?_⟩
      have hlam : (lam : ℂ) = ((c⁻¹ : ℝˣ) : ℂ) := rfl
      rw [val_signatureReindexUnit, hW, hlam]
      refine Matrix.ext fun i j ↦ ?_
      simp [Complex.real_smul, Units.val_inv_eq_inv_val, c.ne_zero]
    · obtain ⟨p, q, hpq, lam, W, hle, hW⟩ :=
        Matrix.exists_signatureDiag_mul_congr_le_skewHermitian_complex (U := U) hU
      refine ⟨InvolutionRow.complexUnitary p q hpq hle, rfl, ?_⟩
      refine (complex_second_multCong_iff R (InvolutionRow.complexUnitary p q hpq hle).starRing
        h2 (isSecondKind_complexUnitary hpq hle) (Or.inr hU) hU_rep'
        (starRing_complexUnitary_unit hpq hle)).mpr ⟨lam⁻¹, W, ?_⟩
      rw [val_signatureReindexUnit, hW, smul_smul, Units.val_inv_eq_inv_val,
        inv_mul_cancel₀ lam.ne_zero, one_smul]

private lemma exists_starAlgEquiv_involutionRow_quaternion {n : ℕ} [NeZero n]
    (R : StarRing (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hM : @StarModule ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ]) _ R.toStar _) :
    ∃ r : InvolutionRow n, r.tag = .quaternion ∧
      Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])
        (Matrix (Fin n) (Fin n) r.tag.Carrier) _ _ _ _ _ _ R.toStar r.starRing.toStar) := by
  obtain ⟨U₀, hU_sym, hU_rep⟩ := exists_unit_conj_involution .quaternion R hM
  let U : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ := ⟨U₀.1, U₀⁻¹.1, U₀.mul_inv, U₀.inv_mul⟩
  have hU_sym' : @Star.star (Matrix (Fin n) (Fin n) ℍ[ℝ])
      (involutionBaseStar .quaternion R).toStar U.1 = U.1 ∨
      @Star.star (Matrix (Fin n) (Fin n) ℍ[ℝ])
      (involutionBaseStar .quaternion R).toStar U.1 = -U.1 := hU_sym
  have hU_rep' : ∀ A : Matrix (Fin n) (Fin n) ℍ[ℝ], @Star.star _ R.toStar A =
      U.1 * (@Star.star (Matrix (Fin n) (Fin n) ℍ[ℝ])
        (involutionBaseStar .quaternion R).toStar A) * U⁻¹.1 := hU_rep
  simp_rw [base_quat_star] at hU_sym' hU_rep'
  rcases hU_sym' with hU | hU
  · obtain ⟨p, q, hpq, c, W, hle, hW⟩ :=
      Matrix.exists_signatureDiag_mul_congr_le_quaternion (U := U) hU
    refine ⟨InvolutionRow.quatSymplectic p q hpq hle, rfl, ?_⟩
    refine (quat_multCong_iff R (InvolutionRow.quatSymplectic p q hpq hle).starRing
      (Or.inl hU) hU_rep' (starRing_quatSymplectic_unit hpq hle)).mpr ⟨c⁻¹, W, ?_⟩
    rw [val_signatureReindexUnit, hW, smul_smul, Units.val_inv_eq_inv_val,
      inv_mul_cancel₀ c.ne_zero, one_smul]
  · obtain ⟨W, hW⟩ :=
      Matrix.exists_unit_mul_mul_conjTranspose_eq_diagImI_one_quaternion (U := U) hU
    refine ⟨InvolutionRow.quatNonstandard, rfl, ?_⟩
    refine (quat_multCong_iff R InvolutionRow.quatNonstandard.starRing (Or.inr hU) hU_rep'
      (starRing_quatNonstandard_unit n)).mpr ⟨1, W, ?_⟩
    rw [Units.val_one, one_smul, hW, val_diagImIUnit]

/-- **Proposition 2.2 (`\ref{prop-involution}`), Existence**: every `ℝ`-algebra involution on
`M_n(𝔻)` (`𝔻 ∈ {ℝ, ℂ, ℍ}`, `n ≥ 1`) is `$*$-isomorphic` to a table row in `InvolutionRow n`. -/
theorem exists_starAlgEquiv_involutionRow (d : RealDivAlgTag) {n : ℕ} [NeZero n]
    (R : StarRing (Matrix (Fin n) (Fin n) d.Carrier))
    (hM : @StarModule ℝ (Matrix (Fin n) (Fin n) d.Carrier) _ R.toStar _) :
    ∃ r : InvolutionRow n, r.tag = d ∧
      Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) d.Carrier)
        (Matrix (Fin n) (Fin n) r.tag.Carrier) _ _ _ _ _ _ R.toStar r.starRing.toStar) := by
  cases d with
  | real => exact exists_starAlgEquiv_involutionRow_real R hM
  | complex => exact exists_starAlgEquiv_involutionRow_complex R hM
  | quaternion => exact exists_starAlgEquiv_involutionRow_quaternion R hM

private lemma tag_eq_of_starAlgEquiv {n : ℕ} [NeZero n] {r₁ r₂ : InvolutionRow n}
    (e : @StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) r₁.tag.Carrier)
      (Matrix (Fin n) (Fin n) r₂.tag.Carrier) _ _ _ _ _ _
      r₁.starRing.toStar r₂.starRing.toStar) : r₁.tag = r₂.tag := by
  have hfin : Module.finrank ℝ (Matrix (Fin n) (Fin n) r₁.tag.Carrier) =
      Module.finrank ℝ (Matrix (Fin n) (Fin n) r₂.tag.Carrier) :=
    (@StarAlgEquiv.toAlgEquiv ℝ _ _ _ _ _ _ _ r₁.starRing.toStar
      r₂.starRing.toStar e).toLinearEquiv.finrank_eq
  have hmat (d : RealDivAlgTag) :
      Module.finrank ℝ (Matrix (Fin n) (Fin n) d.Carrier) =
        n * (n * Module.finrank ℝ d.Carrier) := by
    rw [(Matrix.ofLinearEquiv ℝ :
        (Fin n → Fin n → d.Carrier) ≃ₗ[ℝ] Matrix (Fin n) (Fin n) d.Carrier).symm.finrank_eq,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [hmat r₁.tag, hmat r₂.tag] at hfin
  have hdim : Module.finrank ℝ r₁.tag.Carrier = Module.finrank ℝ r₂.tag.Carrier :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (NeZero.pos n) (NeZero.pos n)) (by linarith)
  rw [RealDivAlgTag.finrank_carrier, RealDivAlgTag.finrank_carrier] at hdim
  cases ht₁ : r₁.tag <;> cases ht₂ : r₂.tag <;> simp_all

private lemma symm_ne_skew_of_transpose {R : Type*} [CommRing R] [Nontrivial R] [Algebra ℝ R]
    {n : ℕ} [NeZero n] {U V W : (Matrix (Fin n) (Fin n) R)ˣ}
    (hU : U.1ᵀ = U.1) (hV : V.1ᵀ = -V.1) {c : R} (hW : V.1 = c • (W.1 * U.1 * W.1ᵀ)) :
    False := by
  have hVt : V.1ᵀ = V.1 := by
    conv_lhs => rw [hW]
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hU, ← Matrix.mul_assoc, ← hW]
  have h1 : (-1 : Matrix (Fin n) (Fin n) R) = 1 := by
    simpa [Matrix.neg_mul, Matrix.mul_assoc, V.mul_inv] using
      congrArg (· * V⁻¹.1) (hV.symm.trans hVt)
  have h00 := congrFun (congrFun h1 0) 0
  simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
  have h2 : (2 : R) = 0 := by calc (2 : R) = 1 - (-1) := by ring
    _ = 1 - 1 := by rw [h00]
    _ = 0 := sub_self 1
  exact two_ne_zero (RingHom.injective (algebraMap ℝ R) (by rw [map_ofNat, map_zero, h2]))

private lemma quat_herm_ne_skewHerm {n : ℕ} [NeZero n] {p q : ℕ} (hpq : p + q = n)
    {W : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ} {c : ℝ}
    (hW : (diagImIUnit n).1 = (c : ℝ) • (W.1 * (signatureReindexUnit ℍ[ℝ] hpq).1 * W.1ᴴ)) :
    False := by
  have hVh : (diagImIUnit n).1ᴴ = (diagImIUnit n).1 := by
    conv_lhs => rw [hW]
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      conjTranspose_signatureReindexUnit ℍ[ℝ] hpq, ← Matrix.mul_assoc, ← hW]
  have h1 : (-1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) = 1 := by
    simpa [Matrix.neg_mul, Matrix.mul_assoc, (diagImIUnit n).mul_inv] using
      congrArg (· * (diagImIUnit n)⁻¹.1) ((conjTranspose_diagImIUnit n).symm.trans hVh)
  have h00 := congrArg (fun q : ℍ[ℝ] ↦ q.re) (congrFun (congrFun h1 0) 0)
  simp only [Matrix.neg_apply, Matrix.one_apply_eq, QuaternionAlgebra.re_neg,
    QuaternionAlgebra.re_one] at h00
  norm_num at h00

private lemma eq_of_starAlgEquiv_realOrthogonal {n p₁ q₁ p₂ q₂ : ℕ} [NeZero n]
    (hpq₁ : p₁ + q₁ = n) (hle₁ : q₁ ≤ p₁) (hpq₂ : p₂ + q₂ = n) (hle₂ : q₂ ≤ p₂)
    (e : @StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ) _ _ _ _ _ _
      (InvolutionRow.realOrthogonal p₁ q₁ hpq₁ hle₁).starRing.toStar
      (InvolutionRow.realOrthogonal p₂ q₂ hpq₂ hle₂).starRing.toStar) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  obtain ⟨lam, W, hW⟩ := (real_multCong_iff
    (InvolutionRow.realOrthogonal p₁ q₁ hpq₁ hle₁).starRing
    (InvolutionRow.realOrthogonal p₂ q₂ hpq₂ hle₂).starRing
    (Or.inl (transpose_signatureReindexUnit ℝ hpq₁))
    (starRing_realOrthogonal_unit hpq₁ hle₁)
    (starRing_realOrthogonal_unit hpq₂ hle₂)).mp ⟨e⟩
  have hW' : W.1 * (Matrix.signatureDiag ℝ p₁ q₁).reindex (finCongr hpq₁) (finCongr hpq₁) *
      W.1ᵀ = ((lam⁻¹ : ℝˣ) : ℝ) •
        (Matrix.signatureDiag ℝ p₂ q₂).reindex (finCongr hpq₂) (finCongr hpq₂) := by
    rw [← val_signatureReindexUnit ℝ hpq₁, ← val_signatureReindexUnit ℝ hpq₂, hW,
      Units.val_inv_eq_inv_val, smul_smul, inv_mul_cancel₀ lam.ne_zero, one_smul]
  exact Matrix.eq_of_unit_mul_signatureDiag_mul_transpose_smul_real
    (finCongr hpq₁) (finCongr hpq₂) hle₁ hle₂ W lam⁻¹ hW'

private lemma not_starAlgEquiv_real_symm_skew {n p q m : ℕ} [NeZero n] (hpq : p + q = n)
    (hle : q ≤ p) (hm : 2 * m = n) (hm_pos : 1 ≤ m)
    (e : @StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ) _ _ _ _ _ _
      (InvolutionRow.realOrthogonal p q hpq hle).starRing.toStar
      (InvolutionRow.realSymplectic m hm hm_pos).starRing.toStar) : False := by
  obtain ⟨_, W, hW⟩ := (real_multCong_iff
    (InvolutionRow.realOrthogonal p q hpq hle).starRing
    (InvolutionRow.realSymplectic m hm hm_pos).starRing
    (Or.inl (transpose_signatureReindexUnit ℝ hpq))
    (starRing_realOrthogonal_unit hpq hle) (starRing_realSymplectic_unit hm hm_pos)).mp ⟨e⟩
  exact symm_ne_skew_of_transpose (transpose_signatureReindexUnit ℝ hpq)
    (transpose_altBlockReindexUnit ℝ hm) hW

private lemma eq_of_starAlgEquiv_complexUnitary {n p₁ q₁ p₂ q₂ : ℕ} [NeZero n]
    (hpq₁ : p₁ + q₁ = n) (hle₁ : q₁ ≤ p₁) (hpq₂ : p₂ + q₂ = n) (hle₂ : q₂ ≤ p₂)
    (e : @StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) _ _ _ _ _ _
      (InvolutionRow.complexUnitary p₁ q₁ hpq₁ hle₁).starRing.toStar
      (InvolutionRow.complexUnitary p₂ q₂ hpq₂ hle₂).starRing.toStar) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  obtain ⟨lam, W, hW⟩ := (complex_second_multCong_iff
    (InvolutionRow.complexUnitary p₁ q₁ hpq₁ hle₁).starRing
    (InvolutionRow.complexUnitary p₂ q₂ hpq₂ hle₂).starRing
    (isSecondKind_complexUnitary hpq₁ hle₁) (isSecondKind_complexUnitary hpq₂ hle₂)
    (Or.inl (conjTranspose_signatureReindexUnit ℂ hpq₁))
    (starRing_complexUnitary_unit hpq₁ hle₁) (starRing_complexUnitary_unit hpq₂ hle₂)).mp ⟨e⟩
  have hW' : W.1 * (Matrix.signatureDiag ℂ p₁ q₁).reindex (finCongr hpq₁) (finCongr hpq₁) *
      W.1ᴴ = ((lam⁻¹ : ℂˣ) : ℂ) •
        (Matrix.signatureDiag ℂ p₂ q₂).reindex (finCongr hpq₂) (finCongr hpq₂) := by
    rw [← val_signatureReindexUnit ℂ hpq₁, ← val_signatureReindexUnit ℂ hpq₂, hW,
      Units.val_inv_eq_inv_val, smul_smul, inv_mul_cancel₀ lam.ne_zero, one_smul]
  exact Matrix.eq_of_unit_mul_signatureDiag_mul_conjTranspose_smul_complex
    (finCongr hpq₁) (finCongr hpq₂) hle₁ hle₂ W lam⁻¹ hW'

private lemma not_starAlgEquiv_complex_symm_skew {n m : ℕ} [NeZero n] (hm : 2 * m = n)
    (hm_pos : 1 ≤ m)
    (e : @StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) _ _ _ _ _ _
      (InvolutionRow.complexOrthogonal (n := n)).starRing.toStar
      (InvolutionRow.complexSymplectic m hm hm_pos).starRing.toStar) : False := by
  obtain ⟨_, W, hW⟩ := (complex_first_multCong_iff
    (InvolutionRow.complexOrthogonal (n := n)).starRing
    (InvolutionRow.complexSymplectic m hm hm_pos).starRing
    (isFirstKind_complexOrthogonal n) (isFirstKind_complexSymplectic hm hm_pos)
    (Or.inl Matrix.transpose_one)
    starRing_complexOrthogonal_unit
    (starRing_complexSymplectic_unit hm hm_pos)).mp ⟨e⟩
  exact symm_ne_skew_of_transpose Matrix.transpose_one (transpose_altBlockReindexUnit ℂ hm) hW

private lemma not_starAlgEquiv_complex_first_second {n : ℕ} [NeZero n]
    (R₁ R₂ : StarRing (Matrix (Fin n) (Fin n) ℂ)) (h1 : IsFirstKind R₁) (h2 : IsSecondKind R₂)
    (e : @StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) _ _ _ _ _ _
      R₁.toStar R₂.toStar) : False :=
  not_isFirstKind_and_isSecondKind R₂ ⟨(isFirstKind_iff_of_starAlgEquiv e).mp h1, h2⟩

private lemma eq_of_starAlgEquiv_quatSymplectic {n p₁ q₁ p₂ q₂ : ℕ} [NeZero n]
    (hpq₁ : p₁ + q₁ = n) (hle₁ : q₁ ≤ p₁) (hpq₂ : p₂ + q₂ = n) (hle₂ : q₂ ≤ p₂)
    (e : @StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ]) (Matrix (Fin n) (Fin n) ℍ[ℝ]) _ _ _ _ _ _
      (InvolutionRow.quatSymplectic p₁ q₁ hpq₁ hle₁).starRing.toStar
      (InvolutionRow.quatSymplectic p₂ q₂ hpq₂ hle₂).starRing.toStar) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  obtain ⟨c, W, hW⟩ := (quat_multCong_iff
    (InvolutionRow.quatSymplectic p₁ q₁ hpq₁ hle₁).starRing
    (InvolutionRow.quatSymplectic p₂ q₂ hpq₂ hle₂).starRing
    (Or.inl (conjTranspose_signatureReindexUnit ℍ[ℝ] hpq₁))
    (starRing_quatSymplectic_unit hpq₁ hle₁) (starRing_quatSymplectic_unit hpq₂ hle₂)).mp ⟨e⟩
  have hW' : W.1 * (Matrix.signatureDiag ℍ[ℝ] p₁ q₁).reindex (finCongr hpq₁) (finCongr hpq₁) *
      W.1ᴴ = ((c⁻¹ : ℝˣ) : ℝ) •
        (Matrix.signatureDiag ℍ[ℝ] p₂ q₂).reindex (finCongr hpq₂) (finCongr hpq₂) := by
    rw [← val_signatureReindexUnit ℍ[ℝ] hpq₁, ← val_signatureReindexUnit ℍ[ℝ] hpq₂, hW,
      Units.val_inv_eq_inv_val, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
  exact Matrix.eq_of_unit_mul_signatureDiag_mul_conjTranspose_smul_quaternion
    (finCongr hpq₁) (finCongr hpq₂) hle₁ hle₂ W c⁻¹ hW'

private lemma not_starAlgEquiv_quat_herm_skew {n p q : ℕ} [NeZero n] (hpq : p + q = n)
    (hle : q ≤ p)
    (e : @StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ]) (Matrix (Fin n) (Fin n) ℍ[ℝ]) _ _ _ _ _ _
      (InvolutionRow.quatSymplectic p q hpq hle).starRing.toStar
      (InvolutionRow.quatNonstandard (n := n)).starRing.toStar) : False := by
  obtain ⟨_, W, hW⟩ := (quat_multCong_iff
    (InvolutionRow.quatSymplectic p q hpq hle).starRing
    (InvolutionRow.quatNonstandard (n := n)).starRing
    (Or.inl (conjTranspose_signatureReindexUnit ℍ[ℝ] hpq))
    (starRing_quatSymplectic_unit hpq hle)
    (starRing_quatNonstandard_unit n)).mp ⟨e⟩
  exact quat_herm_ne_skewHerm hpq hW

/-- **Proposition 2.2 (`\ref{prop-involution}`), Pairwise non-isomorphism**: distinct rows of
`InvolutionRow n` (`n ≥ 1`) give pairwise non-`$*$-isomorphic` `$*$-algebras`. -/
theorem not_starAlgEquiv_involutionRow_of_ne {n : ℕ} [NeZero n] {r₁ r₂ : InvolutionRow n}
    (hne : r₁ ≠ r₂) :
    ¬ Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) r₁.tag.Carrier)
      (Matrix (Fin n) (Fin n) r₂.tag.Carrier) _ _ _ _ _ _
      r₁.starRing.toStar r₂.starRing.toStar) := by
  rintro ⟨e⟩
  have htag := tag_eq_of_starAlgEquiv e
  cases r₁ <;> cases r₂ <;> try exact RealDivAlgTag.noConfusion htag
  · obtain ⟨rfl, rfl⟩ := eq_of_starAlgEquiv_realOrthogonal _ _ _ _ e; exact hne rfl
  · exact not_starAlgEquiv_real_symm_skew _ _ _ _ e
  · exact not_starAlgEquiv_real_symm_skew _ _ _ _ (saeSymm e)
  · rename_i m₁ _ _ m₂ _ _; have hm : m₁ = m₂ := by omega
    subst hm; exact hne rfl
  · obtain ⟨rfl, rfl⟩ := eq_of_starAlgEquiv_complexUnitary _ _ _ _ e; exact hne rfl
  · exact not_starAlgEquiv_complex_first_second _ _ (isFirstKind_complexOrthogonal n)
      (isSecondKind_complexUnitary _ _) (saeSymm e)
  · exact not_starAlgEquiv_complex_first_second _ _ (isFirstKind_complexSymplectic _ _)
      (isSecondKind_complexUnitary _ _) (saeSymm e)
  · exact not_starAlgEquiv_complex_first_second _ _ (isFirstKind_complexOrthogonal n)
      (isSecondKind_complexUnitary _ _) e
  · exact hne rfl
  · exact not_starAlgEquiv_complex_symm_skew _ _ e
  · exact not_starAlgEquiv_complex_first_second _ _ (isFirstKind_complexSymplectic _ _)
      (isSecondKind_complexUnitary _ _) e
  · exact not_starAlgEquiv_complex_symm_skew _ _ (saeSymm e)
  · rename_i m₁ _ _ m₂ _ _; have hm : m₁ = m₂ := by omega
    subst hm; exact hne rfl
  · obtain ⟨rfl, rfl⟩ := eq_of_starAlgEquiv_quatSymplectic _ _ _ _ e; exact hne rfl
  · exact not_starAlgEquiv_quat_herm_skew _ _ e
  · exact not_starAlgEquiv_quat_herm_skew _ _ (saeSymm e)
  · exact hne rfl

/-- Two rows in `InvolutionRow n` (`n ≥ 1`) yield `$*$-isomorphic` algebras iff they are equal. -/
theorem starAlgEquiv_involutionRow_iff {n : ℕ} [NeZero n] (r₁ r₂ : InvolutionRow n) :
    Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) r₁.tag.Carrier)
      (Matrix (Fin n) (Fin n) r₂.tag.Carrier) _ _ _ _ _ _
      r₁.starRing.toStar r₂.starRing.toStar) ↔ r₁ = r₂ := by
  refine ⟨fun h ↦ by_contra fun hne ↦ not_starAlgEquiv_involutionRow_of_ne hne h, fun h ↦ ?_⟩
  subst h; exact ⟨@StarAlgEquiv.refl ℝ _ _ _ _ r₁.starRing.toStar⟩

private lemma involutionRow_eq_of_starAlgEquiv_same {d : RealDivAlgTag} {n : ℕ} [NeZero n]
    {R : StarRing (Matrix (Fin n) (Fin n) d.Carrier)} {r₁ r₂ : InvolutionRow n}
    (h₁ : r₁.tag = d) (h₂ : r₂.tag = d)
    (e₁ : @StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) d.Carrier)
      (Matrix (Fin n) (Fin n) r₁.tag.Carrier) _ _ _ _ _ _ R.toStar r₁.starRing.toStar)
    (e₂ : @StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) d.Carrier)
      (Matrix (Fin n) (Fin n) r₂.tag.Carrier) _ _ _ _ _ _ R.toStar r₂.starRing.toStar) :
    r₁ = r₂ := by
  subst h₁
  have hcomp : Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) r₁.tag.Carrier)
      (Matrix (Fin n) (Fin n) r₂.tag.Carrier) _ _ _ _ _ _
      r₁.starRing.toStar r₂.starRing.toStar) :=
    ⟨saeTrans (saeSymm e₁) e₂⟩
  exact (starAlgEquiv_involutionRow_iff r₁ r₂).mp hcomp

/-- **Proposition 2.2 (`\ref{prop-involution}`), Unique normal form**: every `ℝ`-algebra
involution on `M_n(𝔻)` (`n ≥ 1`) is `$*$-isomorphic` to a unique row of `InvolutionRow n`. -/
theorem existsUnique_starAlgEquiv_involutionRow (d : RealDivAlgTag) {n : ℕ} [NeZero n]
    (R : StarRing (Matrix (Fin n) (Fin n) d.Carrier))
    (hM : @StarModule ℝ (Matrix (Fin n) (Fin n) d.Carrier) _ R.toStar _) :
    ∃! r : InvolutionRow n, r.tag = d ∧
      Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) d.Carrier)
        (Matrix (Fin n) (Fin n) r.tag.Carrier) _ _ _ _ _ _ R.toStar r.starRing.toStar) := by
  obtain ⟨r, hr_tag, ⟨e⟩⟩ := exists_starAlgEquiv_involutionRow d R hM
  exact ⟨r, ⟨hr_tag, ⟨e⟩⟩, fun r' ⟨hr'_tag, ⟨e'⟩⟩ ↦
    (involutionRow_eq_of_starAlgEquiv_same hr_tag hr'_tag e e').symm⟩

/-- **Proposition 2.2 (`\ref{prop-involution}`), Unitary group characterization**: every
involution `R` on `M_n(𝔻)` (`n ≥ 1`) is `$*$-isomorphic` to a unique row `r : InvolutionRow n`
whose unitary group satisfies `r.UnitaryMem`. -/
theorem exists_involutionRow_starAlgEquiv_unitary (d : RealDivAlgTag) {n : ℕ} [NeZero n]
    (R : StarRing (Matrix (Fin n) (Fin n) d.Carrier))
    (hM : @StarModule ℝ (Matrix (Fin n) (Fin n) d.Carrier) _ R.toStar _) :
    ∃ r : InvolutionRow n, r.tag = d ∧
      ∃ e : @StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) d.Carrier)
        (Matrix (Fin n) (Fin n) r.tag.Carrier) _ _ _ _ _ _ R.toStar r.starRing.toStar,
        ∀ A : Matrix (Fin n) (Fin n) d.Carrier,
          A ∈ @unitary _ _ R.toStarMul ↔ r.UnitaryMem (e A) := by
  obtain ⟨r, hr_tag, ⟨e⟩⟩ := exists_starAlgEquiv_involutionRow d R hM
  refine ⟨r, hr_tag, e, fun A ↦ ?_⟩
  rw [← InvolutionRow.mem_unitary_iff r (e A),
    @Unitary.mem_iff _ _ r.starRing.toStarMul, @Unitary.mem_iff _ _ R.toStarMul]
  have hstar : @Star.star _ r.starRing.toStar (e A) = e (@Star.star _ R.toStar A) :=
    (@StarRingEquiv.map_star' _ _ _ _ _ _ R.toStar r.starRing.toStar
      (@StarAlgEquiv.toStarRingEquiv ℝ _ _ _ _ _ _ _ _ R.toStar r.starRing.toStar e) A).symm
  rw [hstar, ← map_mul, ← map_mul]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, map_one], by rw [h2, map_one]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨e.injective (h1.trans (map_one e).symm),
      e.injective (h2.trans (map_one e).symm)⟩⟩

end Classification

/-! ### 3. Polarizable involutions on `M_n(𝔻)` (`\ref{prop-noncompact}`) -/

section NoncompactAndPolarizable

private lemma isPolarizable_compact {A : Type*} [Ring A] (R : StarRing A) [Algebra ℝ A]
    (hM : @StarModule ℝ A _ R.toStar _) [TopologicalSpace A]
    (h : @IsPolarizable A _ R _ hM _) : CompactSpace (@unitary A _ R.toStarMul) :=
  ((@isPolarizable_def A _ R _ hM _).mp h).1

private lemma isPolarizable_span_eq_top {A : Type*} [Ring A] (R : StarRing A) [Algebra ℝ A]
    (hM : @StarModule ℝ A _ R.toStar _) [TopologicalSpace A]
    (h : @IsPolarizable A _ R _ hM _) :
    Submodule.span ℝ {x : A | x ∈ @unitary A _ R.toStarMul} = ⊤ := by
  have h2 := (@generatesStarAlgebra_iff_span_eq_top A _ R _ hM _).mp
    (((@isPolarizable_def A _ R _ hM _).mp h).2)
  have htop : Subtype.val '' ((⊤ : Subgroup (@unitary A _ R.toStarMul)) :
      Set (@unitary A _ R.toStarMul)) = {x : A | x ∈ @unitary A _ R.toStarMul} := by
    ext x; simp
  rwa [htop] at h2

private lemma not_compactSpace_unitary_of_unbounded {n : ℕ} {D : Type*} [Ring D]
    [TopologicalSpace D] (S : StarRing (Matrix (Fin n) (Fin n) D))
    (f : D → ℝ) (hf : Continuous f) (i₀ j₀ : Fin n)
    (hseq : ∀ k : ℕ, ∃ u : Matrix (Fin n) (Fin n) D,
      u ∈ @unitary _ _ S.toStarMul ∧ (k : ℝ) ≤ f (u i₀ j₀)) :
    ¬ CompactSpace (@unitary _ _ S.toStarMul) := by
  intro hcomp
  let _ : CompactSpace (@unitary _ _ S.toStarMul) := hcomp
  let φ : @unitary (Matrix (Fin n) (Fin n) D) _ S.toStarMul → ℝ :=
    fun u ↦ f ((u : Matrix (Fin n) (Fin n) D) i₀ j₀)
  have hφ : Continuous φ := hf.comp (Continuous.matrix_elem continuous_subtype_val i₀ j₀)
  obtain ⟨B, hB⟩ := (isCompact_univ.image hφ).bddAbove
  obtain ⟨k, hk⟩ := exists_nat_gt B
  obtain ⟨u, hu, huk⟩ := hseq k
  exact absurd (hB ⟨⟨u, hu⟩, Set.mem_univ _, rfl⟩) (not_le.mpr (lt_of_lt_of_le hk huk))

private def block2Mat {n : ℕ} {R : Type*} [Zero R] [One R] (i₀ i₁ : Fin n)
    (a b c d : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i = i₀ ∧ j = i₀ then a
    else if i = i₀ ∧ j = i₁ then b
    else if i = i₁ ∧ j = i₀ then c
    else if i = i₁ ∧ j = i₁ then d
    else if i = j then 1
    else 0

private lemma block2Mat_apply_off {n : ℕ} {R : Type*} [Zero R] [One R] {i₀ i₁ : Fin n}
    (a b c d : R) {i j : Fin n} (hi : i ≠ i₀ ∧ i ≠ i₁) :
    block2Mat i₀ i₁ a b c d i j = if i = j then 1 else 0 := by
  simp [block2Mat, hi.1, hi.2]

private lemma block2Mat_apply_off_right {n : ℕ} {R : Type*} [Zero R] [One R] {i₀ i₁ : Fin n}
    (a b c d : R) {i j : Fin n} (hj : j ≠ i₀ ∧ j ≠ i₁) :
    block2Mat i₀ i₁ a b c d i j = if i = j then 1 else 0 := by
  simp [block2Mat, hj.1, hj.2]

private lemma block2Mat_transpose {n : ℕ} {R : Type*} [Zero R] [One R] {i₀ i₁ : Fin n}
    (hne : i₀ ≠ i₁) (a b c d : R) :
    (block2Mat i₀ i₁ a b c d)ᵀ = block2Mat i₀ i₁ a c b d := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hi0 : i = i₀ <;> by_cases hi1 : i = i₁ <;>
    by_cases hj0 : j = i₀ <;> by_cases hj1 : j = i₁
  all_goals simp_all [block2Mat, hne.symm, eq_comm]

private lemma sum_eq_pair {n : ℕ} {R : Type*} [AddCommMonoid R] {i₀ i₁ : Fin n}
    (hne : i₀ ≠ i₁) (f : Fin n → R) (hf : ∀ l, l ≠ i₀ → l ≠ i₁ → f l = 0) :
    ∑ l : Fin n, f l = f i₀ + f i₁ := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
  have h0 : ∑ l ∈ (Finset.univ.erase i₀).erase i₁, f l = 0 :=
    Finset.sum_eq_zero fun l hl ↦ hf l
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl)
  rw [h0, add_zero]

private lemma block2Mat_mul_sandwich_eq {n : ℕ} {R : Type*} [Ring R] {i₀ i₁ : Fin n}
    (hne : i₀ ≠ i₁) (J : Matrix (Fin n) (Fin n) R) (a b c d a' b' c' d' : R)
    (hJ : ∀ x y : Fin n, (x = i₀ ∨ x = i₁) → y ≠ i₀ → y ≠ i₁ → J x y = 0 ∧ J y x = 0)
    (h00 : (a * J i₀ i₀ + b * J i₁ i₀) * a' + (a * J i₀ i₁ + b * J i₁ i₁) * c' = J i₀ i₀)
    (h01 : (a * J i₀ i₀ + b * J i₁ i₀) * b' + (a * J i₀ i₁ + b * J i₁ i₁) * d' = J i₀ i₁)
    (h10 : (c * J i₀ i₀ + d * J i₁ i₀) * a' + (c * J i₀ i₁ + d * J i₁ i₁) * c' = J i₁ i₀)
    (h11 : (c * J i₀ i₀ + d * J i₁ i₀) * b' + (c * J i₀ i₁ + d * J i₁ i₁) * d' = J i₁ i₁) :
    block2Mat i₀ i₁ a b c d * J * block2Mat i₀ i₁ a' b' c' d' = J := by
  have hAJ_row : ∀ i l, i ≠ i₀ → i ≠ i₁ → (block2Mat i₀ i₁ a b c d * J) i l = J i l :=
    fun i l hi0 hi1 ↦ by
      rw [Matrix.mul_apply]
      simp_rw [block2Mat_apply_off a b c d ⟨hi0, hi1⟩]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki]) (by simp)]
      simp
  have hAJ_pair : ∀ i l, (i = i₀ ∨ i = i₁) → (block2Mat i₀ i₁ a b c d * J) i l =
      block2Mat i₀ i₁ a b c d i i₀ * J i₀ l + block2Mat i₀ i₁ a b c d i i₁ * J i₁ l :=
    fun i l hi ↦ by
      rw [Matrix.mul_apply]
      refine sum_eq_pair hne _ fun k hk0 hk1 ↦ ?_
      rw [block2Mat_apply_off_right a b c d ⟨hk0, hk1⟩]
      rcases hi with rfl | rfl <;> simp [hk0.symm, hk1.symm]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply]
  by_cases hj : j ≠ i₀ ∧ j ≠ i₁
  · simp_rw [block2Mat_apply_off_right a' b' c' d' hj]
    rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj]) (by simp)]
    simp only [↓reduceIte, mul_one]
    by_cases hi : i ≠ i₀ ∧ i ≠ i₁
    · exact hAJ_row i j hi.1 hi.2
    · have hi' : i = i₀ ∨ i = i₁ := not_and_or.mp hi |>.imp not_not.mp not_not.mp
      rw [hAJ_pair i j hi', (hJ i₀ j (.inl rfl) hj.1 hj.2).1,
        (hJ i₁ j (.inr rfl) hj.1 hj.2).1, (hJ i j hi' hj.1 hj.2).1, mul_zero, mul_zero, add_zero]
  · have hj' : j = i₀ ∨ j = i₁ := not_and_or.mp hj |>.imp not_not.mp not_not.mp
    rw [sum_eq_pair hne _ fun l hl0 hl1 ↦ by
      have hB : block2Mat i₀ i₁ a' b' c' d' l j = 0 := by
        rw [block2Mat_apply_off a' b' c' d' ⟨hl0, hl1⟩]
        rcases hj' with rfl | rfl <;> simp [hl0, hl1]
      rw [hB, mul_zero]]
    by_cases hi : i ≠ i₀ ∧ i ≠ i₁
    · rw [hAJ_row i i₀ hi.1 hi.2, hAJ_row i i₁ hi.1 hi.2,
        (hJ i₀ i (.inl rfl) hi.1 hi.2).2, (hJ i₁ i (.inr rfl) hi.1 hi.2).2,
        (hJ j i hj' hi.1 hi.2).2]
      simp
    · have hi' : i = i₀ ∨ i = i₁ := not_and_or.mp hi |>.imp not_not.mp not_not.mp
      rw [hAJ_pair i i₀ hi', hAJ_pair i i₁ hi']
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
        simp [block2Mat, hne, hne.symm, h00, h01, h10, h11]

private lemma hypMat_mul_signature {n p q : ℕ} (hpq : p + q = n) (hq : 0 < q) (hle : q ≤ p)
    (c s : ℝ) (hcs : c * c - s * s = 1) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨p, by omega⟩
    (block2Mat i₀ i₁ c s s c)ᵀ * (signatureReindexUnit ℝ hpq).1 * block2Mat i₀ i₁ c s s c =
      (signatureReindexUnit ℝ hpq).1 := by
  intro i₀ i₁
  have hne : i₀ ≠ i₁ := Fin.ne_of_val_ne (by dsimp [i₀, i₁]; omega)
  let J := (signatureReindexUnit ℝ hpq).1
  have hJ00 : J i₀ i₀ = 1 := by
    simp [J, val_signatureReindexUnit, Matrix.reindex_apply, Matrix.signatureDiag_apply, i₀]
    omega
  have hJ11 : J i₁ i₁ = -1 := by
    simp [J, val_signatureReindexUnit, Matrix.reindex_apply, Matrix.signatureDiag_apply, i₁]
  have hJ01 : J i₀ i₁ = 0 := by
    simp [J, val_signatureReindexUnit, Matrix.reindex_apply, Matrix.signatureDiag_apply, hne]
  have hJ10 : J i₁ i₀ = 0 := by
    simp [J, val_signatureReindexUnit, Matrix.reindex_apply, Matrix.signatureDiag_apply, hne.symm]
  rw [block2Mat_transpose hne]
  refine block2Mat_mul_sandwich_eq hne J c s s c c s s c (fun x y hx hy0 hy1 ↦ ?_)
    (by rw [hJ00, hJ01, hJ10, hJ11]; linear_combination hcs)
    (by rw [hJ00, hJ01, hJ10, hJ11]; ring)
    (by rw [hJ00, hJ01, hJ10, hJ11]; ring)
    (by rw [hJ00, hJ01, hJ10, hJ11]; linear_combination -hcs)
  have hne_xy : x ≠ y := by rcases hx with rfl | rfl <;> [exact hy0.symm; exact hy1.symm]
  simp [J, val_signatureReindexUnit, Matrix.reindex_apply, Matrix.signatureDiag_apply,
    hne_xy, hne_xy.symm]

private lemma not_compactSpace_signature_of_pos {n p q : ℕ} (hpq : p + q = n) (hq : 0 < q)
    (hle : q ≤ p) {D : Type*} [Ring D] [StarRing D] [Algebra ℝ D] [StarModule ℝ D]
    [TopologicalSpace D] (S : StarRing (Matrix (Fin n) (Fin n) D)) (f : D → ℝ)
    (hf : Continuous f) (hf_real : ∀ r : ℝ, f (algebraMap ℝ D r) = r)
    (hmem : ∀ M : Matrix (Fin n) (Fin n) D,
      M ∈ @unitary _ _ S.toStarMul ↔ Mᴴ * (signatureReindexUnit D hpq).1 * M =
        (signatureReindexUnit D hpq).1) :
    ¬ CompactSpace (@unitary _ _ S.toStarMul) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨p, by omega⟩
  refine not_compactSpace_unitary_of_unbounded S f hf i₀ i₀ fun k ↦ ?_
  let t : ℝ := 2 * (k : ℝ) + 1
  let c : ℝ := (t + t⁻¹) / 2
  let s : ℝ := (t - t⁻¹) / 2
  have hcs : c * c - s * s = 1 := by
    dsimp [c, s]; field_simp [(by dsimp [t]; positivity : t ≠ 0)]; ring
  let A : Matrix (Fin n) (Fin n) ℝ := block2Mat i₀ i₁ c s s c
  refine ⟨A.map (algebraMap ℝ D), (hmem _).mpr ?_, ?_⟩
  · have hstar : ∀ r : ℝ, star (algebraMap ℝ D r) = algebraMap ℝ D r := fun r ↦ by
      rw [Algebra.algebraMap_eq_smul_one, star_smul, star_trivial, star_one]
    have h1 : (A.map (algebraMap ℝ D))ᴴ = Aᵀ.map (algebraMap ℝ D) := by
      ext i j; simp [Matrix.conjTranspose_apply, hstar]
    have h2 : (signatureReindexUnit D hpq).1 =
        (signatureReindexUnit ℝ hpq).1.map (algebraMap ℝ D) := by
      ext i j; simp [val_signatureReindexUnit, Matrix.reindex_apply, Matrix.signatureDiag_apply]
      split_ifs <;> simp
    rw [h1, h2, ← Matrix.map_mul (f := algebraMap ℝ D),
      ← Matrix.map_mul (f := algebraMap ℝ D), hypMat_mul_signature hpq hq hle c s hcs]
  · have hA00 : A i₀ i₀ = c := by simp [A, block2Mat]
    rw [Matrix.map_apply, hA00, hf_real]
    have hinv : 0 < t⁻¹ := inv_pos.mpr (by dsimp [t]; positivity)
    dsimp [c, t]; linarith

private lemma sympMat_mul_altBlock {n m : ℕ} (hm : 2 * m = n) (hm_pos : 1 ≤ m) (t : ℝ) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    (block2Mat i₀ i₁ t 1 (t - 1) 1)ᵀ * (altBlockReindexUnit ℝ hm).1 *
        block2Mat i₀ i₁ t 1 (t - 1) 1 = (altBlockReindexUnit ℝ hm).1 := by
  intro i₀ i₁
  have hne : i₀ ≠ i₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  let J := (altBlockReindexUnit ℝ hm).1
  have hJ00 : J i₀ i₀ = 0 := by simp [J, val_altBlockReindexUnit, Matrix.reindex_apply, i₀]
  have hJ11 : J i₁ i₁ = 0 := by simp [J, val_altBlockReindexUnit, Matrix.reindex_apply, i₁]
  have hJ01 : J i₀ i₁ = -1 := by simp [J, val_altBlockReindexUnit, Matrix.reindex_apply, i₀, i₁]
  have hJ10 : J i₁ i₀ = 1 := by simp [J, val_altBlockReindexUnit, Matrix.reindex_apply, i₀, i₁]
  rw [block2Mat_transpose hne]
  refine block2Mat_mul_sandwich_eq hne J t (t - 1) 1 1 t 1 (t - 1) 1 (fun a b ha hb0 hb1 ↦ ?_)
    (by rw [hJ00, hJ01, hJ10, hJ11]; ring) (by rw [hJ00, hJ01, hJ10, hJ11]; ring)
    (by rw [hJ00, hJ01, hJ10, hJ11]; ring) (by rw [hJ00, hJ01, hJ10, hJ11]; ring)
  have ha' : (a : ℕ) = 0 ∨ (a : ℕ) = 1 := by rcases ha with rfl | rfl <;> [left; right] <;> rfl
  have hb' : 2 ≤ (b : ℕ) := by
    have h0 : (b : ℕ) ≠ 0 := fun h ↦ hb0 (Fin.ext h)
    have h1 : (b : ℕ) ≠ 1 := fun h ↦ hb1 (Fin.ext h)
    omega
  simp only [J, val_altBlockReindexUnit, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.altBlockMatrix_apply, finCongr, Equiv.coe_fn_symm_mk, Fin.val_cast]
  split_ifs <;> first | exact ⟨rfl, rfl⟩ | omega

private lemma not_compactSpace_symplectic {n m : ℕ} (hm : 2 * m = n) (hm_pos : 1 ≤ m)
    {D : Type*} [Ring D] [Algebra ℝ D] [TopologicalSpace D]
    (S : StarRing (Matrix (Fin n) (Fin n) D)) (f : D → ℝ) (hf : Continuous f)
    (hf_real : ∀ r : ℝ, f (algebraMap ℝ D r) = r)
    (hmem : ∀ M : Matrix (Fin n) (Fin n) D,
      M ∈ @unitary _ _ S.toStarMul ↔
        Mᵀ * (altBlockReindexUnit D hm).1 * M = (altBlockReindexUnit D hm).1) :
    ¬ CompactSpace (@unitary _ _ S.toStarMul) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  refine not_compactSpace_unitary_of_unbounded S f hf i₀ i₀ fun k ↦ ?_
  let A : Matrix (Fin n) (Fin n) ℝ := block2Mat i₀ ⟨1, by omega⟩ (k : ℝ) 1 ((k : ℝ) - 1) 1
  refine ⟨A.map (algebraMap ℝ D), (hmem _).mpr ?_, ?_⟩
  · have h1 : (A.map (algebraMap ℝ D))ᵀ = Aᵀ.map (algebraMap ℝ D) := by ext i j; simp
    have h2 : (altBlockReindexUnit D hm).1 =
        (altBlockReindexUnit ℝ hm).1.map (algebraMap ℝ D) := by
      ext i j; simp [val_altBlockReindexUnit, Matrix.reindex_apply, Matrix.altBlockMatrix_apply]
      split_ifs <;> simp
    rw [h1, h2, ← Matrix.map_mul (f := algebraMap ℝ D),
      ← Matrix.map_mul (f := algebraMap ℝ D), sympMat_mul_altBlock hm hm_pos (k : ℝ)]
  · have hA00 : A i₀ i₀ = (k : ℝ) := by simp [A, block2Mat]
    rw [Matrix.map_apply, hA00, hf_real]

private noncomputable def complexOrthBlock {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  let t : ℝ := 2 * (k : ℝ) + 1
  block2Mat ⟨0, by omega⟩ ⟨1, by omega⟩ (((t + t⁻¹) / 2 : ℝ) : ℂ)
    ((((t - t⁻¹) / 2 : ℝ) : ℂ) * Complex.I) (-((((t - t⁻¹) / 2 : ℝ) : ℂ) * Complex.I))
    (((t + t⁻¹) / 2 : ℝ) : ℂ)

private lemma complexOrthBlock_mul_self {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (complexOrthBlock hn k)ᵀ * complexOrthBlock hn k = 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  let t : ℝ := 2 * (k : ℝ) + 1
  let c : ℂ := (((t + t⁻¹) / 2 : ℝ) : ℂ)
  let s : ℂ := (((t - t⁻¹) / 2 : ℝ) : ℂ) * Complex.I
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [t]; positivity)
  have hcs : c * c + s * s = 1 := by
    dsimp [c, s]; push_cast
    calc (((t : ℂ) + (t : ℂ)⁻¹) / 2) * (((t : ℂ) + (t : ℂ)⁻¹) / 2) +
        (((t : ℂ) - (t : ℂ)⁻¹) / 2 * Complex.I) * (((t : ℂ) - (t : ℂ)⁻¹) / 2 * Complex.I)
        = (((t : ℂ) + (t : ℂ)⁻¹) / 2) ^ 2 +
            (((t : ℂ) - (t : ℂ)⁻¹) / 2) ^ 2 * Complex.I ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; field_simp [ht0]; ring
  change (block2Mat i₀ i₁ c s (-s) c)ᵀ * block2Mat i₀ i₁ c s (-s) c = 1
  rw [block2Mat_transpose hne, ← Matrix.mul_one (block2Mat i₀ i₁ c (-s) s c)]
  refine block2Mat_mul_sandwich_eq hne 1 c (-s) s c c s (-s) c (fun x y hx hy0 hy1 ↦ ?_)
    (by simp only [Matrix.one_apply_eq, Matrix.one_apply_ne hne,
      Matrix.one_apply_ne hne.symm]; linear_combination hcs)
    (by simp only [Matrix.one_apply_eq, Matrix.one_apply_ne hne,
      Matrix.one_apply_ne hne.symm]; ring)
    (by simp only [Matrix.one_apply_eq, Matrix.one_apply_ne hne,
      Matrix.one_apply_ne hne.symm]; ring)
    (by simp only [Matrix.one_apply_eq, Matrix.one_apply_ne hne,
      Matrix.one_apply_ne hne.symm]; linear_combination hcs)
  have hne_xy : x ≠ y := by rcases hx with rfl | rfl <;> [exact hy0.symm; exact hy1.symm]
  simp [Matrix.one_apply_ne hne_xy, Matrix.one_apply_ne hne_xy.symm]

private lemma complexOrthBlock_re_ge {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (k : ℝ) ≤ (complexOrthBlock hn k ⟨0, by omega⟩ ⟨0, by omega⟩).re := by
  simp only [complexOrthBlock, block2Mat, Matrix.of_apply, and_self, ↓reduceIte,
    Complex.ofReal_re]
  have hinv : 0 < (2 * (k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  linarith

private def complexToQuatJ : ℂ →+* ℍ[ℝ] where
  toFun z := ⟨z.re, 0, z.im, 0⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp; ring
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

private lemma not_isPolarizable_complexOrthogonal (n : ℕ) [NeZero n] :
    ¬ @IsPolarizable (Matrix (Fin n) (Fin n) ℂ) _
      (InvolutionRow.complexOrthogonal (n := n)).starRing _
      (InvolutionRow.complexOrthogonal (n := n)).starModule _ := by
  intro hpol
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · exact NeZero.ne n (by omega)
  · have hgen := isPolarizable_span_eq_top
      (InvolutionRow.complexOrthogonal (n := 1)).starRing
      (InvolutionRow.complexOrthogonal (n := 1)).starModule hpol
    let S : Submodule ℝ (Matrix (Fin 1) (Fin 1) ℂ) :=
      { carrier := {M | (M 0 0).im = 0}
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [Matrix.add_apply, Complex.add_im, ha, hb, add_zero]
        smul_mem' := fun r a ha ↦ by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          rw [Matrix.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, ha, mul_zero, zero_mul, add_zero] }
    have hle : Submodule.span ℝ {M : Matrix (Fin 1) (Fin 1) ℂ |
        M ∈ @unitary _ _ (InvolutionRow.complexOrthogonal (n := 1)).starRing.toStarMul} ≤ S := by
      refine Submodule.span_le.mpr fun M hM ↦ ?_
      have hu : Mᵀ * M = 1 := (InvolutionRow.unitaryMem_complexOrthogonal M).mp
        ((InvolutionRow.mem_unitary_iff InvolutionRow.complexOrthogonal M).mp hM)
      have h00 : (M 0 0) ^ 2 = 1 := by
        simpa [Matrix.mul_apply, sq] using congrFun (congrFun hu 0) 0
      rcases sq_eq_one_iff.mp h00 with h | h <;>
        [change (M 0 0).im = 0; change (M 0 0).im = 0] <;> simp [h]
    have hI0 : ((Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0).im = 0 :=
      hle (hgen ▸ trivial)
    simp at hI0
  · refine not_compactSpace_unitary_of_unbounded (D := ℂ)
      (InvolutionRow.complexOrthogonal (n := n)).starRing Complex.re Complex.continuous_re
      ⟨0, by omega⟩ ⟨0, by omega⟩ (fun k ↦ ⟨complexOrthBlock hn2 k,
        (InvolutionRow.mem_unitary_iff InvolutionRow.complexOrthogonal _).mpr
          ((InvolutionRow.unitaryMem_complexOrthogonal _).mpr (complexOrthBlock_mul_self hn2 k)),
        complexOrthBlock_re_ge hn2 k⟩)
      (isPolarizable_compact (InvolutionRow.complexOrthogonal (n := n)).starRing
        (InvolutionRow.complexOrthogonal (n := n)).starModule hpol)

private lemma mem_unitary_quatNonstandard {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    A ∈ @unitary _ _ (InvolutionRow.quatNonstandard (n := n)).starRing.toStarMul ↔
      (A.map nonstandardQuatStar)ᵀ * A = 1 :=
  (InvolutionRow.mem_unitary_iff InvolutionRow.quatNonstandard A).trans
    (InvolutionRow.unitaryMem_quatNonstandard A)

private lemma not_isPolarizable_quatNonstandard (n : ℕ) [NeZero n] :
    ¬ @IsPolarizable (Matrix (Fin n) (Fin n) ℍ[ℝ]) _
      (InvolutionRow.quatNonstandard (n := n)).starRing _
      (InvolutionRow.quatNonstandard (n := n)).starModule _ := by
  intro hpol
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · exact NeZero.ne n (by omega)
  · have hgen := isPolarizable_span_eq_top
      (InvolutionRow.quatNonstandard (n := 1)).starRing
      (InvolutionRow.quatNonstandard (n := 1)).starModule hpol
    let S : Submodule ℝ (Matrix (Fin 1) (Fin 1) ℍ[ℝ]) :=
      { carrier := {M | (M 0 0).imJ = 0 ∧ (M 0 0).imK = 0}
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
        smul_mem' := fun r a ha ↦ by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          exact ⟨by simp [ha.1], by simp [ha.2]⟩ }
    have hle : Submodule.span ℝ {M : Matrix (Fin 1) (Fin 1) ℍ[ℝ] |
        M ∈ @unitary _ _ (InvolutionRow.quatNonstandard (n := 1)).starRing.toStarMul} ≤ S := by
      refine Submodule.span_le.mpr fun M hM ↦ ?_
      have hu : (M.map nonstandardQuatStar)ᵀ * M = 1 :=
        (mem_unitary_quatNonstandard M).mp hM
      set a : ℍ[ℝ] := M 0 0
      have ha : nonstandardQuatStar a * a = 1 := by
        simpa [Matrix.mul_apply, a] using congrFun (congrFun hu 0) 0
      have hre : a.re * a.re + a.imI * a.imI - a.imJ * a.imJ - a.imK * a.imK = 1 := by
        have h := congrArg (fun q : ℍ[ℝ] ↦ q.re) ha
        simp only [Quaternion.re_mul, nonstandardQuatStar_re, nonstandardQuatStar_imI,
          nonstandardQuatStar_imJ, nonstandardQuatStar_imK, QuaternionAlgebra.re_one] at h
        linarith
      have h1 : a.re * a.imJ + a.imI * a.imK = 0 := by
        have h := congrArg (fun q : ℍ[ℝ] ↦ q.imJ) ha
        simp only [Quaternion.imJ_mul, nonstandardQuatStar_re, nonstandardQuatStar_imI,
          nonstandardQuatStar_imJ, nonstandardQuatStar_imK, QuaternionAlgebra.imJ_one] at h
        linarith
      have h2 : a.re * a.imK - a.imI * a.imJ = 0 := by
        have h := congrArg (fun q : ℍ[ℝ] ↦ q.imK) ha
        simp only [Quaternion.imK_mul, nonstandardQuatStar_re, nonstandardQuatStar_imI,
          nonstandardQuatStar_imJ, nonstandardQuatStar_imK, QuaternionAlgebra.imK_one] at h
        linarith
      have hpos : 0 < a.re * a.re + a.imI * a.imI := by
        linarith [mul_self_nonneg a.imJ, mul_self_nonneg a.imK]
      have hJ0 : (a.re * a.re + a.imI * a.imI) * a.imJ = 0 := by
        linear_combination a.re * h1 - a.imI * h2
      have hK0 : (a.re * a.re + a.imI * a.imI) * a.imK = 0 := by
        linear_combination a.imI * h1 + a.re * h2
      exact ⟨(mul_eq_zero.mp hJ0).resolve_left hpos.ne',
        (mul_eq_zero.mp hK0).resolve_left hpos.ne'⟩
    have hJ0 : (((⟨0, 0, 1, 0⟩ : ℍ[ℝ]) • (1 : Matrix (Fin 1) (Fin 1) ℍ[ℝ])) 0 0).imJ = 0 :=
      (hle (hgen ▸ trivial)).1
    simp at hJ0
  · refine not_compactSpace_unitary_of_unbounded (D := ℍ[ℝ])
      (InvolutionRow.quatNonstandard (n := n)).starRing (fun q : ℍ[ℝ] ↦ q.re)
      Quaternion.continuous_re ⟨0, by omega⟩ ⟨0, by omega⟩ (fun k ↦ ?_)
      (isPolarizable_compact (InvolutionRow.quatNonstandard (n := n)).starRing
        (InvolutionRow.quatNonstandard (n := n)).starModule hpol)
    refine ⟨(complexOrthBlock hn2 k).map complexToQuatJ,
      (mem_unitary_quatNonstandard _).mpr ?_, ?_⟩
    · have hmap : ((complexOrthBlock hn2 k).map complexToQuatJ).map nonstandardQuatStar =
          (complexOrthBlock hn2 k).map complexToQuatJ := by
        refine Matrix.ext fun i j ↦ ?_
        ext <;> simp [complexToQuatJ]
      have htr : ((complexOrthBlock hn2 k).map complexToQuatJ)ᵀ =
          (complexOrthBlock hn2 k)ᵀ.map complexToQuatJ := rfl
      rw [hmap, htr, ← Matrix.map_mul (f := complexToQuatJ), complexOrthBlock_mul_self hn2 k]
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · dsimp only [complexToQuatJ, Matrix.map_apply]
      exact complexOrthBlock_re_ge hn2 k

/-- **Proposition 2.1 (`\ref{prop-noncompact}`)**: if `(M_n(𝔻), R)` (`𝔻 ∈ {ℝ, ℂ, ℍ}`, `n ≥ 1`)
is polarizable, then it is `$*$-isomorphic` to `(M_n(𝔻), *)` with the standard conjugate-transpose
involution. -/
theorem starAlgEquiv_conjTranspose_of_isPolarizable (d : RealDivAlgTag) {n : ℕ} [NeZero n]
    (R : StarRing (Matrix (Fin n) (Fin n) d.Carrier))
    (hM : @StarModule ℝ (Matrix (Fin n) (Fin n) d.Carrier) _ R.toStar _)
    (hpol : @IsPolarizable (Matrix (Fin n) (Fin n) d.Carrier) _ R _ hM _) :
    Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) d.Carrier)
      (Matrix (Fin n) (Fin n) d.Carrier) _ _ _ _ _ _ R.toStar
      (@Matrix.instStarRing (Fin n) d.Carrier _ _ d.instStarRing).toStar) := by
  obtain ⟨r, htag, ⟨e⟩⟩ := exists_starAlgEquiv_involutionRow d R hM
  subst htag
  have hpol_r : @IsPolarizable (Matrix (Fin n) (Fin n) r.tag.Carrier) _ r.starRing _
      r.starModule _ :=
    @IsPolarizable.of_starAlgEquiv (Matrix (Fin n) (Fin n) r.tag.Carrier)
      (Matrix (Fin n) (Fin n) r.tag.Carrier) _ R _ hM _ _ _ r.starRing _ r.starModule _ _ hpol e
  cases r with
  | realOrthogonal p q hpq hle =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact ⟨saeTrans e (starAlgEquivRealOrthogonalZero hpq hle)⟩
    · exact absurd
        (isPolarizable_compact (InvolutionRow.realOrthogonal p q hpq hle).starRing
          (InvolutionRow.realOrthogonal p q hpq hle).starModule hpol_r)
        (not_compactSpace_signature_of_pos (D := ℝ) hpq hq hle _ id continuous_id
          (fun _ ↦ rfl) fun M ↦
            (InvolutionRow.mem_unitary_iff (InvolutionRow.realOrthogonal p q hpq hle) M).trans
              ((InvolutionRow.unitaryMem_realOrthogonal hpq hle M).trans (by
                simp only [Matrix.conjTranspose_eq_transpose_of_trivial])))
  | realSymplectic m hm hm_pos =>
    exact absurd
      (isPolarizable_compact (InvolutionRow.realSymplectic m hm hm_pos).starRing
        (InvolutionRow.realSymplectic m hm hm_pos).starModule hpol_r)
      (not_compactSpace_symplectic (D := ℝ) hm hm_pos _ id continuous_id (fun _ ↦ rfl) fun M ↦
        (InvolutionRow.mem_unitary_iff (InvolutionRow.realSymplectic m hm hm_pos) M).trans
          (InvolutionRow.unitaryMem_realSymplectic hm hm_pos M))
  | complexUnitary p q hpq hle =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact ⟨saeTrans e (starAlgEquivComplexUnitaryZero hpq hle)⟩
    · exact absurd
        (isPolarizable_compact (InvolutionRow.complexUnitary p q hpq hle).starRing
          (InvolutionRow.complexUnitary p q hpq hle).starModule hpol_r)
        (not_compactSpace_signature_of_pos (D := ℂ) hpq hq hle _ Complex.re
          Complex.continuous_re (fun r ↦ rfl) fun M ↦
            (InvolutionRow.mem_unitary_iff (InvolutionRow.complexUnitary p q hpq hle) M).trans
              (InvolutionRow.unitaryMem_complexUnitary hpq hle M))
  | complexOrthogonal => exact absurd hpol_r (not_isPolarizable_complexOrthogonal n)
  | complexSymplectic m hm hm_pos =>
    exact absurd
      (isPolarizable_compact (InvolutionRow.complexSymplectic m hm hm_pos).starRing
        (InvolutionRow.complexSymplectic m hm hm_pos).starModule hpol_r)
      (not_compactSpace_symplectic (D := ℂ) hm hm_pos _ Complex.re Complex.continuous_re
        (fun r ↦ rfl) fun M ↦
          (InvolutionRow.mem_unitary_iff (InvolutionRow.complexSymplectic m hm hm_pos) M).trans
            (InvolutionRow.unitaryMem_complexSymplectic hm hm_pos M))
  | quatSymplectic p q hpq hle =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact ⟨saeTrans e (starAlgEquivQuatSymplecticZero hpq hle)⟩
    · exact absurd
        (isPolarizable_compact (InvolutionRow.quatSymplectic p q hpq hle).starRing
          (InvolutionRow.quatSymplectic p q hpq hle).starModule hpol_r)
        (not_compactSpace_signature_of_pos (D := ℍ[ℝ]) hpq hq hle _ (fun q : ℍ[ℝ] ↦ q.re)
          Quaternion.continuous_re (fun r ↦ rfl) fun M ↦
            (InvolutionRow.mem_unitary_iff (InvolutionRow.quatSymplectic p q hpq hle) M).trans
              (InvolutionRow.unitaryMem_quatSymplectic hpq hle M))
  | quatNonstandard => exact absurd hpol_r (not_isPolarizable_quatNonstandard n)

end NoncompactAndPolarizable

end Papers.arxiv_2204_12014

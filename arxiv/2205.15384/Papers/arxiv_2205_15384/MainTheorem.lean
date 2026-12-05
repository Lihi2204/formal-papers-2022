module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Tlyustangelov, "Proper symmetries of
   3-dimensional continued fractions", arXiv:2205.15384, https://arxiv.org/abs/2205.15384.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15384.ProperSymmetryGeometry
public import Papers.arxiv_2205_15384.SymmetryMatrices

/-!
# Proper Palindromic Symmetry Criterion in Dimension 4 (Theorem 1)

This module proves Theorem 1 and its orbit-class reformulation from
Sections 2 and 6 of I. A. Tlyustangelov, *Proper symmetries of 3-dimensional continued fractions*
(`arXiv:2205.15384v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_15384.exists_isProperSymmetry_iff_exists_inCFOrbitClass`: an algebraic
  3-dimensional continued fraction `CF(l₁, l₂, l₃, l₄) ∈ 𝔄₃` admits a proper palindromic symmetry
  if and only if it belongs to one of the ten `GL₄(ℤ)`-orbit classes `\overline{CF}_1, …,
  \overline{CF}_{10}` (Section 6 reformulation of Theorem 1).
* `Papers.arxiv_2205_15384.hasProperPalindromicSymmetry_four_dim_iff`: criterion for the
  existence of a proper palindromic symmetry in terms of `SatisfiesTheoremProperCond i α β γ`
  (`i : Fin 10`, Theorem 1, ).
* `Papers.arxiv_2205_15384.hasProperPalindromicSymmetry_four_dim_explicit_iff`: self-contained
  statement of Theorem 1 expanding the embedding relations and all ten
  algebraic relation families `(1)`–`(10)` explicitly.

## Source correspondence

* Section 2, Theorem 1 (, lines 274–301):
  `hasProperPalindromicSymmetry_four_dim_iff`,
  `hasProperPalindromicSymmetry_four_dim_explicit_iff`.
* Section 6 (, lines 1047–1071):
  `exists_isProperSymmetry_iff_exists_inCFOrbitClass`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_15384

/-! ### Concrete `GL₄(ℤ)` conjugators from the basis cases of Lemma 5 to `G₁, …, G₉` -/

private def caseActionMat (k : Fin 11) : Matrix (Fin 4) (Fin 4) ℤ :=
  match k with
  | ⟨0, _⟩ => Matrix.of ![![0, -1, 1, 0], ![0, -1, 0, 0], ![1, -1, 0, 0], ![0, 4, 0, 1]]
  | ⟨1, _⟩ => Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]]
  | ⟨2, _⟩ => Matrix.of ![![-1, -1, 0, -1], ![0, 0, 0, 1], ![2, 1, 1, 1], ![0, 1, 0, 0]]
  | ⟨3, _⟩ => Matrix.of ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![2, -2, 1, 0], ![0, 4, 0, 1]]
  | ⟨4, _⟩ => Matrix.of ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![2, 0, 1, 0], ![0, 2, 0, 1]]
  | ⟨5, _⟩ => Matrix.of ![![0, -1, 1, 1], ![0, 1, 0, 0], ![1, -1, 0, 1], ![0, 2, 0, -1]]
  | ⟨6, _⟩ => Matrix.of ![![0, -3, 1, -1], ![0, -1, 0, 0], ![1, 1, 0, 1], ![0, 4, 0, 1]]
  | ⟨7, _⟩ => Matrix.of ![![0, 0, 1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 2, 0, 1]]
  | ⟨8, _⟩ => Matrix.of ![![-1, -1, 0, -1], ![0, -1, 0, 0], ![2, 1, 1, 1], ![0, 2, 0, 1]]
  | ⟨9, _⟩ => 1
  | ⟨10, _⟩ => Matrix.of ![![0, -1, 1, 1], ![0, 1, 0, 0], ![1, 0, 0, 1], ![0, 1, 0, -1]]

private def caseConjGL (k : Fin 11) : Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  match k with
  | ⟨0, _⟩ => glOfIntInv
      (Matrix.of ![![1, 1, 1, 1], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, -1, 0]])
      (Matrix.of ![![0, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 0], ![1, 1, -2, -1]])
      (by decide) (by decide)
  | ⟨1, _⟩ => glOfIntInv
      (Matrix.of ![![1, 1, 1, 1], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]])
      (Matrix.of ![![1, -1, -1, -1], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]])
      (by decide) (by decide)
  | ⟨2, _⟩ => glOfIntInv
      (Matrix.of ![![1, 1, 1, 1], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]])
      (Matrix.of ![![1, -1, -1, -1], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]])
      (by decide) (by decide)
  | ⟨3, _⟩ => glOfIntInv
      (Matrix.of ![![0, 2, 0, 1], ![1, 0, 1, 0], ![0, 0, -1, 0], ![1, -1, 1, 0]])
      (Matrix.of ![![0, 1, 1, 0], ![0, 1, 0, -1], ![0, 0, -1, 0], ![1, -2, 0, 2]])
      (by decide) (by decide)
  | ⟨4, _⟩ => glOfIntInv
      (Matrix.of ![![1, 1, 1, 1], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 1, 0]])
      (Matrix.of ![![0, -1, 0, 1], ![1, 0, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0]])
      (by decide) (by decide)
  | ⟨5, _⟩ => glOfIntInv
      (Matrix.of ![![1, 1, 1, 1], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0]])
      (Matrix.of ![![0, -1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![1, 1, -1, -1]])
      (by decide) (by decide)
  | ⟨6, _⟩ => glOfIntInv
      (Matrix.of ![![1, 1, 1, 1], ![1, 0, 0, 0], ![0, 0, 1, 1], ![1, -1, 1, 0]])
      (Matrix.of ![![0, 1, 0, 0], ![1, -1, -1, 0], ![1, -2, -1, 1], ![-1, 2, 2, -1]])
      (by decide) (by decide)
  | ⟨7, _⟩ => glOfIntInv
      (Matrix.of ![![1, 1, 1, 1], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 1]])
      (Matrix.of ![![1, 0, -1, -1], ![0, -1, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]])
      (by decide) (by decide)
  | ⟨8, _⟩ => glOfIntInv
      (Matrix.of ![![1, 1, 1, 1], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 1]])
      (Matrix.of ![![1, 0, -1, -1], ![0, -1, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]])
      (by decide) (by decide)
  | ⟨9, _⟩ => 1
  | ⟨10, _⟩ => glOfIntInv
      (Matrix.of ![![1, 1, 1, 1], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, -1]])
      (Matrix.of ![![1, -2, -1, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]])
      (by decide) (by decide)

private def caseTargetClass (k : Fin 11) : Fin 10 :=
  match k with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 5
  | ⟨6, _⟩ => 6
  | ⟨7, _⟩ => 7
  | ⟨8, _⟩ => 8
  | ⟨9, _⟩ => 0
  | ⟨10, _⟩ => 1

private theorem glOfIntInv_inv_val {n : ℕ} (M M_inv : Matrix (Fin n) (Fin n) ℤ)
    (h1 : M * M_inv = 1) (h2 : M_inv * M = 1) :
    ((glOfIntInv M M_inv h1 h2)⁻¹).1 = M_inv := by
  have hmul : glOfIntInv M M_inv h1 h2 * glOfIntInv M_inv M h2 h1 = 1 := by
    apply Units.ext
    simpa [Units.val_mul] using h1
  rw [inv_eq_of_mul_eq_one_right hmul, glOfIntInv_val]

private theorem caseConjGL_conj_eq (k : Fin 11) (hk : k ≠ 9) :
    (caseConjGL k).1 * caseActionMat k * ((caseConjGL k)⁻¹).1 =
      (properSymMatrix (caseTargetClass k)).1 := by
  fin_cases k
  · simp only [caseConjGL, caseActionMat, caseTargetClass, glOfIntInv_val, glOfIntInv_inv_val,
      properSymMatrix_zero_val]; decide
  · simp only [caseConjGL, caseActionMat, caseTargetClass, glOfIntInv_val, glOfIntInv_inv_val,
      properSymMatrix_one_val]; decide
  · simp only [caseConjGL, caseActionMat, caseTargetClass, glOfIntInv_val, glOfIntInv_inv_val,
      properSymMatrix_two_val]; decide
  · simp only [caseConjGL, caseActionMat, caseTargetClass, glOfIntInv_val, glOfIntInv_inv_val,
      properSymMatrix_three_val]; decide
  · simp only [caseConjGL, caseActionMat, caseTargetClass, glOfIntInv_val, glOfIntInv_inv_val,
      properSymMatrix_four_val]; decide
  · simp only [caseConjGL, caseActionMat, caseTargetClass, glOfIntInv_val, glOfIntInv_inv_val,
      properSymMatrix_five_val]; decide
  · simp only [caseConjGL, caseActionMat, caseTargetClass, glOfIntInv_val, glOfIntInv_inv_val,
      properSymMatrix_six_val]; decide
  · simp only [caseConjGL, caseActionMat, caseTargetClass, glOfIntInv_val, glOfIntInv_inv_val,
      properSymMatrix_seven_val]; decide
  · simp only [caseConjGL, caseActionMat, caseTargetClass, glOfIntInv_val, glOfIntInv_inv_val,
      properSymMatrix_eight_val]; decide
  · exact absurd rfl hk
  · simp only [caseConjGL, caseActionMat, caseTargetClass, glOfIntInv_val, glOfIntInv_inv_val,
      properSymMatrix_one_val]; decide

noncomputable section

private theorem permOfSym_conj_mapLineFamily {n : ℕ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsAlgebraicCF l)
    (X F : Matrix.GeneralLinearGroup (Fin n) ℤ) (hF : F ∈ symGroup l)
    (hXF : X * F * X⁻¹ ∈ symGroup (mapLineFamily X l)) :
    permOfSym ((isAlgebraicCF_mapLineFamily_iff X l).mpr hl) ⟨X * F * X⁻¹, hXF⟩ =
      permOfSym hl ⟨F, hF⟩ := by
  apply permOfSym_eq_of_forall_map_eq
  intro i
  have hlin : (glLinearEquiv (X * F * X⁻¹)).toLinearMap.comp (glLinearEquiv X).toLinearMap =
      (glLinearEquiv X).toLinearMap.comp (glLinearEquiv F).toLinearMap :=
    LinearMap.ext fun x ↦ by
      change glLinearEquiv (X * F * X⁻¹) (glLinearEquiv X x) = glLinearEquiv X (glLinearEquiv F x)
      rw [← glLinearEquiv_mul_apply, ← glLinearEquiv_mul_apply]
      simp [mul_assoc]
  rw [mapLineFamily_apply, ← Submodule.map_comp, hlin, Submodule.map_comp,
    map_eq_apply_permOfSym hl ⟨F, hF⟩ i, ← mapLineFamily_apply]

private theorem vec_eq_of_intCast_smul_two {u v : Fin 4 → ℤ}
    (h : (2 : ℝ)⁻¹ • intCastVec u = intCastVec v) : u = (2 : ℤ) • v := by
  apply intCastVec_injective
  ext i
  have hi := congr_fun h i
  simp only [Pi.smul_apply, intCastVec_apply, smul_eq_mul] at hi ⊢
  push_cast
  linarith

private theorem vec_eq_of_intCast_smul_four {u v : Fin 4 → ℤ}
    (h : (4 : ℝ)⁻¹ • intCastVec u = intCastVec v) : u = (4 : ℤ) • v := by
  apply intCastVec_injective
  ext i
  have hi := congr_fun h i
  simp only [Pi.smul_apply, intCastVec_apply, smul_eq_mul] at hi ⊢
  push_cast
  linarith

private theorem mul_left_apply_col (F M : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 4) :
    (F * M) i j = (F *ᵥ fun r ↦ M r j) i := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private theorem mul_right_apply_four (M A : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 4) :
    (M * A) i j =
      M i 0 * A 0 j + M i 1 * A 1 j + M i 2 * A 2 j + M i 3 * A 3 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_four]

private theorem zsmul_mulVec_apply (A : Matrix (Fin 4) (Fin 4) ℤ) (c : ℤ)
    (v : Fin 4 → ℤ) (i : Fin 4) :
    c * (A *ᵥ v) i = (A *ᵥ (c • v)) i := by
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

private theorem mul_eq_mul_of_cols {F M A : Matrix (Fin 4) (Fin 4) ℤ}
    (h : ∀ i : Fin 4,
      (F *ᵥ fun r ↦ M r 0) i = M i 0 * A 0 0 + M i 1 * A 1 0 + M i 2 * A 2 0 + M i 3 * A 3 0 ∧
      (F *ᵥ fun r ↦ M r 1) i = M i 0 * A 0 1 + M i 1 * A 1 1 + M i 2 * A 2 1 + M i 3 * A 3 1 ∧
      (F *ᵥ fun r ↦ M r 2) i = M i 0 * A 0 2 + M i 1 * A 1 2 + M i 2 * A 2 2 + M i 3 * A 3 2 ∧
      (F *ᵥ fun r ↦ M r 3) i = M i 0 * A 0 3 + M i 1 * A 1 3 + M i 2 * A 2 3 + M i 3 * A 3 3) :
    F * M = M * A := by
  ext i j
  rw [mul_left_apply_col, mul_right_apply_four]
  fin_cases j
  · exact (h i).1
  · exact (h i).2.1
  · exact (h i).2.2.1
  · exact (h i).2.2.2

private theorem mul_basis_eq_caseActionMat {F : Matrix.GeneralLinearGroup (Fin 4) ℤ}
    {z₁ z₂ z₃ z₄ : Fin 4 → ℤ}
    (hz₁ : F.1 *ᵥ z₁ = z₃) (hz₂ : F.1 *ᵥ z₂ = z₄)
    (hz₃ : F.1 *ᵥ z₃ = z₁) (hz₄ : F.1 *ᵥ z₄ = z₂)
    (k : Fin 11)
    (hk : MainLem2BasisCase k
      (intCastVec z₁) (intCastVec z₂) (intCastVec z₃) (intCastVec z₄)) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 4) ℤ,
      k ≠ 9 ∧ F.1 * M.1 = M.1 * caseActionMat k := by
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      mainLem2BasisCase_zero, mainLem2BasisCase_one, mainLem2BasisCase_two,
      mainLem2BasisCase_three, mainLem2BasisCase_four, mainLem2BasisCase_five,
      mainLem2BasisCase_six, mainLem2BasisCase_seven, mainLem2BasisCase_eight,
      mainLem2BasisCase_nine, mainLem2BasisCase_ten, isZLatticeBasis_iff_exists_gl] at hk ⊢
  · rcases hk with ⟨M, hM⟩
    let b : Fin 4 → (Fin 4 → ℤ) := fun j i ↦ M.1 i j
    have hb0 : z₁ = b 0 := intCastVec_injective (hM 0)
    have hb1 : z₂ = b 1 := intCastVec_injective (hM 1)
    have hb2 : z₃ = b 2 := intCastVec_injective (hM 2)
    have hb3 : z₁ + z₂ + z₃ + z₄ = (4 : ℤ) • b 3 := vec_eq_of_intCast_smul_four (by
      simpa [intCastVec_add] using hM 3)
    refine ⟨M, by decide, mul_eq_mul_of_cols fun i ↦ ?_⟩
    have hz1i := congr_fun hb0 i; have hz2i := congr_fun hb1 i
    have hz3i := congr_fun hb2 i; have h3 := congr_fun hb3 i
    have hF0 := congr_fun (hb0 ▸ hz₁ : F.1 *ᵥ b 0 = z₃) i
    have hF1 := congr_fun (hb1 ▸ hz₂ : F.1 *ᵥ b 1 = z₄) i
    have hF2 := congr_fun (hb2 ▸ hz₃ : F.1 *ᵥ b 2 = z₁) i
    have hF3 : 4 * (F.1 *ᵥ b 3) i = z₃ i + z₄ i + z₁ i + z₂ i := by
      rw [zsmul_mulVec_apply, ← hb3]
      simp only [Matrix.mulVec_add, Pi.add_apply, hz₁, hz₂, hz₃, hz₄]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b] at hz1i hz2i hz3i h3 hF0 hF1 hF2 hF3
    norm_num [caseActionMat]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rcases hk with ⟨M, hM⟩
    let b : Fin 4 → (Fin 4 → ℤ) := fun j i ↦ M.1 i j
    have hb0 : z₁ = b 0 := intCastVec_injective (hM 0)
    have hb1 : z₂ = b 1 := intCastVec_injective (hM 1)
    have hb2 : z₃ = b 2 := intCastVec_injective (hM 2)
    have hb3 : z₄ = b 3 := intCastVec_injective (hM 3)
    refine ⟨M, by decide, mul_eq_mul_of_cols fun i ↦ ?_⟩
    have hz1i := congr_fun hb0 i; have hz2i := congr_fun hb1 i
    have hz3i := congr_fun hb2 i; have hz4i := congr_fun hb3 i
    have hF0 := congr_fun (hb0 ▸ hz₁ : F.1 *ᵥ b 0 = z₃) i
    have hF1 := congr_fun (hb1 ▸ hz₂ : F.1 *ᵥ b 1 = z₄) i
    have hF2 := congr_fun (hb2 ▸ hz₃ : F.1 *ᵥ b 2 = z₁) i
    have hF3 := congr_fun (hb3 ▸ hz₄ : F.1 *ᵥ b 3 = z₂) i
    simp only [b] at hz1i hz2i hz3i hz4i hF0 hF1 hF2 hF3
    norm_num [caseActionMat]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rcases hk with ⟨M, hM⟩
    let b : Fin 4 → (Fin 4 → ℤ) := fun j i ↦ M.1 i j
    have hb0 : z₁ = b 0 := intCastVec_injective (hM 0)
    have hb1 : z₁ + z₂ = (2 : ℤ) • b 1 :=
      vec_eq_of_intCast_smul_two (by simpa [intCastVec_add] using hM 1)
    have hb2 : z₁ + z₃ = (2 : ℤ) • b 2 :=
      vec_eq_of_intCast_smul_two (by simpa [intCastVec_add] using hM 2)
    have hb3 : z₁ + z₄ = (2 : ℤ) • b 3 :=
      vec_eq_of_intCast_smul_two (by simpa [intCastVec_add] using hM 3)
    refine ⟨M, by decide, mul_eq_mul_of_cols fun i ↦ ?_⟩
    have hz1i := congr_fun hb0 i
    have h1 := congr_fun hb1 i; have h2 := congr_fun hb2 i; have h3 := congr_fun hb3 i
    have hF0 := congr_fun (hb0 ▸ hz₁ : F.1 *ᵥ b 0 = z₃) i
    have hF1 : 2 * (F.1 *ᵥ b 1) i = z₃ i + z₄ i := by
      rw [zsmul_mulVec_apply, ← hb1]; simp only [Matrix.mulVec_add, Pi.add_apply, hz₁, hz₂]
    have hF2 : 2 * (F.1 *ᵥ b 2) i = z₃ i + z₁ i := by
      rw [zsmul_mulVec_apply, ← hb2]; simp only [Matrix.mulVec_add, Pi.add_apply, hz₁, hz₃]
    have hF3 : 2 * (F.1 *ᵥ b 3) i = z₃ i + z₂ i := by
      rw [zsmul_mulVec_apply, ← hb3]; simp only [Matrix.mulVec_add, Pi.add_apply, hz₁, hz₄]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b] at hz1i h1 h2 h3 hF0 hF1 hF2 hF3
    norm_num [caseActionMat]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rcases hk with ⟨M, hM⟩
    let b : Fin 4 → (Fin 4 → ℤ) := fun j i ↦ M.1 i j
    have hb0 : z₁ = b 0 := intCastVec_injective (hM 0)
    have hb1 : z₂ = b 1 := intCastVec_injective (hM 1)
    have hb2 : z₁ + z₃ = (2 : ℤ) • b 2 :=
      vec_eq_of_intCast_smul_two (by simpa [intCastVec_add] using hM 2)
    have hb3 : z₁ + z₂ + z₃ + z₄ = (4 : ℤ) • b 3 := vec_eq_of_intCast_smul_four (by
      simpa [intCastVec_add] using hM 3)
    refine ⟨M, by decide, mul_eq_mul_of_cols fun i ↦ ?_⟩
    have hz1i := congr_fun hb0 i; have hz2i := congr_fun hb1 i
    have h2 := congr_fun hb2 i; have h3 := congr_fun hb3 i
    have hF0 := congr_fun (hb0 ▸ hz₁ : F.1 *ᵥ b 0 = z₃) i
    have hF1 := congr_fun (hb1 ▸ hz₂ : F.1 *ᵥ b 1 = z₄) i
    have hF2 : 2 * (F.1 *ᵥ b 2) i = z₃ i + z₁ i := by
      rw [zsmul_mulVec_apply, ← hb2]; simp only [Matrix.mulVec_add, Pi.add_apply, hz₁, hz₃]
    have hF3 : 4 * (F.1 *ᵥ b 3) i = z₃ i + z₄ i + z₁ i + z₂ i := by
      rw [zsmul_mulVec_apply, ← hb3]
      simp only [Matrix.mulVec_add, Pi.add_apply, hz₁, hz₂, hz₃, hz₄]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b] at hz1i hz2i h2 h3 hF0 hF1 hF2 hF3
    norm_num [caseActionMat]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rcases hk with ⟨M, hM⟩
    let b : Fin 4 → (Fin 4 → ℤ) := fun j i ↦ M.1 i j
    have hb0 : z₁ = b 0 := intCastVec_injective (hM 0)
    have hb1 : z₂ = b 1 := intCastVec_injective (hM 1)
    have hb2 : z₁ + z₃ = (2 : ℤ) • b 2 :=
      vec_eq_of_intCast_smul_two (by simpa [intCastVec_add] using hM 2)
    have hb3 : z₂ + z₄ = (2 : ℤ) • b 3 :=
      vec_eq_of_intCast_smul_two (by simpa [intCastVec_add] using hM 3)
    refine ⟨M, by decide, mul_eq_mul_of_cols fun i ↦ ?_⟩
    have hz1i := congr_fun hb0 i; have hz2i := congr_fun hb1 i
    have h2 := congr_fun hb2 i; have h3 := congr_fun hb3 i
    have hF0 := congr_fun (hb0 ▸ hz₁ : F.1 *ᵥ b 0 = z₃) i
    have hF1 := congr_fun (hb1 ▸ hz₂ : F.1 *ᵥ b 1 = z₄) i
    have hF2 : 2 * (F.1 *ᵥ b 2) i = z₃ i + z₁ i := by
      rw [zsmul_mulVec_apply, ← hb2]; simp only [Matrix.mulVec_add, Pi.add_apply, hz₁, hz₃]
    have hF3 : 2 * (F.1 *ᵥ b 3) i = z₄ i + z₂ i := by
      rw [zsmul_mulVec_apply, ← hb3]; simp only [Matrix.mulVec_add, Pi.add_apply, hz₂, hz₄]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b] at hz1i hz2i h2 h3 hF0 hF1 hF2 hF3
    norm_num [caseActionMat]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rcases hk with ⟨M, hM⟩
    let b : Fin 4 → (Fin 4 → ℤ) := fun j i ↦ M.1 i j
    have hb0 : z₁ = b 0 := intCastVec_injective (hM 0)
    have hb1 : z₂ = b 1 := intCastVec_injective (hM 1)
    have hb2 : z₃ = b 2 := intCastVec_injective (hM 2)
    have hb3 : z₁ + z₃ + z₄ - z₂ = (2 : ℤ) • b 3 := vec_eq_of_intCast_smul_two (by
      simpa [intCastVec_add, intCastVec_sub] using hM 3)
    refine ⟨M, by decide, mul_eq_mul_of_cols fun i ↦ ?_⟩
    have hz1i := congr_fun hb0 i; have hz2i := congr_fun hb1 i
    have hz3i := congr_fun hb2 i; have h3 := congr_fun hb3 i
    have hF0 := congr_fun (hb0 ▸ hz₁ : F.1 *ᵥ b 0 = z₃) i
    have hF1 := congr_fun (hb1 ▸ hz₂ : F.1 *ᵥ b 1 = z₄) i
    have hF2 := congr_fun (hb2 ▸ hz₃ : F.1 *ᵥ b 2 = z₁) i
    have hF3 : 2 * (F.1 *ᵥ b 3) i = z₃ i + z₁ i + z₂ i - z₄ i := by
      rw [zsmul_mulVec_apply, ← hb3]
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, hz₁, hz₂,
        hz₃, hz₄]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, b]
      at hz1i hz2i hz3i h3 hF0 hF1 hF2 hF3
    norm_num [caseActionMat]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rcases hk with ⟨M, hM⟩
    let b : Fin 4 → (Fin 4 → ℤ) := fun j i ↦ M.1 i j
    have hb0 : z₁ = b 0 := intCastVec_injective (hM 0)
    have hb1 : z₂ = b 1 := intCastVec_injective (hM 1)
    have hb2 : z₃ = b 2 := intCastVec_injective (hM 2)
    have hb3 : (3 : ℤ) • z₁ + z₂ - z₃ + z₄ = (4 : ℤ) • b 3 := by
      apply intCastVec_injective
      ext r
      have hr := congr_fun (hM 3) r
      simp only [Matrix.cons_val, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        intCastVec_apply, smul_eq_mul] at hr ⊢
      push_cast; linarith
    refine ⟨M, by decide, mul_eq_mul_of_cols fun i ↦ ?_⟩
    have hz1i := congr_fun hb0 i; have hz2i := congr_fun hb1 i
    have hz3i := congr_fun hb2 i; have h3 := congr_fun hb3 i
    have hF0 := congr_fun (hb0 ▸ hz₁ : F.1 *ᵥ b 0 = z₃) i
    have hF1 := congr_fun (hb1 ▸ hz₂ : F.1 *ᵥ b 1 = z₄) i
    have hF2 := congr_fun (hb2 ▸ hz₃ : F.1 *ᵥ b 2 = z₁) i
    have hF3 : 4 * (F.1 *ᵥ b 3) i = 3 * z₃ i + z₄ i - z₁ i + z₂ i := by
      rw [zsmul_mulVec_apply, ← hb3]
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz₁, hz₂, hz₃, hz₄]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, b]
      at hz1i hz2i hz3i h3 hF0 hF1 hF2 hF3
    norm_num [caseActionMat]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rcases hk with ⟨M, hM⟩
    let b : Fin 4 → (Fin 4 → ℤ) := fun j i ↦ M.1 i j
    have hb0 : z₁ = b 0 := intCastVec_injective (hM 0)
    have hb1 : z₂ = b 1 := intCastVec_injective (hM 1)
    have hb2 : z₃ = b 2 := intCastVec_injective (hM 2)
    have hb3 : z₂ + z₄ = (2 : ℤ) • b 3 :=
      vec_eq_of_intCast_smul_two (by simpa [intCastVec_add] using hM 3)
    refine ⟨M, by decide, mul_eq_mul_of_cols fun i ↦ ?_⟩
    have hz1i := congr_fun hb0 i; have hz2i := congr_fun hb1 i
    have hz3i := congr_fun hb2 i; have h3 := congr_fun hb3 i
    have hF0 := congr_fun (hb0 ▸ hz₁ : F.1 *ᵥ b 0 = z₃) i
    have hF1 := congr_fun (hb1 ▸ hz₂ : F.1 *ᵥ b 1 = z₄) i
    have hF2 := congr_fun (hb2 ▸ hz₃ : F.1 *ᵥ b 2 = z₁) i
    have hF3 : 2 * (F.1 *ᵥ b 3) i = z₄ i + z₂ i := by
      rw [zsmul_mulVec_apply, ← hb3]; simp only [Matrix.mulVec_add, Pi.add_apply, hz₂, hz₄]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b] at hz1i hz2i hz3i h3 hF0 hF1 hF2 hF3
    norm_num [caseActionMat]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rcases hk with ⟨M, hM⟩
    let b : Fin 4 → (Fin 4 → ℤ) := fun j i ↦ M.1 i j
    have hb0 : z₁ = b 0 := intCastVec_injective (hM 0)
    have hb1 : z₂ = b 1 := intCastVec_injective (hM 1)
    have hb2 : z₁ + z₃ = (2 : ℤ) • b 2 :=
      vec_eq_of_intCast_smul_two (by simpa [intCastVec_add] using hM 2)
    have hb3 : z₁ + (2 : ℤ) • z₂ - z₃ + (2 : ℤ) • z₄ = (4 : ℤ) • b 3 := by
      apply intCastVec_injective
      ext r
      have hr := congr_fun (hM 3) r
      simp only [Matrix.cons_val, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        intCastVec_apply, smul_eq_mul] at hr ⊢
      push_cast; linarith
    refine ⟨M, by decide, mul_eq_mul_of_cols fun i ↦ ?_⟩
    have hz1i := congr_fun hb0 i; have hz2i := congr_fun hb1 i
    have h2 := congr_fun hb2 i; have h3 := congr_fun hb3 i
    have hF0 := congr_fun (hb0 ▸ hz₁ : F.1 *ᵥ b 0 = z₃) i
    have hF1 := congr_fun (hb1 ▸ hz₂ : F.1 *ᵥ b 1 = z₄) i
    have hF2 : 2 * (F.1 *ᵥ b 2) i = z₃ i + z₁ i := by
      rw [zsmul_mulVec_apply, ← hb2]; simp only [Matrix.mulVec_add, Pi.add_apply, hz₁, hz₃]
    have hF3 : 4 * (F.1 *ᵥ b 3) i = z₃ i + 2 * z₄ i - z₁ i + 2 * z₂ i := by
      rw [zsmul_mulVec_apply, ← hb3]
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz₁, hz₂, hz₃, hz₄]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, b]
      at hz1i hz2i h2 h3 hF0 hF1 hF2 hF3
    norm_num [caseActionMat]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · exfalso
    rcases hk with ⟨M, hM⟩
    let b : Fin 4 → (Fin 4 → ℤ) := fun j i ↦ M.1 i j
    have hb1 : z₂ = b 1 := intCastVec_injective (hM 1)
    have hb3 : (2 : ℤ) • z₁ + z₂ + (2 : ℤ) • z₄ = (4 : ℤ) • b 3 := by
      apply intCastVec_injective
      ext r
      have hr := congr_fun (hM 3) r
      simp only [Matrix.cons_val, Pi.add_apply, Pi.smul_apply,
        intCastVec_apply, smul_eq_mul] at hr ⊢
      push_cast; linarith
    have heven : b 1 = (2 : ℤ) • ((2 : ℤ) • b 3 - z₁ - z₄) := by
      ext r; have hr := congr_fun hb3 r
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hb1] at hr ⊢
      omega
    have hinv_b1 : ((M⁻¹).1 *ᵥ b 1) 1 = 1 := by
      have h1 : (M⁻¹).1 * M.1 = 1 := congr_arg Units.val (inv_mul_cancel M)
      have h11 := congr_fun (congr_fun h1 1) 1
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, b] using h11
    rw [heven, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hinv_b1
    omega
  · rcases hk with ⟨M, hM⟩
    let b : Fin 4 → (Fin 4 → ℤ) := fun j i ↦ M.1 i j
    have hb0 : z₁ = b 0 := intCastVec_injective (hM 0)
    have hb1 : z₁ + z₂ = (2 : ℤ) • b 1 :=
      vec_eq_of_intCast_smul_two (by simpa [intCastVec_add] using hM 1)
    have hb2 : z₃ = b 2 := intCastVec_injective (hM 2)
    have hb3 : z₁ + z₃ + z₄ - z₂ = (2 : ℤ) • b 3 := vec_eq_of_intCast_smul_two (by
      simpa [intCastVec_add, intCastVec_sub] using hM 3)
    refine ⟨M, by decide, mul_eq_mul_of_cols fun i ↦ ?_⟩
    have hz1i := congr_fun hb0 i; have h1 := congr_fun hb1 i
    have hz3i := congr_fun hb2 i; have h3 := congr_fun hb3 i
    have hF0 := congr_fun (hb0 ▸ hz₁ : F.1 *ᵥ b 0 = z₃) i
    have hF1 : 2 * (F.1 *ᵥ b 1) i = z₃ i + z₄ i := by
      rw [zsmul_mulVec_apply, ← hb1]; simp only [Matrix.mulVec_add, Pi.add_apply, hz₁, hz₂]
    have hF2 := congr_fun (hb2 ▸ hz₃ : F.1 *ᵥ b 2 = z₁) i
    have hF3 : 2 * (F.1 *ᵥ b 3) i = z₃ i + z₁ i + z₂ i - z₄ i := by
      rw [zsmul_mulVec_apply, ← hb3]
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, hz₁, hz₂,
        hz₃, hz₄]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, b]
      at hz1i h1 hz3i h3 hF0 hF1 hF2 hF3
    norm_num [caseActionMat]
    exact ⟨by omega, by omega, by omega, by omega⟩

/-! ### Orbit-class reformulation and proof of Theorem 1 -/

/-- An algebraic 3-dimensional continued fraction `CF(l₁, l₂, l₃, l₄) ∈ 𝔄₃` admits a proper
palindromic symmetry if and only if it belongs to at least one of the ten `GL₄(ℤ)`-orbit classes
`InCFOrbitClass i` (`i : Fin 10`). -/
theorem exists_isProperSymmetry_iff_exists_inCFOrbitClass
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l) :
    (∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsProperSymmetry hl G) ↔
      ∃ i : Fin 10, InCFOrbitClass i l := by
  constructor
  · rintro ⟨G, hG⟩
    let F := reducedPalindromicSym hl G hG.1.1
    have hF_prop : IsProperSymmetry hl F :=
      (isProperSymmetry_iff_reducedPalindromicSym hl hG.1).mp hG
    have hF_ord : orderOf (permOfSym hl ⟨F, hF_prop.1.1⟩) = 2 :=
      orderOf_permOfSym_reducedPalindromicSym_eq_two hl hG.1
    obtain ⟨z₁, z₂, z₃, z₄, hz₁, hz₂, hz₃, hz₄, k, hk⟩ :=
      exists_int_quadruple_of_isProperSymmetry hl hG
    have hz₁' : F.1 *ᵥ z₁ = z₃ := intCastVec_injective (by rwa [← glLinearEquiv_intCastVec])
    have hz₂' : F.1 *ᵥ z₂ = z₄ := intCastVec_injective (by rwa [← glLinearEquiv_intCastVec])
    have hz₃' : F.1 *ᵥ z₃ = z₁ := intCastVec_injective (by rwa [← glLinearEquiv_intCastVec])
    have hz₄' : F.1 *ᵥ z₄ = z₂ := intCastVec_injective (by rwa [← glLinearEquiv_intCastVec])
    obtain ⟨M, hk_ne9, hFM⟩ := mul_basis_eq_caseActionMat hz₁' hz₂' hz₃' hz₄' k hk
    let X : Matrix.GeneralLinearGroup (Fin 4) ℤ := caseConjGL k * M⁻¹
    have hXFX : X * F * X⁻¹ = properSymMatrix (caseTargetClass k) := by
      apply Units.ext
      have hMinvFM : (M⁻¹).1 * F.1 * M.1 = caseActionMat k := by
        calc (M⁻¹).1 * F.1 * M.1 = (M⁻¹).1 * (F.1 * M.1) := by rw [Matrix.mul_assoc]
          _ = (M⁻¹).1 * (M.1 * caseActionMat k) := by rw [hFM]
          _ = ((M⁻¹).1 * M.1) * caseActionMat k := by rw [Matrix.mul_assoc]
          _ = caseActionMat k := by
              rw [show (M⁻¹).1 * M.1 = 1 from congr_arg Units.val (inv_mul_cancel M),
                Matrix.one_mul]
      have hgrp : X * F * X⁻¹ = caseConjGL k * (M⁻¹ * F * M) * (caseConjGL k)⁻¹ := by
        simp only [X]
        group
      rw [hgrp]
      change (caseConjGL k).1 * ((M⁻¹).1 * F.1 * M.1) * ((caseConjGL k)⁻¹).1 = _
      rw [hMinvFM, caseConjGL_conj_eq k hk_ne9]
    have hlX : IsAlgebraicCF (mapLineFamily X l) := (isAlgebraicCF_mapLineFamily_iff X l).mpr hl
    have hprop_X : IsProperSymmetry hlX (properSymMatrix (caseTargetClass k)) := by
      rw [← hXFX]
      exact (isProperSymmetry_mapLineFamily_iff hl X F).mpr hF_prop
    have hord_X : orderOf (permOfSym hlX
        ⟨properSymMatrix (caseTargetClass k), hprop_X.1.1⟩) = 2 := by
      have hperm_eq :
          permOfSym hlX ⟨properSymMatrix (caseTargetClass k), hprop_X.1.1⟩ =
            permOfSym hl ⟨F, hF_prop.1.1⟩ := by
        have hXF_sym : X * F * X⁻¹ ∈ symGroup (mapLineFamily X l) := by
          rw [hXFX]; exact hprop_X.1.1
        have hsub :
            (⟨properSymMatrix (caseTargetClass k), hprop_X.1.1⟩ : symGroup (mapLineFamily X l)) =
              ⟨X * F * X⁻¹, hXF_sym⟩ := Subtype.ext hXFX.symm
        rw [hsub]
        exact permOfSym_conj_mapLineFamily hl X F hF_prop.1.1 hXF_sym
      rw [hperm_eq]
      exact hF_ord
    refine ⟨caseTargetClass k, inCFOrbitClass_iff.mpr ⟨hl, X, ?_⟩⟩
    exact (inCFClass_iff_isProperSymmetry_properSymMatrix hlX (caseTargetClass k)).mpr
      ⟨hprop_X, hord_X⟩
  · rintro ⟨i, hi⟩
    exact hi.exists_isProperSymmetry hl

/-- An algebraic 3-dimensional continued fraction `CF(l₁, l₂, l₃, l₄) ∈ 𝔄₃` with
`(1, α, β, γ) ∈ l 0` has a proper palindromic symmetry if and only if
`SatisfiesTheoremProperCond i α β γ` holds for some `i : Fin 10`. -/
theorem hasProperPalindromicSymmetry_four_dim_iff
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {α β γ : ℝ} (hαβγ : (![1, α, β, γ] : Fin 4 → ℝ) ∈ l 0) :
    (∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsProperSymmetry hl G) ↔
      ∃ i : Fin 10, SatisfiesTheoremProperCond i α β γ := by
  rw [exists_isProperSymmetry_iff_exists_inCFOrbitClass hl]
  exact exists_congr fun i ↦ (satisfiesTheoremProperCond_iff_inCFOrbitClass hl hαβγ i).symm

/-- Let `CF(l₁, l₂, l₃, l₄) ∈ 𝔄₃` with `(1, α, β, γ) ∈ l 0` and `K = ℚ(α, β, γ)`. Then
`CF(l₁, l₂, l₃, l₄)` has a proper palindromic symmetry if and only if there exists an enumeration
`σ : Fin 4 ≃ (K →+* ℝ)` of all real embeddings of `K` with `σ 0 = id` such that
`σ₃(K) = K`, `σ₄(K) = σ₂(K)`, `σ₃² = id`, and `σ₄ = σ₂ ∘ σ₃` (where `σ₂ = σ 1`, `σ₃ = σ 2`,
`σ₄ = σ 3`), together with degree-`4` algebraic elements `ω, ψ ∈ K` (with `ω' = σ₃(ω)` and
`ψ' = σ₃(ψ)`) satisfying at least one of the ten conditions `(1)`–`(10)`. -/
theorem hasProperPalindromicSymmetry_four_dim_explicit_iff
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {α β γ : ℝ} (hαβγ : (![1, α, β, γ] : Fin 4 → ℝ) ∈ l 0) :
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
    (∃ G : Matrix.GeneralLinearGroup (Fin 4) ℤ, IsProperSymmetry hl G) ↔
      ∃ σ : Fin 4 ≃ (K →+* ℝ),
        σ 0 = K.val.toRingHom ∧
        Set.range (σ 2) = (K : Set ℝ) ∧
        Set.range (σ 3) = Set.range (σ 1) ∧
        (∃ τ : K →+* K,
          (∀ x : K, (τ x : ℝ) = σ 2 x) ∧
          τ.comp τ = RingHom.id K ∧
          (σ 1).comp τ = σ 3) ∧
        ∃ ω ψ : K,
          (minpoly ℚ ω).natDegree = 4 ∧
          (minpoly ℚ ψ).natDegree = 4 ∧
          ((VecEquiv ![1, α, β, γ] ![1, (ω : ℝ), (ψ : ℝ), σ 2 ω] ∧
              (ψ : ℝ) + σ 2 ψ = -((ω : ℝ) + σ 2 ω)) ∨
            (VecEquiv ![1, α, β, γ] ![1, (ω : ℝ), (ψ : ℝ), σ 2 ω] ∧
              (ψ : ℝ) + σ 2 ψ = 1 - ((ω : ℝ) + σ 2 ω)) ∨
            (VecEquiv ![1, α, β, γ] ![1, (ω : ℝ), (ψ : ℝ), σ 2 ω] ∧
              (ψ : ℝ) + σ 2 ψ = 2 - ((ω : ℝ) + σ 2 ω)) ∨
            (VecEquiv ![1, α, β, γ] ![1, (ω : ℝ), (ψ : ℝ), ((ω : ℝ) + σ 2 ω) / 2] ∧
              (ψ : ℝ) + σ 2 ψ = -((ω : ℝ) + σ 2 ω)) ∨
            (VecEquiv ![1, α, β, γ] ![1, (ω : ℝ), (ψ : ℝ), ((ω : ℝ) + σ 2 ω) / 2] ∧
              (ψ : ℝ) + σ 2 ψ = 2 - ((ω : ℝ) + σ 2 ω)) ∨
            (VecEquiv ![1, α, β, γ] ![1, (ω : ℝ), (ψ : ℝ), ((ω : ℝ) + σ 2 ω + 1) / 2] ∧
              (ψ : ℝ) + σ 2 ψ = -((ω : ℝ) + σ 2 ω)) ∨
            (VecEquiv ![1, α, β, γ] ![1, (ω : ℝ), (ψ : ℝ), ((ω : ℝ) + σ 2 ω + 1) / 2] ∧
              (ψ : ℝ) + σ 2 ψ = 2 - ((ω : ℝ) + σ 2 ω)) ∨
            (VecEquiv ![1, α, β, γ] ![1, (ω : ℝ), (ψ : ℝ), ((ω : ℝ) + σ 2 ω) / 2] ∧
              (ψ : ℝ) + σ 2 ψ = 1 - ((ω : ℝ) + σ 2 ω) / 2) ∨
            (VecEquiv ![1, α, β, γ] ![1, (ω : ℝ), (ψ : ℝ), ((ω : ℝ) + σ 2 ω) / 2] ∧
              (ψ : ℝ) + σ 2 ψ = 2 - ((ω : ℝ) + σ 2 ω) / 2) ∨
            (VecEquiv ![1, α, β, γ] ![1, (ω : ℝ), (ψ : ℝ), (σ 2 ω - (ω : ℝ)) / 4] ∧
              (ψ : ℝ) + σ 2 ψ = 2 - ((ω : ℝ) + σ 2 ω) / 2)) := by
  intro K
  rw [hasProperPalindromicSymmetry_four_dim_iff hl hαβγ]
  constructor
  · rintro ⟨i, hi⟩
    rw [satisfiesTheoremProperCond_iff] at hi
    dsimp only at hi
    rcases hi with ⟨σ, hσ, ω, ψ, hdω, hdψ, heqv, htr⟩
    rw [hasQuarticSymmetryEmbeddings_iff] at hσ
    rcases hσ with ⟨h0, hr2, hr3, hτ⟩
    refine ⟨σ, h0, hr2, hr3, hτ, ω, ψ, hdω, hdψ, ?_⟩
    fin_cases i <;> simp_all
  · rintro ⟨σ, h0, hr2, hr3, hτ, ω, ψ, hdω, hdψ, hcases⟩
    have hσ : HasQuarticSymmetryEmbeddings K σ :=
      hasQuarticSymmetryEmbeddings_iff.mpr ⟨h0, hr2, hr3, hτ⟩
    rcases hcases with h | h | h | h | h | h | h | h | h | h
    · exact ⟨0, satisfiesTheoremProperCond_iff.mpr ⟨σ, hσ, ω, ψ, hdω, hdψ, by simpa using h.1,
        by simpa using h.2⟩⟩
    · exact ⟨1, satisfiesTheoremProperCond_iff.mpr ⟨σ, hσ, ω, ψ, hdω, hdψ, by simpa using h.1,
        by simpa using h.2⟩⟩
    · exact ⟨2, satisfiesTheoremProperCond_iff.mpr ⟨σ, hσ, ω, ψ, hdω, hdψ, by simpa using h.1,
        by simpa using h.2⟩⟩
    · exact ⟨3, satisfiesTheoremProperCond_iff.mpr ⟨σ, hσ, ω, ψ, hdω, hdψ, by simpa using h.1,
        by simpa using h.2⟩⟩
    · exact ⟨4, satisfiesTheoremProperCond_iff.mpr ⟨σ, hσ, ω, ψ, hdω, hdψ, by simpa using h.1,
        by simpa using h.2⟩⟩
    · exact ⟨5, satisfiesTheoremProperCond_iff.mpr ⟨σ, hσ, ω, ψ, hdω, hdψ, by simpa using h.1,
        by simpa using h.2⟩⟩
    · exact ⟨6, satisfiesTheoremProperCond_iff.mpr ⟨σ, hσ, ω, ψ, hdω, hdψ, by simpa using h.1,
        by simpa using h.2⟩⟩
    · exact ⟨7, satisfiesTheoremProperCond_iff.mpr ⟨σ, hσ, ω, ψ, hdω, hdψ, by simpa using h.1,
        by simpa using h.2⟩⟩
    · exact ⟨8, satisfiesTheoremProperCond_iff.mpr ⟨σ, hσ, ω, ψ, hdω, hdψ, by simpa using h.1,
        by simpa using h.2⟩⟩
    · exact ⟨9, satisfiesTheoremProperCond_iff.mpr ⟨σ, hσ, ω, ψ, hdω, hdψ, by simpa using h.1,
        by simpa using h.2⟩⟩

end

end Papers.arxiv_2205_15384

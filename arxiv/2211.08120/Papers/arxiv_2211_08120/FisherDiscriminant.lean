module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Igor V. Kravchenko,
   Michiel E. Hochstenbach, M. Rosário Oliveira, "On the trace ratio method and Fisher's
   discriminant analysis for robust multigroup classification", arXiv:2211.08120v2,
   https://arxiv.org/abs/2211.08120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import Papers.arxiv_2211_08120.ScatterMatrices

import PaperLib.Analysis.Matrix.GrassmannMultiplier
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Fisher's Discriminant Analysis and Equivalent Trace Formulations

Fisher's Rayleigh quotient, generalized eigenvalues and eigenvectors of symmetric-SPD scatter
pencils `(B, W)` via the whitened matrix `W^{-1/2} B W^{-1/2}`, nonnegativity and rank
characterization of generalized eigenvalues, sequential constrained maximization for both
`W`-orthonormal and `S`-orthonormal scalings, and equivalent constrained and generalized Rayleigh
trace formulations, formalized in `namespace Papers.«arxiv-2211.08120»` under standard Lean axioms.

## Main declarations
- **Fisher's Rayleigh quotient**: `fisherRayleigh`, `fisherRayleigh_def`, `fisherRayleigh_smul`,
  `fisherRayleigh_classical_eq`.
- **Whitened matrix & generalized spectrum**: `whitenedMat`, `whitenedMat_def`,
  `isHermitian_whitenedMat`, `posSemidef_whitenedMat`, `genEigenvalues`, `genEigenvalues_def`,
  `genEigenvalues_antitone`, `genEigenvalues_nonneg`, `genEigenvalues_pos_iff_lt_rank`,
  `genEigenvalues_eq_zero_iff_rank_le`, `genEigenvectorMat`, `genEigenvectorMat_def`,
  `isPencilEigenbasis_genEigenvectorMat`, `isPencilEigenbasis_scaled_genEigenvectorMat`.
- **Sequential maximization & trace formulations**: `isMax_fisherRayleigh_ith_genEigenvector`,
  `isMax_fisherRayleigh_ith_scaled_genEigenvector`, `isMax_fisherRayleigh_first_genEigenvector`,
  `trace_transpose_mul_le_sum_genEigenvalues_of_orth`,
  `trace_transpose_mul_eq_sum_genEigenvalues_firstCols`, `posDef_transpose_mul_of_rank_eq`,
  `trace_inv_mul_le_sum_genEigenvalues_of_rank_eq`,
  `trace_inv_mul_eq_sum_genEigenvalues_firstCols`.

## Source correspondence
Corresponds to `arXiv:2211.08120v2` (`RobTRatios_v2.tex`), Section 2.1:
- `\label{eq:FDA.MaxProblem}`: `fisherRayleigh`, `fisherRayleigh_classical_eq`
- `\label{prop:gep}`, `\label{eq:gep1}`: `isMax_fisherRayleigh_first_genEigenvector`,
  `isMax_fisherRayleigh_ith_genEigenvector`, `isMax_fisherRayleigh_ith_scaled_genEigenvector`,
  `genEigenvalues_nonneg`, `genEigenvalues_pos_iff_lt_rank`, `genEigenvalues_eq_zero_iff_rank_le`
- `\label{eq:gep}` & generalized Rayleigh trace form:
  `trace_transpose_mul_le_sum_genEigenvalues_of_orth`,
  `trace_transpose_mul_eq_sum_genEigenvalues_firstCols`,
  `trace_inv_mul_le_sum_genEigenvalues_of_rank_eq`,
  `trace_inv_mul_eq_sum_genEigenvalues_firstCols`
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08120

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

section FDA

variable {p : ℕ}

private lemma vecMulVec_mulVec_eq {m : ℕ} (u v x : Fin m → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Fisher's Rayleigh quotient `ρ(v) = (vᵀ B v) / (vᵀ W v)` of a matrix pencil `(B, W)`. -/
def fisherRayleigh (B W : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) : ℝ :=
  (v ⬝ᵥ B *ᵥ v) / (v ⬝ᵥ W *ᵥ v)

/-- Definitional unfolding of `fisherRayleigh`. -/
theorem fisherRayleigh_def (B W : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) :
    fisherRayleigh B W v = (v ⬝ᵥ B *ᵥ v) / (v ⬝ᵥ W *ᵥ v) := by rfl

/-- Fisher's Rayleigh quotient is invariant under nonzero scalar rescaling of the vector. -/
theorem fisherRayleigh_smul (B W : Matrix (Fin p) (Fin p) ℝ) {a : ℝ} (ha : a ≠ 0) (v : Fin p → ℝ) :
    fisherRayleigh B W (a • v) = fisherRayleigh B W v := by
  simp only [fisherRayleigh_def, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc a a, ← mul_assoc a a, mul_div_mul_left _ _ (mul_ne_zero ha ha)]

/-- **Classical FDA objective identity**: for `N > 0`, the ratio of between-group to within-group
projected sums of squares equals
`fisherRayleigh (classicalBetweenScatter x) (classicalWithinScatter x) v`. -/
theorem fisherRayleigh_classical_eq {g : ℕ} {n : Fin g → ℕ}
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (hN : 0 < ∑ j : Fin g, n j) (v : Fin p → ℝ) :
    (∑ j : Fin g, (n j : ℝ) * (v ⬝ᵥ sampleGroupMean x j - v ⬝ᵥ sampleOverallMean x) ^ 2) /
      (∑ j : Fin g, ∑ h : Fin (n j), (v ⬝ᵥ x j h - v ⬝ᵥ sampleGroupMean x j) ^ 2) =
      fisherRayleigh (classicalBetweenScatter x) (classicalWithinScatter x) v := by
  have hN_inv_ne : ((∑ j : Fin g, (n j : ℝ))⁻¹) ≠ 0 := by
    rw [← Nat.cast_sum]; exact inv_ne_zero (by exact_mod_cast hN.ne')
  have hquad_vec (u : Fin p → ℝ) : v ⬝ᵥ (vecMulVec u u *ᵥ v) = (v ⬝ᵥ u) ^ 2 := by
    rw [vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul, dotProduct_comm u v, sq]
  have hnum : v ⬝ᵥ classicalBetweenScatter x *ᵥ v = (∑ j : Fin g, (n j : ℝ))⁻¹ *
      ∑ j : Fin g, (n j : ℝ) * (v ⬝ᵥ sampleGroupMean x j - v ⬝ᵥ sampleOverallMean x) ^ 2 := by
    rw [classicalBetweenScatter_def, smul_mulVec, dotProduct_smul, smul_eq_mul, sum_mulVec,
      dotProduct_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hquad_vec, dotProduct_sub])
  have hden : v ⬝ᵥ classicalWithinScatter x *ᵥ v = (∑ j : Fin g, (n j : ℝ))⁻¹ *
      ∑ j : Fin g, ∑ h : Fin (n j), (v ⬝ᵥ x j h - v ⬝ᵥ sampleGroupMean x j) ^ 2 := by
    rw [classicalWithinScatter_def, smul_mulVec, dotProduct_smul, smul_eq_mul, sum_mulVec,
      dotProduct_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [hquad_vec, dotProduct_sub]
  rw [fisherRayleigh_def, hnum, hden, mul_div_mul_left _ _ hN_inv_ne]

private lemma sqrt_inv_isSymm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ((CFC.sqrt M)⁻¹)ᵀ = (CFC.sqrt M)⁻¹ := by
  rw [transpose_nonsing_inv]; exact congrArg Inv.inv (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq)

private lemma inv_sqrt_props {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ * M * (CFC.sqrt M)⁻¹ = 1 ∧ (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ := by
  let R : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt M
  have hR_det : IsUnit R.det :=
    (isUnit_iff_isUnit_det R).mp (IsStrictlyPositive.isUnit_cfcSqrt M hM.isStrictlyPositive)
  have hR_sq : R * R = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have h1 : R⁻¹ * M * R⁻¹ = 1 := by
    rw [← hR_sq, ← Matrix.mul_assoc R⁻¹ R R, nonsing_inv_mul R hR_det, Matrix.one_mul,
      mul_nonsing_inv R hR_det]
  refine ⟨h1, (inv_eq_left_inv ?_).symm⟩
  calc (R⁻¹ * R⁻¹) * M
      = R⁻¹ * ((R⁻¹ * R) * R) := by rw [← hR_sq]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul R hR_det, Matrix.one_mul, nonsing_inv_mul R hR_det]

/-- The whitened matrix `W^{-1/2} B W^{-1/2}` associated to `B` and a positive-definite `W`,
constructed via the invertible square root unit of `W`. -/
def whitenedMat (B : Matrix (Fin p) (Fin p) ℝ) {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef) :
    Matrix (Fin p) (Fin p) ℝ :=
  let R := (IsStrictlyPositive.isUnit_cfcSqrt W hW.isStrictlyPositive).unit
  (↑R⁻¹ : Matrix (Fin p) (Fin p) ℝ) * B * (↑R⁻¹ : Matrix (Fin p) (Fin p) ℝ)

/-- Definitional unfolding of `whitenedMat` in terms of `(CFC.sqrt W)⁻¹`. -/
theorem whitenedMat_def (B : Matrix (Fin p) (Fin p) ℝ) {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosDef) : whitenedMat B hW = (CFC.sqrt W)⁻¹ * B * (CFC.sqrt W)⁻¹ := by
  simp [whitenedMat]

/-- When `B` is symmetric and `W` is positive definite, `whitenedMat B hW` is Hermitian. -/
theorem isHermitian_whitenedMat {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef) :
    (whitenedMat B hW).IsHermitian := by
  rw [isHermitian_iff_isSymm, whitenedMat_def, IsSymm, transpose_mul, transpose_mul,
    sqrt_inv_isSymm, hB.eq, Matrix.mul_assoc]

/-- When `B` is positive semidefinite and `W` is positive definite, `whitenedMat B hW` is
positive semidefinite. -/
theorem posSemidef_whitenedMat {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) (hW : W.PosDef) : (whitenedMat B hW).PosSemidef := by
  rw [whitenedMat_def]
  have hsymm : ((CFC.sqrt W)⁻¹)ᴴ = (CFC.sqrt W)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using sqrt_inv_isSymm W
  simpa only [hsymm] using hB.conjTranspose_mul_mul_same (CFC.sqrt W)⁻¹

/-- Decreasingly sorted generalized eigenvalues `λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_{p-1}` of a symmetric-SPD
matrix pencil `(B, W)`, defined as the sorted eigenvalues of `whitenedMat B hW`. -/
def genEigenvalues {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef) : Fin p → ℝ :=
  fun i ↦ (isHermitian_whitenedMat hB hW).eigenvalues₀ (Fin.cast (Fintype.card_fin p).symm i)

/-- Definitional unfolding of `genEigenvalues`. -/
theorem genEigenvalues_def {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef)
    (i : Fin p) : genEigenvalues hB hW i =
      (isHermitian_whitenedMat hB hW).eigenvalues₀ (Fin.cast (Fintype.card_fin p).symm i) := by rfl

/-- `genEigenvalues hB hW` is antitone (nonincreasing). -/
theorem genEigenvalues_antitone {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef) :
    Antitone (genEigenvalues hB hW) := fun _ _ hij ↦
  (isHermitian_whitenedMat hB hW).eigenvalues₀_antitone hij

/-- Matrix `V = W^{-1/2} U` of `W`-orthonormal generalized eigenvectors of `(B, W)` ordered to
match `genEigenvalues hB hW`. -/
def genEigenvectorMat {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef) :
    Matrix (Fin p) (Fin p) ℝ :=
  let hM := isHermitian_whitenedMat hB hW
  let R := (IsStrictlyPositive.isUnit_cfcSqrt W hW.isStrictlyPositive).unit
  let e := (Fin.castOrderIso (Fintype.card_fin p).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))
  (↑R⁻¹ : Matrix (Fin p) (Fin p) ℝ) * (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ).submatrix
    id e

/-- Definitional unfolding of `genEigenvectorMat` in terms of `(CFC.sqrt W)⁻¹`. -/
theorem genEigenvectorMat_def {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef) :
    genEigenvectorMat hB hW = (CFC.sqrt W)⁻¹ *
      ((isHermitian_whitenedMat hB hW).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ).submatrix
        id ((Fin.castOrderIso (Fintype.card_fin p).symm).toEquiv.trans
          (Fintype.equivOfCardEq (Fintype.card_fin _))) := by simp [genEigenvectorMat]

private lemma genEigenvectorMat_isOrthogonal_U {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) :
    let hM := isHermitian_whitenedMat hB hW
    let e : Fin p ≃ Fin p := (Fin.castOrderIso (Fintype.card_fin p).symm).toEquiv.trans
      (Fintype.equivOfCardEq (Fintype.card_fin _))
    let U : Matrix (Fin p) (Fin p) ℝ :=
      (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ).submatrix id e
    Uᵀ * U = 1 ∧ Uᵀ * whitenedMat B hW * U = diagonal (genEigenvalues hB hW) := by
  intro hM e U
  let Q : Matrix (Fin p) (Fin p) ℝ := (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Q, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.property
  have hQdiag : Qᵀ * whitenedMat B hW * Q = diagonal hM.eigenvalues := by
    simpa only [Q, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose,
      RCLike.ofReal_real_eq_id, Function.id_comp, Matrix.mul_assoc] using
      hM.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨?_, ?_⟩
  · ext i j
    have h1 : (Uᵀ * U) i j = (Qᵀ * Q) (e i) (e j) := by simp [U, Q, Matrix.mul_apply]
    rw [h1, hQtQ, Matrix.one_apply, Matrix.one_apply]; simp [e.injective.eq_iff]
  · ext i j
    have h1 : (Uᵀ * whitenedMat B hW * U) i j = (Qᵀ * whitenedMat B hW * Q) (e i) (e j) := by
      simp [U, Q, Matrix.mul_apply]
    rw [h1, hQdiag, diagonal_apply, diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, e, Equiv.trans_apply, OrderIso.coe_toEquiv, Fin.castOrderIso_apply,
        IsHermitian.eigenvalues, Equiv.symm_apply_apply, genEigenvalues]
    · simp [hij, e.injective.ne hij]

/-- The columns of `genEigenvectorMat hB hW` form a `W`-orthonormal generalized eigenbasis of
`(B, W)` with eigenvalues `genEigenvalues hB hW`. -/
theorem isPencilEigenbasis_genEigenvectorMat {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) :
    IsPencilEigenbasis B W (genEigenvectorMat hB hW) (genEigenvalues hB hW) := by
  obtain ⟨hUtU, hUdiag⟩ := genEigenvectorMat_isOrthogonal_U hB hW
  have hRWR : (CFC.sqrt W)⁻¹ * W * (CFC.sqrt W)⁻¹ = 1 := (inv_sqrt_props hW).1
  set U : Matrix (Fin p) (Fin p) ℝ :=
    ((isHermitian_whitenedMat hB hW).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ).submatrix id
      ((Fin.castOrderIso (Fintype.card_fin p).symm).toEquiv.trans
        (Fintype.equivOfCardEq (Fintype.card_fin _)))
  rw [isPencilEigenbasis_iff, genEigenvectorMat_def]
  refine ⟨?_, ?_⟩
  · calc ((CFC.sqrt W)⁻¹ * U)ᵀ * W * ((CFC.sqrt W)⁻¹ * U)
        = Uᵀ * ((CFC.sqrt W)⁻¹ * W * (CFC.sqrt W)⁻¹) * U := by
            rw [transpose_mul, sqrt_inv_isSymm]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRWR, Matrix.mul_one, hUtU]
  · rw [transpose_mul, sqrt_inv_isSymm]
    simpa only [U, whitenedMat_def, Matrix.mul_assoc] using hUdiag

/-- When `B` is positive semidefinite and `W` is positive definite, every generalized eigenvalue
of `(B, W)` is nonnegative. -/
theorem genEigenvalues_nonneg {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) (hW : W.PosDef) (i : Fin p) :
    0 ≤ genEigenvalues hB.isHermitian.isSymm hW i := by
  have hbasis := isPencilEigenbasis_genEigenvectorMat hB.isHermitian.isSymm hW
  obtain ⟨-, hVtBV⟩ := isPencilEigenbasis_iff.mp hbasis
  let v : Fin p → ℝ := fun m ↦ genEigenvectorMat hB.isHermitian.isSymm hW m i
  have hquad : v ⬝ᵥ B *ᵥ v = genEigenvalues hB.isHermitian.isSymm hW i := by
    rw [Matrix.mul_assoc] at hVtBV
    simpa only [diagonal_apply_eq, Matrix.mul_apply, transpose_apply, mulVec, dotProduct, v] using
      congr_fun₂ hVtBV i i
  rw [← hquad]
  simpa only [star_trivial] using hB.dotProduct_mulVec_nonneg v

private lemma rank_mul_of_isUnit_right {A P : Matrix (Fin p) (Fin p) ℝ} (hP : IsUnit P) :
    (A * P).rank = A.rank := by
  obtain ⟨u, rfl⟩ := hP
  have hsurj : Function.Surjective (u : Matrix (Fin p) (Fin p) ℝ).mulVecLin := fun y ↦
    ⟨(↑u⁻¹ : Matrix (Fin p) (Fin p) ℝ) *ᵥ y, by
      rw [mulVecLin_apply, mulVec_mulVec, u.mul_inv, one_mulVec]⟩
  change Module.finrank ℝ (LinearMap.range (A * (u : Matrix (Fin p) (Fin p) ℝ)).mulVecLin) =
    Module.finrank ℝ (LinearMap.range A.mulVecLin)
  rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]

private lemma rank_mul_of_isUnit_left {P A : Matrix (Fin p) (Fin p) ℝ} (hP : IsUnit P) :
    (P * A).rank = A.rank := by
  obtain ⟨u, rfl⟩ := hP
  have hinj : Function.Injective (u : Matrix (Fin p) (Fin p) ℝ).mulVecLin := fun x y h ↦ by
    have h' := congrArg ((↑u⁻¹ : Matrix (Fin p) (Fin p) ℝ) *ᵥ ·) h
    simpa only [mulVecLin_apply, mulVec_mulVec, u.inv_mul, one_mulVec] using h'
  change Module.finrank ℝ (LinearMap.range ((u : Matrix (Fin p) (Fin p) ℝ) * A).mulVecLin) =
    Module.finrank ℝ (LinearMap.range A.mulVecLin)
  rw [mulVecLin_mul, LinearMap.range_comp,
    (Submodule.equivMapOfInjective _ hinj (LinearMap.range A.mulVecLin)).finrank_eq.symm]

private lemma rank_diagonal_eq_card_ne_zero (d : Fin p → ℝ) :
    (diagonal d).rank = (Finset.univ.filter (fun i : Fin p ↦ d i ≠ 0)).card := by
  classical
  let e : LinearMap.range (diagonal d).mulVecLin ≃ₗ[ℝ] {i : Fin p // d i ≠ 0} → ℝ :=
    { toFun := fun y i ↦ y.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦
        ⟨fun j ↦ if h : d j ≠ 0 then z ⟨j, h⟩ else 0,
          ⟨fun j ↦ if h : d j ≠ 0 then (d j)⁻¹ * z ⟨j, h⟩ else 0, by
            ext j
            simp only [mulVecLin_apply, mulVec_diagonal]
            split_ifs with h
            · rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]
            · rw [not_not.mp h, zero_mul]⟩⟩
      left_inv := fun ⟨y, u, hu⟩ ↦ by
        ext j
        dsimp only
        split_ifs with h
        · rfl
        · rw [← hu, mulVecLin_apply, mulVec_diagonal, not_not.mp h, zero_mul]
      right_inv := fun z ↦ by
        ext ⟨j, hj⟩
        simp [hj] }
  change Module.finrank ℝ (LinearMap.range (diagonal d).mulVecLin) = _
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_subtype]

/-- When `B` is positive semidefinite and `W` is positive definite, the `i`-th generalized
eigenvalue of `(B, W)` is strictly positive if and only if `(i : ℕ) < B.rank`. -/
theorem genEigenvalues_pos_iff_lt_rank {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) (hW : W.PosDef) (i : Fin p) :
    0 < genEigenvalues hB.isHermitian.isSymm hW i ↔ (i : ℕ) < B.rank := by
  classical
  let d : Fin p → ℝ := genEigenvalues hB.isHermitian.isSymm hW
  let V := genEigenvectorMat hB.isHermitian.isSymm hW
  have hbasis := isPencilEigenbasis_genEigenvectorMat hB.isHermitian.isSymm hW
  obtain ⟨-, hVtBV⟩ := isPencilEigenbasis_iff.mp hbasis
  have hV_unit : IsUnit V := hbasis.isUnit
  have hVt_unit : IsUnit Vᵀ := (isUnit_iff_isUnit_det Vᵀ).mpr <| by
    rw [det_transpose]; exact (isUnit_iff_isUnit_det V).mp hV_unit
  have hrank_diag : B.rank = (Finset.univ.filter (fun j : Fin p ↦ 0 < d j)).card := by
    have h1 : (diagonal d).rank = B.rank := by
      rw [← hVtBV, rank_mul_of_isUnit_right hV_unit, rank_mul_of_isUnit_left hVt_unit]
    rw [← h1, rank_diagonal_eq_card_ne_zero]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hne ↦ lt_of_le_of_ne (genEigenvalues_nonneg hB hW j) hne.symm, ne_of_gt⟩
  set s := Finset.univ.filter (fun j : Fin p ↦ 0 < d j)
  rw [hrank_diag]
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ s := fun j hj ↦ by
      simp only [Finset.mem_Iic] at hj
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_le hi (genEigenvalues_antitone hB.isHermitian.isSymm hW hj)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega
  · intro hi
    by_contra hni
    have hsub : s ⊆ Finset.Iio i := fun j hj ↦ by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Iio]
      by_contra hji
      have hle := genEigenvalues_antitone hB.isHermitian.isSymm hW (not_lt.mp hji)
      linarith
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega

/-- When `B` is positive semidefinite and `W` is positive definite, the `i`-th generalized
eigenvalue of `(B, W)` equals zero if and only if `B.rank ≤ (i : ℕ)`. -/
theorem genEigenvalues_eq_zero_iff_rank_le {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) (hW : W.PosDef) (i : Fin p) :
    genEigenvalues hB.isHermitian.isSymm hW i = 0 ↔ B.rank ≤ (i : ℕ) := by
  have hnn := genEigenvalues_nonneg hB hW i
  rw [← not_lt, ← genEigenvalues_pos_iff_lt_rank hB hW i]
  exact ⟨fun h ↦ by linarith, fun h ↦ le_antisymm (not_lt.mp h) hnn⟩

/-- When `W = c • S` with `c > 0`, scaling `genEigenvectorMat hB hW` by `√c` yields an
`S`-orthonormal generalized eigenbasis of `(B, W)` satisfying `(√c • V)ᵀ S (√c • V) = 1`. -/
theorem isPencilEigenbasis_scaled_genEigenvectorMat {B W S : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) {c : ℝ} (hc : 0 < c) (hWS : W = c • S) :
    ((Real.sqrt c • genEigenvectorMat hB hW)ᵀ * S * (Real.sqrt c • genEigenvectorMat hB hW) = 1) ∧
      ∀ i : Fin p,
        IsPencilEigenpair B W (genEigenvalues hB hW i)
          (fun m ↦ (Real.sqrt c • genEigenvectorMat hB hW) m i) := by
  have hbasis := isPencilEigenbasis_genEigenvectorMat hB hW
  obtain ⟨hVtWV, -⟩ := isPencilEigenbasis_iff.mp hbasis
  have hS : S = c⁻¹ • W := by rw [hWS, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  refine ⟨?_, fun i ↦ ?_⟩
  · simp only [hS, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show Real.sqrt c * (c⁻¹ * Real.sqrt c) = 1 by
      rw [mul_comm c⁻¹, ← mul_assoc, Real.mul_self_sqrt hc.le, mul_inv_cancel₀ hc.ne'],
      one_smul, hVtWV]
  · have heig := hbasis.isPencilEigenpair i
    have hcol : (fun m ↦ (Real.sqrt c • genEigenvectorMat hB hW) m i) =
        Real.sqrt c • (fun m ↦ genEigenvectorMat hB hW m i) := by ext m; simp [Matrix.smul_apply]
    rw [hcol, isPencilEigenpair_iff]
    exact ⟨smul_ne_zero (Real.sqrt_pos.mpr hc).ne' heig.ne_zero,
      by rw [mulVec_smul, heig.mulVec_eq, mulVec_smul, smul_comm]⟩

private lemma quadForms_in_genEigenbasis {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) (v : Fin p → ℝ) :
    let V := genEigenvectorMat hB hW
    let α : Fin p → ℝ := Vᵀ *ᵥ (W *ᵥ v)
    v = V *ᵥ α ∧ v ⬝ᵥ W *ᵥ v = ∑ j : Fin p, (α j) ^ 2 ∧
      v ⬝ᵥ B *ᵥ v = ∑ j : Fin p, genEigenvalues hB hW j * (α j) ^ 2 := by
  intro V α
  have hbasis := isPencilEigenbasis_genEigenvectorMat hB hW
  obtain ⟨hVtWV, hVtBV⟩ := isPencilEigenbasis_iff.mp hbasis
  have hVW : V * Vᵀ * W = 1 := by
    rw [← hbasis.inv_right_eq, nonsing_inv_mul W ((isUnit_iff_isUnit_det W).mp hbasis.isUnit_right)]
  have hv_eq : v = V *ᵥ α := by dsimp only [α]; rw [mulVec_mulVec, mulVec_mulVec, hVW, one_mulVec]
  have hquad (M : Matrix (Fin p) (Fin p) ℝ) :
      (V *ᵥ α) ⬝ᵥ M *ᵥ (V *ᵥ α) = α ⬝ᵥ (Vᵀ * M * V) *ᵥ α := by
    symm
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]
  refine ⟨hv_eq, ?_, ?_⟩
  · conv_lhs => rw [hv_eq]
    rw [hquad W, hVtWV, one_mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ (sq (α j)).symm
  · conv_lhs => rw [hv_eq]
    rw [hquad B, hVtBV, dotProduct]; simp only [mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Sequential constrained maximization of Fisher's Rayleigh quotient**:
For any `i : Fin p` and `S` with `W = c • S` (`c > 0`), the `i`-th generalized eigenvector `v_i`
of `(B, W)` is nonzero, achieves `fisherRayleigh B W v_i = λ_i`, is `S`-orthogonal to `v_j` for
`j < i`, and maximizes `fisherRayleigh B W v` over nonzero `v` `S`-orthogonal to `v_j` (`j < i`). -/
theorem isMax_fisherRayleigh_ith_genEigenvector {B W S : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) {c : ℝ} (hc : 0 < c) (hWS : W = c • S) (i : Fin p) :
    let V := genEigenvectorMat hB hW
    let v_i : Fin p → ℝ := fun m ↦ V m i
    (v_i ≠ 0) ∧ (∀ j : Fin p, j < i → (fun m ↦ V m j) ⬝ᵥ S *ᵥ v_i = 0) ∧
    fisherRayleigh B W v_i = genEigenvalues hB hW i ∧
    ∀ v : Fin p → ℝ, v ≠ 0 → (∀ j : Fin p, j < i → (fun m ↦ V m j) ⬝ᵥ S *ᵥ v = 0) →
      fisherRayleigh B W v ≤ genEigenvalues hB hW i := by
  intro V v_i
  have hbasis := isPencilEigenbasis_genEigenvectorMat hB hW
  have hS : S = c⁻¹ • W := by rw [hWS, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  refine ⟨hbasis.col_ne_zero i, fun j hj ↦ ?_, ?_, fun v hv horth ↦ ?_⟩
  · rw [hS, smul_mulVec, dotProduct_smul, hbasis.col_dotProduct_mulVec_eq_zero_of_ne hj.ne,
      smul_zero]
  · rw [fisherRayleigh_def]; exact ((hbasis.isPencilEigenpair i).eq_rayleigh_div_of_posDef hW).symm
  · obtain ⟨-, hW_quad, hB_quad⟩ := quadForms_in_genEigenbasis hB hW v
    set α : Fin p → ℝ := Vᵀ *ᵥ (W *ᵥ v)
    have hα_zero (j : Fin p) (hj : j < i) : α j = 0 := by
      have h2 := horth j hj
      rw [hS, smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
      simpa only [α, mulVec, dotProduct, transpose_apply] using
        (mul_eq_zero.mp h2).resolve_left (inv_ne_zero hc.ne')
    have hden_pos : 0 < v ⬝ᵥ W *ᵥ v := by
      simpa only [star_trivial] using hW.dotProduct_mulVec_pos hv
    rw [fisherRayleigh_def, div_le_iff₀ hden_pos, hW_quad, hB_quad, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hji : j < i
    · simp [hα_zero j hji]
    · nlinarith [genEigenvalues_antitone hB hW (not_lt.mp hji), sq_nonneg (α j)]

/-- **Sequential constrained maximization of Fisher's Rayleigh quotient (`S`-orthonormal scaling)**:
For any `i : Fin p` and `S` with `W = c • S` (`c > 0`), the `S`-orthonormalized `i`-th generalized
eigenvector `v_i = √c • (genEigenvectorMat hB hW · i)` of `(B, W)` is nonzero, satisfies
`v_iᵀ S v_i = 1`, is `S`-orthogonal to `v_j` for `j < i`, achieves
`fisherRayleigh B W v_i = λ_i`, and maximizes `fisherRayleigh B W v` over nonzero `v`
`S`-orthogonal to `v_j` (`j < i`). -/
theorem isMax_fisherRayleigh_ith_scaled_genEigenvector {B W S : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) {c : ℝ} (hc : 0 < c) (hWS : W = c • S) (i : Fin p) :
    let v : Fin p → Fin p → ℝ := fun j ↦ Real.sqrt c • (fun m ↦ genEigenvectorMat hB hW m j)
    (v i ≠ 0) ∧
    (v i ⬝ᵥ S *ᵥ v i = 1) ∧
    (∀ j : Fin p, j < i → v j ⬝ᵥ S *ᵥ v i = 0) ∧
    fisherRayleigh B W (v i) = genEigenvalues hB hW i ∧
    ∀ u : Fin p → ℝ, u ≠ 0 → (∀ j : Fin p, j < i → v j ⬝ᵥ S *ᵥ u = 0) →
      fisherRayleigh B W u ≤ genEigenvalues hB hW i := by
  intro v
  have hsqrt_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hith := isMax_fisherRayleigh_ith_genEigenvector hB hW hc hWS i
  have hS : S = c⁻¹ • W := by rw [hWS, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hbasis := isPencilEigenbasis_genEigenvectorMat hB hW
  obtain ⟨hVtWV, -⟩ := isPencilEigenbasis_iff.mp hbasis
  refine ⟨smul_ne_zero hsqrt_ne hith.1, ?_, fun j hj ↦ ?_, ?_, fun u hu horth ↦ ?_⟩
  · have hii : (fun m ↦ genEigenvectorMat hB hW m i) ⬝ᵥ
        W *ᵥ (fun m ↦ genEigenvectorMat hB hW m i) = 1 := by
      rw [Matrix.mul_assoc] at hVtWV
      simpa only [Matrix.one_apply_eq, Matrix.mul_apply, transpose_apply, mulVec, dotProduct] using
        congr_fun₂ hVtWV i i
    simp only [v, hS, smul_mulVec, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hii,
      mul_one]
    rw [mul_comm (Real.sqrt c), mul_assoc, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  · simp only [v, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hith.2.1 j hj, mul_zero, mul_zero]
  · rw [fisherRayleigh_smul B W hsqrt_ne, hith.2.2.1]
  · refine hith.2.2.2 u hu fun j hj ↦ ?_
    have h0 := horth j hj
    simp only [v, smul_dotProduct, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hsqrt_ne

/-- **First Fisher discriminant maximization**:
For `p > 0`, the first generalized eigenvector `v_0` of `(B, W)` maximizes `fisherRayleigh B W`
over all nonzero `v : Fin p → ℝ`, with maximum value `genEigenvalues hB hW ⟨0, hp⟩`. -/
theorem isMax_fisherRayleigh_first_genEigenvector {B W : Matrix (Fin p) (Fin p) ℝ}
    (hp : 0 < p) (hB : B.IsSymm) (hW : W.PosDef) :
    let v₀ : Fin p → ℝ := fun m ↦ genEigenvectorMat hB hW m ⟨0, hp⟩
    v₀ ≠ 0 ∧ fisherRayleigh B W v₀ = genEigenvalues hB hW ⟨0, hp⟩ ∧
    ∀ v : Fin p → ℝ, v ≠ 0 → fisherRayleigh B W v ≤ genEigenvalues hB hW ⟨0, hp⟩ := by
  have h := isMax_fisherRayleigh_ith_genEigenvector hB hW zero_lt_one (one_smul ℝ W).symm ⟨0, hp⟩
  exact ⟨h.1, h.2.2.1, fun v hv ↦ h.2.2.2 v hv fun j hj ↦ absurd hj (Nat.not_lt_zero j.1)⟩

private lemma trace_transpose_mul_diagonal_le_sum_top {k : ℕ} (hk : k ≤ p)
    {d : Fin p → ℝ} (hd : Antitone d) {U : Matrix (Fin p) (Fin k) ℝ} (hU : Uᵀ * U = 1) :
    (Uᵀ * diagonal d * U).trace ≤ ∑ i : Fin k, d (Fin.castLE hk i) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  let m : Fin p := ⟨k - 1, by omega⟩
  let w : Fin p → ℝ := fun r ↦ ∑ j : Fin k, (U r j) ^ 2
  have hw0 (r : Fin p) : 0 ≤ w r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrow_le_one (r : Fin p) : w r ≤ 1 := by
    let er : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single r 1
    have her : ⟪er, (U * Uᵀ).toEuclideanLin er⟫_ℝ = w r := by
      simp [er, w, sq, EuclideanSpace.inner_single_left, Matrix.toEuclideanLin, Matrix.mulVec,
        dotProduct]
    rw [← her]
    exact (real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm _ _)
        (norm_nonneg _)).trans <| (by simp [er] : _ = Matrix.spectralNorm (U * Uᵀ)).le.trans <|
          Matrix.spectralNorm_orthonormalProjMat_le_one (isOrthonormalCols_iff.mpr hU)
  have hsum_row : ∑ r : Fin p, w r = (k : ℝ) := by
    dsimp only [w]; rw [Finset.sum_comm]
    have hcol (j : Fin k) : ∑ r : Fin p, (U r j) ^ 2 = 1 := by
      simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq, sq] using
        congr_fun₂ hU j j
    simp [hcol]
  have htr : (Uᵀ * diagonal d * U).trace = ∑ r : Fin p, d r * w r := by
    rw [Matrix.mul_assoc, trace_mul_comm Uᵀ, Matrix.mul_assoc, Matrix.trace]
    simp only [Matrix.diag_apply, diagonal_mul]
    simp only [w, Matrix.mul_apply, transpose_apply]
    exact Finset.sum_congr rfl fun r _ ↦
      congrArg (d r * ·) (Finset.sum_congr rfl fun j _ ↦ (sq (U r j)).symm)
  have hbi : (Finset.univ.filter (fun r : Fin p ↦ (r : ℕ) < k)) =
      Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  have htop : ∑ r : Fin p, (if (r : ℕ) < k then (1 : ℝ) else 0) = (k : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one,
      hbi, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsum_top : ∑ i : Fin k, d (Fin.castLE hk i) =
      ∑ r : Fin p, d r * (if (r : ℕ) < k then (1 : ℝ) else 0) := by
    have hmap : ∑ r ∈ Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩, d r =
        ∑ i : Fin k, d (Fin.castLE hk i) := Finset.sum_map _ _ _
    rw [← hmap, ← hbi, Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [htr, hsum_top, ← sub_nonneg, ← Finset.sum_sub_distrib]
  have hshift : ∑ r : Fin p, (d r * (if (r : ℕ) < k then (1 : ℝ) else 0) - d r * w r) =
      ∑ r : Fin p, (d r - d m) * ((if (r : ℕ) < k then (1 : ℝ) else 0) - w r) := by
    have hconst : ∑ r : Fin p, d m * ((if (r : ℕ) < k then (1 : ℝ) else 0) - w r) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, htop, hsum_row, sub_self, mul_zero]
    have hdiff : ∑ r : Fin p, (d r - d m) * ((if (r : ℕ) < k then (1 : ℝ) else 0) - w r) =
        ∑ r : Fin p, (d r * (if (r : ℕ) < k then (1 : ℝ) else 0) - d r * w r) -
          ∑ r : Fin p, d m * ((if (r : ℕ) < k then (1 : ℝ) else 0) - w r) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [hshift]; refine Finset.sum_nonneg fun r _ ↦ ?_
  by_cases hr : (r : ℕ) < k
  · simp only [hr, ↓reduceIte]
    exact mul_nonneg (sub_nonneg.mpr (hd (show r ≤ m by rw [Fin.le_def]; dsimp [m]; omega)))
      (sub_nonneg.mpr (hrow_le_one r))
  · simp only [hr, ↓reduceIte, zero_sub]
    exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (hd (show m ≤ r by rw [Fin.le_def]; dsimp [m]; omega)))
      (neg_nonpos.mpr (hw0 r))

/-- **Constrained trace formulation of FDA, upper bound**:
For any `V ∈ ℝ^{p × k}` (`k ≤ p`) satisfying `Vᵀ W V = I_k`,
`tr(Vᵀ B V) ≤ ∑ i : Fin k, λ_i(B, W)`. -/
theorem trace_transpose_mul_le_sum_genEigenvalues_of_orth {k : ℕ} (hk : k ≤ p)
    {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef)
    {V : Matrix (Fin p) (Fin k) ℝ} (hV : Vᵀ * W * V = 1) :
    (Vᵀ * B * V).trace ≤ ∑ i : Fin k, genEigenvalues hB hW (Fin.castLE hk i) := by
  let V₀ := genEigenvectorMat hB hW
  have hbasis := isPencilEigenbasis_genEigenvectorMat hB hW
  obtain ⟨hV₀W, hV₀B⟩ := isPencilEigenbasis_iff.mp hbasis
  have hV₀_det : IsUnit V₀.det := (isUnit_iff_isUnit_det V₀).mp hbasis.isUnit
  let U : Matrix (Fin p) (Fin k) ℝ := V₀⁻¹ * V
  have hV_eq : V = V₀ * U := by
    dsimp only [U]; rw [← Matrix.mul_assoc, mul_nonsing_inv V₀ hV₀_det, Matrix.one_mul]
  have hU : Uᵀ * U = 1 := by
    calc Uᵀ * U = Uᵀ * (V₀ᵀ * W * V₀) * U := by rw [hV₀W, Matrix.mul_one]
      _ = (V₀ * U)ᵀ * W * (V₀ * U) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [← hV_eq, hV]
  have hB_eq : Vᵀ * B * V = Uᵀ * diagonal (genEigenvalues hB hW) * U := by
    rw [hV_eq]
    calc (V₀ * U)ᵀ * B * (V₀ * U)
        = Uᵀ * (V₀ᵀ * B * V₀) * U := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * diagonal (genEigenvalues hB hW) * U := by rw [hV₀B]
  rw [hB_eq]; exact trace_transpose_mul_diagonal_le_sum_top hk (genEigenvalues_antitone hB hW) hU

/-- **Constrained trace formulation of FDA, attainment**:
The first `k` columns `V_FDA` of `genEigenvectorMat hB hW` satisfy `V_FDAᵀ W V_FDA = I_k` and
`tr(V_FDAᵀ B V_FDA) = ∑ i : Fin k, λ_i(B, W)`. -/
theorem trace_transpose_mul_eq_sum_genEigenvalues_firstCols {k : ℕ} (hk : k ≤ p)
    {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef) :
    let V_FDA := (genEigenvectorMat hB hW).submatrix id (Fin.castLE hk)
    V_FDAᵀ * W * V_FDA = 1 ∧
      (V_FDAᵀ * B * V_FDA).trace = ∑ i : Fin k, genEigenvalues hB hW (Fin.castLE hk i) := by
  intro V_FDA
  have hbasis := isPencilEigenbasis_genEigenvectorMat hB hW
  obtain ⟨-, hV₀B⟩ := isPencilEigenbasis_iff.mp hbasis
  refine ⟨hbasis.transpose_submatrix_mul_mul_eq_one (Fin.castLE_injective hk), ?_⟩
  have hsub : V_FDAᵀ * B * V_FDA =
      diagonal (fun i : Fin k ↦ genEigenvalues hB hW (Fin.castLE hk i)) := by
    ext i j
    have h1 : (V_FDAᵀ * B * V_FDA) i j =
        ((genEigenvectorMat hB hW)ᵀ * B * genEigenvectorMat hB hW)
          (Fin.castLE hk i) (Fin.castLE hk j) := by simp [V_FDA, Matrix.mul_apply]
    rw [h1, hV₀B, diagonal_apply, diagonal_apply]; simp [(Fin.castLE_injective hk).eq_iff]
  rw [hsub, trace_diagonal]

/-- If `W.PosDef` and `V ∈ ℝ^{p × k}` has full column rank `k`, then `(Vᵀ * W * V).PosDef`. -/
theorem posDef_transpose_mul_of_rank_eq {k : ℕ} {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef)
    {V : Matrix (Fin p) (Fin k) ℝ} (hV : V.rank = k) : (Vᵀ * W * V).PosDef := by
  have hinj : Function.Injective V.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective V).mp (by simpa only [Fintype.card_fin] using hV)
  have hsymm : (Vᵀ * W * V).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      hW.isHermitian.isSymm.eq, Matrix.mul_assoc]
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun u hu ↦ ?_
  have hVu : V *ᵥ u ≠ 0 := fun h0 ↦ hu (hinj (by rw [h0, mulVec_zero]))
  rw [star_trivial, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    ← mulVec_mulVec]
  simpa only [star_trivial] using hW.dotProduct_mulVec_pos hVu

/-- **Generalized Rayleigh quotient trace formulation, upper bound**:
For `V ∈ ℝ^{p × k}` (`k ≤ p`) of rank `k`, `tr((Vᵀ W V)⁻¹ (Vᵀ B V)) ≤ ∑ i : Fin k, λ_i(B, W)`. -/
theorem trace_inv_mul_le_sum_genEigenvalues_of_rank_eq {k : ℕ} (hk : k ≤ p)
    {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef)
    {V : Matrix (Fin p) (Fin k) ℝ} (hV : V.rank = k) :
    ((Vᵀ * W * V)⁻¹ * (Vᵀ * B * V)).trace ≤
      ∑ i : Fin k, genEigenvalues hB hW (Fin.castLE hk i) := by
  obtain ⟨hRGR, hR_inv_sq⟩ := inv_sqrt_props (posDef_transpose_mul_of_rank_eq hW hV)
  let R : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (Vᵀ * W * V)
  have hR_inv_symm : (R⁻¹)ᵀ = R⁻¹ := sqrt_inv_isSymm _
  let Vtilde : Matrix (Fin p) (Fin k) ℝ := V * R⁻¹
  have hVtilde : Vtildeᵀ * W * Vtilde = 1 := by
    simpa only [Vtilde, R, transpose_mul, sqrt_inv_isSymm, Matrix.mul_assoc] using hRGR
  have htr : ((Vᵀ * W * V)⁻¹ * (Vᵀ * B * V)).trace = (Vtildeᵀ * B * Vtilde).trace := by
    calc ((Vᵀ * W * V)⁻¹ * (Vᵀ * B * V)).trace
        = (R⁻¹ * (R⁻¹ * (Vᵀ * B * V))).trace := by rw [← hR_inv_sq, Matrix.mul_assoc]
      _ = (R⁻¹ * (Vᵀ * B * V) * R⁻¹).trace := trace_mul_comm _ _
      _ = (Vtildeᵀ * B * Vtilde).trace := by
          simp only [Vtilde, transpose_mul, hR_inv_symm, Matrix.mul_assoc]
  rw [htr]; exact trace_transpose_mul_le_sum_genEigenvalues_of_orth hk hB hW hVtilde

/-- **Generalized Rayleigh quotient trace formulation, attainment**:
The first `k` columns `V_FDA` of `genEigenvectorMat hB hW` have rank `k` and attain
`tr((V_FDAᵀ W V_FDA)⁻¹ (V_FDAᵀ B V_FDA)) = ∑ i : Fin k, λ_i(B, W)`. -/
theorem trace_inv_mul_eq_sum_genEigenvalues_firstCols {k : ℕ} (hk : k ≤ p)
    {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef) :
    let V_FDA := (genEigenvectorMat hB hW).submatrix id (Fin.castLE hk)
    V_FDA.rank = k ∧ ((V_FDAᵀ * W * V_FDA)⁻¹ * (V_FDAᵀ * B * V_FDA)).trace =
      ∑ i : Fin k, genEigenvalues hB hW (Fin.castLE hk i) := by
  intro V_FDA
  obtain ⟨horth, htr⟩ := trace_transpose_mul_eq_sum_genEigenvalues_firstCols hk hB hW
  change V_FDAᵀ * W * V_FDA = 1 at horth; change (V_FDAᵀ * B * V_FDA).trace = _ at htr
  refine ⟨?_, by rw [horth, inv_one, Matrix.one_mul, htr]⟩
  have hinj : Function.Injective V_FDA.mulVec := fun u₁ u₂ h ↦ by
    have h' : (V_FDAᵀ * W * V_FDA) *ᵥ u₁ = (V_FDAᵀ * W * V_FDA) *ᵥ u₂ := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h]
    rwa [horth, one_mulVec, one_mulVec] at h'
  simpa only [Fintype.card_fin] using (Matrix.rank_eq_card_iff_mulVec_injective V_FDA).mpr hinj

end FDA

end Papers.arxiv_2211_08120

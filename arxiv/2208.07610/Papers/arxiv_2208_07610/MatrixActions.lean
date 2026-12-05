module

/- Source paper attribution (adapted work):
Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, Peter D. Grünwald,
"E-statistics, group invariance and anytime valid testing",
arXiv:2208.07610 (https://arxiv.org/abs/2208.07610, DOI: https://doi.org/10.1214/24-aos2394).
Copyright © 2022–2024 the authors. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranty (CC BY 4.0 Section 5). Adapted as an AI-generated Lean 4 formalization;
no endorsement by the authors is implied. -/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2208_07610.GroupFactorization
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank.Closed

/-!
# Linear and Affine Group Actions on Real Matrices

This module formalizes the concrete matrix group actions and Lebesgue multipliers from Section 3
(`rmk:assumptions_check`) of Pérez-Ortiz, Lardy, de Heide, and Grünwald (arXiv:2208.07610):

1. **General linear action on full-rank `d × n` real matrices (`rmk:assumptions_check` item 1)**:
   `GL(d, ℝ)` acts continuously by left matrix multiplication on `Matrix (Fin d) (Fin n) ℝ` and
   preserves the open subset `FullRankMatrix d n` of matrices of rank `d`
   (`isOpen_fullRankMatrix`). On `FullRankMatrix d n`, the action is free
   (`isFreeAction_gl_fullRankMatrix`) and proper (`properSMul_gl_fullRankMatrix`), and Lebesgue
   measure on `Matrix (Fin d) (Fin n) ℝ` is relatively left-invariant with multiplier
   `χ(g) = |det g|^n` (`glLebesgueMultiplier`, `isRelativelyLeftInvariantMeasure_volume_gl`).
2. **Affine linear action on `d × n` real matrices (`rmk:assumptions_check` item 2)**:
   the affine linear group `AffineLinearGroup d` (`AL(d) = GL(d, ℝ) ⋉ ℝ^d`)
   is a topological group acting continuously and columnwise on `Matrix (Fin d) (Fin n) ℝ` via
   `((A, b) • X)_{i, j} = (A * X)_{i, j} + b_i`, and Lebesgue measure is relatively left-invariant
   with multiplier `χ(A, v) = |det A|^n` (`affineLebesgueMultiplier`,
   `isRelativelyLeftInvariantMeasure_volume_affine`). On matrices of full affine rank `d`
   (`FullAffineRankMatrix d m`, where `colDiffMatrix X` has rank `d`), the
   `AL(d)` action is both free (`isFreeAction_affine_fullAffineRankMatrix`) and proper
   (`properSMul_affine_fullAffineRankMatrix`), with concrete inhabitedness witnesses in
   `exists_fullRankMatrix_and_fullAffineRankMatrix_witness`.

## Main declarations

* `Papers.«arxiv-2208.07610».FullRankMatrix`,
  `Papers.«arxiv-2208.07610».isOpen_fullRankMatrix`,
  `Papers.«arxiv-2208.07610».isFreeAction_gl_fullRankMatrix`,
  `Papers.«arxiv-2208.07610».properSMul_gl_fullRankMatrix`,
  `Papers.«arxiv-2208.07610».glLebesgueMultiplier`,
  `Papers.«arxiv-2208.07610».isRelativelyLeftInvariantMeasure_volume_gl`.
* `Papers.«arxiv-2208.07610».AffineLinearGroup`,
  `Papers.«arxiv-2208.07610».affineLebesgueMultiplier`,
  `Papers.«arxiv-2208.07610».isRelativelyLeftInvariantMeasure_volume_affine`,
  `Papers.«arxiv-2208.07610».not_isFreeAction_affine_fullRankMatrix`,
  `Papers.«arxiv-2208.07610».not_properSMul_affine_fullRankMatrix`.
* `Papers.«arxiv-2208.07610».colDiffMatrix`,
  `Papers.«arxiv-2208.07610».FullAffineRankMatrix`,
  `Papers.«arxiv-2208.07610».isFreeAction_affine_fullAffineRankMatrix`,
  `Papers.«arxiv-2208.07610».properSMul_affine_fullAffineRankMatrix`,
  `Papers.«arxiv-2208.07610».exists_fullRankMatrix_and_fullAffineRankMatrix_witness`.

## Source correspondence

* `HaarPaper.tex`:
  - `rmk:assumptions_check` (item 1): `FullRankMatrix`, `isOpen_fullRankMatrix`,
    `isFreeAction_gl_fullRankMatrix`, `properSMul_gl_fullRankMatrix`, `glLebesgueMultiplier`,
    `isRelativelyLeftInvariantMeasure_volume_gl`.
  - `rmk:assumptions_check` (item 2): `AffineLinearGroup`, `affineLebesgueMultiplier`,
    `isRelativelyLeftInvariantMeasure_volume_affine`,
    `not_isFreeAction_affine_fullRankMatrix`, `not_properSMul_affine_fullRankMatrix`,
    `colDiffMatrix`, `FullAffineRankMatrix`, `isFreeAction_affine_fullAffineRankMatrix`,
    `properSMul_affine_fullAffineRankMatrix`,
    `exists_fullRankMatrix_and_fullAffineRankMatrix_witness`.

-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2208_07610

/-! ### 1. General linear action on full-rank `d × n` matrices (`rmk:assumptions_check` item 1) -/

section GLMatrixAction

/-- Full-row-rank `d × n` real matrices: `{X : Matrix (Fin d) (Fin n) ℝ | X.rank = d}`. -/
abbrev FullRankMatrix (d n : ℕ) : Type :=
  {X : Matrix (Fin d) (Fin n) ℝ // X.rank = d}

/-- Left multiplication action of `GL (Fin d) ℝ` on `Matrix (Fin d) (Fin n) ℝ`. -/
scoped instance instMulActionGLMatrix (d n : ℕ) :
    MulAction (GL (Fin d) ℝ) (Matrix (Fin d) (Fin n) ℝ) where
  smul g X := (g : Matrix (Fin d) (Fin d) ℝ) * X
  one_smul X := by simp
  mul_smul g₁ g₂ X := by simp [Matrix.mul_assoc]

/-- Evaluation of the `GL (Fin d) ℝ` action on `Matrix (Fin d) (Fin n) ℝ`. -/
@[scoped simp, scoped grind =]
lemma gl_smul_matrix_def {d n : ℕ} (g : GL (Fin d) ℝ) (X : Matrix (Fin d) (Fin n) ℝ) :
    g • X = (g : Matrix (Fin d) (Fin d) ℝ) * X :=
  rfl

/-- Continuous action of `GL (Fin d) ℝ` on `Matrix (Fin d) (Fin n) ℝ`. -/
scoped instance instContinuousSMulGLMatrix (d n : ℕ) :
    ContinuousSMul (GL (Fin d) ℝ) (Matrix (Fin d) (Fin n) ℝ) where
  continuous_smul := (Units.continuous_val.comp continuous_fst).matrix_mul continuous_snd

/-- Left multiplication by `GL (Fin d) ℝ` preserves matrix rank and restricts to
`FullRankMatrix d n`. -/
scoped instance instMulActionGLFullRankMatrix (d n : ℕ) :
    MulAction (GL (Fin d) ℝ) (FullRankMatrix d n) where
  smul g X := ⟨(g : Matrix (Fin d) (Fin d) ℝ) * X.1, by
    rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_invertible _), X.2]⟩
  one_smul X := Subtype.ext <| by
    change ((1 : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) * X.1 = X.1
    rw [Units.val_one, Matrix.one_mul]
  mul_smul g₁ g₂ X := Subtype.ext <| by
    change ((g₁ * g₂ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) * X.1 =
      (g₁ : Matrix (Fin d) (Fin d) ℝ) * ((g₂ : Matrix (Fin d) (Fin d) ℝ) * X.1)
    rw [Units.val_mul, Matrix.mul_assoc]

/-- Coercion of the `GL (Fin d) ℝ` action on `FullRankMatrix d n` to underlying matrices. -/
@[scoped simp, scoped grind =]
lemma gl_smul_fullRankMatrix_val {d n : ℕ} (g : GL (Fin d) ℝ) (X : FullRankMatrix d n) :
    (g • X).1 = (g : Matrix (Fin d) (Fin d) ℝ) * X.1 :=
  rfl

/-- For a full-row-rank `d × n` real matrix `X`, the square Gram matrix `X * Xᵀ` is invertible
(`det (X * Xᵀ) ≠ 0`). -/
lemma det_mul_transpose_ne_zero_of_rank_eq {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    (hX : X.rank = d) : (X * Xᵀ).det ≠ 0 := by
  have hrank : (X * Xᵀ).rank = Fintype.card (Fin d) := by
    rw [Matrix.rank_self_mul_transpose, hX, Fintype.card_fin]
  have hsurj : (X * Xᵀ).mulVec.Surjective := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrank
  have hunit : IsUnit (X * Xᵀ) := by
    have hbij : Function.Bijective (X * Xᵀ).mulVecLin :=
      ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    let e := LinearEquiv.ofBijective (X * Xᵀ).mulVecLin hbij
    have hlin : Matrix.toLin' (X * Xᵀ) = (e : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) := rfl
    have hdet_ne : (X * Xᵀ).det ≠ 0 := by
      rw [← LinearMap.det_toLin', hlin]
      exact (LinearEquiv.isUnit_det' e).ne_zero
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet_ne.isUnit
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- The subset `{X : Matrix (Fin d) (Fin n) ℝ | X.rank = d}` is open in
`Matrix (Fin d) (Fin n) ℝ`. -/
lemma isOpen_fullRankMatrix (d n : ℕ) :
    IsOpen {X : Matrix (Fin d) (Fin n) ℝ | X.rank = d} := by
  have hEq : {X : Matrix (Fin d) (Fin n) ℝ | X.rank = d} =
      {X : Matrix (Fin d) (Fin n) ℝ | X.mulVec.Surjective} := by
    ext X
    simp [Matrix.mulVec_surjective_iff_rank_eq_card]
  rw [hEq]
  exact Matrix.isOpen_setOfPred_mulVec_surjective

/-- The action of `GL(d, ℝ)` on `FullRankMatrix d n` is free (`rmk:assumptions_check` item 1). -/
theorem isFreeAction_gl_fullRankMatrix (d n : ℕ) :
    IsFreeAction (GL (Fin d) ℝ) (FullRankMatrix d n) := by
  rw [isFreeAction_iff]
  intro g X hgX
  have hmul : (g : Matrix (Fin d) (Fin d) ℝ) * X.1 = X.1 := congrArg Subtype.val hgX
  have hgram : (g : Matrix (Fin d) (Fin d) ℝ) * (X.1 * X.1ᵀ) = X.1 * X.1ᵀ := by
    rw [← Matrix.mul_assoc, hmul]
  have hdet : (X.1 * X.1ᵀ).det ≠ 0 := det_mul_transpose_ne_zero_of_rank_eq X.2
  have hunit : IsUnit (X.1 * X.1ᵀ) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit
  obtain ⟨u, hu⟩ := hunit
  have hEq : (g : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    have h1 := congrArg (· * (u⁻¹ : Matrix (Fin d) (Fin d) ℝ)) hgram
    simpa [← hu, Matrix.mul_assoc] using h1
  exact Units.ext hEq

/-- Continuous action of `GL (Fin d) ℝ` on `FullRankMatrix d n`. -/
scoped instance instContinuousSMulGLFullRankMatrix (d n : ℕ) :
    ContinuousSMul (GL (Fin d) ℝ) (FullRankMatrix d n) where
  continuous_smul := Continuous.subtype_mk
    ((Units.continuous_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)) _

/-- Pointwise filter limit of rectangular real matrix multiplication. -/
private lemma tendsto_matrix_mul {α l m n : Type*} [Fintype m]
      {F : Filter α} {f : α → Matrix l m ℝ} {g : α → Matrix m n ℝ}
      {A : Matrix l m ℝ} {B : Matrix m n ℝ}
      (hf : Tendsto f F (𝓝 A)) (hg : Tendsto g F (𝓝 B)) :
      Tendsto (fun x ↦ f x * g x) F (𝓝 (A * B)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto (A, B)).comp (hf.prodMk_nhds hg)

/-- Pointwise filter limit of matrix transposition. -/
private lemma tendsto_matrix_transpose {α m n : Type*}
    {F : Filter α} {f : α → Matrix m n ℝ} {A : Matrix m n ℝ}
    (hf : Tendsto f F (𝓝 A)) :
    Tendsto (fun x ↦ (f x)ᵀ) F (𝓝 Aᵀ) :=
  (continuous_id.matrix_transpose.tendsto A).comp hf

/-- Nonsingular matrix inversion is continuous at every invertible real square matrix. -/
private lemma continuousAt_matrix_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hdet : A.det ≠ 0) : ContinuousAt Inv.inv A := by
  have hcont : ContinuousAt (fun B : Matrix (Fin d) (Fin d) ℝ ↦ (B.det)⁻¹ • B.adjugate) A :=
    ((continuousAt_inv₀ hdet).comp continuous_id.matrix_det.continuousAt).smul
      continuous_id.matrix_adjugate.continuousAt
  refine hcont.congr (Filter.Eventually.of_forall fun B ↦ ?_)
  change (B.det)⁻¹ • B.adjugate = B⁻¹
  rw [Matrix.inv_def, Ring.inverse_eq_inv']

/-- The action of `GL(d, ℝ)` on `FullRankMatrix d n` is proper (`rmk:assumptions_check` item 1). -/
theorem properSMul_gl_fullRankMatrix (d n : ℕ) :
    ProperSMul (GL (Fin d) ℝ) (FullRankMatrix d n) := by
  rw [properSMul_iff_continuousSMul_ultrafilter_tendsto_t2]
  refine ⟨inferInstance, fun 𝒰 Y X hlim ↦ ?_⟩
  have hlim1 : Tendsto (fun p : GL (Fin d) ℝ × FullRankMatrix d n ↦ (p.1 • p.2).1) 𝒰 (𝓝 Y.1) :=
    (continuous_subtype_val.comp continuous_fst).tendsto (Y, X) |>.comp hlim
  have hlim2 : Tendsto (fun p : GL (Fin d) ℝ × FullRankMatrix d n ↦ p.2.1) 𝒰 (𝓝 X.1) :=
    (continuous_subtype_val.comp continuous_snd).tendsto (Y, X) |>.comp hlim
  have hdetX : (X.1 * X.1ᵀ).det ≠ 0 := det_mul_transpose_ne_zero_of_rank_eq X.2
  have hdetY : (Y.1 * Y.1ᵀ).det ≠ 0 := det_mul_transpose_ne_zero_of_rank_eq Y.2
  let M : Matrix (Fin d) (Fin d) ℝ := (Y.1 * X.1ᵀ) * (X.1 * X.1ᵀ)⁻¹
  let N : Matrix (Fin d) (Fin d) ℝ := (X.1 * Y.1ᵀ) * (Y.1 * Y.1ᵀ)⁻¹
  have hgramX_lim : Tendsto (fun p : GL (Fin d) ℝ × FullRankMatrix d n ↦ p.2.1 * p.2.1ᵀ)
      𝒰 (𝓝 (X.1 * X.1ᵀ)) := tendsto_matrix_mul hlim2 (tendsto_matrix_transpose hlim2)
  have hgramX_inv_lim :
      Tendsto (fun p : GL (Fin d) ℝ × FullRankMatrix d n ↦ (p.2.1 * p.2.1ᵀ)⁻¹)
        𝒰 (𝓝 (X.1 * X.1ᵀ)⁻¹) :=
    (continuousAt_matrix_inv hdetX).tendsto.comp hgramX_lim
  have hg_val_lim : Tendsto (fun p : GL (Fin d) ℝ × FullRankMatrix d n ↦
      (p.1 : Matrix (Fin d) (Fin d) ℝ)) 𝒰 (𝓝 M) := by
    have hprod_lim : Tendsto (fun p : GL (Fin d) ℝ × FullRankMatrix d n ↦
        ((p.1 • p.2).1 * p.2.1ᵀ) * (p.2.1 * p.2.1ᵀ)⁻¹) 𝒰 (𝓝 M) :=
      tendsto_matrix_mul (tendsto_matrix_mul hlim1 (tendsto_matrix_transpose hlim2)) hgramX_inv_lim
    refine hprod_lim.congr' (Filter.Eventually.of_forall fun p ↦ ?_)
    have hdetp : (p.2.1 * p.2.1ᵀ).det ≠ 0 := det_mul_transpose_ne_zero_of_rank_eq p.2.2
    rw [gl_smul_fullRankMatrix_val,
      Matrix.mul_assoc (p.1 : Matrix (Fin d) (Fin d) ℝ) p.2.1 p.2.1ᵀ, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdetp.isUnit, Matrix.mul_one]
  have hgramY_lim : Tendsto (fun p : GL (Fin d) ℝ × FullRankMatrix d n ↦
      (p.1 • p.2).1 * (p.1 • p.2).1ᵀ) 𝒰 (𝓝 (Y.1 * Y.1ᵀ)) :=
    tendsto_matrix_mul hlim1 (tendsto_matrix_transpose hlim1)
  have hgramY_inv_lim :
      Tendsto (fun p : GL (Fin d) ℝ × FullRankMatrix d n ↦
        ((p.1 • p.2).1 * (p.1 • p.2).1ᵀ)⁻¹) 𝒰 (𝓝 (Y.1 * Y.1ᵀ)⁻¹) :=
    (continuousAt_matrix_inv hdetY).tendsto.comp hgramY_lim
  have hg_inv_lim : Tendsto (fun p : GL (Fin d) ℝ × FullRankMatrix d n ↦
      ((p.1⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) 𝒰 (𝓝 N) := by
    have hprod_lim : Tendsto (fun p : GL (Fin d) ℝ × FullRankMatrix d n ↦
        (p.2.1 * (p.1 • p.2).1ᵀ) * ((p.1 • p.2).1 * (p.1 • p.2).1ᵀ)⁻¹) 𝒰 (𝓝 N) :=
      tendsto_matrix_mul (tendsto_matrix_mul hlim2 (tendsto_matrix_transpose hlim1)) hgramY_inv_lim
    refine hprod_lim.congr' (Filter.Eventually.of_forall fun p ↦ ?_)
    have hdetpY : ((p.1 • p.2).1 * (p.1 • p.2).1ᵀ).det ≠ 0 :=
      det_mul_transpose_ne_zero_of_rank_eq (p.1 • p.2).2
    have hre : p.2.1 = ((p.1⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) * (p.1 • p.2).1 := by
      simp [gl_smul_fullRankMatrix_val, ← Matrix.mul_assoc]
    conv_lhs =>
      rw [hre,
        Matrix.mul_assoc ((p.1⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
          (p.1 • p.2).1 (p.1 • p.2).1ᵀ,
        Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hdetpY.isUnit, Matrix.mul_one]
  have hMN : M * N = 1 := by
    have h1 : Tendsto (fun p : GL (Fin d) ℝ × FullRankMatrix d n ↦
        (p.1 : Matrix (Fin d) (Fin d) ℝ) * ((p.1⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ))
        𝒰 (𝓝 (M * N)) := tendsto_matrix_mul hg_val_lim hg_inv_lim
    have hconst : (fun p : GL (Fin d) ℝ × FullRankMatrix d n ↦
        (p.1 : Matrix (Fin d) (Fin d) ℝ) * ((p.1⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) =
        fun _ ↦ 1 := by
      funext p
      exact Units.mul_inv p.1
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hNM : N * M = 1 := by
    have h1 : Tendsto (fun p : GL (Fin d) ℝ × FullRankMatrix d n ↦
        ((p.1⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) * (p.1 : Matrix (Fin d) (Fin d) ℝ))
        𝒰 (𝓝 (N * M)) := tendsto_matrix_mul hg_inv_lim hg_val_lim
    have hconst : (fun p : GL (Fin d) ℝ × FullRankMatrix d n ↦
        ((p.1⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) * (p.1 : Matrix (Fin d) (Fin d) ℝ)) =
        fun _ ↦ 1 := by
      funext p
      exact Units.inv_mul p.1
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  refine ⟨⟨M, N, hMN, hNM⟩, ?_⟩
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  exact hg_val_lim.prodMk_nhds ((MulOpposite.continuous_op.tendsto N).comp hg_inv_lim)

/-- The Lebesgue multiplier `g ↦ |det g|^n` as a group homomorphism `GL (Fin d) ℝ →* ℝ≥0`. -/
noncomputable def glLebesgueMultiplier (d n : ℕ) : GL (Fin d) ℝ →* ℝ≥0 where
  toFun g := (Real.toNNReal |(g : Matrix (Fin d) (Fin d) ℝ).det|) ^ n
  map_one' := by simp
  map_mul' g₁ g₂ := by
    simp [Matrix.det_mul, abs_mul, Real.toNNReal_mul (abs_nonneg _), mul_pow]

/-- Evaluation of `glLebesgueMultiplier`. -/
@[simp, grind =]
lemma glLebesgueMultiplier_apply {d n : ℕ} (g : GL (Fin d) ℝ) :
    glLebesgueMultiplier d n g = (Real.toNNReal |(g : Matrix (Fin d) (Fin d) ℝ).det|) ^ n :=
  rfl

/-- Left multiplication by `A : Matrix (Fin d) (Fin d) ℝ` on `Fin d → Fin n → ℝ` (viewed as
matrix entries) as a linear map. -/
private def matMulLeftFunLinearMap (d n : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (Fin d → Fin n → ℝ) →ₗ[ℝ] (Fin d → Fin n → ℝ) where
  toFun X i j := (A * Matrix.of X) i j
  map_add' X Y := by
    ext i j
    change (A * (Matrix.of X + Matrix.of Y)) i j =
      (A * Matrix.of X) i j + (A * Matrix.of Y) i j
    rw [Matrix.mul_add, Matrix.add_apply]
  map_smul' c X := by
    ext i j
    change (A * (c • Matrix.of X)) i j = c * (A * Matrix.of X) i j
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

/-- `matMulLeftFunLinearMap d n A` has determinant `A.det ^ n`. -/
private lemma det_matMulLeftFunLinearMap (d n : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.det (matMulLeftFunLinearMap d n A) = A.det ^ n := by
  let e : (Fin d → Fin n → ℝ) ≃ₗ[ℝ] (Fin d × Fin n → ℝ) :=
    { toFun := fun X ij ↦ X ij.1 ij.2
      invFun := fun f i j ↦ f (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L : (Fin d × Fin n → ℝ) →ₗ[ℝ] (Fin d × Fin n → ℝ) :=
    e.toLinearMap.comp ((matMulLeftFunLinearMap d n A).comp e.symm.toLinearMap)
  have hdet_eq : LinearMap.det (matMulLeftFunLinearMap d n A) = LinearMap.det L :=
    (LinearMap.det_conj (matMulLeftFunLinearMap d n A) e).symm
  rw [hdet_eq]
  let b := Pi.basisFun ℝ (Fin d × Fin n)
  rw [← LinearMap.det_toMatrix b]
  have hblock : LinearMap.toMatrix b b L = Matrix.blockDiagonal (fun _ : Fin n ↦ A) := by
    refine Matrix.ext fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_
    simp only [LinearMap.toMatrix_apply, b, Pi.basisFun_repr, Pi.basisFun_apply, L,
      LinearMap.comp_apply, LinearEquiv.coe_coe, e, matMulLeftFunLinearMap, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mul_apply, Matrix.of_apply, Matrix.blockDiagonal_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      simp [Pi.single_apply, Prod.mk.injEq]
    · have hne : ∀ x : Fin d, (x, j₁) ≠ (i₂, j₂) := fun _ h ↦ hj (congrArg Prod.snd h)
      simp [hj, hne]
  rw [hblock, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Lebesgue measure on `Matrix (Fin d) (Fin n) ℝ` is relatively left-invariant under `GL(d, ℝ)`
with multiplier `χ(g) = |det g|^n` (`rmk:assumptions_check` item 1). -/
theorem isRelativelyLeftInvariantMeasure_volume_gl (d n : ℕ) :
    IsRelativelyLeftInvariantMeasure (GL (Fin d) ℝ)
      (volume : Measure (Matrix (Fin d) (Fin n) ℝ)) (glLebesgueMultiplier d n) := by
  rw [isRelativelyLeftInvariantMeasure_iff]
  intro g
  let eₘ := Matrix.ofMeasurableEquiv (Fin d) (Fin n) ℝ
  have hv : (volume : Measure (Fin d → Fin n → ℝ)).map eₘ =
      (volume : Measure (Matrix (Fin d) (Fin n) ℝ)) :=
    (Matrix.volume_preserving_ofMeasurableEquiv (Fin d) (Fin n) ℝ).map_eq
  let f₀ := matMulLeftFunLinearMap d n (g : Matrix (Fin d) (Fin d) ℝ)
  have hdet_f : LinearMap.det f₀ = ((g : Matrix (Fin d) (Fin d) ℝ).det) ^ n :=
    det_matMulLeftFunLinearMap d n g
  have hdet_ne : LinearMap.det f₀ ≠ 0 := by
    rw [hdet_f]
    exact pow_ne_zero n (Matrix.isUnit_det_of_invertible _).ne_zero
  have hcomm : (g • · : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ) ∘ eₘ =
      eₘ ∘ f₀ := by
    funext X
    exact Matrix.ext fun _ _ ↦ rfl
  rw [← hv, Measure.map_map (continuous_const_smul g).measurable eₘ.measurable, hcomm,
    ← Measure.map_map eₘ.measurable f₀.continuous_of_finiteDimensional.measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := (volume : Measure (Fin d → Fin n → ℝ))) hdet_ne,
    Measure.map_smul _ eₘ.measurable.aemeasurable, hdet_f]
  congr 1
  have hd_pos : 0 < |(g : Matrix (Fin d) (Fin d) ℝ).det| :=
    abs_pos.mpr (Matrix.isUnit_det_of_invertible _).ne_zero
  rw [abs_inv, abs_pow, ENNReal.ofReal_inv_of_pos (pow_pos hd_pos n),
    ENNReal.ofReal_pow hd_pos.le, glLebesgueMultiplier_apply, ENNReal.coe_pow]
  rfl

end GLMatrixAction

/-! ### 2. Affine linear action and full affine rank (`rmk:assumptions_check` item 2) -/

section AffineMatrixAction

/-- The affine linear group `AL(d)` consisting of pairs `(A, b) ∈ GL(d, ℝ) × ℝ^d` with
group multiplication `(A, v)(B, u) = (AB, A u + v)` (`rmk:assumptions_check` item 2). -/
@[ext]
structure AffineLinearGroup (d : ℕ) where
  /-- The invertible linear part `A ∈ GL(d, ℝ)`. -/
  linear : GL (Fin d) ℝ
  /-- The translation vector `b ∈ ℝ^d`. -/
  translation : Fin d → ℝ

/-- Group structure on `AffineLinearGroup d`: `(A, v)(B, u) = (A B, A u + v)`. -/
instance instGroupAffineLinearGroup (d : ℕ) : Group (AffineLinearGroup d) where
  mul g h :=
    ⟨g.linear * h.linear,
      (g.linear : Matrix (Fin d) (Fin d) ℝ) *ᵥ h.translation + g.translation⟩
  one := ⟨1, 0⟩
  inv g :=
    ⟨g.linear⁻¹,
      -(((g.linear⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *ᵥ g.translation)⟩
  mul_assoc g₁ g₂ g₃ := by
    ext : 1
    · exact mul_assoc g₁.linear g₂.linear g₃.linear
    · change ((g₁.linear * g₂.linear : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *ᵥ
          g₃.translation + ((g₁.linear : Matrix (Fin d) (Fin d) ℝ) *ᵥ g₂.translation +
          g₁.translation) =
        (g₁.linear : Matrix (Fin d) (Fin d) ℝ) *ᵥ
          ((g₂.linear : Matrix (Fin d) (Fin d) ℝ) *ᵥ g₃.translation + g₂.translation) +
          g₁.translation
      rw [Units.val_mul, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
  one_mul g := by
    ext : 1
    · exact one_mul g.linear
    · change ((1 : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *ᵥ g.translation + 0 = g.translation
      rw [Units.val_one, Matrix.one_mulVec, add_zero]
  mul_one g := by
    ext : 1
    · exact mul_one g.linear
    · change (g.linear : Matrix (Fin d) (Fin d) ℝ) *ᵥ 0 + g.translation = g.translation
      rw [Matrix.mulVec_zero, zero_add]
  inv_mul_cancel g := by
    ext : 1
    · exact inv_mul_cancel g.linear
    · change ((g.linear⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *ᵥ g.translation +
        -(((g.linear⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *ᵥ g.translation) = 0
      exact add_neg_cancel _

/-- Linear part of a product in `AffineLinearGroup d`. -/
@[simp, grind =]
lemma affineLinearGroup_mul_linear {d : ℕ} (g h : AffineLinearGroup d) :
    (g * h).linear = g.linear * h.linear :=
  rfl

/-- Translation part of a product in `AffineLinearGroup d`. -/
@[simp, grind =]
lemma affineLinearGroup_mul_translation {d : ℕ} (g h : AffineLinearGroup d) :
    (g * h).translation =
      (g.linear : Matrix (Fin d) (Fin d) ℝ) *ᵥ h.translation + g.translation :=
  rfl

/-- Linear part of `1 : AffineLinearGroup d`. -/
@[simp, grind =]
lemma affineLinearGroup_one_linear {d : ℕ} : (1 : AffineLinearGroup d).linear = 1 :=
  rfl

/-- Translation part of `1 : AffineLinearGroup d`. -/
@[simp, grind =]
lemma affineLinearGroup_one_translation {d : ℕ} : (1 : AffineLinearGroup d).translation = 0 :=
  rfl

/-- Product topology on `AffineLinearGroup d` induced by `g ↦ (g.linear, g.translation)`. -/
instance instTopologicalSpaceAffineLinearGroup (d : ℕ) :
    TopologicalSpace (AffineLinearGroup d) :=
  TopologicalSpace.induced (fun g ↦ (g.linear, g.translation)) inferInstance

/-- `AffineLinearGroup d` is a topological group. -/
instance instIsTopologicalGroupAffineLinearGroup (d : ℕ) :
    IsTopologicalGroup (AffineLinearGroup d) where
  continuous_mul := by
    have hind : Topology.IsInducing (fun g : AffineLinearGroup d ↦ (g.linear, g.translation)) :=
      ⟨rfl⟩
    have hlin : Continuous (fun g : AffineLinearGroup d ↦ g.linear) :=
      continuous_fst.comp hind.continuous
    have htr : Continuous (fun g : AffineLinearGroup d ↦ g.translation) :=
      continuous_snd.comp hind.continuous
    rw [hind.continuous_iff]
    refine Continuous.prodMk ((hlin.comp continuous_fst).mul (hlin.comp continuous_snd)) ?_
    exact ((Units.continuous_val.comp (hlin.comp continuous_fst)).matrix_mulVec
      (htr.comp continuous_snd)).add (htr.comp continuous_fst)
  continuous_inv := by
    have hind : Topology.IsInducing (fun g : AffineLinearGroup d ↦ (g.linear, g.translation)) :=
      ⟨rfl⟩
    have hlin : Continuous (fun g : AffineLinearGroup d ↦ g.linear) :=
      continuous_fst.comp hind.continuous
    have htr : Continuous (fun g : AffineLinearGroup d ↦ g.translation) :=
      continuous_snd.comp hind.continuous
    rw [hind.continuous_iff]
    exact Continuous.prodMk hlin.inv
      ((Units.continuous_val.comp hlin.inv).matrix_mulVec htr).neg

/-- Columnwise action of `AL(d)` on `d × n` real matrices:
`((A, b) • X)_{i, j} = (A * X)_{i, j} + b_i` (`rmk:assumptions_check` item 2). -/
instance instMulActionAffineMatrix (d n : ℕ) :
    MulAction (AffineLinearGroup d) (Matrix (Fin d) (Fin n) ℝ) where
  smul g X := (g.linear : Matrix (Fin d) (Fin d) ℝ) * X + Matrix.of (fun i _ ↦ g.translation i)
  one_smul X := by
    change ((1 : AffineLinearGroup d).linear : Matrix (Fin d) (Fin d) ℝ) * X +
      Matrix.of (fun i _ ↦ (1 : AffineLinearGroup d).translation i) = X
    refine Matrix.ext fun i j ↦ ?_
    simp
  mul_smul g₁ g₂ X := by
    change ((g₁ * g₂).linear : Matrix (Fin d) (Fin d) ℝ) * X +
        Matrix.of (fun i _ ↦ (g₁ * g₂).translation i) =
      (g₁.linear : Matrix (Fin d) (Fin d) ℝ) *
        ((g₂.linear : Matrix (Fin d) (Fin d) ℝ) * X +
          Matrix.of (fun i _ ↦ g₂.translation i)) +
        Matrix.of (fun i _ ↦ g₁.translation i)
    refine Matrix.ext fun i j ↦ ?_
    simp [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mulVec, dotProduct, add_assoc]

/-- Entrywise evaluation of the `AL(d)` action on `Matrix (Fin d) (Fin n) ℝ`. -/
@[simp, grind =]
lemma affine_smul_matrix_apply {d n : ℕ} (g : AffineLinearGroup d)
    (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin d) (j : Fin n) :
    (g • X) i j = ((g.linear : Matrix (Fin d) (Fin d) ℝ) * X) i j + g.translation i :=
  rfl

/-- The affine action of `AL(d)` on `Matrix (Fin d) (Fin n) ℝ` is continuous. -/
instance instContinuousSMulAffineMatrix (d n : ℕ) :
    ContinuousSMul (AffineLinearGroup d) (Matrix (Fin d) (Fin n) ℝ) where
  continuous_smul := by
    have hind : Topology.IsInducing (fun g : AffineLinearGroup d ↦ (g.linear, g.translation)) :=
      ⟨rfl⟩
    have hlin : Continuous (fun g : AffineLinearGroup d ↦ g.linear) :=
      continuous_fst.comp hind.continuous
    have htr : Continuous (fun g : AffineLinearGroup d ↦ g.translation) :=
      continuous_snd.comp hind.continuous
    refine Continuous.add
      ((Units.continuous_val.comp (hlin.comp continuous_fst)).matrix_mul continuous_snd) ?_
    exact continuous_matrix fun i _ ↦ (continuous_apply i).comp (htr.comp continuous_fst)

/-- The Lebesgue multiplier `(A, v) ↦ |det A|^n` for `AL(d)` (`rmk:assumptions_check` item 2). -/
noncomputable def affineLebesgueMultiplier (d n : ℕ) : AffineLinearGroup d →* ℝ≥0 where
  toFun g := glLebesgueMultiplier d n g.linear
  map_one' := by simp
  map_mul' g₁ g₂ := (glLebesgueMultiplier d n).map_mul g₁.linear g₂.linear

/-- Evaluation of `affineLebesgueMultiplier`. -/
@[simp, grind =]
lemma affineLebesgueMultiplier_apply {d n : ℕ} (g : AffineLinearGroup d) :
    affineLebesgueMultiplier d n g =
      (Real.toNNReal |(g.linear : Matrix (Fin d) (Fin d) ℝ).det|) ^ n :=
  rfl

/-- Lebesgue measure on `Matrix (Fin d) (Fin n) ℝ` is relatively left-invariant under `AL(d)`
with multiplier `χ(A, v) = |det A|^n` (`rmk:assumptions_check` item 2). -/
theorem isRelativelyLeftInvariantMeasure_volume_affine (d n : ℕ) :
    IsRelativelyLeftInvariantMeasure (AffineLinearGroup d)
      (volume : Measure (Matrix (Fin d) (Fin n) ℝ)) (affineLebesgueMultiplier d n) := by
  rw [isRelativelyLeftInvariantMeasure_iff]
  intro g
  let eₘ := Matrix.ofMeasurableEquiv (Fin d) (Fin n) ℝ
  have hv : (volume : Measure (Fin d → Fin n → ℝ)).map eₘ =
      (volume : Measure (Matrix (Fin d) (Fin n) ℝ)) :=
    (Matrix.volume_preserving_ofMeasurableEquiv (Fin d) (Fin n) ℝ).map_eq
  let bFun : Fin d → Fin n → ℝ := fun i _ ↦ g.translation i
  let bMat : Matrix (Fin d) (Fin n) ℝ := Matrix.of bFun
  have hcomp : (g • · : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ) =
      (bMat + ·) ∘ (g.linear • ·) := by
    funext X
    refine Matrix.ext fun i j ↦ ?_
    simp [bMat, bFun, add_comm]
  have hb_meas : Measurable (bMat + · : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ) :=
    (continuous_const.add continuous_id).measurable
  have hb_inv : (volume : Measure (Matrix (Fin d) (Fin n) ℝ)).map (bMat + ·) = volume := by
    have htr_comm : (bMat + ·) ∘ eₘ = eₘ ∘ (bFun + ·) := by
      funext X
      exact Matrix.ext fun _ _ ↦ rfl
    rw [← hv, Measure.map_map hb_meas eₘ.measurable, htr_comm,
      ← Measure.map_map eₘ.measurable (measurable_const_add bFun),
      map_add_left_eq_self (volume : Measure (Fin d → Fin n → ℝ)) bFun]
  rw [hcomp, ← Measure.map_map hb_meas (continuous_const_smul g.linear).measurable,
    isRelativelyLeftInvariantMeasure_volume_gl d n g.linear,
    Measure.map_smul _ hb_meas.aemeasurable, hb_inv]
  rfl

/-- The `1 × 2` all-ones real matrix `[1, 1]` has rank `1`. -/
private lemma rank_ones_fin_one_two :
    (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)).rank = 1 := by
  let X : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hsurj : X.mulVec.Surjective := fun v ↦
    ⟨fun j ↦ if j = 0 then v 0 else 0, by
      ext i
      fin_cases i
      simp [X, Matrix.mulVec, dotProduct]⟩
  simpa [X] using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj

/-- Counterexample to freeness of the `AL(d)` action on rank-`d` `d × n` matrices when `n ≥ d + 1`
(`rmk:assumptions_check` item 2): for `d = 1, n = 2`, the matrix `X = [1, 1]` has rank `1`, yet
the non-identity element `g = (2, -1) ∈ AL(1)` satisfies `g • X = X`. -/
theorem not_isFreeAction_affine_fullRankMatrix :
    ∃ (X : Matrix (Fin 1) (Fin 2) ℝ) (g : AffineLinearGroup 1),
      X.rank = 1 ∧ g • X = X ∧ g ≠ 1 := by
  let X : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let A : GL (Fin 1) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of fun _ _ ↦ (2 : ℝ)) (by simp)
  let g : AffineLinearGroup 1 := ⟨A, fun _ ↦ (-1 : ℝ)⟩
  refine ⟨X, g, rank_ones_fin_one_two, ?_, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    fin_cases i
    simp only [affine_smul_matrix_apply, g, A, X, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
      Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.of_apply]
    norm_num
  · intro hg1
    have htr := congrArg AffineLinearGroup.translation hg1
    have h0 := congrFun htr 0
    simp [g] at h0

/-- Counterexample to properness of the `AL(d)` action on rank-`d` `d × n` matrices when
`n ≥ d + 1` (`rmk:assumptions_check` item 2): for `d = 1, n = 2`, the rank-`1` matrix `X = [1, 1]`
has noncompact stabilizer `{(a, 1 - a) : a ≠ 0}` in `AL(1)`. -/
theorem not_properSMul_affine_fullRankMatrix :
    ∃ X : Matrix (Fin 1) (Fin 2) ℝ,
      X.rank = 1 ∧ ¬ IsCompact {g : AffineLinearGroup 1 | g • X = X} := by
  let X : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  refine ⟨X, rank_ones_fin_one_two, fun hcomp ↦ ?_⟩
  have htr_cont : Continuous (fun g : AffineLinearGroup 1 ↦ g.translation 0) :=
    (continuous_apply 0).comp (continuous_snd.comp (Topology.IsInducing.continuous
      (f := fun g : AffineLinearGroup 1 ↦ (g.linear, g.translation)) ⟨rfl⟩))
  have himg_comp : IsCompact ((fun g : AffineLinearGroup 1 ↦ g.translation 0) ''
      {g : AffineLinearGroup 1 | g • X = X}) := hcomp.image htr_cont
  have hbdd : BddBelow ((fun g : AffineLinearGroup 1 ↦ g.translation 0) ''
      {g : AffineLinearGroup 1 | g • X = X}) := himg_comp.bddBelow
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨k, hk⟩ := exists_nat_gt (-M)
  let A_k : GL (Fin 1) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of fun _ _ ↦ ((k : ℝ) + 1))
      (by
        simp only [Matrix.det_fin_one, Matrix.of_apply]
        positivity)
  let g_k : AffineLinearGroup 1 := ⟨A_k, fun _ ↦ -(k : ℝ)⟩
  have hfix : g_k • X = X := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i
    simp [g_k, A_k, X, Matrix.mul_apply]
  have hmem : -(k : ℝ) ∈ (fun g : AffineLinearGroup 1 ↦ g.translation 0) ''
      {g : AffineLinearGroup 1 | g • X = X} := ⟨g_k, hfix, rfl⟩
  have hle : M ≤ -(k : ℝ) := hM hmem
  linarith

/-- Column-difference matrix `[x_0 - x_m, ..., x_{m-1} - x_m]` of a `d × (m + 1)` matrix `X`,
used to express full affine rank `d` for the `AL(d)` action (`rmk:assumptions_check` item 2). -/
def colDiffMatrix {d m : ℕ} (X : Matrix (Fin d) (Fin (m + 1)) ℝ) :
    Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun i j ↦ X i j.castSucc - X i (Fin.last m)

/-- Definitional unfolding of `colDiffMatrix`. -/
lemma colDiffMatrix_def {d m : ℕ} (X : Matrix (Fin d) (Fin (m + 1)) ℝ) :
    colDiffMatrix X = Matrix.of (fun i j ↦ X i j.castSucc - X i (Fin.last m)) :=
  rfl

/-- Entrywise evaluation of `colDiffMatrix`. -/
@[simp, grind =]
lemma colDiffMatrix_apply {d m : ℕ} (X : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (i : Fin d) (j : Fin m) :
    colDiffMatrix X i j = X i j.castSucc - X i (Fin.last m) :=
  rfl

/-- `colDiffMatrix` intertwines the affine action of `(A, b) ∈ AL(d)` with left multiplication by
`A ∈ GL(d, ℝ)`. -/
@[simp, grind =]
lemma colDiffMatrix_affine_smul {d m : ℕ} (g : AffineLinearGroup d)
    (X : Matrix (Fin d) (Fin (m + 1)) ℝ) :
    colDiffMatrix (g • X) = (g.linear : Matrix (Fin d) (Fin d) ℝ) * colDiffMatrix X := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [colDiffMatrix_apply, affine_smul_matrix_apply, add_sub_add_right_eq_sub,
    Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib]

/-- Continuity of `colDiffMatrix`. -/
lemma continuous_colDiffMatrix (d m : ℕ) :
    Continuous (colDiffMatrix (d := d) (m := m)) :=
  continuous_matrix fun i j ↦
    (continuous_id.matrix_elem i j.castSucc).sub (continuous_id.matrix_elem i (Fin.last m))

/-- Real `d × (m + 1)` matrices of full affine rank `d`, meaning that the column-difference matrix
`colDiffMatrix X` has rank `d`. -/
abbrev FullAffineRankMatrix (d m : ℕ) : Type :=
  {X : Matrix (Fin d) (Fin (m + 1)) ℝ // (colDiffMatrix X).rank = d}

/-- The affine action of `AL(d)` preserves affine rank and restricts to
`FullAffineRankMatrix d m`. -/
instance instMulActionAffineFullAffineRankMatrix (d m : ℕ) :
    MulAction (AffineLinearGroup d) (FullAffineRankMatrix d m) where
  smul g X := ⟨g • X.1, by
    rw [colDiffMatrix_affine_smul,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_invertible _), X.2]⟩
  one_smul X := Subtype.ext (one_smul _ X.1)
  mul_smul g₁ g₂ X := Subtype.ext (mul_smul g₁ g₂ X.1)

/-- Coercion of the `AL(d)` action on `FullAffineRankMatrix d m` to underlying matrices. -/
@[simp, grind =]
lemma affine_smul_fullAffineRankMatrix_val {d m : ℕ} (g : AffineLinearGroup d)
    (X : FullAffineRankMatrix d m) : (g • X).1 = g • X.1 :=
  rfl

/-- The action of `AL(d)` on `FullAffineRankMatrix d m` is continuous. -/
instance instContinuousSMulAffineFullAffineRankMatrix (d m : ℕ) :
    ContinuousSMul (AffineLinearGroup d) (FullAffineRankMatrix d m) where
  continuous_smul := Continuous.subtype_mk
    (continuous_smul.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _

/-- On `FullAffineRankMatrix d m` (matrices of full affine rank `d`), the columnwise action of
`AL(d)` is free (`rmk:assumptions_check` item 2). -/
theorem isFreeAction_affine_fullAffineRankMatrix (d m : ℕ) :
    IsFreeAction (AffineLinearGroup d) (FullAffineRankMatrix d m) := by
  rw [isFreeAction_iff]
  intro g X hgX
  have h1 : g • X.1 = X.1 := congrArg Subtype.val hgX
  have hdiff : g.linear • (⟨colDiffMatrix X.1, X.2⟩ : FullRankMatrix d m) =
      ⟨colDiffMatrix X.1, X.2⟩ := by
    apply Subtype.ext
    rw [gl_smul_fullRankMatrix_val, ← colDiffMatrix_affine_smul, h1]
  have hlin : g.linear = 1 := isFreeAction_gl_fullRankMatrix d m g.linear _ hdiff
  have htr : g.translation = 0 := by
    funext i
    have hlast := congrFun (congrFun h1 i) (Fin.last m)
    simp only [affine_smul_matrix_apply, hlin, Units.val_one, Matrix.one_mul,
      Pi.zero_apply] at hlast ⊢
    linarith
  exact AffineLinearGroup.ext hlin htr

/-- On `FullAffineRankMatrix d m` (matrices of full affine rank `d`), the columnwise action of
`AL(d)` is proper (`rmk:assumptions_check` item 2). -/
theorem properSMul_affine_fullAffineRankMatrix (d m : ℕ) :
    ProperSMul (AffineLinearGroup d) (FullAffineRankMatrix d m) := by
  rw [properSMul_iff_continuousSMul_ultrafilter_tendsto_t2]
  refine ⟨inferInstance, fun 𝒰 Y X hlim ↦ ?_⟩
  have hlim1 : Tendsto (fun p : AffineLinearGroup d × FullAffineRankMatrix d m ↦ (p.1 • p.2).1)
      𝒰 (𝓝 Y.1) := (continuous_subtype_val.comp continuous_fst).tendsto (Y, X) |>.comp hlim
  have hlim2 : Tendsto (fun p : AffineLinearGroup d × FullAffineRankMatrix d m ↦ p.2.1)
      𝒰 (𝓝 X.1) := (continuous_subtype_val.comp continuous_snd).tendsto (Y, X) |>.comp hlim
  -- Push the ultrafilter to `GL(d, ℝ) × FullRankMatrix d m` via `(g.linear, colDiffMatrix X)`
  let π : AffineLinearGroup d × FullAffineRankMatrix d m → GL (Fin d) ℝ × FullRankMatrix d m :=
    fun p ↦ (p.1.linear, ⟨colDiffMatrix p.2.1, p.2.2⟩)
  have hGL_proper : ProperSMul (GL (Fin d) ℝ) (FullRankMatrix d m) :=
    properSMul_gl_fullRankMatrix d m
  have hlim_gl : Tendsto
      (fun q : GL (Fin d) ℝ × FullRankMatrix d m ↦ (q.1 • q.2, q.2))
      (𝒰.map π) (𝓝 (⟨colDiffMatrix Y.1, Y.2⟩, ⟨colDiffMatrix X.1, X.2⟩)) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    refine Tendsto.prodMk_nhds ?_ ?_
    · rw [tendsto_subtype_rng]
      have hEq : (fun p : AffineLinearGroup d × FullAffineRankMatrix d m ↦
          ((π p).1 • (π p).2).1) = fun p ↦ colDiffMatrix (p.1 • p.2).1 := by
        funext p
        simp [π]
      rw [hEq]
      exact (continuous_colDiffMatrix d m).tendsto Y.1 |>.comp hlim1
    · rw [tendsto_subtype_rng]
      exact (continuous_colDiffMatrix d m).tendsto X.1 |>.comp hlim2
  obtain ⟨A, hA_lim⟩ :=
    (properSMul_iff_continuousSMul_ultrafilter_tendsto_t2.mp hGL_proper).2
      (𝒰.map π) ⟨colDiffMatrix Y.1, Y.2⟩ ⟨colDiffMatrix X.1, X.2⟩ hlim_gl
  rw [Ultrafilter.coe_map, tendsto_map'_iff] at hA_lim
  -- Recover the translation limit from the last column: `b = (g • X)_{·, last} - A *ᵥ X_{·, last}`
  let b : Fin d → ℝ := fun i ↦
    Y.1 i (Fin.last m) - ((A : Matrix (Fin d) (Fin d) ℝ) * X.1) i (Fin.last m)
  have hb_lim : Tendsto (fun p : AffineLinearGroup d × FullAffineRankMatrix d m ↦ p.1.translation)
      𝒰 (𝓝 b) := by
    rw [tendsto_pi_nhds]
    intro i
    have h1 : Tendsto (fun p : AffineLinearGroup d × FullAffineRankMatrix d m ↦
        (p.1 • p.2).1 i (Fin.last m)) 𝒰 (𝓝 (Y.1 i (Fin.last m))) :=
      (continuous_id.matrix_elem i (Fin.last m)).tendsto Y.1 |>.comp hlim1
    have h2 : Tendsto (fun p : AffineLinearGroup d × FullAffineRankMatrix d m ↦
        ((p.1.linear : Matrix (Fin d) (Fin d) ℝ) * p.2.1) i (Fin.last m)) 𝒰
        (𝓝 (((A : Matrix (Fin d) (Fin d) ℝ) * X.1) i (Fin.last m))) := by
      have hmul := tendsto_matrix_mul (Units.continuous_val.tendsto A |>.comp hA_lim) hlim2
      exact (continuous_id.matrix_elem i (Fin.last m)).tendsto _ |>.comp hmul
    refine (h1.sub h2).congr (fun p ↦ ?_)
    simp [affine_smul_fullAffineRankMatrix_val, affine_smul_matrix_apply]
  refine ⟨⟨A, b⟩, ?_⟩
  have hind : Topology.IsInducing (fun g : AffineLinearGroup d ↦ (g.linear, g.translation)) :=
    ⟨rfl⟩
  rw [hind.tendsto_nhds_iff]
  exact hA_lim.prodMk_nhds hb_lim

/-- Non-vacuity witness showing that `FullRankMatrix 2 2` (for `d = 2, n = 2`) and
`FullAffineRankMatrix 1 1` (for `d = 1, n = 2`, i.e. `m = 1`) are inhabited by concrete matrices:
the `2 × 2` identity matrix has rank `2`, and `[1, 0]` has column-difference matrix `[1]` of
rank `1`. -/
theorem exists_fullRankMatrix_and_fullAffineRankMatrix_witness :
    Nonempty (FullRankMatrix 2 2) ∧ Nonempty (FullAffineRankMatrix 1 1) := by
  refine ⟨⟨⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), ?_⟩⟩,
    ⟨⟨Matrix.of (fun _ j ↦ if j = 0 then (1 : ℝ) else 0), ?_⟩⟩⟩
  · have hsurj : (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec.Surjective :=
      fun v ↦ ⟨v, Matrix.one_mulVec v⟩
    simp [Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj]
  · have hEq : colDiffMatrix (Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦
        if j = 0 then (1 : ℝ) else 0)) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i
      fin_cases j
      simp [colDiffMatrix_apply]
    rw [hEq]
    have hsurj : (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec.Surjective :=
      fun v ↦ ⟨v, Matrix.one_mulVec v⟩
    simp [Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj]

end AffineMatrixAction

end Papers.arxiv_2208_07610

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Casazza, Laura De Carli, Tin T.
   Tran, "Piecewise scalable frames", arXiv:2203.12678, https://arxiv.org/abs/2203.12678, DOI:
   https://doi.org/10.1016/j.laa.2024.04.008. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12678.Characterizations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Piecewise Scalable Frames: Non-Scalable Bases, Lifted Frames, and Nonzero Piecewise Scaling

Explicit constructions of piecewise scalable finite frames in Euclidean spaces under standard Lean
axioms: non-scalable piecewise-scalable bases in dimension `≥ 2`, coordinate-lifted scalable
frames, and arbitrarily large frames in `ℝ⁴` admitting strictly nonzero piecewise scalings.

## Main declarations

- **Non-scalable piecewise-scalable bases**: `tiltedBasisVec`, `det_colMatrix_tiltedBasisVec`,
  `linearIndependent_tiltedBasisVec`, `isFrame_tiltedBasisVec`, `not_isScalable_tiltedBasisVec`,
  `isPiecewiseScalableWith_tiltedBasisVec`, `exists_basis_not_isScalable_and_isPiecewiseScalable`,
  `isScalable_basis_of_le_one`.
- **Coordinate-lifted scalable frames**: `liftedScalableFrame`, `isFrame_liftedScalableFrame`,
  `isPiecewiseScalableWith_liftedScalableFrame`, `isPiecewiseScalable_liftedScalableFrame`.
- **Frames in `ℝ⁴` with strictly nonzero piecewise scaling**: `pairVecFinFour`, `quadrupleBlockVec`,
  `nonZeroPiecewiseFrame`, `sparseScaleVec`, `isParseval_sparseScaleVec_nonZeroPiecewiseFrame`,
  `densePiecewiseScaleA`, `densePiecewiseScaleB`,
  `isParseval_densePiecewiseScale_nonZeroPiecewiseFrame`,
  `isPiecewiseScalableWith_nonZeroPiecewiseFrame`.

## Source correspondence

Corresponds to Peter G. Casazza, Laura De Carli, and Tin T. Tran, *Piecewise scalable frames*,
`arXiv:2203.12678` (`main.tex`), Section 2: Example
 (`lines 289–304`), coordinate-lifting example (`lines 308–312`), and `4(m + 1)`
block-frame example (`lines 319–336`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_12678

open ContinuousLinearMap FiniteFrame
open Module (finrank)
open scoped InnerProductSpace InnerProduct Matrix

/-! ### Shared Prefix-Projection Lifting Helpers -/

section PrefixLiftHelpers

private lemma canonicalProjPrefix_snoc {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    canonicalProjPrefix ℝ n (WithLp.toLp 2 (Fin.snoc (fun j ↦ v j) c)) =
      WithLp.toLp 2 (Fin.snoc (fun j ↦ v j) 0) := by
  ext j; exact Fin.lastCases (by simp) (fun k ↦ by simp [k.isLt]) j

private lemma one_sub_canonicalProjPrefix_single_last {n : ℕ} :
    (1 - canonicalProjPrefix ℝ n)
        (EuclideanSpace.single (Fin.last n) (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1))) =
      EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  have h0 : canonicalProjPrefix ℝ n
      (EuclideanSpace.single (Fin.last n) (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    ext j; exact Fin.lastCases (by simp) (fun k ↦ by simp [Fin.castSucc_ne_last]) j
  rw [sub_apply, one_apply_eq_self, h0, sub_zero]

private lemma single_last_ne_zero {n : ℕ} :
    (EuclideanSpace.single (Fin.last n) (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by
  intro h
  have h1 : (EuclideanSpace.single (Fin.last n) (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1)))
      (Fin.last n) = 0 := by rw [h]; rfl
  simp at h1

private lemma inner_snoc_snoc {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    ⟪(WithLp.toLp 2 (Fin.snoc (fun j ↦ u j) a) : EuclideanSpace ℝ (Fin (n + 1))),
      WithLp.toLp 2 (Fin.snoc (fun j ↦ v j) b)⟫_ℝ = ⟪u, v⟫_ℝ + a * b := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]; simp [mul_comm]

private def prefixRangeEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      LinearMap.range (canonicalProjPrefix ℝ (n := n + 1) n :
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) where
  toFun v := projToRange (canonicalProjPrefix ℝ n) (WithLp.toLp 2 (Fin.snoc (fun j ↦ v j) 0))
  map_add' u v := Subtype.ext <| by
    ext j; exact Fin.lastCases (by simp [canonicalProjPrefix_snoc])
      (fun k ↦ by simp [canonicalProjPrefix_snoc]) j
  map_smul' c v := Subtype.ext <| by
    ext j; exact Fin.lastCases (by simp [canonicalProjPrefix_snoc])
      (fun k ↦ by simp [canonicalProjPrefix_snoc]) j
  invFun w := WithLp.toLp 2 fun k : Fin n ↦ (w : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc k)
  left_inv v := by ext k; simp [canonicalProjPrefix_snoc]
  right_inv w := by
    obtain ⟨x, hx⟩ := w.2
    apply Subtype.ext; ext j; refine Fin.lastCases ?_ (fun k ↦ by simp) j
    simp only [coe_projToRange, ← hx]; simp
  norm_map' v := by
    have hsq : ‖projToRange (canonicalProjPrefix ℝ n)
        (WithLp.toLp 2 (Fin.snoc (fun j ↦ v j) 0))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, Submodule.coe_inner,
        coe_projToRange, canonicalProjPrefix_snoc, inner_snoc_snoc, mul_zero, add_zero]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma projToRange_canonicalProjPrefix_snoc {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    projToRange (canonicalProjPrefix ℝ n) (WithLp.toLp 2 (Fin.snoc (fun j ↦ v j) c)) =
      prefixRangeEquiv n v := by
  apply Subtype.ext
  dsimp only [prefixRangeEquiv, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [coe_projToRange, coe_projToRange, canonicalProjPrefix_snoc, canonicalProjPrefix_snoc]

end PrefixLiftHelpers

/-! ### Non-Scalable Piecewise-Scalable Bases -/

section TiltedBases

/-- The `(n + 1)`-element vector family in `EuclideanSpace ℝ (Fin (n + 1))` sending
`Fin.castSucc i` to `(y i, ε)` and `Fin.last n` to `(0, …, 0, 1)`. -/
def tiltedBasisVec {n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
  Fin.lastCases (EuclideanSpace.single (Fin.last n) (1 : ℝ))
    (fun i ↦ WithLp.toLp 2 (Fin.snoc (fun j ↦ y i j) ε))

/-- Definitional equation for `tiltedBasisVec`. -/
theorem tiltedBasisVec_def {n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    tiltedBasisVec y ε = Fin.lastCases (EuclideanSpace.single (Fin.last n) (1 : ℝ))
      (fun i ↦ WithLp.toLp 2 (Fin.snoc (fun j ↦ y i j) ε)) := by rfl

@[simp, grind =]
theorem tiltedBasisVec_apply {n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (k : Fin (n + 1)) :
    tiltedBasisVec y ε k = Fin.lastCases (EuclideanSpace.single (Fin.last n) (1 : ℝ))
      (fun i ↦ WithLp.toLp 2 (Fin.snoc (fun j ↦ y i j) ε)) k := by rfl

/-- Evaluation of `tiltedBasisVec y ε` on `Fin.castSucc i` yields `(y i, ε)`. -/
theorem tiltedBasisVec_castSucc {n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (i : Fin n) :
    tiltedBasisVec y ε (Fin.castSucc i) = WithLp.toLp 2 (Fin.snoc (fun j ↦ y i j) ε) := by simp

/-- Evaluation of `tiltedBasisVec y ε` at `Fin.last n` yields `(0, …, 0, 1)`. -/
theorem tiltedBasisVec_last {n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    tiltedBasisVec y ε (Fin.last n) = EuclideanSpace.single (Fin.last n) (1 : ℝ) := by simp

/-- The synthesis-matrix determinant of `tiltedBasisVec y ε` equals that of `y`. -/
theorem det_colMatrix_tiltedBasisVec {n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    (colMatrix (tiltedBasisVec y ε)).det = (colMatrix y).det := by
  rw [Matrix.det_succ_column _ (Fin.last n), Fin.sum_univ_castSucc]
  have hzero : ∑ i : Fin n,
      (-1 : ℝ) ^ ((Fin.castSucc i).val + (Fin.last n).val) *
        colMatrix (tiltedBasisVec y ε) (Fin.castSucc i) (Fin.last n) *
        ((colMatrix (tiltedBasisVec y ε)).submatrix
          (Fin.castSucc i).succAbove (Fin.last n).succAbove).det = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [Fin.castSucc_ne_last]
  have hsub : (colMatrix (tiltedBasisVec y ε)).submatrix
      (Fin.last n).succAbove (Fin.last n).succAbove = colMatrix y := by
    ext k ℓ; simp [Fin.succAbove_last]
  have hsign : (-1 : ℝ) ^ ((Fin.last n).val + (Fin.last n).val) = 1 := by
    change (-1 : ℝ) ^ (n + n) = 1; rw [← two_mul, pow_mul]; norm_num
  rw [hzero, zero_add, hsub, hsign]; simp

private lemma det_colMatrix_ne_zero_of_orthogonal {n : ℕ}
    {y : Fin n → EuclideanSpace ℝ (Fin n)} (hy_ne : ∀ i, y i ≠ 0)
    (hy_orth : Pairwise fun i j ↦ ⟪y i, y j⟫_ℝ = 0) :
    (colMatrix y).det ≠ 0 := by
  have hgram : (colMatrix y)ᵀ * colMatrix y = Matrix.diagonal fun i ↦ ‖y i‖ ^ 2 := by
    ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have hsum : ∑ k : Fin n, (colMatrix y)ᵀ i k * colMatrix y k j = ⟪y j, y i⟫_ℝ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hsum]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hy_orth (Ne.symm hij)]
  have hdet_prod : ((colMatrix y)ᵀ * colMatrix y).det ≠ 0 := by
    rw [hgram, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hy_ne i))
  rw [Matrix.det_mul, Matrix.det_transpose] at hdet_prod
  exact left_ne_zero_of_mul hdet_prod

private lemma linearIndependent_of_det_colMatrix_ne_zero {m : ℕ}
    {Φ : Fin m → EuclideanSpace ℝ (Fin m)} (hdet : (colMatrix Φ).det ≠ 0) :
    LinearIndependent ℝ Φ := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hmv : colMatrix Φ *ᵥ g = 0 := by
    ext j; have hj : (∑ i : Fin m, g i • Φ i) j = 0 := by rw [hg]; rfl
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
  have hg0 : g = 0 := by
    rw [← Matrix.one_mulVec g, ← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      ← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_zero]
  exact congrFun hg0

/-- For any orthogonal basis `y` of `EuclideanSpace ℝ (Fin n)` and `ε : ℝ`, the synthesis matrix
of `tiltedBasisVec y ε` has nonzero determinant. -/
theorem det_colMatrix_tiltedBasisVec_ne_zero {n : ℕ} {y : Fin n → EuclideanSpace ℝ (Fin n)}
    (hy_ne : ∀ i, y i ≠ 0) (hy_orth : Pairwise fun i j ↦ ⟪y i, y j⟫_ℝ = 0) (ε : ℝ) :
    (colMatrix (tiltedBasisVec y ε)).det ≠ 0 :=
  (det_colMatrix_tiltedBasisVec y ε).symm ▸ det_colMatrix_ne_zero_of_orthogonal hy_ne hy_orth

/-- `tiltedBasisVec y ε` is linearly independent over `ℝ` via its synthesis determinant. -/
theorem linearIndependent_tiltedBasisVec {n : ℕ} {y : Fin n → EuclideanSpace ℝ (Fin n)}
    (hy_ne : ∀ i, y i ≠ 0) (hy_orth : Pairwise fun i j ↦ ⟪y i, y j⟫_ℝ = 0) (ε : ℝ) :
    LinearIndependent ℝ (tiltedBasisVec y ε) :=
  linearIndependent_of_det_colMatrix_ne_zero <|
    det_colMatrix_tiltedBasisVec_ne_zero hy_ne hy_orth ε

/-- `tiltedBasisVec y ε` is a finite frame for `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isFrame_tiltedBasisVec {n : ℕ} {y : Fin n → EuclideanSpace ℝ (Fin n)}
    (hy_ne : ∀ i, y i ≠ 0) (hy_orth : Pairwise fun i j ↦ ⟪y i, y j⟫_ℝ = 0) (ε : ℝ) :
    IsFrame ℝ (tiltedBasisVec y ε) := by
  have hli := linearIndependent_tiltedBasisVec hy_ne hy_orth ε
  have hcard : Fintype.card (Fin (n + 1)) = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
  rw [isFrame_iff_span_range_eq_top, ← coe_basisOfLinearIndependentOfCardEqFinrank hli hcard]
  exact (basisOfLinearIndependentOfCardEqFinrank hli hcard).span_eq

/-- For `1 ≤ n` and `0 < ε`, `tiltedBasisVec y ε` is not scalable because its first vector has
inner product `ε ≠ 0` with the final standard basis vector. -/
theorem not_isScalable_tiltedBasisVec {n : ℕ} (hn : 1 ≤ n)
    {y : Fin n → EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε) :
    ¬ IsScalable ℝ (tiltedBasisVec y ε) := by
  have hcard : Fintype.card (Fin (n + 1)) = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
  rw [isScalable_iff_orthogonal_basis hcard]; rintro ⟨_, horth⟩
  let i₀ : Fin n := ⟨0, hn⟩
  have h0 := horth (Fin.castSucc_ne_last i₀)
  have hval : ⟪tiltedBasisVec y ε (Fin.castSucc i₀), tiltedBasisVec y ε (Fin.last n)⟫_ℝ = ε := by
    rw [tiltedBasisVec_castSucc, tiltedBasisVec_last, PiLp.inner_apply, Fin.sum_univ_castSucc]
    have hpre : ∑ j : Fin n,
        (EuclideanSpace.single (Fin.last n) (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1)))
          (Fin.castSucc j) * y i₀ j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [Fin.castSucc_ne_last]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, RCLike.inner_apply, conj_trivial] at *
    rw [hpre, zero_add]; simp
  exact hε.ne' (hval.symm.trans h0)

/-- For any orthogonal basis `y` of `EuclideanSpace ℝ (Fin n)` and `ε : ℝ`, `tiltedBasisVec y ε`
is piecewise scalable with respect to `canonicalProjPrefix ℝ n`. -/
theorem isPiecewiseScalableWith_tiltedBasisVec {n : ℕ} {y : Fin n → EuclideanSpace ℝ (Fin n)}
    (hy_ne : ∀ i, y i ≠ 0) (hy_orth : Pairwise fun i j ↦ ⟪y i, y j⟫_ℝ = 0) (ε : ℝ) :
    IsPiecewiseScalableWith ℝ (canonicalProjPrefix ℝ n) (tiltedBasisVec y ε) := by
  let P := canonicalProjPrefix ℝ (n := n + 1) n
  let I : Finset (Fin (n + 1)) := Finset.univ.image Fin.castSucc
  have hcard : I.card = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 := by
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n), Finset.card_univ,
      Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin]; omega
  refine isPiecewiseScalableWith_of_orthogonal_card_pred
    (isFrame_tiltedBasisVec hy_ne hy_orth ε) (isStarProjection_canonicalProjPrefix ℝ n) I hcard
    (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hk12 ↦ ?_) ⟨Fin.last n, by simp [I], ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    intro h0; apply hy_ne i; ext j
    have hj := congrArg (fun u : EuclideanSpace ℝ (Fin (n + 1)) ↦ u (Fin.castSucc j)) h0
    simpa [P, tiltedBasisVec_castSucc, canonicalProjPrefix_snoc] using hj
  · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hk₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hk₂
    have hi12 : i₁ ≠ i₂ := fun h ↦ hk12 (congrArg Fin.castSucc h)
    rw [tiltedBasisVec_castSucc, tiltedBasisVec_castSucc, canonicalProjPrefix_snoc,
      canonicalProjPrefix_snoc, inner_snoc_snoc, hy_orth hi12, mul_zero, add_zero]
  · rw [tiltedBasisVec_last, one_sub_canonicalProjPrefix_single_last]; exact single_last_ne_zero

/-- For any orthogonal basis `y` of `EuclideanSpace ℝ (Fin n)` and `ε : ℝ`, `tiltedBasisVec y ε`
is piecewise scalable. -/
theorem isPiecewiseScalable_tiltedBasisVec {n : ℕ} {y : Fin n → EuclideanSpace ℝ (Fin n)}
    (hy_ne : ∀ i, y i ≠ 0) (hy_orth : Pairwise fun i j ↦ ⟪y i, y j⟫_ℝ = 0) (ε : ℝ) :
    IsPiecewiseScalable ℝ (tiltedBasisVec y ε) :=
  (isPiecewiseScalableWith_tiltedBasisVec hy_ne hy_orth ε).isPiecewiseScalable

/-- Every `EuclideanSpace ℝ (Fin d)` of dimension `2 ≤ d` admits a basis over `ℝ` that is not
scalable yet is piecewise scalable. -/
theorem exists_basis_not_isScalable_and_isPiecewiseScalable {d : ℕ} (hd : 2 ≤ d) :
    ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      ¬ IsScalable ℝ (⇑b) ∧ IsPiecewiseScalable ℝ (⇑b) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hli := linearIndependent_tiltedBasisVec e.orthonormal.ne_zero e.orthonormal.2 1
  have hcard : Fintype.card (Fin (n + 1)) = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hcard, ?_, ?_⟩ <;>
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  · exact not_isScalable_tiltedBasisVec hn zero_lt_one
  · exact isPiecewiseScalable_tiltedBasisVec e.orthonormal.ne_zero e.orthonormal.2 1

/-- In dimension `d ≤ 1`, every basis of `EuclideanSpace ℝ (Fin d)` is scalable, witnessing
sharpness of `2 ≤ d` in `exists_basis_not_isScalable_and_isPiecewiseScalable`. -/
theorem isScalable_basis_of_le_one {d : ℕ} (hd : d ≤ 1)
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) : IsScalable ℝ (⇑b) := by
  have hcard : Fintype.card (Fin d) = finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simp
  rw [isScalable_iff_orthogonal_basis hcard]
  exact ⟨fun i ↦ b.ne_zero i, fun i j hij ↦ False.elim (hij (Fin.ext (by omega)))⟩

end TiltedBases

/-! ### Coordinate-Lifted Scalable Frames -/

section LiftedScalableFrames

/-- Lifting `y : Fin m → EuclideanSpace ℝ (Fin n)` with arbitrary last coordinates `ε : Fin m → ℝ`
to `Fin (m + 1) → EuclideanSpace ℝ (Fin (n + 1))` by sending `Fin.castSucc i` to `(y i, ε i)` and
`Fin.last m` to `(0, …, 0, 1)`. -/
def liftedScalableFrame {n m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin n)) (ε : Fin m → ℝ) :
    Fin (m + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
  Fin.lastCases (EuclideanSpace.single (Fin.last n) (1 : ℝ))
    (fun i ↦ WithLp.toLp 2 (Fin.snoc (fun j ↦ y i j) (ε i)))

/-- Definitional equation for `liftedScalableFrame`. -/
theorem liftedScalableFrame_def {n m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin n))
    (ε : Fin m → ℝ) :
    liftedScalableFrame y ε = Fin.lastCases (EuclideanSpace.single (Fin.last n) (1 : ℝ))
      (fun i ↦ WithLp.toLp 2 (Fin.snoc (fun j ↦ y i j) (ε i))) := by rfl

@[simp, grind =]
theorem liftedScalableFrame_apply {n m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin n))
    (ε : Fin m → ℝ) (k : Fin (m + 1)) :
    liftedScalableFrame y ε k = Fin.lastCases (EuclideanSpace.single (Fin.last n) (1 : ℝ))
      (fun i ↦ WithLp.toLp 2 (Fin.snoc (fun j ↦ y i j) (ε i))) k := by rfl

/-- Evaluation of `liftedScalableFrame y ε` on `Fin.castSucc i` yields `(y i, ε i)`. -/
theorem liftedScalableFrame_castSucc {n m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin n))
    (ε : Fin m → ℝ) (i : Fin m) :
    liftedScalableFrame y ε (Fin.castSucc i) =
      WithLp.toLp 2 (Fin.snoc (fun j ↦ y i j) (ε i)) := by simp

/-- Evaluation of `liftedScalableFrame y ε` at `Fin.last m` yields `(0, …, 0, 1)`. -/
theorem liftedScalableFrame_last {n m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin n))
    (ε : Fin m → ℝ) :
    liftedScalableFrame y ε (Fin.last m) = EuclideanSpace.single (Fin.last n) (1 : ℝ) := by simp

/-- If `y : Fin m → EuclideanSpace ℝ (Fin n)` is a scalable frame, then `liftedScalableFrame y ε`
is a frame for `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isFrame_liftedScalableFrame {n m : ℕ} {y : Fin m → EuclideanSpace ℝ (Fin n)}
    (hy : IsScalable ℝ y) (ε : Fin m → ℝ) : IsFrame ℝ (liftedScalableFrame y ε) := by
  have hspan_y : Submodule.span ℝ (Set.range y) = ⊤ := isFrame_iff_span_range_eq_top.mp hy.isFrame
  rw [isFrame_iff_span_range_eq_top, eq_top_iff]; intro z _
  let S := Submodule.span ℝ (Set.range (liftedScalableFrame y ε))
  let embed0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun v ↦ WithLp.toLp 2 (Fin.snoc (fun j ↦ v j) 0)
      map_add' := fun u v ↦ by ext j; exact Fin.lastCases (by simp) (fun k ↦ by simp) j
      map_smul' := fun c v ↦ by ext j; exact Fin.lastCases (by simp) (fun k ↦ by simp) j }
  have hlast : liftedScalableFrame y ε (Fin.last m) ∈ S := Submodule.subset_span ⟨Fin.last m, rfl⟩
  have hembed : ∀ v : EuclideanSpace ℝ (Fin n), embed0 v ∈ S := fun v ↦ by
    refine Submodule.span_induction (p := fun w _ ↦ embed0 w ∈ S) ?_
      (by rw [map_zero]; exact S.zero_mem)
      (fun u w _ _ hu hw ↦ by rw [map_add]; exact S.add_mem hu hw)
      (fun c w _ hw ↦ by rw [map_smul]; exact S.smul_mem c hw) (by rw [hspan_y]; trivial)
    rintro _ ⟨i, rfl⟩
    have hdec : embed0 (y i) = liftedScalableFrame y ε (Fin.castSucc i) -
        ε i • liftedScalableFrame y ε (Fin.last m) := by
      ext j; refine Fin.lastCases (by simp [embed0]) ?_ j
      intro k; simp [embed0, Fin.castSucc_ne_last]
    rw [hdec]; exact S.sub_mem (Submodule.subset_span ⟨Fin.castSucc i, rfl⟩) (S.smul_mem _ hlast)
  have hz : z = embed0 (WithLp.toLp 2 fun k : Fin n ↦ z (Fin.castSucc k)) +
      z (Fin.last n) • liftedScalableFrame y ε (Fin.last m) := by
    ext j; refine Fin.lastCases (by simp [embed0]) ?_ j
    intro k; simp [embed0, Fin.castSucc_ne_last]
  rw [hz]; exact S.add_mem (hembed _) (S.smul_mem _ hlast)

/-- If `y : Fin m → EuclideanSpace ℝ (Fin n)` is scalable, then `liftedScalableFrame y ε` is
piecewise scalable with respect to `canonicalProjPrefix ℝ n` for any `ε : Fin m → ℝ`. -/
theorem isPiecewiseScalableWith_liftedScalableFrame {n m : ℕ}
    {y : Fin m → EuclideanSpace ℝ (Fin n)} (hy : IsScalable ℝ y) (ε : Fin m → ℝ) :
    IsPiecewiseScalableWith ℝ (canonicalProjPrefix ℝ n) (liftedScalableFrame y ε) := by
  let P := canonicalProjPrefix ℝ (n := n + 1) n
  let I : Finset (Fin (m + 1)) := Finset.univ.image Fin.castSucc
  have hIc_eq : (Iᶜ : Finset (Fin (m + 1))) = {Fin.last m} := by
    ext k; simp only [I, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine Fin.lastCases (by simp [Fin.castSucc_ne_last]) ?_ k
    intro i; simp [Fin.castSucc_ne_last i]
  refine isPiecewiseScalableWith_of_compl_scalable (isFrame_liftedScalableFrame hy ε)
    (isStarProjection_canonicalProjPrefix ℝ n) I ?_ ?_
  · let eI : Fin m ≃ I := Equiv.ofBijective
      (fun i ↦ ⟨Fin.castSucc i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun i₁ i₂ h ↦ Fin.castSucc_injective m (congrArg Subtype.val h), fun k ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp k.2; exact ⟨i, Subtype.ext hi⟩⟩
    rw [← isScalable_comp_equiv_iff eI]
    have hcomp : ((fun k : I ↦ projToRange P (liftedScalableFrame y ε k)) ∘ eI) =
        fun i : Fin m ↦ prefixRangeEquiv n (y i) := by
      ext i : 1
      change projToRange P (liftedScalableFrame y ε (Fin.castSucc i)) = prefixRangeEquiv n (y i)
      rw [liftedScalableFrame_castSucc]; exact projToRange_canonicalProjPrefix_snoc (y i) (ε i)
    rw [hcomp, isScalable_comp_linearIsometryEquiv_iff]; exact hy
  · have hcard : Fintype.card (Iᶜ : Finset (Fin (m + 1))) =
        finrank ℝ (LinearMap.range
          ((1 - P : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
            EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))) := by
      rw [Fintype.card_coe, hIc_eq, Finset.card_singleton,
        finrank_range_one_sub_canonicalProjPrefix ℝ (n := n + 1) n]; omega
    rw [isScalable_iff_orthogonal_basis hcard]
    refine ⟨fun k hk0 ↦ ?_, fun k₁ k₂ hk12 ↦ ?_⟩
    · have hk : (k : Fin (m + 1)) = Fin.last m := Finset.mem_singleton.mp (hIc_eq ▸ k.2)
      have hval := congrArg Subtype.val hk0
      rw [coe_projToRange, hk, liftedScalableFrame_last,
        one_sub_canonicalProjPrefix_single_last] at hval
      exact single_last_ne_zero hval
    · have hk₁ : (k₁ : Fin (m + 1)) = Fin.last m := Finset.mem_singleton.mp (hIc_eq ▸ k₁.2)
      have hk₂ : (k₂ : Fin (m + 1)) = Fin.last m := Finset.mem_singleton.mp (hIc_eq ▸ k₂.2)
      exact False.elim (hk12 (Subtype.ext (hk₁.trans hk₂.symm)))

/-- If `y : Fin m → EuclideanSpace ℝ (Fin n)` is scalable, then `liftedScalableFrame y ε` is
piecewise scalable for any `ε : Fin m → ℝ`. -/
theorem isPiecewiseScalable_liftedScalableFrame {n m : ℕ}
    {y : Fin m → EuclideanSpace ℝ (Fin n)} (hy : IsScalable ℝ y) (ε : Fin m → ℝ) :
    IsPiecewiseScalable ℝ (liftedScalableFrame y ε) :=
  (isPiecewiseScalableWith_liftedScalableFrame hy ε).isPiecewiseScalable

end LiftedScalableFrames

/-! ### Arbitrarily Large Frames in `ℝ⁴` with Strictly Nonzero Piecewise Scaling -/

section NonZeroPiecewiseScalingFinFour

/-- Concatenation `(u, v) ∈ EuclideanSpace ℝ (Fin 4)` of `u, v ∈ EuclideanSpace ℝ (Fin 2)`. -/
def pairVecFinFour (u v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![u 0, u 1, v 0, v 1]

/-- Definitional equation for `pairVecFinFour`. -/
theorem pairVecFinFour_def (u v : EuclideanSpace ℝ (Fin 2)) :
    pairVecFinFour u v = WithLp.toLp 2 ![u 0, u 1, v 0, v 1] := by rfl

@[simp, grind =]
theorem pairVecFinFour_apply (u v : EuclideanSpace ℝ (Fin 2)) (j : Fin 4) :
    pairVecFinFour u v j = (![u 0, u 1, v 0, v 1] : Fin 4 → ℝ) j := by rfl

private lemma inner_pairVecFinFour (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)) :
    ⟪pairVecFinFour u₁ v₁, pairVecFinFour u₂ v₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ + ⟪v₁, v₂⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [pairVecFinFour_apply, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_three]; ring

private lemma canonicalProjPrefix_two_pairVecFinFour (u v : EuclideanSpace ℝ (Fin 2)) :
    canonicalProjPrefix ℝ 2 (pairVecFinFour u v) = pairVecFinFour u 0 := by
  ext j; fin_cases j <;> simp

private lemma one_sub_canonicalProjPrefix_two_pairVecFinFour (u v : EuclideanSpace ℝ (Fin 2)) :
    (1 - canonicalProjPrefix ℝ 2) (pairVecFinFour u v) = pairVecFinFour 0 v := by
  ext j; fin_cases j <;> simp

private lemma piecewise_pairVecFinFour_smul (a b c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    a • canonicalProjPrefix ℝ 2 (pairVecFinFour u (c • u)) +
      b • (1 - canonicalProjPrefix ℝ 2) (pairVecFinFour u (c • u)) =
    pairVecFinFour (a • u) ((b * c) • u) := by
  have hadd : a • pairVecFinFour u 0 + b • pairVecFinFour 0 (c • u) =
      pairVecFinFour (a • u) (b • (c • u)) := by ext j; fin_cases j <;> simp
  rw [canonicalProjPrefix_two_pairVecFinFour, one_sub_canonicalProjPrefix_two_pairVecFinFour,
    hadd, smul_smul]

private lemma inner_pairVecFinFour_smul (s₁ c₁ s₂ c₂ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin 2)) :
    ⟪pairVecFinFour (s₁ • u₁) (c₁ • u₁), pairVecFinFour (s₂ • u₂) (c₂ • u₂)⟫_ℝ =
      (s₁ * s₂ + c₁ * c₂) * ⟪u₁, u₂⟫_ℝ := by
  rw [inner_pairVecFinFour, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right]; ring

/-- The `4`-vector block `((b 0, 2 b 0), (b 0, -2 b 0), (b 1, 2 b 1), (b 1, -2 b 1))` in
`EuclideanSpace ℝ (Fin 4)` built from an orthonormal basis `b` of `EuclideanSpace ℝ (Fin 2)`. -/
def quadrupleBlockVec (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  if k = 0 then pairVecFinFour (b 0) ((2 : ℝ) • b 0)
  else if k = 1 then pairVecFinFour (b 0) ((-2 : ℝ) • b 0)
  else if k = 2 then pairVecFinFour (b 1) ((2 : ℝ) • b 1)
  else pairVecFinFour (b 1) ((-2 : ℝ) • b 1)

/-- Definitional equation for `quadrupleBlockVec`. -/
theorem quadrupleBlockVec_def (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    quadrupleBlockVec b = fun k ↦ if k = 0 then pairVecFinFour (b 0) ((2 : ℝ) • b 0)
      else if k = 1 then pairVecFinFour (b 0) ((-2 : ℝ) • b 0)
      else if k = 2 then pairVecFinFour (b 1) ((2 : ℝ) • b 1)
      else pairVecFinFour (b 1) ((-2 : ℝ) • b 1) := by rfl

@[simp, grind =]
theorem quadrupleBlockVec_apply (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : Fin 4) :
    quadrupleBlockVec b k = if k = 0 then pairVecFinFour (b 0) ((2 : ℝ) • b 0)
      else if k = 1 then pairVecFinFour (b 0) ((-2 : ℝ) • b 0)
      else if k = 2 then pairVecFinFour (b 1) ((2 : ℝ) • b 1)
      else pairVecFinFour (b 1) ((-2 : ℝ) • b 1) := by rfl

/-- Projecting either parity pair `{0, 2}` or `{1, 3}` of `quadrupleBlockVec b` onto
`canonicalProjPrefix ℝ 2` (and onto `1 - canonicalProjPrefix ℝ 2` scaled by `1 / 2`) yields
orthonormal pairs in the respective `2`-dimensional ranges. -/
theorem orthonormal_projToRange_quadrupleBlockVec
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (δ : Fin 2) :
    Orthonormal ℝ (fun s : Fin 2 ↦
      projToRange (canonicalProjPrefix ℝ 2) (quadrupleBlockVec b ⟨2 * s.val + δ.val, by omega⟩)) ∧
    Orthonormal ℝ (fun s : Fin 2 ↦
      (1 / 2 : ℝ) • projToRange (1 - canonicalProjPrefix ℝ 2)
        (quadrupleBlockVec b ⟨2 * s.val + δ.val, by omega⟩)) := by
  refine ⟨orthonormal_iff_ite.mpr fun s₁ s₂ ↦ ?_, orthonormal_iff_ite.mpr fun s₁ s₂ ↦ ?_⟩
  · rw [inner_projToRange]
    fin_cases δ <;> fin_cases s₁ <;> fin_cases s₂ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, mul_zero, mul_one, add_zero, zero_add,
        Nat.reduceAdd, Fin.reduceFinMk, quadrupleBlockVec_apply, Fin.reduceEq, ↓reduceIte,
        canonicalProjPrefix_two_pairVecFinFour]
    all_goals
      rw [inner_pairVecFinFour, inner_zero_left, add_zero, orthonormal_iff_ite.mp b.orthonormal]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · rw [real_inner_smul_left, real_inner_smul_right, inner_projToRange]
    fin_cases δ <;> fin_cases s₁ <;> fin_cases s₂ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, mul_zero, mul_one, add_zero, zero_add,
        Nat.reduceAdd, Fin.reduceFinMk, quadrupleBlockVec_apply, Fin.reduceEq, ↓reduceIte,
        one_sub_canonicalProjPrefix_two_pairVecFinFour]
    all_goals
      rw [inner_pairVecFinFour, inner_zero_left, zero_add, real_inner_smul_left,
        real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num

/-- Applying weights `1 / √2` on `canonicalProjPrefix ℝ 2` and `1 / (2 √2)` on
`1 - canonicalProjPrefix ℝ 2` transforms `quadrupleBlockVec b` into an orthonormal family of `4`
vectors in `EuclideanSpace ℝ (Fin 4)`. -/
theorem orthonormal_piecewise_quadrupleBlockVec
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    Orthonormal ℝ (fun k : Fin 4 ↦
      (1 / Real.sqrt 2 : ℝ) • canonicalProjPrefix ℝ 2 (quadrupleBlockVec b k) +
        (1 / (2 * Real.sqrt 2) : ℝ) • (1 - canonicalProjPrefix ℝ 2) (quadrupleBlockVec b k)) := by
  let s : ℝ := 1 / Real.sqrt 2
  have hs_sq : s * s = 1 / 2 := by
    dsimp only [s]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hne]; linarith
  have hhalf2 : (1 / (2 * Real.sqrt 2) : ℝ) * 2 = s := by dsimp only [s]; ring
  have hhalf_neg2 : (1 / (2 * Real.sqrt 2) : ℝ) * (-2) = -s := by dsimp only [s]; ring
  let q : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun k ↦
    if k = 0 then pairVecFinFour (s • b 0) (s • b 0)
    else if k = 1 then pairVecFinFour (s • b 0) ((-s) • b 0)
    else if k = 2 then pairVecFinFour (s • b 1) (s • b 1)
    else pairVecFinFour (s • b 1) ((-s) • b 1)
  have hvec : ∀ k : Fin 4,
      (1 / Real.sqrt 2 : ℝ) • canonicalProjPrefix ℝ 2 (quadrupleBlockVec b k) +
        (1 / (2 * Real.sqrt 2) : ℝ) • (1 - canonicalProjPrefix ℝ 2) (quadrupleBlockVec b k) =
      q k := fun k ↦ by
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, quadrupleBlockVec_apply,
        q, Fin.reduceEq, ↓reduceIte]
    · rw [piecewise_pairVecFinFour_smul, hhalf2]
    · rw [piecewise_pairVecFinFour_smul, hhalf_neg2]
    · rw [piecewise_pairVecFinFour_smul, hhalf2]
    · rw [piecewise_pairVecFinFour_smul, hhalf_neg2]
  rw [orthonormal_iff_ite]; intro k₁ k₂; rw [hvec k₁, hvec k₂]
  fin_cases k₁ <;> fin_cases k₂ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, q, Fin.reduceEq,
      ↓reduceIte]
  all_goals
    rw [inner_pairVecFinFour_smul, orthonormal_iff_ite.mp b.orthonormal]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; linarith [hs_sq]

private lemma isParseval_piecewise_quadrupleBlockVec
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsParseval ℝ (fun k : Fin 4 ↦
      (1 / Real.sqrt 2 : ℝ) • canonicalProjPrefix ℝ 2 (quadrupleBlockVec b k) +
        (1 / (2 * Real.sqrt 2) : ℝ) • (1 - canonicalProjPrefix ℝ 2) (quadrupleBlockVec b k)) := by
  let ψ := fun k : Fin 4 ↦
    (1 / Real.sqrt 2 : ℝ) • canonicalProjPrefix ℝ 2 (quadrupleBlockVec b k) +
      (1 / (2 * Real.sqrt 2) : ℝ) • (1 - canonicalProjPrefix ℝ 2) (quadrupleBlockVec b k)
  have horth : Orthonormal ℝ ψ := orthonormal_piecewise_quadrupleBlockVec b
  have hcard : Fintype.card (Fin 4) = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
  let bas := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent hcard
  let onb := bas.toOrthonormalBasis (by
    convert horth using 1; ext k; simp [bas, coe_basisOfLinearIndependentOfCardEqFinrank])
  have hcoe : ⇑onb = ψ := by ext k; simp [onb, bas, coe_basisOfLinearIndependentOfCardEqFinrank]
  change IsParseval ℝ ψ; rw [← hcoe]; exact isParseval_orthonormalBasis onb

/-- The `4 * (m + 1)`-element vector family in `EuclideanSpace ℝ (Fin 4)` combining an orthonormal
basis `x₀` on the first `4` indices with `m` blocks `quadrupleBlockVec (y r)` on the remaining
`4 * m` indices. -/
def nonZeroPiecewiseFrame {m : ℕ} (x₀ : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (y : Fin m → OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin (4 * (m + 1))) : EuclideanSpace ℝ (Fin 4) :=
  if hi : i.val < 4 then x₀ ⟨i.val, hi⟩
  else quadrupleBlockVec (y ⟨(i.val - 4) / 4, by omega⟩) ⟨(i.val - 4) % 4, by omega⟩

/-- Definitional equation for `nonZeroPiecewiseFrame`. -/
theorem nonZeroPiecewiseFrame_def {m : ℕ}
    (x₀ : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (y : Fin m → OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    nonZeroPiecewiseFrame x₀ y = fun i ↦
      if hi : i.val < 4 then x₀ ⟨i.val, hi⟩
      else quadrupleBlockVec (y ⟨(i.val - 4) / 4, by omega⟩) ⟨(i.val - 4) % 4, by omega⟩ := by rfl

@[simp, grind =]
theorem nonZeroPiecewiseFrame_apply {m : ℕ}
    (x₀ : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (y : Fin m → OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (i : Fin (4 * (m + 1))) :
    nonZeroPiecewiseFrame x₀ y i =
      if hi : i.val < 4 then x₀ ⟨i.val, hi⟩
      else quadrupleBlockVec (y ⟨(i.val - 4) / 4, by omega⟩) ⟨(i.val - 4) % 4, by omega⟩ := by rfl

private def blockIndexEquiv (m : ℕ) : Fin 4 ⊕ (Fin m × Fin 4) ≃ Fin (4 * (m + 1)) where
  toFun
    | Sum.inl k => ⟨k.val, by omega⟩
    | Sum.inr (r, k) => ⟨4 * (r.val + 1) + k.val, by omega⟩
  invFun i := if hi : i.val < 4 then Sum.inl ⟨i.val, hi⟩
    else Sum.inr (⟨(i.val - 4) / 4, by omega⟩, ⟨(i.val - 4) % 4, by omega⟩)
  left_inv
    | Sum.inl k => by simp [k.isLt]
    | Sum.inr (r, k) => by
        have hnot : ¬ (4 * (r.val + 1) + k.val < 4) := by omega
        have hdiv : (4 * (r.val + 1) + k.val - 4) / 4 = r.val := by omega
        have hmod : (4 * (r.val + 1) + k.val - 4) % 4 = k.val := by omega
        simp [hnot, hdiv, hmod]
  right_inv i := by
    by_cases hi : i.val < 4
    · simp [hi]
    · simp only [hi, ↓reduceDIte]; ext; dsimp only; omega

/-- Sparse standard-scaling vector equal to `1` on the first `4` indices and `0` thereafter. -/
def sparseScaleVec (m : ℕ) (i : Fin (4 * (m + 1))) : ℝ := if i.val < 4 then 1 else 0

/-- Definitional equation for `sparseScaleVec`. -/
theorem sparseScaleVec_def (m : ℕ) :
    sparseScaleVec m = fun i ↦ if i.val < 4 then 1 else 0 := by rfl

@[simp, grind =]
theorem sparseScaleVec_apply (m : ℕ) (i : Fin (4 * (m + 1))) :
    sparseScaleVec m i = if i.val < 4 then 1 else 0 := by rfl

/-- First strictly nonzero piecewise scaling sequence `a_i` for `nonZeroPiecewiseFrame`. -/
def densePiecewiseScaleA (m : ℕ) (i : Fin (4 * (m + 1))) : ℝ :=
  if i.val < 4 then 1 / Real.sqrt ((m : ℝ) + 1) else 1 / (Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1))

/-- Definitional equation for `densePiecewiseScaleA`. -/
theorem densePiecewiseScaleA_def (m : ℕ) :
    densePiecewiseScaleA m = fun i ↦ if i.val < 4 then 1 / Real.sqrt ((m : ℝ) + 1)
      else 1 / (Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1)) := by rfl

@[simp, grind =]
theorem densePiecewiseScaleA_apply (m : ℕ) (i : Fin (4 * (m + 1))) :
    densePiecewiseScaleA m i = if i.val < 4 then 1 / Real.sqrt ((m : ℝ) + 1)
      else 1 / (Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1)) := by rfl

/-- Second strictly nonzero piecewise scaling sequence `b_i` for `nonZeroPiecewiseFrame`. -/
def densePiecewiseScaleB (m : ℕ) (i : Fin (4 * (m + 1))) : ℝ :=
  if i.val < 4 then 1 / Real.sqrt ((m : ℝ) + 1)
  else 1 / (2 * Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1))

/-- Definitional equation for `densePiecewiseScaleB`. -/
theorem densePiecewiseScaleB_def (m : ℕ) :
    densePiecewiseScaleB m = fun i ↦ if i.val < 4 then 1 / Real.sqrt ((m : ℝ) + 1)
      else 1 / (2 * Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1)) := by rfl

@[simp, grind =]
theorem densePiecewiseScaleB_apply (m : ℕ) (i : Fin (4 * (m + 1))) :
    densePiecewiseScaleB m i = if i.val < 4 then 1 / Real.sqrt ((m : ℝ) + 1)
      else 1 / (2 * Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1)) := by rfl

/-- Every coefficient `densePiecewiseScaleA m i` is strictly positive. -/
theorem densePiecewiseScaleA_pos (m : ℕ) (i : Fin (4 * (m + 1))) :
    0 < densePiecewiseScaleA m i := by
  have hm : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [densePiecewiseScaleA_apply]; split_ifs <;> positivity

/-- Every coefficient `densePiecewiseScaleA m i` is nonzero. -/
theorem densePiecewiseScaleA_ne_zero (m : ℕ) (i : Fin (4 * (m + 1))) :
    densePiecewiseScaleA m i ≠ 0 := (densePiecewiseScaleA_pos m i).ne'

/-- Every coefficient `densePiecewiseScaleB m i` is strictly positive. -/
theorem densePiecewiseScaleB_pos (m : ℕ) (i : Fin (4 * (m + 1))) :
    0 < densePiecewiseScaleB m i := by
  have hm : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [densePiecewiseScaleB_apply]; split_ifs <;> positivity

/-- Every coefficient `densePiecewiseScaleB m i` is nonzero. -/
theorem densePiecewiseScaleB_ne_zero (m : ℕ) (i : Fin (4 * (m + 1))) :
    densePiecewiseScaleB m i ≠ 0 := (densePiecewiseScaleB_pos m i).ne'

section FamilyProperties
variable {m : ℕ} (x₀ : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (y : Fin m → OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))

/-- On the first `4` indices `k : Fin 4`, `nonZeroPiecewiseFrame x₀ y` agrees with `x₀ k`. -/
theorem nonZeroPiecewiseFrame_prefix (k : Fin 4) :
    nonZeroPiecewiseFrame x₀ y ⟨k.val, by omega⟩ = x₀ k := by simp [k.isLt]

/-- On block `r : Fin m` and offset `k : Fin 4`, `nonZeroPiecewiseFrame x₀ y` evaluates to
`quadrupleBlockVec (y r) k`. -/
theorem nonZeroPiecewiseFrame_block (r : Fin m) (k : Fin 4) :
    nonZeroPiecewiseFrame x₀ y ⟨4 * (r.val + 1) + k.val, by omega⟩ =
      quadrupleBlockVec (y r) k := by
  have hnot : ¬ (4 * (r.val + 1) + k.val < 4) := by omega
  have hdiv : (4 * (r.val + 1) + k.val - 4) / 4 = r.val := by omega
  have hmod : (4 * (r.val + 1) + k.val - 4) % 4 = k.val := by omega
  simp [hnot, hdiv, hmod]

/-- The sparse weights `sparseScaleVec m` are nonnegative, equal `1` on the first `4` vectors, and
vanish on all remaining `4 * m` vectors, scaling `nonZeroPiecewiseFrame x₀ y` to a Parseval
frame. -/
theorem isParseval_sparseScaleVec_nonZeroPiecewiseFrame :
    (∀ i, 0 ≤ sparseScaleVec m i) ∧
      (∀ i : Fin (4 * (m + 1)), i.val < 4 → sparseScaleVec m i = 1) ∧
      (∀ i : Fin (4 * (m + 1)), 4 ≤ i.val → sparseScaleVec m i = 0) ∧
      IsParseval ℝ (fun i ↦ sparseScaleVec m i • nonZeroPiecewiseFrame x₀ y i) := by
  refine ⟨fun i ↦ by rw [sparseScaleVec_apply]; split_ifs <;> norm_num,
    fun i hi ↦ by simp [hi], fun i hi ↦ by simp [not_lt.mpr hi], isParseval_iff.mpr fun w ↦ ?_⟩
  rw [← Equiv.sum_comp (blockIndexEquiv m)
    (fun i ↦ ‖⟪sparseScaleVec m i • nonZeroPiecewiseFrame x₀ y i, w⟫_ℝ‖ ^ 2),
    Fintype.sum_sum_type]
  have hinl : ∑ k : Fin 4,
      ‖⟪sparseScaleVec m (blockIndexEquiv m (Sum.inl k)) •
        nonZeroPiecewiseFrame x₀ y (blockIndexEquiv m (Sum.inl k)), w⟫_ℝ‖ ^ 2 = ‖w‖ ^ 2 := by
    have hcongr : ∀ k : Fin 4, sparseScaleVec m (blockIndexEquiv m (Sum.inl k)) •
        nonZeroPiecewiseFrame x₀ y (blockIndexEquiv m (Sum.inl k)) = x₀ k :=
      fun k ↦ by simp [blockIndexEquiv, k.isLt]
    simp_rw [hcongr]; exact isParseval_iff.mp (isParseval_orthonormalBasis x₀) w
  have hinr : ∑ p : Fin m × Fin 4,
      ‖⟪sparseScaleVec m (blockIndexEquiv m (Sum.inr p)) •
        nonZeroPiecewiseFrame x₀ y (blockIndexEquiv m (Sum.inr p)), w⟫_ℝ‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun ⟨r, k⟩ _ ↦ by
      have hnot : ¬ (4 * (r.val + 1) + k.val < 4) := by omega
      simp [blockIndexEquiv, hnot]
  rw [hinl, hinr, add_zero]

/-- `nonZeroPiecewiseFrame x₀ y` is a scalable frame for `EuclideanSpace ℝ (Fin 4)`. -/
theorem isScalable_nonZeroPiecewiseFrame : IsScalable ℝ (nonZeroPiecewiseFrame x₀ y) := by
  obtain ⟨hnonneg, _, _, hp⟩ := isParseval_sparseScaleVec_nonZeroPiecewiseFrame x₀ y
  exact isScalable_iff.mpr ⟨sparseScaleVec m, hnonneg, hp⟩

/-- `nonZeroPiecewiseFrame x₀ y` is a finite frame for `EuclideanSpace ℝ (Fin 4)`. -/
theorem isFrame_nonZeroPiecewiseFrame : IsFrame ℝ (nonZeroPiecewiseFrame x₀ y) :=
  (isScalable_nonZeroPiecewiseFrame x₀ y).isFrame

/-- With `P = canonicalProjPrefix ℝ 2` and the strictly nonzero sequences `densePiecewiseScaleA m`
and `densePiecewiseScaleB m`, `i ↦ a_i • P (Φ i) + b_i • (1 - P) (Φ i)` is a Parseval frame for
`EuclideanSpace ℝ (Fin 4)`. -/
theorem isParseval_densePiecewiseScale_nonZeroPiecewiseFrame :
    IsParseval ℝ (fun i ↦
      densePiecewiseScaleA m i • canonicalProjPrefix ℝ 2 (nonZeroPiecewiseFrame x₀ y i) +
        densePiecewiseScaleB m i •
          (1 - canonicalProjPrefix ℝ 2) (nonZeroPiecewiseFrame x₀ y i)) := by
  let P := canonicalProjPrefix ℝ (n := 4) 2
  let Φ := nonZeroPiecewiseFrame x₀ y
  let z := fun i : Fin (4 * (m + 1)) ↦
    densePiecewiseScaleA m i • P (Φ i) + densePiecewiseScaleB m i • (1 - P) (Φ i)
  let c : ℝ := 1 / Real.sqrt ((m : ℝ) + 1)
  have hc_sq : c ^ 2 = 1 / ((m : ℝ) + 1) := by
    dsimp only [c]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  refine isParseval_iff.mpr fun w ↦ ?_
  have hterm : ∀ u : EuclideanSpace ℝ (Fin 4), ‖⟪c • u, w⟫_ℝ‖ ^ 2 = c ^ 2 * ‖⟪u, w⟫_ℝ‖ ^ 2 :=
    fun u ↦ by rw [real_inner_smul_left, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← Equiv.sum_comp (blockIndexEquiv m) (fun i ↦ ‖⟪z i, w⟫_ℝ‖ ^ 2),
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hinl : ∑ k : Fin 4, ‖⟪z (blockIndexEquiv m (Sum.inl k)), w⟫_ℝ‖ ^ 2 = c ^ 2 * ‖w‖ ^ 2 := by
    have hvec : ∀ k : Fin 4, z (blockIndexEquiv m (Sum.inl k)) = c • x₀ k := fun k ↦ by
      have hk : (blockIndexEquiv m (Sum.inl k)).val < 4 := k.isLt
      have hΦk : Φ (blockIndexEquiv m (Sum.inl k)) = x₀ k := nonZeroPiecewiseFrame_prefix x₀ y k
      simp only [z, densePiecewiseScaleA_apply, densePiecewiseScaleB_apply, hk, ↓reduceIte, hΦk,
        c]
      rw [← smul_add, sub_apply, one_apply_eq_self, add_sub_cancel]
    simp_rw [hvec, hterm, ← Finset.mul_sum]; exact congrArg (c ^ 2 * ·)
      (isParseval_iff.mp (isParseval_orthonormalBasis x₀) w)
  have hinr : ∀ r : Fin m,
      ∑ k : Fin 4, ‖⟪z (blockIndexEquiv m (Sum.inr (r, k))), w⟫_ℝ‖ ^ 2 = c ^ 2 * ‖w‖ ^ 2 :=
    fun r ↦ by
      let ψ := fun k : Fin 4 ↦ (1 / Real.sqrt 2 : ℝ) • P (quadrupleBlockVec (y r) k) +
        (1 / (2 * Real.sqrt 2) : ℝ) • (1 - P) (quadrupleBlockVec (y r) k)
      have hvec : ∀ k : Fin 4, z (blockIndexEquiv m (Sum.inr (r, k))) = c • ψ k := fun k ↦ by
        have hk : ¬ ((blockIndexEquiv m (Sum.inr (r, k))).val < 4) := by
          change ¬ (4 * (r.val + 1) + k.val < 4); omega
        have hΦk : Φ (blockIndexEquiv m (Sum.inr (r, k))) = quadrupleBlockVec (y r) k :=
          nonZeroPiecewiseFrame_block x₀ y r k
        have ha : (1 / (Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1)) : ℝ) = c * (1 / Real.sqrt 2) := by
          dsimp only [c]; ring
        have hb : (1 / (2 * Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1)) : ℝ) =
            c * (1 / (2 * Real.sqrt 2)) := by dsimp only [c]; ring
        simp only [z, densePiecewiseScaleA_apply, densePiecewiseScaleB_apply, hk, ↓reduceIte, hΦk]
        rw [ha, hb, smul_add, smul_smul, smul_smul]
      simp_rw [hvec, hterm, ← Finset.mul_sum]; exact congrArg (c ^ 2 * ·)
        (isParseval_iff.mp (isParseval_piecewise_quadrupleBlockVec (y r)) w)
  simp_rw [hinl, hinr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [hc_sq]; field_simp [hm_ne]; ring

/-- `nonZeroPiecewiseFrame x₀ y` is `canonicalProjPrefix ℝ 2`-piecewise scalable. -/
theorem isPiecewiseScalableWith_nonZeroPiecewiseFrame :
    IsPiecewiseScalableWith ℝ (canonicalProjPrefix ℝ 2) (nonZeroPiecewiseFrame x₀ y) := by
  rw [isPiecewiseScalableWith_iff]
  refine ⟨isFrame_nonZeroPiecewiseFrame x₀ y, isStarProjection_canonicalProjPrefix ℝ 2,
    densePiecewiseScaleA m, densePiecewiseScaleB m, ?_⟩
  simpa using isParseval_densePiecewiseScale_nonZeroPiecewiseFrame x₀ y

/-- `nonZeroPiecewiseFrame x₀ y` is piecewise scalable and admits a `canonicalProjPrefix ℝ 2`
piecewise Parseval scaling with strictly nonzero scaling sequences `a` and `b`. -/
theorem isPiecewiseScalable_nonZeroPiecewiseFrame :
    IsPiecewiseScalable ℝ (nonZeroPiecewiseFrame x₀ y) ∧
      ∃ a b : Fin (4 * (m + 1)) → ℝ,
        (∀ i, a i ≠ 0) ∧ (∀ i, b i ≠ 0) ∧
          IsParseval ℝ (fun i ↦
            a i • canonicalProjPrefix ℝ 2 (nonZeroPiecewiseFrame x₀ y i) +
              b i • (1 - canonicalProjPrefix ℝ 2) (nonZeroPiecewiseFrame x₀ y i)) :=
  ⟨(isPiecewiseScalableWith_nonZeroPiecewiseFrame x₀ y).isPiecewiseScalable,
    densePiecewiseScaleA m, densePiecewiseScaleB m,
    densePiecewiseScaleA_ne_zero m, densePiecewiseScaleB_ne_zero m,
    isParseval_densePiecewiseScale_nonZeroPiecewiseFrame x₀ y⟩

end FamilyProperties

end NonZeroPiecewiseScalingFinFour

end Papers.arxiv_2203_12678

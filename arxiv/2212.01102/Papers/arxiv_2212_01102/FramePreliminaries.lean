module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura De Carli, Pierluigi Vellucci,
   "Applications of Lax-Milgram theorem to problems in frame theory", arXiv:2212.01102,
   https://arxiv.org/abs/2212.01102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis

/-!
# Frame Preliminaries, Orthogonal Projections, and Scalable Frames

Formalization in Lean with standard axioms of the Hilbert-frame preliminaries, finite-dimensional
frame matrix representations, orthogonal projections of frames, coordinate projections onto leading
principal submatrices, and scalable / piecewise scalable frame operator characterizations over real
Hilbert spaces without separability or countability restrictions.

## Main declarations

- Frame reconstruction, Parseval identity, and energy bounds: `frameCoeff`,
  `hasSum_frameCoeff_smul`, `frameCLM_eq_id_of_isParsevalFrame`,
  `frameEquiv_eq_refl_of_isParsevalFrame`, `frameEquiv_symm_eq_refl_of_isParsevalFrame`,
  `inner_frameCLM_self_of_isParsevalFrame`, `hasSum_inner_smul_of_isParsevalFrame`,
  `isParsevalFrame_iff_frameCLM_eq_id`, `isParsevalFrame_iff_forall_norm_analysisCLM_sq`,
  `frame_inner_eq_tsum_and_bounds`.
- Finite-dimensional frame matrices on `EuclideanSpace ℝ (Fin n)`: `frameMatrix`,
  `summable_coord_mul_of_isBesselFamily`, `toEuclideanLin_frameMatrix`,
  `frameCLM_apply_eq_frameMatrix_mulVec`, `synthesisMatrix`, `toEuclideanLin_synthesisMatrix`,
  `frameMatrix_eq_synthesisMatrix_mul_transpose`, `isSymm_frameMatrix`,
  `posSemidef_frameMatrix`, `posDef_frameMatrix`, `frameMatrix_diag_pos`.
- Orthogonal projections of frames and coordinate projections on `ℓ²(ℕ, ℝ)`:
  `isClosed_range_of_isStarProjection`, `completeSpace_range_of_isStarProjection`,
  `projectedFamily`, `isBesselFamily_comp_clm`, `isBesselFamily_projectedAmbient`,
  `frameCLM_projectedAmbient`, `isHilbertFrame_projectedFamily`, `coe_frameCLM_projectedFamily`,
  `submoduleProjectedFamily`, `isHilbertFrame_submoduleProjectedFamily`,
  `coe_frameCLM_submoduleProjectedFamily`, `coordProjL2`, `isStarProjection_coordProjL2`,
  `coordRangeEquiv`, `coordProjectedEuclideanFamily`,
  `isHilbertFrame_coordProjectedEuclideanFamily`,
  `frameMatrix_coordProjectedEuclideanFamily_apply`,
  `posDef_frameMatrix_coordProjectedEuclideanFamily`, `posDef_principalSubmatrix_frameMatrix`.
- Scalable and piecewise scalable frames and non-vacuity witness: `diagL2`, `scaledFamily`,
  `IsScalableFrame`, `IsStrictlyScalableFrame`, `isBesselFamily_scaledFamily`,
  `analysisCLM_scaledFamily`, `synthesisCLM_scaledFamily`, `frameCLM_scaledFamily`,
  `hasSum_frameCLM_scaledFamily`, `isParsevalFrame_scaledFamily_iff_comp_eq_id`,
  `isScalableFrame_iff_exists_comp_eq_id`, `piecewiseScaledFamily`, `IsPiecewiseScalableWith`,
  `IsPiecewiseScalableFrame`, `isBesselFamily_piecewiseScaledFamily`,
  `analysisCLM_piecewiseScaledFamily`, `synthesisCLM_piecewiseScaledFamily`, `piecewiseCrossOp`,
  `frameCLM_piecewiseScaledFamily`, `isParsevalFrame_piecewiseScaledFamily_iff`,
  `isParsevalFrame_piecewiseScaledFamily_iff_crossOp`,
  `isPiecewiseScalableWith_iff_ortho_and_norm_sq`, `realMercedesBenzFrame`,
  `isStrictlyScalableFrame_realMercedesBenzFrame`.

## Source correspondence

From `main.tex` (Section 1 and Sections 2.1–2.2, lines 169–400):

- `\eqref{eq3}`, `\eqref{invframe}`, `\eqref{eq66}`: `frameCoeff`, `hasSum_frameCoeff_smul`,
  `frameCLM_eq_id_of_isParsevalFrame`, `hasSum_inner_smul_of_isParsevalFrame`,
  `frame_inner_eq_tsum_and_bounds`, `isParsevalFrame_iff_frameCLM_eq_id`,
  `isParsevalFrame_iff_forall_norm_analysisCLM_sq`.
- `\eqref{mij}` (lines 237–245): `frameMatrix`, `toEuclideanLin_frameMatrix`,
  `synthesisMatrix`, `toEuclideanLin_synthesisMatrix`,
  `frameMatrix_eq_synthesisMatrix_mul_transpose`, `posSemidef_frameMatrix`,
  `posDef_frameMatrix`, `frameMatrix_diag_pos`.
- `\label{PF}` (Proposition 2.1 and coordinate-projection remark, lines 248–274):
  `projectedFamily`, `isHilbertFrame_projectedFamily`, `coe_frameCLM_projectedFamily`,
  `coordProjL2`, `coordRangeEquiv`, `isHilbertFrame_coordProjectedEuclideanFamily`,
  `frameMatrix_coordProjectedEuclideanFamily_apply`,
  `posDef_frameMatrix_coordProjectedEuclideanFamily`, `posDef_principalSubmatrix_frameMatrix`.
- `\label{def-scalable}`, `\eqref{ss}`, `\eqref{dil}`, `\eqref{Sc}`: `diagL2`, `scaledFamily`,
  `IsScalableFrame`, `IsStrictlyScalableFrame`, `analysisCLM_scaledFamily`,
  `synthesisCLM_scaledFamily`, `frameCLM_scaledFamily`, `hasSum_frameCLM_scaledFamily`,
  `isScalableFrame_iff_exists_comp_eq_id`.
- `\label{def-scalable2}`, `\eqref{f2}`, `\label{pf}` (Lemma 2.2, lines 331–400):
  `piecewiseScaledFamily`, `IsPiecewiseScalableWith`, `IsPiecewiseScalableFrame`,
  `piecewiseCrossOp`, `frameCLM_piecewiseScaledFamily`,
  `isParsevalFrame_piecewiseScaledFamily_iff`,
  `isParsevalFrame_piecewiseScaledFamily_iff_crossOp`,
  `isPiecewiseScalableWith_iff_ortho_and_norm_sq`.

## Formalization Notes

None.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal lp Matrix

namespace Papers.arxiv_2212_01102

/-! ### Frame Reconstruction, Parseval Identity, and Energy Bounds -/

section FrameReconstruction

private lemma isSelfAdjoint_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (x y : H) :
    ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT) x y

private lemma eq_zero_of_isSelfAdjoint_of_forall_inner_self_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H}
    (hT : IsSelfAdjoint T) (h0 : ∀ x : H, ⟪T x, x⟫_ℝ = 0) : T = 0 := by
  ext x
  refine ext_inner_right ℝ fun y ↦ ?_
  have hsymm : ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ := by
    rw [isSelfAdjoint_inner hT y x, real_inner_comm]
  have hpol : ⟪T (x + y), x + y⟫_ℝ =
      ⟪T x, x⟫_ℝ + ⟪T x, y⟫_ℝ + ⟪T y, x⟫_ℝ + ⟪T y, y⟫_ℝ := by
    simp only [map_add, inner_add_left, inner_add_right]
    ring
  rw [h0 (x + y), h0 x, h0 y, hsymm] at hpol
  simp only [zero_apply, inner_zero_left]
  linarith

private lemma eq_id_of_isSelfAdjoint_of_forall_inner_self_eq_norm_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H}
    (hT : IsSelfAdjoint T) (h1 : ∀ x : H, ⟪T x, x⟫_ℝ = ‖x‖ ^ 2) :
    T = ContinuousLinearMap.id ℝ H := by
  have hsub : T - ContinuousLinearMap.id ℝ H = 0 := by
    refine eq_zero_of_isSelfAdjoint_of_forall_inner_self_eq_zero
      (hT.sub (IsSelfAdjoint.one (R := H →L[ℝ] H))) fun x ↦ ?_
    rw [sub_apply, inner_sub_left, h1 x, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq, sub_self]
  exact sub_eq_zero.mp hsub

private lemma analysisCLM_eq_of_isBesselFamily {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : J → H} {B₁ B₂ : ℝ} (hv₁ : IsBesselFamily ℝ v B₁)
    (hv₂ : IsBesselFamily ℝ v B₂) : hv₁.analysisCLM = hv₂.analysisCLM := by
  ext x j
  simp [IsBesselFamily.analysisCLM_apply]

private lemma frameCLM_eq_of_isBesselFamily {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {B₁ B₂ : ℝ}
    (hv₁ : IsBesselFamily ℝ v B₁) (hv₂ : IsBesselFamily ℝ v B₂) :
    hv₁.frameCLM = hv₂.frameCLM := by
  have ha : hv₁.analysisCLM = hv₂.analysisCLM := analysisCLM_eq_of_isBesselFamily hv₁ hv₂
  simp only [IsBesselFamily.frameCLM_def, IsBesselFamily.synthesisCLM_def, ha]

/-- Frame coefficient `⟪x, S⁻¹ (v j)⟫_ℝ` of a vector `x` relative to a real Hilbert frame `v`. -/
def frameCoeff {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {v : J → H} {A B : ℝ} (hf : IsHilbertFrame ℝ v A B) (x : H) (j : J) : ℝ :=
  ⟪x, hf.frameEquiv.symm (v j)⟫_ℝ

/-- Definitional equation for `frameCoeff`. -/
theorem frameCoeff_def {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : J → H} {A B : ℝ} (hf : IsHilbertFrame ℝ v A B) :
    frameCoeff hf = fun x j ↦ ⟪x, hf.frameEquiv.symm (v j)⟫_ℝ := by
  rfl

/-- Evaluation of `frameCoeff` at `x` and index `j`. -/
@[simp, grind =]
theorem frameCoeff_eq {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : J → H} {A B : ℝ} (hf : IsHilbertFrame ℝ v A B) (x : H) (j : J) :
    frameCoeff hf x j = ⟪x, hf.frameEquiv.symm (v j)⟫_ℝ := by
  rfl

/-- Unconditional frame reconstruction `x = ∑' j, ⟪x, S⁻¹ (v j)⟫_ℝ • v j` in `H`. -/
theorem hasSum_frameCoeff_smul {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : J → H} {A B : ℝ} (hf : IsHilbertFrame ℝ v A B) (x : H) :
    HasSum (fun j ↦ frameCoeff hf x j • v j) x := by
  simpa [frameCoeff_eq, IsHilbertFrame.dualFamily_apply, real_inner_comm] using
    hf.hasSum_inner_dualFamily_smul x

/-- The frame operator of a real Parseval frame equals the identity operator on `H`. -/
theorem frameCLM_eq_id_of_isParsevalFrame {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} (hf : IsParsevalFrame ℝ v) :
    (IsHilbertFrame.isBesselFamily (isParsevalFrame_iff.mp hf)).frameCLM =
      ContinuousLinearMap.id ℝ H := by
  refine eq_id_of_isSelfAdjoint_of_forall_inner_self_eq_norm_sq
    (IsHilbertFrame.isBesselFamily (isParsevalFrame_iff.mp hf)).isSelfAdjoint_frameCLM fun x ↦ ?_
  have hself :=
    (IsHilbertFrame.isBesselFamily (isParsevalFrame_iff.mp hf)).inner_frameCLM_self x
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hself
  have hbounds := (isHilbertFrame_iff.mp (isParsevalFrame_iff.mp hf)).2.2 x
  linarith [hbounds.2.1, hbounds.2.2]

/-- The frame operator equivalence of a real Parseval frame is `ContinuousLinearEquiv.refl ℝ H`. -/
theorem frameEquiv_eq_refl_of_isParsevalFrame {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} (hf : IsParsevalFrame ℝ v) :
    IsHilbertFrame.frameEquiv (isParsevalFrame_iff.mp hf) = ContinuousLinearEquiv.refl ℝ H := by
  ext x
  rw [IsHilbertFrame.frameEquiv_apply, ContinuousLinearEquiv.refl_apply]
  exact DFunLike.congr_fun (frameCLM_eq_id_of_isParsevalFrame hf) x

/-- The inverse frame equivalence of a real Parseval frame is `ContinuousLinearEquiv.refl ℝ H`. -/
theorem frameEquiv_symm_eq_refl_of_isParsevalFrame {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} (hf : IsParsevalFrame ℝ v) :
    (IsHilbertFrame.frameEquiv (isParsevalFrame_iff.mp hf)).symm =
      ContinuousLinearEquiv.refl ℝ H := by
  rw [frameEquiv_eq_refl_of_isParsevalFrame hf, ContinuousLinearEquiv.refl_symm]

/-- For a real Parseval frame, `⟪S x, x⟫_ℝ = ‖x‖ ^ 2` for every `x : H`. -/
theorem inner_frameCLM_self_of_isParsevalFrame {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} (hf : IsParsevalFrame ℝ v) (x : H) :
    ⟪(IsHilbertFrame.isBesselFamily (isParsevalFrame_iff.mp hf)).frameCLM x, x⟫_ℝ = ‖x‖ ^ 2 := by
  rw [frameCLM_eq_id_of_isParsevalFrame hf, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq]

/-- Unconditional Parseval reconstruction `x = ∑' j, ⟪x, v j⟫_ℝ • v j` for a Parseval frame. -/
theorem hasSum_inner_smul_of_isParsevalFrame {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} (hf : IsParsevalFrame ℝ v) (x : H) :
    HasSum (fun j ↦ ⟪x, v j⟫_ℝ • v j) x := by
  simpa [frameCoeff_eq, frameEquiv_symm_eq_refl_of_isParsevalFrame hf] using
    hasSum_frameCoeff_smul (isParsevalFrame_iff.mp hf) x

/-- A Bessel family `v` over `ℝ` is a Parseval frame if and only if its frame operator is `id`. -/
theorem isParsevalFrame_iff_frameCLM_eq_id {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B) :
    IsParsevalFrame ℝ v ↔ hv.frameCLM = ContinuousLinearMap.id ℝ H := by
  refine ⟨fun hf ↦
    (frameCLM_eq_of_isBesselFamily hv
      (IsHilbertFrame.isBesselFamily (isParsevalFrame_iff.mp hf))).trans
      (frameCLM_eq_id_of_isParsevalFrame hf), fun hid ↦ ?_⟩
  refine isParsevalFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩)
  have htsum : (∑' j : J, ‖⟪v j, x⟫_ℝ‖ ^ 2) = ‖x‖ ^ 2 := by
    have hs := hv.inner_frameCLM_self x
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hs
    rw [← hs, hid, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  exact ⟨hv.summable x, by linarith, by linarith⟩

/-- A Bessel family `v` over `ℝ` is a Parseval frame iff `‖T^* x‖ ^ 2 = ‖x‖ ^ 2` for all `x`. -/
theorem isParsevalFrame_iff_forall_norm_analysisCLM_sq {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B) :
    IsParsevalFrame ℝ v ↔ ∀ x : H, ‖hv.analysisCLM x‖ ^ 2 = ‖x‖ ^ 2 := by
  refine ⟨fun hf x ↦ ?_, fun hnorm ↦ ?_⟩
  · rw [hv.norm_analysisCLM_apply_sq x]
    have hb := (isHilbertFrame_iff.mp (isParsevalFrame_iff.mp hf)).2.2 x
    linarith [hb.2.1, hb.2.2]
  · refine isParsevalFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩)
    have htsum : (∑' j : J, ‖⟪v j, x⟫_ℝ‖ ^ 2) = ‖x‖ ^ 2 := by
      rw [← hv.norm_analysisCLM_apply_sq x, hnorm x]
    exact ⟨hv.summable x, by linarith, by linarith⟩

/-- Quadratic form identity and frame bounds
`A * ‖x‖ ^ 2 ≤ ⟪S x, x⟫_ℝ = ∑' j, ‖⟪x, v j⟫_ℝ‖ ^ 2 = ‖T^* x‖ ^ 2 ≤ B * ‖x‖ ^ 2`. -/
theorem frame_inner_eq_tsum_and_bounds {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (x : H) :
    A * ‖x‖ ^ 2 ≤ ⟪hf.isBesselFamily.frameCLM x, x⟫_ℝ ∧
      ⟪hf.isBesselFamily.frameCLM x, x⟫_ℝ = ∑' j : J, ‖⟪x, v j⟫_ℝ‖ ^ 2 ∧
      (∑' j : J, ‖⟪x, v j⟫_ℝ‖ ^ 2) = ‖hf.isBesselFamily.analysisCLM x‖ ^ 2 ∧
      ‖hf.isBesselFamily.analysisCLM x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  have hinner : ⟪hf.isBesselFamily.frameCLM x, x⟫_ℝ = ∑' j : J, ‖⟪v j, x⟫_ℝ‖ ^ 2 := by
    simpa using hf.isBesselFamily.inner_frameCLM_self x
  have hcomm : (∑' j : J, ‖⟪v j, x⟫_ℝ‖ ^ 2) = ∑' j : J, ‖⟪x, v j⟫_ℝ‖ ^ 2 := by
    refine tsum_congr fun j ↦ ?_
    rw [real_inner_comm]
  have hnorm := hf.isBesselFamily.norm_analysisCLM_apply_sq x
  have hb := (isHilbertFrame_iff.mp hf).2.2 x
  refine ⟨?_, hinner.trans hcomm, hcomm.symm.trans hnorm.symm, ?_⟩
  · rw [hinner]
    exact hb.2.1
  · rw [hnorm]
    exact hb.2.2

end FrameReconstruction

/-! ### Finite-Dimensional Matrix Representation -/

section FrameMatrix

/-- Matrix `M_S` of the frame operator on `EuclideanSpace ℝ (Fin n)` with `(i, k)`-entry
`∑' j : J, v j k * v j i`. -/
def frameMatrix {J : Type*} {n : ℕ} {v : J → EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (_hv : IsBesselFamily ℝ v B) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ ∑' j : J, v j k * v j i

/-- Definitional equation for `frameMatrix`. -/
theorem frameMatrix_def {J : Type*} {n : ℕ} {v : J → EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hv : IsBesselFamily ℝ v B) :
    frameMatrix hv = Matrix.of fun i k ↦ ∑' j : J, v j k * v j i := by
  rfl

/-- Entry `(i, k)` of `frameMatrix hv` equals `∑' j : J, v j k * v j i`. -/
@[simp, grind =]
theorem frameMatrix_apply {J : Type*} {n : ℕ} {v : J → EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hv : IsBesselFamily ℝ v B) (i k : Fin n) :
    frameMatrix hv i k = ∑' j : J, v j k * v j i := by
  rfl

/-- Summability of coordinate products `j ↦ v j k * v j i` for a Bessel family in `ℝⁿ`. -/
theorem summable_coord_mul_of_isBesselFamily {J : Type*} {n : ℕ}
    {v : J → EuclideanSpace ℝ (Fin n)} {B : ℝ} (hv : IsBesselFamily ℝ v B) (i k : Fin n) :
    Summable fun j : J ↦ v j k * v j i := by
  have hs := lp.summable_inner (𝕜 := ℝ)
    (hv.analysisCLM (EuclideanSpace.basisFun (Fin n) ℝ i))
    (hv.analysisCLM (EuclideanSpace.basisFun (Fin n) ℝ k))
  refine hs.congr fun j ↦ ?_
  simp [IsBesselFamily.analysisCLM_apply, EuclideanSpace.inner_single_right]

private lemma inner_frameCLM_basisFun_eq_frameMatrix {J : Type*} {n : ℕ}
    {v : J → EuclideanSpace ℝ (Fin n)} {B : ℝ} (hv : IsBesselFamily ℝ v B) (i k : Fin n) :
    ⟪hv.frameCLM (EuclideanSpace.basisFun (Fin n) ℝ k),
      EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ = frameMatrix hv i k := by
  rw [hv.inner_frameCLM_left, lp.inner_eq_tsum, frameMatrix_apply]
  refine tsum_congr fun j ↦ ?_
  simp [IsBesselFamily.analysisCLM_apply, EuclideanSpace.inner_single_right, mul_comm]

/-- Pointwise coordinate formula `(hv.frameCLM x) i = (frameMatrix hv *ᵥ WithLp.ofLp x) i`. -/
theorem frameCLM_apply_eq_frameMatrix_mulVec {J : Type*} {n : ℕ}
    {v : J → EuclideanSpace ℝ (Fin n)} {B : ℝ} (hv : IsBesselFamily ℝ v B)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (hv.frameCLM x) i = (frameMatrix hv *ᵥ WithLp.ofLp x) i := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hx : x = ∑ k : Fin n, x k • b k := by
    ext m
    simp [b, Pi.single_apply]
  calc (hv.frameCLM x) i = ⟪hv.frameCLM x, b i⟫_ℝ :=
          (EuclideanSpace.inner_basisFun_real (Fin n) (hv.frameCLM x) i).symm
    _ = ⟪hv.frameCLM (∑ k : Fin n, x k • b k), b i⟫_ℝ := by rw [← hx]
    _ = ∑ k : Fin n, x k * ⟪hv.frameCLM (b k), b i⟫_ℝ := by
          simp only [map_sum, map_smul, sum_inner, inner_smul_left, RCLike.conj_to_real]
    _ = ∑ k : Fin n, frameMatrix hv i k * x k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [inner_frameCLM_basisFun_eq_frameMatrix hv i k, mul_comm]
    _ = (frameMatrix hv *ᵥ WithLp.ofLp x) i := by
          simp [Matrix.mulVec, dotProduct]

/-- The Euclidean linear map of `frameMatrix hv` equals `hv.frameCLM.toLinearMap`. -/
theorem toEuclideanLin_frameMatrix {J : Type*} {n : ℕ} {v : J → EuclideanSpace ℝ (Fin n)}
    {B : ℝ} (hv : IsBesselFamily ℝ v B) :
    Matrix.toEuclideanLin (frameMatrix hv) = hv.frameCLM.toLinearMap := by
  ext x i
  simpa [Matrix.toLpLin_apply] using (frameCLM_apply_eq_frameMatrix_mulVec hv x i).symm

/-- Synthesis matrix `M_T : Matrix (Fin n) J ℝ` whose `j`-th column is the vector `v j`. -/
def synthesisMatrix {J : Type*} {n : ℕ} (v : J → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) J ℝ :=
  Matrix.of fun i j ↦ v j i

/-- Definitional equation for `synthesisMatrix`. -/
theorem synthesisMatrix_def {J : Type*} {n : ℕ} (v : J → EuclideanSpace ℝ (Fin n)) :
    synthesisMatrix v = Matrix.of fun i j ↦ v j i := by
  rfl

/-- Entry `(i, j)` of `synthesisMatrix v` is `v j i`. -/
@[simp, grind =]
theorem synthesisMatrix_apply {J : Type*} {n : ℕ} (v : J → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (j : J) :
    synthesisMatrix v i j = v j i := by
  rfl

/-- On finite index sets, `Matrix.toEuclideanLin (synthesisMatrix v)` equals
`TauCeti.synthesisMap ℝ v`. -/
theorem toEuclideanLin_synthesisMatrix {J : Type*} [Fintype J] [DecidableEq J] {n : ℕ}
    (v : J → EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (synthesisMatrix v) = TauCeti.synthesisMap ℝ v := by
  ext a i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, TauCeti.synthesisMap_apply, mul_comm]

/-- Factorization `M_S = M_T * M_Tᵀ` for finite index sets `J`. -/
theorem frameMatrix_eq_synthesisMatrix_mul_transpose {J : Type*} [Fintype J] {n : ℕ}
    {v : J → EuclideanSpace ℝ (Fin n)} {B : ℝ} (hv : IsBesselFamily ℝ v B) :
    frameMatrix hv = synthesisMatrix v * (synthesisMatrix v)ᵀ := by
  ext i k
  simp [frameMatrix_apply, Matrix.mul_apply, tsum_fintype, mul_comm]

/-- Symmetry of the frame operator matrix `frameMatrix hv`. -/
theorem isSymm_frameMatrix {J : Type*} {n : ℕ} {v : J → EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hv : IsBesselFamily ℝ v B) : (frameMatrix hv).IsSymm := by
  ext i k
  simp only [Matrix.transpose_apply, frameMatrix_apply]
  exact tsum_congr fun j ↦ mul_comm (v j i) (v j k)

private lemma dotProduct_frameMatrix_mulVec_eq_inner {J : Type*} {n : ℕ}
    {v : J → EuclideanSpace ℝ (Fin n)} {B : ℝ} (hv : IsBesselFamily ℝ v B) (w : Fin n → ℝ) :
    star w ⬝ᵥ (frameMatrix hv *ᵥ w) =
      ⟪hv.frameCLM (WithLp.toLp 2 w), WithLp.toLp 2 w⟫_ℝ := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  calc star w ⬝ᵥ (frameMatrix hv *ᵥ w)
      = ∑ i : Fin n, w i * (frameMatrix hv *ᵥ WithLp.ofLp x) i := by
          simp [x, dotProduct]
    _ = ∑ i : Fin n, w i * (hv.frameCLM x) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [frameCLM_apply_eq_frameMatrix_mulVec hv x i]
    _ = ⟪hv.frameCLM x, x⟫_ℝ := by
          simp [x, PiLp.inner_apply]

/-- Positive semidefiniteness of `frameMatrix hv` for any Bessel family in `ℝⁿ`. -/
theorem posSemidef_frameMatrix {J : Type*} {n : ℕ} {v : J → EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hv : IsBesselFamily ℝ v B) : (frameMatrix hv).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_frameMatrix hv)) fun w ↦ ?_
  rw [dotProduct_frameMatrix_mulVec_eq_inner hv w]
  have hs : ⟪hv.frameCLM (WithLp.toLp 2 w), WithLp.toLp 2 w⟫_ℝ =
      ∑' j : J, ‖⟪v j, WithLp.toLp 2 w⟫_ℝ‖ ^ 2 := by
    simpa using hv.inner_frameCLM_self (WithLp.toLp 2 w)
  rw [hs]
  exact tsum_nonneg fun _ ↦ sq_nonneg _

/-- Positive definiteness of `frameMatrix hf.isBesselFamily` for any Hilbert frame in `ℝⁿ`. -/
theorem posDef_frameMatrix {J : Type*} {n : ℕ} {v : J → EuclideanSpace ℝ (Fin n)} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) : (frameMatrix hf.isBesselFamily).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_frameMatrix hf.isBesselFamily), fun w hw ↦ ?_⟩
  rw [dotProduct_frameMatrix_mulVec_eq_inner hf.isBesselFamily w]
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  have hx : x ≠ 0 := fun h0 ↦ hw (congrArg WithLp.ofLp h0)
  have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hA : 0 < A := (isHilbertFrame_iff.mp hf).1
  exact lt_of_lt_of_le (mul_pos hA hxpos) (frame_inner_eq_tsum_and_bounds hf x).1

/-- Every diagonal entry `m_{k, k}` of the frame operator matrix of a frame in `ℝⁿ` is strictly
positive. -/
theorem frameMatrix_diag_pos {J : Type*} {n : ℕ} {v : J → EuclideanSpace ℝ (Fin n)} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (k : Fin n) :
    0 < frameMatrix hf.isBesselFamily k k :=
  (posDef_frameMatrix hf).diag_pos

end FrameMatrix

/-! ### Orthogonal Projections of Frames and Coordinate Projections on `ℓ²(ℕ, ℝ)` -/

section ProjectedFrames

/-- The range of an orthogonal projection `P : H →L[ℝ] H` is closed in `H`. -/
theorem isClosed_range_of_isStarProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} (hP : IsStarProjection P) :
    IsClosed (LinearMap.range (P : H →ₗ[ℝ] H) : Set H) :=
  hP.isIdempotentElem.isClosed_range

/-- In a complete real Hilbert space `H`, `LinearMap.range (P : H →ₗ[ℝ] H)` is complete for any
orthogonal projection `P`. -/
theorem completeSpace_range_of_isStarProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} (hP : IsStarProjection P) :
    CompleteSpace (LinearMap.range (P : H →ₗ[ℝ] H)) :=
  (isClosed_range_of_isStarProjection hP).completeSpace_coe

/-- Projected family `j ↦ P (v j)` viewed inside `LinearMap.range (P : H →ₗ[ℝ] H)`. -/
def projectedFamily {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (v : J → H) (j : J) : LinearMap.range (P : H →ₗ[ℝ] H) :=
  ⟨P (v j), LinearMap.mem_range_self (P : H →ₗ[ℝ] H) (v j)⟩

/-- Definitional equation for `projectedFamily`. -/
theorem projectedFamily_def {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (v : J → H) :
    projectedFamily P v =
      fun j ↦ ⟨P (v j), LinearMap.mem_range_self (P : H →ₗ[ℝ] H) (v j)⟩ := by
  rfl

/-- Coercion `(projectedFamily P v j : H)` equals `P (v j)`. -/
@[simp, grind =]
theorem coe_projectedFamily {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (v : J → H) (j : J) :
    (projectedFamily P v j : H) = P (v j) := by
  rfl

/-- Applying any continuous linear map `L : H →L[ℝ] H'` to a `B`-Bessel family yields a
`(B * ‖L‖ ^ 2)`-Bessel family. -/
theorem isBesselFamily_comp_clm {H H' J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {v : J → H} {B : ℝ} (L : H →L[ℝ] H') (hv : IsBesselFamily ℝ v B) :
    IsBesselFamily ℝ (fun j ↦ L (v j)) (B * ‖L‖ ^ 2) := by
  refine isBesselFamily_iff.mpr ⟨mul_nonneg hv.nonneg (sq_nonneg ‖L‖), fun y ↦ ?_⟩
  have hadj : ∀ j : J, ⟪L (v j), y⟫_ℝ = ⟪v j, L.adjoint y⟫_ℝ := fun j ↦
    (L.adjoint_inner_right (v j) y).symm
  simp_rw [hadj]
  refine ⟨hv.summable (L.adjoint y), (hv.tsum_le (L.adjoint y)).trans ?_⟩
  have hnorm : ‖L.adjoint y‖ ≤ ‖L‖ * ‖y‖ := by
    simpa [LinearIsometryEquiv.norm_map] using L.adjoint.le_opNorm y
  calc B * ‖L.adjoint y‖ ^ 2 ≤ B * (‖L‖ * ‖y‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hv.nonneg
    _ = (B * ‖L‖ ^ 2) * ‖y‖ ^ 2 := by ring

private lemma norm_sq_eq_add_norm_sq_of_isStarProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} (hP : IsStarProjection P)
    (x : H) : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖(ContinuousLinearMap.id ℝ H - P) x‖ ^ 2 := by
  have horth : ⟪P x, (ContinuousLinearMap.id ℝ H - P) x⟫_ℝ = 0 := by
    rw [← P.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq, sub_apply,
      ContinuousLinearMap.id_apply, map_sub]
    have hidem : P (P x) = P x := DFunLike.congr_fun hP.isIdempotentElem.eq x
    rw [hidem, sub_self, inner_zero_right]
  have hsum : P x + (ContinuousLinearMap.id ℝ H - P) x = x := by
    simp
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P x)
    ((ContinuousLinearMap.id ℝ H - P) x) horth
  rw [hsum] at hpyth
  simpa only [sq] using hpyth

private lemma apply_eq_self_of_mem_range_isStarProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} (hP : IsStarProjection P)
    (y : LinearMap.range (P : H →ₗ[ℝ] H)) : P y = y := by
  obtain ⟨z, hz⟩ := y.2
  calc P y = P (P z) := by rw [← hz]; rfl
    _ = P z := DFunLike.congr_fun hP.isIdempotentElem.eq z
    _ = y := hz

/-- Projecting a `B`-Bessel family along an orthogonal projection `P` yields a `B`-Bessel family
in the ambient space `H`. -/
theorem isBesselFamily_projectedAmbient {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {B : ℝ}
    (hP : IsStarProjection P) (hv : IsBesselFamily ℝ v B) :
    IsBesselFamily ℝ (fun j ↦ P (v j)) B := by
  refine isBesselFamily_iff.mpr ⟨hv.nonneg, fun x ↦ ?_⟩
  have hadj : ∀ j : J, ⟪P (v j), x⟫_ℝ = ⟪v j, P x⟫_ℝ := fun j ↦
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint) _ _
  simp_rw [hadj]
  have hle : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_add_norm_sq_of_isStarProjection hP x]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact ⟨hv.summable (P x), (hv.tsum_le (P x)).trans (mul_le_mul_of_nonneg_left hle hv.nonneg)⟩

/-- Ambient frame operator identity `S_{P v} = P ∘ S_v ∘ P` for an orthogonal projection `P`. -/
theorem frameCLM_projectedAmbient {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {B : ℝ} (hP : IsStarProjection P)
    (hv : IsBesselFamily ℝ v B) :
    (isBesselFamily_projectedAmbient hP hv).frameCLM = P.comp (hv.frameCLM.comp P) := by
  have hana : (isBesselFamily_projectedAmbient hP hv).analysisCLM = hv.analysisCLM.comp P := by
    ext x j
    simp only [IsBesselFamily.analysisCLM_apply, ContinuousLinearMap.comp_apply]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint) (v j) x
  have hsyn : (isBesselFamily_projectedAmbient hP hv).synthesisCLM = P.comp hv.synthesisCLM := by
    rw [IsBesselFamily.synthesisCLM_def, hana, ContinuousLinearMap.adjoint_comp,
      hP.isSelfAdjoint.adjoint_eq, ← IsBesselFamily.synthesisCLM_def]
  rw [IsBesselFamily.frameCLM_def, hana, hsyn, IsBesselFamily.frameCLM_def]
  ext x
  rfl

/-- If `v` is an `(A, B)`-Hilbert frame on `H` and `P` is an orthogonal projection, then
`projectedFamily P v` is an `(A, B)`-Hilbert frame on `LinearMap.range (P : H →ₗ[ℝ] H)`. -/
theorem isHilbertFrame_projectedFamily {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B) :
    IsHilbertFrame ℝ (projectedFamily P v) A B := by
  obtain ⟨hA, hAB, hfb⟩ := isHilbertFrame_iff.mp hf
  refine isHilbertFrame_iff.mpr ⟨hA, hAB, fun y ↦ ?_⟩
  have hinner : ∀ j : J, ⟪projectedFamily P v j, y⟫_ℝ = ⟪v j, (y : H)⟫_ℝ := fun j ↦ by
    calc ⟪projectedFamily P v j, y⟫_ℝ = ⟪P (v j), (y : H)⟫_ℝ := rfl
      _ = ⟪v j, P y⟫_ℝ :=
            (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint) (v j) y
      _ = ⟪v j, (y : H)⟫_ℝ := by rw [apply_eq_self_of_mem_range_isStarProjection hP y]
  simp_rw [hinner]
  simpa using hfb (y : H)

/-- The frame operator of `projectedFamily P v` on `LinearMap.range (P : H →ₗ[ℝ] H)` acts as
`y ↦ P (S_v (P y))`. -/
theorem coe_frameCLM_projectedFamily {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B)
    (y : LinearMap.range (P : H →ₗ[ℝ] H)) :
    let _ : CompleteSpace (LinearMap.range (P : H →ₗ[ℝ] H)) :=
      completeSpace_range_of_isStarProjection hP
    ((isHilbertFrame_projectedFamily hP hf).isBesselFamily.frameCLM y : H) =
      P (hf.isBesselFamily.frameCLM (P y)) := by
  let _ : CompleteSpace (LinearMap.range (P : H →ₗ[ℝ] H)) :=
    completeSpace_range_of_isStarProjection hP
  let hfP := (isHilbertFrame_projectedFamily hP hf).isBesselFamily
  refine ext_inner_right ℝ fun w ↦ ?_
  let wP : LinearMap.range (P : H →ₗ[ℝ] H) :=
    ⟨P w, LinearMap.mem_range_self (P : H →ₗ[ℝ] H) w⟩
  have hz : P (hfP.frameCLM y : H) = (hfP.frameCLM y : H) :=
    apply_eq_self_of_mem_range_isStarProjection hP (hfP.frameCLM y)
  have hana_y : hfP.analysisCLM y = hf.isBesselFamily.analysisCLM (P y) := by
    ext j
    simp only [IsBesselFamily.analysisCLM_apply]
    exact isSelfAdjoint_inner hP.isSelfAdjoint (v j) y
  have hana_w : hfP.analysisCLM wP = hf.isBesselFamily.analysisCLM (P w) := by
    ext j
    simp only [IsBesselFamily.analysisCLM_apply]
    calc ⟪P (v j), P w⟫_ℝ = ⟪v j, P (P w)⟫_ℝ := isSelfAdjoint_inner hP.isSelfAdjoint (v j) (P w)
      _ = ⟪v j, P w⟫_ℝ :=
          congrArg (⟪v j, ·⟫_ℝ) (DFunLike.congr_fun hP.isIdempotentElem.eq w)
  calc ⟪(hfP.frameCLM y : H), w⟫_ℝ
      = ⟪P (hfP.frameCLM y : H), w⟫_ℝ := by rw [hz]
    _ = ⟪hfP.frameCLM y, wP⟫_ℝ := isSelfAdjoint_inner hP.isSelfAdjoint _ w
    _ = ⟪hfP.analysisCLM y, hfP.analysisCLM wP⟫_ℝ := hfP.inner_frameCLM_left y wP
    _ = ⟪hf.isBesselFamily.analysisCLM (P y), hf.isBesselFamily.analysisCLM (P w)⟫_ℝ := by
          rw [hana_y, hana_w]
    _ = ⟪hf.isBesselFamily.frameCLM (P y), P w⟫_ℝ :=
          (hf.isBesselFamily.inner_frameCLM_left (P y) (P w)).symm
    _ = ⟪P (hf.isBesselFamily.frameCLM (P y)), w⟫_ℝ :=
          (isSelfAdjoint_inner hP.isSelfAdjoint _ w).symm

/-- Any submodule `K : Submodule ℝ H` admitting an orthogonal projection in a complete space `H` is
complete. -/
theorem completeSpace_of_hasOrthogonalProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (K : Submodule ℝ H) [K.HasOrthogonalProjection] :
    CompleteSpace K := by
  have hclosed : IsClosed (K : Set H) := by
    rw [← Submodule.range_starProjection K]
    exact K.isIdempotentElem_starProjection.isClosed_range
  exact hclosed.completeSpace_coe

/-- Orthogonal projection of a family `v : J → H` onto a submodule `K` with orthogonal projection.
-/
def submoduleProjectedFamily {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Submodule ℝ H) [K.HasOrthogonalProjection] (v : J → H) (j : J) : K :=
  K.orthogonalProjectionOnto (v j)

/-- Definitional equation for `submoduleProjectedFamily`. -/
theorem submoduleProjectedFamily_def {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Submodule ℝ H) [K.HasOrthogonalProjection] (v : J → H) :
    submoduleProjectedFamily K v = fun j ↦ K.orthogonalProjectionOnto (v j) := by
  rfl

/-- Coercion `(submoduleProjectedFamily K v j : H)` equals `K.starProjection (v j)`. -/
@[simp, grind =]
theorem coe_submoduleProjectedFamily {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Submodule ℝ H) [K.HasOrthogonalProjection] (v : J → H) (j : J) :
    (submoduleProjectedFamily K v j : H) = K.starProjection (v j) := by
  rfl

/-- Closed-submodule form of projected frames: `submoduleProjectedFamily K v` is an `(A, B)`-frame
on `K`. -/
theorem isHilbertFrame_submoduleProjectedFamily {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Submodule ℝ H) [K.HasOrthogonalProjection] {v : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) :
    IsHilbertFrame ℝ (submoduleProjectedFamily K v) A B := by
  obtain ⟨hA, hAB, hfb⟩ := isHilbertFrame_iff.mp hf
  refine isHilbertFrame_iff.mpr ⟨hA, hAB, fun y ↦ ?_⟩
  have hinner : ∀ j : J, ⟪submoduleProjectedFamily K v j, y⟫_ℝ = ⟪v j, (y : H)⟫_ℝ := fun j ↦
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y (v j)
  simp_rw [hinner]
  simpa using hfb (y : H)

/-- Frame operator of `submoduleProjectedFamily K v` on `K` acts as `K.starProjection ∘ S_v ∘ ι_K`.
-/
theorem coe_frameCLM_submoduleProjectedFamily {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    {v : J → H} {A B : ℝ} (hf : IsHilbertFrame ℝ v A B) (y : K) :
    let _ : CompleteSpace K := completeSpace_of_hasOrthogonalProjection K
    ((isHilbertFrame_submoduleProjectedFamily K hf).isBesselFamily.frameCLM y : H) =
      K.starProjection (hf.isBesselFamily.frameCLM (K.starProjection y)) := by
  let _ : CompleteSpace K := completeSpace_of_hasOrthogonalProjection K
  let hfK := (isHilbertFrame_submoduleProjectedFamily K hf).isBesselFamily
  refine ext_inner_right ℝ fun w ↦ ?_
  have hy : K.starProjection y = (y : H) := Submodule.starProjection_mem_subspace_eq_self y
  have hz : K.starProjection (hfK.frameCLM y : H) = (hfK.frameCLM y : H) :=
    Submodule.starProjection_mem_subspace_eq_self (hfK.frameCLM y)
  have hana_y : hfK.analysisCLM y = hf.isBesselFamily.analysisCLM (y : H) := by
    ext j
    simp only [IsBesselFamily.analysisCLM_apply]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y (v j)
  have hana_w : hfK.analysisCLM (K.orthogonalProjectionOnto w) =
      hf.isBesselFamily.analysisCLM (K.starProjection w) := by
    ext j
    simp only [IsBesselFamily.analysisCLM_apply]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
      (K.orthogonalProjectionOnto w) (v j)
  rw [hy]
  calc ⟪(hfK.frameCLM y : H), w⟫_ℝ
      = ⟪K.starProjection (hfK.frameCLM y : H), w⟫_ℝ := by rw [hz]
    _ = ⟪hfK.frameCLM y, K.orthogonalProjectionOnto w⟫_ℝ :=
          K.inner_starProjection_left_eq_right _ w
    _ = ⟪hfK.analysisCLM y, hfK.analysisCLM (K.orthogonalProjectionOnto w)⟫_ℝ :=
          hfK.inner_frameCLM_left y (K.orthogonalProjectionOnto w)
    _ = ⟪hf.isBesselFamily.analysisCLM (y : H),
          hf.isBesselFamily.analysisCLM (K.starProjection w)⟫_ℝ := by rw [hana_y, hana_w]
    _ = ⟪hf.isBesselFamily.frameCLM (y : H), K.starProjection w⟫_ℝ :=
          (hf.isBesselFamily.inner_frameCLM_left (y : H) (K.starProjection w)).symm
    _ = ⟪K.starProjection (hf.isBesselFamily.frameCLM (y : H)), w⟫_ℝ :=
          (K.inner_starProjection_left_eq_right _ w).symm

/-! #### Coordinate projection `Π_k` on `ℓ²(ℕ, ℝ)` and principal submatrices -/

private def coordProjL2Linear (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun x := ⟨fun n ↦ if n < k then x n else 0,
    (lp.memℓp x).mono' fun n ↦ by split_ifs <;> simp⟩
  map_add' x y := by
    ext n
    change (if n < k then (x + y) n else 0) =
      (if n < k then x n else 0) + (if n < k then y n else 0)
    split_ifs <;> simp
  map_smul' c x := by
    ext n
    change (if n < k then (c • x) n else 0) = c * (if n < k then x n else 0)
    split_ifs <;> simp

/-- Orthogonal projection `Π_k` onto the first `k` coordinates of `ℓ²(ℕ, ℝ)`. -/
def coordProjL2 (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  (coordProjL2Linear k).mkContinuous 1 fun x ↦ by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) fun n ↦ by
      change ‖if n < k then x n else 0‖ ≤ ‖x n‖
      split_ifs <;> simp

/-- Coordinate evaluation `(coordProjL2 k x) n = if n < k then x n else 0`. -/
@[simp, grind =]
theorem coordProjL2_apply (k : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    coordProjL2 k x n = if n < k then x n else 0 := by
  rfl

/-- `coordProjL2 k` is an orthogonal projection (`IsStarProjection`). -/
theorem isStarProjection_coordProjL2 (k : ℕ) : IsStarProjection (coordProjL2 k) := by
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_⟩
  · ext x n
    simp only [mul_apply_eq_comp, coordProjL2_apply]
    split_ifs <;> rfl
  · simp only [lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    change ⟪coordProjL2 k x n, y n⟫_ℝ = ⟪x n, coordProjL2 k y n⟫_ℝ
    simp only [coordProjL2_apply]
    split_ifs <;> simp

private def padZeroL2 (k : ℕ) (w : EuclideanSpace ℝ (Fin k)) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ if h : n < k then w ⟨n, h⟩ else 0, by
    refine memℓp_gen (summable_of_ne_finset_zero (s := Finset.range k) fun n hn ↦ ?_)
    have hnk : ¬ n < k := by simpa [Finset.mem_range] using hn
    simp [hnk]⟩

private lemma padZeroL2_mem_range (k : ℕ) (w : EuclideanSpace ℝ (Fin k)) :
    padZeroL2 k w ∈
      LinearMap.range (coordProjL2 k : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  refine ⟨padZeroL2 k w, ?_⟩
  ext n
  simp only [padZeroL2]
  change (if n < k then (if h : n < k then w ⟨n, h⟩ else 0) else 0) =
    if h : n < k then w ⟨n, h⟩ else 0
  split_ifs <;> rfl

/-- Canonical linear isometric equivalence `Π_k(ℓ²(ℕ, ℝ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)`. -/
def coordRangeEquiv (k : ℕ) :
    LinearMap.range (coordProjL2 k : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin k) where
  toFun y := WithLp.toLp 2 fun i : Fin k ↦ (y : lp (fun _ : ℕ ↦ ℝ) 2) i.1
  invFun w := ⟨padZeroL2 k w, padZeroL2_mem_range k w⟩
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl
  left_inv y := by
    ext n
    have hy : coordProjL2 k y = (y : lp (fun _ : ℕ ↦ ℝ) 2) :=
      apply_eq_self_of_mem_range_isStarProjection (isStarProjection_coordProjL2 k) y
    change (if h : n < k then (y : lp (fun _ : ℕ ↦ ℝ) 2) n else 0) =
      (y : lp (fun _ : ℕ ↦ ℝ) 2) n
    rw [← hy, coordProjL2_apply]
    split_ifs <;> rfl
  right_inv w := by
    ext i
    change (if h : i.1 < k then w ⟨i.1, h⟩ else 0) = w i
    split_ifs with h
    · rfl
    · exact absurd i.2 h
  norm_map' y := by
    have hy : coordProjL2 k y = (y : lp (fun _ : ℕ ↦ ℝ) 2) :=
      apply_eq_self_of_mem_range_isStarProjection (isStarProjection_coordProjL2 k) y
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsupp : ∀ n : ℕ, n ∉ Finset.range k → ‖(y : lp (fun _ : ℕ ↦ ℝ) 2) n‖ ^ 2 = 0 := by
      intro n hn
      have hnk : ¬ n < k := by simpa [Finset.mem_range] using hn
      have hyn : (y : lp (fun _ : ℕ ↦ ℝ) 2) n = 0 := by
        rw [← hy, coordProjL2_apply, ite_eq_right hnk]
      simp [hyn]
    have hsq : ‖(WithLp.toLp 2 fun i : Fin k ↦ (y : lp (fun _ : ℕ ↦ ℝ) 2) i.1)‖ ^ 2 =
        ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hlp := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity)
        (y : lp (fun _ : ℕ ↦ ℝ) 2)
      rw [h2] at hlp
      simp only [Real.rpow_two] at hlp
      change (∑ i : Fin k, ‖(y : lp (fun _ : ℕ ↦ ℝ) 2) i.1‖ ^ 2) =
        ‖(y : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2
      rw [hlp, tsum_eq_sum hsupp,
        Fin.sum_univ_eq_sum_range (fun n ↦ ‖(y : lp (fun _ : ℕ ↦ ℝ) 2) n‖ ^ 2) k]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Forward evaluation of `coordRangeEquiv k`. -/
@[simp, grind =]
theorem coordRangeEquiv_apply (k : ℕ)
    (y : LinearMap.range (coordProjL2 k : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2))
    (i : Fin k) :
    coordRangeEquiv k y i = (y : lp (fun _ : ℕ ↦ ℝ) 2) i.1 := by
  rfl

/-- Inverse evaluation of `coordRangeEquiv k`, extending by `0` at indices `n ≥ k`. -/
@[simp, grind =]
theorem coordRangeEquiv_symm_apply (k : ℕ) (w : EuclideanSpace ℝ (Fin k)) (n : ℕ) :
    ((coordRangeEquiv k).symm w : lp (fun _ : ℕ ↦ ℝ) 2) n =
      if h : n < k then w ⟨n, h⟩ else 0 := by
  rfl

/-- Family in `EuclideanSpace ℝ (Fin k)` obtained by pushing `projectedFamily (coordProjL2 k) v`
along `coordRangeEquiv k`. -/
def coordProjectedEuclideanFamily {J : Type*} (k : ℕ) (v : J → lp (fun _ : ℕ ↦ ℝ) 2) (j : J) :
    EuclideanSpace ℝ (Fin k) :=
  coordRangeEquiv k (projectedFamily (coordProjL2 k) v j)

/-- Definitional equation for `coordProjectedEuclideanFamily`. -/
theorem coordProjectedEuclideanFamily_def {J : Type*} (k : ℕ) (v : J → lp (fun _ : ℕ ↦ ℝ) 2) :
    coordProjectedEuclideanFamily k v =
      fun j ↦ coordRangeEquiv k (projectedFamily (coordProjL2 k) v j) := by
  rfl

/-- Coordinate `i : Fin k` of `coordProjectedEuclideanFamily k v j` is `v j i.1`. -/
@[simp, grind =]
theorem coordProjectedEuclideanFamily_apply {J : Type*} (k : ℕ) (v : J → lp (fun _ : ℕ ↦ ℝ) 2)
    (j : J) (i : Fin k) :
    coordProjectedEuclideanFamily k v j i = v j i.1 := by
  change (projectedFamily (coordProjL2 k) v j : lp (fun _ : ℕ ↦ ℝ) 2) i.1 = v j i.1
  rw [coe_projectedFamily, coordProjL2_apply, ite_eq_left_iff.mpr fun h ↦ absurd i.2 h]

/-- Pushing `Π_k(v)` along `coordRangeEquiv k` yields an `(A, B)`-frame on
`EuclideanSpace ℝ (Fin k)`. -/
theorem isHilbertFrame_coordProjectedEuclideanFamily {J : Type*} (k : ℕ)
    {v : J → lp (fun _ : ℕ ↦ ℝ) 2} {A B : ℝ} (hf : IsHilbertFrame ℝ v A B) :
    IsHilbertFrame ℝ (coordProjectedEuclideanFamily k v) A B :=
  (isHilbertFrame_map_linearIsometryEquiv_iff (coordRangeEquiv k)).mpr
    (isHilbertFrame_projectedFamily (isStarProjection_coordProjL2 k) hf)

/-- The `k × k` frame matrix of `coordProjectedEuclideanFamily k v` is the `k × k` leading
principal block of `S_v`: its `(i, q)`-entry equals `∑' j, v j q.1 * v j i.1` and
`⟪S_v e_q, e_i⟫_ℝ`. -/
theorem frameMatrix_coordProjectedEuclideanFamily_apply {J : Type*} (k : ℕ)
    {v : J → lp (fun _ : ℕ ↦ ℝ) 2} {A B : ℝ} (hf : IsHilbertFrame ℝ v A B) (i q : Fin k) :
    frameMatrix (isHilbertFrame_coordProjectedEuclideanFamily k hf).isBesselFamily i q =
      (∑' j : J, v j q.1 * v j i.1) ∧
    (∑' j : J, v j q.1 * v j i.1) =
      ⟪hf.isBesselFamily.frameCLM (lp.single 2 q.1 1), lp.single 2 i.1 1⟫_ℝ := by
  refine ⟨by simp [frameMatrix_apply], ?_⟩
  rw [hf.isBesselFamily.inner_frameCLM_left, lp.inner_eq_tsum]
  refine tsum_congr fun j ↦ ?_
  simp [IsBesselFamily.analysisCLM_apply, lp.inner_single_right, mul_comm]

/-- Positive definiteness of the `k × k` leading frame matrix of `Π_k(v)`. -/
theorem posDef_frameMatrix_coordProjectedEuclideanFamily {J : Type*} (k : ℕ)
    {v : J → lp (fun _ : ℕ ↦ ℝ) 2} {A B : ℝ} (hf : IsHilbertFrame ℝ v A B) :
    (frameMatrix (isHilbertFrame_coordProjectedEuclideanFamily k hf).isBesselFamily).PosDef :=
  posDef_frameMatrix (isHilbertFrame_coordProjectedEuclideanFamily k hf)

/-- Every principal submatrix of a positive-definite frame matrix is positive-definite. -/
theorem posDef_principalSubmatrix_frameMatrix {J m : Type*} {n : ℕ}
    {v : J → EuclideanSpace ℝ (Fin n)} {A B : ℝ} (hf : IsHilbertFrame ℝ v A B)
    {e : m → Fin n} (he : Function.Injective e) :
    ((frameMatrix hf.isBesselFamily).submatrix e e).PosDef :=
  (posDef_frameMatrix hf).submatrix he

end ProjectedFrames

/-! ### Scalable and Piecewise Scalable Frames -/

section ScalableFrames

private def diagL2Linear {J : Type*} (c : lp (fun _ : J ↦ ℝ) ⊤) :
    lp (fun _ : J ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : J ↦ ℝ) 2 where
  toFun y := ⟨fun j ↦ y j * c j, (lp.memℓp (‖c‖ • y)).mono' fun j ↦ by
    change ‖y j * c j‖ ≤ ‖‖c‖ * y j‖
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (norm_nonneg c), mul_comm ‖y j‖]
    exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero c j)
      (norm_nonneg (y j))⟩
  map_add' x y := by ext j; exact add_mul (x j) (y j) (c j)
  map_smul' r x := by ext j; exact mul_assoc r (x j) (c j)

/-- Diagonal multiplication operator `D_c : ℓ²(J, ℝ) →L[ℝ] ℓ²(J, ℝ)` sending `y` to
`j ↦ y j * c j` for `c : ℓ^∞(J, ℝ)`. -/
def diagL2 {J : Type*} (c : lp (fun _ : J ↦ ℝ) ⊤) :
    lp (fun _ : J ↦ ℝ) 2 →L[ℝ] lp (fun _ : J ↦ ℝ) 2 :=
  (diagL2Linear c).mkContinuous ‖c‖ fun y ↦ by
    have hle : ‖diagL2Linear c y‖ ≤ ‖‖c‖ • y‖ :=
      lp.norm_mono (by norm_num) fun j ↦ by
        change ‖y j * c j‖ ≤ ‖‖c‖ * y j‖
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (norm_nonneg c), mul_comm ‖y j‖]
        exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero c j)
          (norm_nonneg (y j))
    exact hle.trans_eq (by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg c)])

/-- Coordinate evaluation `(diagL2 c y) j = y j * c j`. -/
@[simp, grind =]
theorem diagL2_apply {J : Type*} (c : lp (fun _ : J ↦ ℝ) ⊤) (y : lp (fun _ : J ↦ ℝ) 2) (j : J) :
    diagL2 c y j = y j * c j := by
  rfl

/-- Operator norm bound `‖diagL2 c‖ ≤ ‖c‖`. -/
theorem norm_diagL2_le {J : Type*} (c : lp (fun _ : J ↦ ℝ) ⊤) : ‖diagL2 c‖ ≤ ‖c‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg c) _

/-- Self-adjointness of the diagonal operator `diagL2 c` on `ℓ²(J, ℝ)`. -/
theorem isSelfAdjoint_diagL2 {J : Type*} (c : lp (fun _ : J ↦ ℝ) ⊤) :
    IsSelfAdjoint (diagL2 c) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
  simp only [lp.inner_eq_tsum, RCLike.inner_apply, RCLike.conj_to_real]
  refine tsum_congr fun j ↦ ?_
  change y j * diagL2 c x j = diagL2 c y j * x j
  simp only [diagL2_apply]
  ring

/-- Composition identity `(diagL2 c).comp (diagL2 d) = diagL2 (c * d)`. -/
theorem diagL2_comp_diagL2 {J : Type*} (c d : lp (fun _ : J ↦ ℝ) ⊤) :
    (diagL2 c).comp (diagL2 d) = diagL2 (c * d) := by
  ext y j
  change (y j * d j) * c j = y j * (c j * d j)
  ring

/-- Scaled vector family `j ↦ c j • v j`. -/
def scaledFamily {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : J → ℝ) (v : J → H) (j : J) : H :=
  c j • v j

/-- Definitional equation for `scaledFamily`. -/
theorem scaledFamily_def {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : J → ℝ) (v : J → H) :
    scaledFamily c v = fun j ↦ c j • v j := by
  rfl

/-- Pointwise evaluation `scaledFamily c v j = c j • v j`. -/
@[simp, grind =]
theorem scaledFamily_apply {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : J → ℝ) (v : J → H) (j : J) :
    scaledFamily c v j = c j • v j := by
  rfl

/-- A family `v : J → H` is a scalable frame if `v` is a Hilbert frame and there exists
`c : ℓ^∞(J, ℝ)` such that `scaledFamily c v` is a Parseval frame. -/
def IsScalableFrame {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : J → H) : Prop :=
  (∃ A B : ℝ, IsHilbertFrame ℝ v A B) ∧
    ∃ c : lp (fun _ : J ↦ ℝ) ⊤, IsParsevalFrame ℝ (scaledFamily c v)

/-- Definitional equation for `IsScalableFrame`. -/
theorem isScalableFrame_def {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : J → H) :
    IsScalableFrame v = ((∃ A B : ℝ, IsHilbertFrame ℝ v A B) ∧
      ∃ c : lp (fun _ : J ↦ ℝ) ⊤, IsParsevalFrame ℝ (scaledFamily c v)) := by
  rfl

/-- Characterization of `IsScalableFrame`. -/
@[simp, grind =]
theorem isScalableFrame_iff {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : J → H} :
    IsScalableFrame v ↔ (∃ A B : ℝ, IsHilbertFrame ℝ v A B) ∧
      ∃ c : lp (fun _ : J ↦ ℝ) ⊤, IsParsevalFrame ℝ (scaledFamily c v) := by
  rfl

/-- A family `v : J → H` is a strictly scalable frame if `v` is a Hilbert frame and admits a
scaling `c : ℓ^∞(J, ℝ)` with `∀ j, c j ≠ 0` such that `scaledFamily c v` is a Parseval frame. -/
def IsStrictlyScalableFrame {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : J → H) : Prop :=
  (∃ A B : ℝ, IsHilbertFrame ℝ v A B) ∧
    ∃ c : lp (fun _ : J ↦ ℝ) ⊤, (∀ j : J, c j ≠ 0) ∧ IsParsevalFrame ℝ (scaledFamily c v)

/-- Definitional equation for `IsStrictlyScalableFrame`. -/
theorem isStrictlyScalableFrame_def {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : J → H) :
    IsStrictlyScalableFrame v = ((∃ A B : ℝ, IsHilbertFrame ℝ v A B) ∧
      ∃ c : lp (fun _ : J ↦ ℝ) ⊤, (∀ j : J, c j ≠ 0) ∧ IsParsevalFrame ℝ (scaledFamily c v)) := by
  rfl

/-- Characterization of `IsStrictlyScalableFrame`. -/
@[simp, grind =]
theorem isStrictlyScalableFrame_iff {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : J → H} :
    IsStrictlyScalableFrame v ↔ (∃ A B : ℝ, IsHilbertFrame ℝ v A B) ∧
      ∃ c : lp (fun _ : J ↦ ℝ) ⊤, (∀ j : J, c j ≠ 0) ∧ IsParsevalFrame ℝ (scaledFamily c v) := by
  rfl

/-- Every strictly scalable frame is a scalable frame. -/
theorem IsStrictlyScalableFrame.isScalableFrame {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : J → H} (hs : IsStrictlyScalableFrame v) :
    IsScalableFrame v :=
  ⟨hs.1, let ⟨c, _, hp⟩ := hs.2; ⟨c, hp⟩⟩

/-- Scaling a `B`-Bessel family by `c : ℓ^∞(J, ℝ)` produces a `(B * ‖c‖ ^ 2)`-Bessel family. -/
theorem isBesselFamily_scaledFamily {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B) (c : lp (fun _ : J ↦ ℝ) ⊤) :
    IsBesselFamily ℝ (scaledFamily c v) (B * ‖c‖ ^ 2) := by
  refine isBesselFamily_iff.mpr ⟨mul_nonneg hv.nonneg (sq_nonneg ‖c‖), fun x ↦ ?_⟩
  let y := diagL2 c (hv.analysisCLM x)
  have hy_eq : ∀ j : J, ‖⟪scaledFamily c v j, x⟫_ℝ‖ ^ 2 = ‖y j‖ ^ 2 := fun j ↦ by
    simp [y, scaledFamily_apply, inner_smul_left, mul_comm]
  simp_rw [hy_eq]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun j : J ↦ ‖y j‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp y).summable (by rw [h2]; positivity)
  have htsum : (∑' j : J, ‖y j‖ ^ 2) = ‖y‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) y
    rw [h2] at hn
    simpa [Real.rpow_two] using hn.symm
  refine ⟨hsum, ?_⟩
  rw [htsum]
  have hnorm : ‖y‖ ≤ ‖c‖ * ‖hv.analysisCLM x‖ :=
    ((diagL2 c).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_diagL2_le c) (norm_nonneg _))
  calc ‖y‖ ^ 2 ≤ (‖c‖ * ‖hv.analysisCLM x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg y) hnorm 2
    _ = ‖c‖ ^ 2 * ‖hv.analysisCLM x‖ ^ 2 := mul_pow _ _ 2
    _ ≤ ‖c‖ ^ 2 * (B * ‖x‖ ^ 2) := by
        rw [hv.norm_analysisCLM_apply_sq x]
        exact mul_le_mul_of_nonneg_left (hv.tsum_le x) (sq_nonneg ‖c‖)
    _ = (B * ‖c‖ ^ 2) * ‖x‖ ^ 2 := by ring

/-- Analysis operator factorization `T^*_c = D_c ∘ T^*` for a scaled Bessel family. -/
theorem analysisCLM_scaledFamily {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B) (c : lp (fun _ : J ↦ ℝ) ⊤) :
    (isBesselFamily_scaledFamily hv c).analysisCLM = (diagL2 c).comp hv.analysisCLM := by
  ext x j
  simp [scaledFamily_apply, inner_smul_left, mul_comm]

/-- Synthesis operator factorization `T_c = T ∘ D_c` for a scaled Bessel family. -/
theorem synthesisCLM_scaledFamily {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B)
    (c : lp (fun _ : J ↦ ℝ) ⊤) :
    (isBesselFamily_scaledFamily hv c).synthesisCLM = hv.synthesisCLM.comp (diagL2 c) := by
  rw [IsBesselFamily.synthesisCLM_def, analysisCLM_scaledFamily hv c,
    ContinuousLinearMap.adjoint_comp, (isSelfAdjoint_diagL2 c).adjoint_eq,
    ← IsBesselFamily.synthesisCLM_def]

/-- Frame operator factorization `S_c = T ∘ D_c ^ 2 ∘ T^*` for a scaled Bessel family. -/
theorem frameCLM_scaledFamily {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B)
    (c : lp (fun _ : J ↦ ℝ) ⊤) :
    (isBesselFamily_scaledFamily hv c).frameCLM =
      hv.synthesisCLM.comp ((diagL2 c ^ 2).comp hv.analysisCLM) := by
  rw [IsBesselFamily.frameCLM_def, analysisCLM_scaledFamily hv c,
    synthesisCLM_scaledFamily hv c, sq]
  ext x
  rfl

/-- Unconditional series expansion `S_c x = ∑' j, (|c j| ^ 2 * ⟪x, v j⟫_ℝ) • v j`. -/
theorem hasSum_frameCLM_scaledFamily {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B)
    (c : lp (fun _ : J ↦ ℝ) ⊤) (x : H) :
    HasSum (fun j ↦ (|c j| ^ 2 * ⟪x, v j⟫_ℝ) • v j)
      ((isBesselFamily_scaledFamily hv c).frameCLM x) := by
  rw [(isBesselFamily_scaledFamily hv c).frameCLM_apply]
  have hs := (isBesselFamily_scaledFamily hv c).hasSum_synthesisCLM
    ((isBesselFamily_scaledFamily hv c).analysisCLM x)
  refine hs.congr_fun fun j ↦ ?_
  simp only [IsBesselFamily.analysisCLM_apply, scaledFamily_apply, inner_smul_left,
    RCLike.conj_to_real, smul_smul, sq_abs, real_inner_comm x (v j)]
  congr 1
  ring

/-- `scaledFamily c v` is a Parseval frame iff `T ∘ D_c ^ 2 ∘ T^* = id`. -/
theorem isParsevalFrame_scaledFamily_iff_comp_eq_id {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B)
    (c : lp (fun _ : J ↦ ℝ) ⊤) :
    IsParsevalFrame ℝ (scaledFamily c v) ↔
      hv.synthesisCLM.comp ((diagL2 c ^ 2).comp hv.analysisCLM) = ContinuousLinearMap.id ℝ H := by
  rw [isParsevalFrame_iff_frameCLM_eq_id (isBesselFamily_scaledFamily hv c), frameCLM_scaledFamily]

/-- A Hilbert frame `v` is scalable iff `T ∘ D_c ^ 2 ∘ T^* = id` for some `c : ℓ^∞(J, ℝ)`. -/
theorem isScalableFrame_iff_exists_comp_eq_id {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) :
    IsScalableFrame v ↔ ∃ c : lp (fun _ : J ↦ ℝ) ⊤,
      hf.isBesselFamily.synthesisCLM.comp ((diagL2 c ^ 2).comp hf.isBesselFamily.analysisCLM) =
        ContinuousLinearMap.id ℝ H := by
  rw [isScalableFrame_iff]
  exact ⟨fun ⟨_, c, hp⟩ ↦ ⟨c, (isParsevalFrame_scaledFamily_iff_comp_eq_id hf.isBesselFamily c).mp
    hp⟩, fun ⟨c, hc⟩ ↦ ⟨⟨A, B, hf⟩, c,
    (isParsevalFrame_scaledFamily_iff_comp_eq_id hf.isBesselFamily c).mpr hc⟩⟩

/-! #### Piecewise scalable frames and cross-operator characterization -/

/-- Piecewise scaled vector family `j ↦ a j • P (v j) + b j • ((id - P) (v j))`. -/
def piecewiseScaledFamily {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (a b : J → ℝ) (v : J → H) (j : J) : H :=
  a j • P (v j) + b j • ((ContinuousLinearMap.id ℝ H - P) (v j))

/-- Definitional equation for `piecewiseScaledFamily`. -/
theorem piecewiseScaledFamily_def {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (a b : J → ℝ) (v : J → H) :
    piecewiseScaledFamily P a b v =
      fun j ↦ a j • P (v j) + b j • ((ContinuousLinearMap.id ℝ H - P) (v j)) := by
  rfl

/-- Pointwise evaluation of `piecewiseScaledFamily P a b v j`. -/
@[simp, grind =]
theorem piecewiseScaledFamily_apply {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (a b : J → ℝ) (v : J → H) (j : J) :
    piecewiseScaledFamily P a b v j =
      a j • P (v j) + b j • ((ContinuousLinearMap.id ℝ H - P) (v j)) := by
  rfl

/-- Piecewise scalability of a frame `v` with respect to a specific orthogonal projection `P`. -/
def IsPiecewiseScalableWith {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : H →L[ℝ] H) (v : J → H) : Prop :=
  IsStarProjection P ∧ (∃ A B : ℝ, IsHilbertFrame ℝ v A B) ∧
    ∃ a b : lp (fun _ : J ↦ ℝ) ⊤, IsParsevalFrame ℝ (piecewiseScaledFamily P a b v)

/-- Definitional equation for `IsPiecewiseScalableWith`. -/
theorem isPiecewiseScalableWith_def {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : H →L[ℝ] H) (v : J → H) :
    IsPiecewiseScalableWith P v = (IsStarProjection P ∧ (∃ A B : ℝ, IsHilbertFrame ℝ v A B) ∧
      ∃ a b : lp (fun _ : J ↦ ℝ) ⊤, IsParsevalFrame ℝ (piecewiseScaledFamily P a b v)) := by
  rfl

/-- Characterization of `IsPiecewiseScalableWith`. -/
@[simp, grind =]
theorem isPiecewiseScalableWith_iff {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} :
    IsPiecewiseScalableWith P v ↔ IsStarProjection P ∧ (∃ A B : ℝ, IsHilbertFrame ℝ v A B) ∧
      ∃ a b : lp (fun _ : J ↦ ℝ) ⊤, IsParsevalFrame ℝ (piecewiseScaledFamily P a b v) := by
  rfl

/-- A family `v` is a piecewise scalable frame if it is piecewise scalable with respect to some
orthogonal projection `P : H →L[ℝ] H`. -/
def IsPiecewiseScalableFrame {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : J → H) : Prop :=
  ∃ P : H →L[ℝ] H, IsPiecewiseScalableWith P v

/-- Definitional equation for `IsPiecewiseScalableFrame`. -/
theorem isPiecewiseScalableFrame_def {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : J → H) :
    IsPiecewiseScalableFrame v = ∃ P : H →L[ℝ] H, IsPiecewiseScalableWith P v := by
  rfl

/-- Characterization of `IsPiecewiseScalableFrame`. -/
@[simp, grind =]
theorem isPiecewiseScalableFrame_iff {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : J → H} :
    IsPiecewiseScalableFrame v ↔ ∃ P : H →L[ℝ] H, IsPiecewiseScalableWith P v := by
  rfl

/-- Every scalable frame is piecewise scalable (taking `P = id` and `b = 0`). -/
theorem IsScalableFrame.isPiecewiseScalableFrame {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} (hs : IsScalableFrame v) :
    IsPiecewiseScalableFrame v := by
  obtain ⟨hf, c, hp⟩ := hs
  refine ⟨ContinuousLinearMap.id ℝ H,
    ⟨IsIdempotentElem.one, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ rfl⟩,
    hf, c, 0, ?_⟩
  have heq : piecewiseScaledFamily (ContinuousLinearMap.id ℝ H) c (0 : lp (fun _ : J ↦ ℝ) ⊤) v =
      scaledFamily c v := by
    ext j
    simp [piecewiseScaledFamily, scaledFamily]
  rwa [heq]

/-- Piecewise scaling a `B`-Bessel family along an orthogonal projection `P` by
`a, b : ℓ^∞(J, ℝ)` yields a `(B * (‖a‖ + ‖b‖) ^ 2)`-Bessel family. -/
theorem isBesselFamily_piecewiseScaledFamily {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {B : ℝ}
    (hP : IsStarProjection P) (hv : IsBesselFamily ℝ v B) (a b : lp (fun _ : J ↦ ℝ) ⊤) :
    IsBesselFamily ℝ (piecewiseScaledFamily P a b v) (B * (‖a‖ + ‖b‖) ^ 2) := by
  let Q : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - P
  have hQ_sa : IsSelfAdjoint Q := (IsSelfAdjoint.one (R := H →L[ℝ] H)).sub hP.isSelfAdjoint
  refine isBesselFamily_iff.mpr
    ⟨mul_nonneg hv.nonneg (sq_nonneg (‖a‖ + ‖b‖)), fun x ↦ ?_⟩
  let y := diagL2 a (hv.analysisCLM (P x)) + diagL2 b (hv.analysisCLM (Q x))
  have hy_eq : ∀ j : J, ‖⟪piecewiseScaledFamily P a b v j, x⟫_ℝ‖ ^ 2 = ‖y j‖ ^ 2 := fun j ↦ by
    have hpj : ⟪P (v j), x⟫_ℝ = ⟪v j, P x⟫_ℝ := isSelfAdjoint_inner hP.isSelfAdjoint (v j) x
    have hqj : ⟪Q (v j), x⟫_ℝ = ⟪v j, Q x⟫_ℝ := isSelfAdjoint_inner hQ_sa (v j) x
    simp only [y, Q, piecewiseScaledFamily_apply, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, hpj, hqj, lp.coeFn_add, Pi.add_apply, diagL2_apply,
      IsBesselFamily.analysisCLM_apply]
    ring_nf
  simp_rw [hy_eq]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun j : J ↦ ‖y j‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp y).summable (by rw [h2]; positivity)
  have htsum : (∑' j : J, ‖y j‖ ^ 2) = ‖y‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) y
    rw [h2] at hn
    simpa [Real.rpow_two] using hn.symm
  refine ⟨hsum, ?_⟩
  rw [htsum]
  have hsq_eq := norm_sq_eq_add_norm_sq_of_isStarProjection hP x
  have hPx : ‖P x‖ ≤ ‖x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [sq_nonneg ‖Q x‖])
  have hQx : ‖Q x‖ ≤ ‖x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [sq_nonneg ‖P x‖])
  have hterm : ∀ (d : lp (fun _ : J ↦ ℝ) ⊤) (z : H), ‖z‖ ≤ ‖x‖ →
      ‖diagL2 d (hv.analysisCLM z)‖ ≤ ‖d‖ * (√B * ‖x‖) := fun d z hz ↦ by
    have h1 : ‖diagL2 d (hv.analysisCLM z)‖ ≤ ‖d‖ * ‖hv.analysisCLM z‖ :=
      ((diagL2 d).le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_diagL2_le d) (norm_nonneg _))
    have h2 : ‖hv.analysisCLM z‖ ≤ √B * ‖x‖ :=
      ((hv.analysisCLM.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hv.norm_analysisCLM_le (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg B))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg d))
  have hy_le : ‖y‖ ≤ (√B * (‖a‖ + ‖b‖)) * ‖x‖ :=
    (norm_add_le _ _).trans
      ((add_le_add (hterm a (P x) hPx) (hterm b (Q x) hQx)).trans_eq (by ring))
  calc ‖y‖ ^ 2 ≤ ((√B * (‖a‖ + ‖b‖)) * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy_le 2
    _ = (B * (‖a‖ + ‖b‖) ^ 2) * ‖x‖ ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hv.nonneg]

/-- Analysis operator decomposition `T^*_{a, b} = D_a T^* P + D_b T^* (id - P)`. -/
theorem analysisCLM_piecewiseScaledFamily {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {B : ℝ}
    (hP : IsStarProjection P) (hv : IsBesselFamily ℝ v B) (a b : lp (fun _ : J ↦ ℝ) ⊤) :
    (isBesselFamily_piecewiseScaledFamily hP hv a b).analysisCLM =
      (diagL2 a).comp (hv.analysisCLM.comp P) +
        (diagL2 b).comp (hv.analysisCLM.comp (ContinuousLinearMap.id ℝ H - P)) := by
  have hQ_sa : IsSelfAdjoint (ContinuousLinearMap.id ℝ H - P) :=
    (IsSelfAdjoint.one (R := H →L[ℝ] H)).sub hP.isSelfAdjoint
  ext x j
  have hpj : ⟪P (v j), x⟫_ℝ = ⟪v j, P x⟫_ℝ := isSelfAdjoint_inner hP.isSelfAdjoint (v j) x
  have hqj : ⟪(ContinuousLinearMap.id ℝ H - P) (v j), x⟫_ℝ =
      ⟪v j, (ContinuousLinearMap.id ℝ H - P) x⟫_ℝ := isSelfAdjoint_inner hQ_sa (v j) x
  simp only [IsBesselFamily.analysisCLM_apply, piecewiseScaledFamily_apply, inner_add_left,
    inner_smul_left, RCLike.conj_to_real, hpj, hqj, add_apply,
    ContinuousLinearMap.comp_apply, lp.coeFn_add, Pi.add_apply, diagL2_apply]
  ring

/-- Synthesis operator decomposition `T_{a, b} = P T D_a + (id - P) T D_b`. -/
theorem synthesisCLM_piecewiseScaledFamily {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {B : ℝ}
    (hP : IsStarProjection P) (hv : IsBesselFamily ℝ v B) (a b : lp (fun _ : J ↦ ℝ) ⊤) :
    (isBesselFamily_piecewiseScaledFamily hP hv a b).synthesisCLM =
      P.comp (hv.synthesisCLM.comp (diagL2 a)) +
        (ContinuousLinearMap.id ℝ H - P).comp (hv.synthesisCLM.comp (diagL2 b)) := by
  have hQ_sa : IsSelfAdjoint (ContinuousLinearMap.id ℝ H - P) :=
    (IsSelfAdjoint.one (R := H →L[ℝ] H)).sub hP.isSelfAdjoint
  rw [IsBesselFamily.synthesisCLM_def, analysisCLM_piecewiseScaledFamily hP hv a b, map_add,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    (isSelfAdjoint_diagL2 a).adjoint_eq, (isSelfAdjoint_diagL2 b).adjoint_eq,
    hP.isSelfAdjoint.adjoint_eq, hQ_sa.adjoint_eq, ← IsBesselFamily.synthesisCLM_def]
  ext c
  rfl

/-- Cross-term operator `R = (id - P) T D_b D_a T^* P` in the piecewise-scaled frame operator. -/
def piecewiseCrossOp {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B) (P : H →L[ℝ] H)
    (a b : lp (fun _ : J ↦ ℝ) ⊤) : H →L[ℝ] H :=
  (ContinuousLinearMap.id ℝ H - P).comp
    (hv.synthesisCLM.comp ((diagL2 b).comp ((diagL2 a).comp (hv.analysisCLM.comp P))))

/-- Definitional equation for `piecewiseCrossOp`. -/
theorem piecewiseCrossOp_def {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B) (P : H →L[ℝ] H)
    (a b : lp (fun _ : J ↦ ℝ) ⊤) :
    piecewiseCrossOp hv P a b =
      (ContinuousLinearMap.id ℝ H - P).comp
        (hv.synthesisCLM.comp ((diagL2 b).comp ((diagL2 a).comp (hv.analysisCLM.comp P)))) := by
  rfl

/-- Frame operator expansion `S_{a, b} = P S_a P + (id - P) S_b (id - P) + (R + R^*)` for a
piecewise scaled Bessel family. -/
theorem frameCLM_piecewiseScaledFamily {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {B : ℝ} (hP : IsStarProjection P)
    (hv : IsBesselFamily ℝ v B) (a b : lp (fun _ : J ↦ ℝ) ⊤) :
    (isBesselFamily_piecewiseScaledFamily hP hv a b).frameCLM =
      P.comp ((isBesselFamily_scaledFamily hv a).frameCLM.comp P) +
        (ContinuousLinearMap.id ℝ H - P).comp
          ((isBesselFamily_scaledFamily hv b).frameCLM.comp (ContinuousLinearMap.id ℝ H - P)) +
        (piecewiseCrossOp hv P a b + (piecewiseCrossOp hv P a b).adjoint) := by
  have hQ_sa : IsSelfAdjoint (ContinuousLinearMap.id ℝ H - P) :=
    (IsSelfAdjoint.one (R := H →L[ℝ] H)).sub hP.isSelfAdjoint
  have hadj : (piecewiseCrossOp hv P a b).adjoint =
      P.comp (hv.synthesisCLM.comp ((diagL2 a).comp ((diagL2 b).comp
        (hv.analysisCLM.comp (ContinuousLinearMap.id ℝ H - P))))) := by
    simp only [piecewiseCrossOp_def, ContinuousLinearMap.adjoint_comp,
      hP.isSelfAdjoint.adjoint_eq, hQ_sa.adjoint_eq, (isSelfAdjoint_diagL2 a).adjoint_eq,
      (isSelfAdjoint_diagL2 b).adjoint_eq, IsBesselFamily.adjoint_synthesisCLM,
      ← IsBesselFamily.synthesisCLM_def]
    ext x
    rfl
  rw [IsBesselFamily.frameCLM_def, analysisCLM_piecewiseScaledFamily hP hv a b,
    synthesisCLM_piecewiseScaledFamily hP hv a b, frameCLM_scaledFamily hv a,
    frameCLM_scaledFamily hv b, hadj, piecewiseCrossOp_def, sq, sq]
  ext x
  simp only [add_apply, ContinuousLinearMap.comp_apply, mul_apply_eq_comp, map_add]
  abel

private lemma inner_piecewiseCrossOp {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {B : ℝ} (hP : IsStarProjection P)
    (hv : IsBesselFamily ℝ v B) (a b : lp (fun _ : J ↦ ℝ) ⊤) (u w : H) :
    ⟪piecewiseCrossOp hv P a b u, w⟫_ℝ =
      ⟪diagL2 a (hv.analysisCLM (P u)),
        diagL2 b (hv.analysisCLM ((ContinuousLinearMap.id ℝ H - P) w))⟫_ℝ := by
  have hQ_sa : IsSelfAdjoint (ContinuousLinearMap.id ℝ H - P) :=
    (IsSelfAdjoint.one (R := H →L[ℝ] H)).sub hP.isSelfAdjoint
  calc ⟪piecewiseCrossOp hv P a b u, w⟫_ℝ
      = ⟪hv.synthesisCLM (diagL2 b (diagL2 a (hv.analysisCLM (P u)))),
          (ContinuousLinearMap.id ℝ H - P) w⟫_ℝ := isSelfAdjoint_inner hQ_sa _ w
    _ = ⟪diagL2 b (diagL2 a (hv.analysisCLM (P u))),
          hv.analysisCLM ((ContinuousLinearMap.id ℝ H - P) w)⟫_ℝ :=
          hv.inner_synthesisCLM_left _ _
    _ = ⟪diagL2 a (hv.analysisCLM (P u)),
          diagL2 b (hv.analysisCLM ((ContinuousLinearMap.id ℝ H - P) w))⟫_ℝ :=
          isSelfAdjoint_inner (isSelfAdjoint_diagL2 b) _ _

/-- Orthogonality and norm-decomposition characterization of when `piecewiseScaledFamily P a b v`
is a Parseval frame. -/
theorem isParsevalFrame_piecewiseScaledFamily_iff {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {B : ℝ}
    (hP : IsStarProjection P) (hv : IsBesselFamily ℝ v B) (a b : lp (fun _ : J ↦ ℝ) ⊤) :
    IsParsevalFrame ℝ (piecewiseScaledFamily P a b v) ↔
      (∀ u w : H, ⟪diagL2 a (hv.analysisCLM (P u)),
        diagL2 b (hv.analysisCLM ((ContinuousLinearMap.id ℝ H - P) w))⟫_ℝ = 0) ∧
      (∀ u : H, ‖diagL2 a (hv.analysisCLM (P u))‖ ^ 2 +
        ‖diagL2 b (hv.analysisCLM ((ContinuousLinearMap.id ℝ H - P) u))‖ ^ 2 = ‖u‖ ^ 2) := by
  let Q : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - P
  let hv' := isBesselFamily_piecewiseScaledFamily hP hv a b
  rw [isParsevalFrame_iff_forall_norm_analysisCLM_sq hv']
  have hana : ∀ z : H, hv'.analysisCLM z =
      diagL2 a (hv.analysisCLM (P z)) + diagL2 b (hv.analysisCLM (Q z)) := fun z ↦
    DFunLike.congr_fun (analysisCLM_piecewiseScaledFamily hP hv a b) z
  have hidemP : ∀ z : H, P (P z) = P z := DFunLike.congr_fun hP.isIdempotentElem.eq
  have hPQ : ∀ z : H, P (Q z) = 0 := fun z ↦ by simp [Q, map_sub, hidemP z]
  have hQP : ∀ z : H, Q (P z) = 0 := fun z ↦ by simp [Q, hidemP z]
  have hidemQ : ∀ z : H, Q (Q z) = Q z := fun z ↦ by simp [Q, map_sub, hQP z]
  refine ⟨fun hnorm ↦ ?_, fun ⟨horth, hsum⟩ u ↦ ?_⟩
  · have hPnorm : ∀ u : H, ‖diagL2 a (hv.analysisCLM (P u))‖ ^ 2 = ‖P u‖ ^ 2 := fun u ↦ by
      have hp := hnorm (P u)
      rwa [hana (P u), hidemP u, hQP u, map_zero, map_zero, add_zero] at hp
    have hQnorm : ∀ w : H, ‖diagL2 b (hv.analysisCLM (Q w))‖ ^ 2 = ‖Q w‖ ^ 2 := fun w ↦ by
      have hq := hnorm (Q w)
      rwa [hana (Q w), hPQ w, hidemQ w, map_zero, map_zero, zero_add] at hq
    have hb_part : ∀ u : H, ‖diagL2 a (hv.analysisCLM (P u))‖ ^ 2 +
        ‖diagL2 b (hv.analysisCLM (Q u))‖ ^ 2 = ‖u‖ ^ 2 := fun u ↦ by
      rw [hPnorm u, hQnorm u, ← norm_sq_eq_add_norm_sq_of_isStarProjection hP u]
    refine ⟨fun u w ↦ ?_, hb_part⟩
    let z := P u + Q w
    have hPz : P z = P u := by simp [z, map_add, hidemP u, hPQ w]
    have hQz : Q z = Q w := by simp [z, map_add, hQP u, hidemQ w]
    have horthPQ : ⟪P u, Q w⟫_ℝ = 0 := by
      rw [← P.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq, hPQ w, inner_zero_right]
    have hz_norm : ‖z‖ ^ 2 = ‖P u‖ ^ 2 + ‖Q w‖ ^ 2 := by
      simpa [z, sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P u) (Q w) horthPQ
    have hz_ana : ‖hv'.analysisCLM z‖ ^ 2 =
        ‖P u‖ ^ 2 + 2 * ⟪diagL2 a (hv.analysisCLM (P u)), diagL2 b (hv.analysisCLM (Q w))⟫_ℝ +
          ‖Q w‖ ^ 2 := by
      rw [hana z, hPz, hQz, norm_add_sq_real, hPnorm u, hQnorm w]
    have heq := hnorm z
    rw [hz_ana, hz_norm] at heq
    linarith
  · rw [hana u]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth u u)
    simp only [← sq] at hpyth
    exact hpyth.trans (hsum u)

/-- Operator characterization of piecewise Parseval scaling: `piecewiseScaledFamily P a b v` is a
Parseval frame iff `R = 0` and `P S_a P + (id - P) S_b (id - P) = id`. -/
theorem isParsevalFrame_piecewiseScaledFamily_iff_crossOp {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {B : ℝ}
    (hP : IsStarProjection P) (hv : IsBesselFamily ℝ v B) (a b : lp (fun _ : J ↦ ℝ) ⊤) :
    IsParsevalFrame ℝ (piecewiseScaledFamily P a b v) ↔
      piecewiseCrossOp hv P a b = 0 ∧
      P.comp ((isBesselFamily_scaledFamily hv a).frameCLM.comp P) +
        (ContinuousLinearMap.id ℝ H - P).comp
          ((isBesselFamily_scaledFamily hv b).frameCLM.comp (ContinuousLinearMap.id ℝ H - P)) =
        ContinuousLinearMap.id ℝ H := by
  rw [isParsevalFrame_piecewiseScaledFamily_iff hP hv a b]
  let Q : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - P
  have hQ_sa : IsSelfAdjoint Q := (IsSelfAdjoint.one (R := H →L[ℝ] H)).sub hP.isSelfAdjoint
  let M : H →L[ℝ] H := P.comp ((isBesselFamily_scaledFamily hv a).frameCLM.comp P) +
    Q.comp ((isBesselFamily_scaledFamily hv b).frameCLM.comp Q)
  have hR_iff : (∀ u w : H, ⟪diagL2 a (hv.analysisCLM (P u)),
      diagL2 b (hv.analysisCLM (Q w))⟫_ℝ = 0) ↔ piecewiseCrossOp hv P a b = 0 := by
    refine ⟨fun h ↦ ?_, fun h u w ↦ ?_⟩
    · ext u
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [zero_apply, inner_zero_left, inner_piecewiseCrossOp hP hv a b u w]
      exact h u w
    · rw [← inner_piecewiseCrossOp hP hv a b u w, h, zero_apply, inner_zero_left]
  have hM_inner : ∀ u : H, ⟪M u, u⟫_ℝ = ‖diagL2 a (hv.analysisCLM (P u))‖ ^ 2 +
      ‖diagL2 b (hv.analysisCLM (Q u))‖ ^ 2 := fun u ↦ by
    have h1 : ⟪P ((isBesselFamily_scaledFamily hv a).frameCLM (P u)), u⟫_ℝ =
        ‖diagL2 a (hv.analysisCLM (P u))‖ ^ 2 := by
      rw [isSelfAdjoint_inner hP.isSelfAdjoint _ u,
        (isBesselFamily_scaledFamily hv a).inner_frameCLM_left, analysisCLM_scaledFamily,
        ContinuousLinearMap.comp_apply, real_inner_self_eq_norm_sq]
    have h2 : ⟪Q ((isBesselFamily_scaledFamily hv b).frameCLM (Q u)), u⟫_ℝ =
        ‖diagL2 b (hv.analysisCLM (Q u))‖ ^ 2 := by
      rw [isSelfAdjoint_inner hQ_sa _ u, (isBesselFamily_scaledFamily hv b).inner_frameCLM_left,
        analysisCLM_scaledFamily, ContinuousLinearMap.comp_apply, real_inner_self_eq_norm_sq]
    simp only [M, add_apply, ContinuousLinearMap.comp_apply, inner_add_left, h1, h2]
  have hM_sa : IsSelfAdjoint M := by
    have hsa1 : IsSelfAdjoint (P.comp ((isBesselFamily_scaledFamily hv a).frameCLM.comp P)) := by
      simpa [hP.isSelfAdjoint.adjoint_eq, ContinuousLinearMap.comp_assoc] using
        (isBesselFamily_scaledFamily hv a).isSelfAdjoint_frameCLM.conj_adjoint P
    have hsa2 : IsSelfAdjoint (Q.comp ((isBesselFamily_scaledFamily hv b).frameCLM.comp Q)) := by
      simpa [hQ_sa.adjoint_eq, ContinuousLinearMap.comp_assoc] using
        (isBesselFamily_scaledFamily hv b).isSelfAdjoint_frameCLM.conj_adjoint Q
    exact hsa1.add hsa2
  have hM_iff : (∀ u : H, ‖diagL2 a (hv.analysisCLM (P u))‖ ^ 2 +
      ‖diagL2 b (hv.analysisCLM (Q u))‖ ^ 2 = ‖u‖ ^ 2) ↔ M = ContinuousLinearMap.id ℝ H := by
    refine ⟨fun h ↦ eq_id_of_isSelfAdjoint_of_forall_inner_self_eq_norm_sq hM_sa
      fun u ↦ (hM_inner u).trans (h u), fun h u ↦ ?_⟩
    rw [← hM_inner u, h, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  exact and_congr hR_iff hM_iff

/-- Characterization of `IsPiecewiseScalableWith P v` for a Hilbert frame `v` and an orthogonal
projection `P` via cross-subspace orthogonality and squared-norm decomposition. -/
theorem isPiecewiseScalableWith_iff_ortho_and_norm_sq {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B) :
    IsPiecewiseScalableWith P v ↔ ∃ a b : lp (fun _ : J ↦ ℝ) ⊤,
      (∀ u w : H, ⟪diagL2 a (hf.isBesselFamily.analysisCLM (P u)),
        diagL2 b (hf.isBesselFamily.analysisCLM ((ContinuousLinearMap.id ℝ H - P) w))⟫_ℝ = 0) ∧
      (∀ u : H, ‖diagL2 a (hf.isBesselFamily.analysisCLM (P u))‖ ^ 2 +
        ‖diagL2 b (hf.isBesselFamily.analysisCLM ((ContinuousLinearMap.id ℝ H - P) u))‖ ^ 2 =
          ‖u‖ ^ 2) := by
  rw [isPiecewiseScalableWith_iff]
  refine ⟨fun ⟨_, _, a, b, hp⟩ ↦ ⟨a, b,
      (isParsevalFrame_piecewiseScaledFamily_iff hP hf.isBesselFamily a b).mp hp⟩,
    fun ⟨a, b, hab⟩ ↦ ⟨hP, ⟨A, B, hf⟩, a, b,
      (isParsevalFrame_piecewiseScaledFamily_iff hP hf.isBesselFamily a b).mpr hab⟩⟩

end ScalableFrames

/-! ### Non-Vacuity Witness: Distinct Unit-Norm Real Mercedes-Benz Frame in `ℝ²` -/

section NonVacuityWitness

/-- Three-vector unit-norm Mercedes-Benz `(3 / 2)`-tight frame on `EuclideanSpace ℝ (Fin 2)`. -/
def realMercedesBenzFrame : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![-1 / 2, √3 / 2]
  | 2 => WithLp.toLp 2 ![-1 / 2, -√3 / 2]

/-- The vectors of `realMercedesBenzFrame` are pairwise distinct. -/
theorem injective_realMercedesBenzFrame : Function.Injective realMercedesBenzFrame := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (dsimp only at hij
       have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hij
       have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hij
       simp only [realMercedesBenzFrame, PiLp.toLp_apply, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
       have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
       linarith)

/-- Every vector of `realMercedesBenzFrame` has unit Euclidean norm. -/
theorem norm_realMercedesBenzFrame (j : Fin 3) : ‖realMercedesBenzFrame j‖ = 1 := by
  have hsq : ‖realMercedesBenzFrame j‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases j <;>
      · simp only [realMercedesBenzFrame, PiLp.toLp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
        nlinarith [hs3]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- `realMercedesBenzFrame` is a `(3 / 2)`-tight frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isTightFrame_realMercedesBenzFrame :
    IsTightFrame ℝ realMercedesBenzFrame (3 / 2) := by
  refine isTightFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨by norm_num, le_rfl, fun x ↦ ?_⟩)
  refine ⟨Summable.of_finite, ?_⟩
  have hsum : (∑' j : Fin 3, ‖⟪realMercedesBenzFrame j, x⟫_ℝ‖ ^ 2) = (3 / 2) * ‖x‖ ^ 2 := by
    rw [tsum_fintype, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [realMercedesBenzFrame, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
      RCLike.conj_to_real, Real.norm_eq_abs, sq_abs]
    nlinarith [hs3]
  exact ⟨hsum.ge, hsum.le⟩

/-- `realMercedesBenzFrame` is not a Parseval frame prior to scaling. -/
theorem not_isParsevalFrame_realMercedesBenzFrame :
    ¬ IsParsevalFrame ℝ realMercedesBenzFrame := by
  intro hp
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h1 : (∑' j : Fin 3, ‖⟪realMercedesBenzFrame j, e₀⟫_ℝ‖ ^ 2) ≤ 1 := by
    simpa [he₀] using ((isHilbertFrame_iff.mp (isParsevalFrame_iff.mp hp)).2.2 e₀).2.2
  have h32 : (3 / 2 : ℝ) ≤ ∑' j : Fin 3, ‖⟪realMercedesBenzFrame j, e₀⟫_ℝ‖ ^ 2 := by
    simpa [he₀] using
      ((isHilbertFrame_iff.mp (isTightFrame_iff.mp isTightFrame_realMercedesBenzFrame)).2.2 e₀).2.1
  linarith

/-- `realMercedesBenzFrame` is strictly scalable (with uniform nonzero weight `√(2 / 3)`). -/
theorem isStrictlyScalableFrame_realMercedesBenzFrame :
    IsStrictlyScalableFrame realMercedesBenzFrame := by
  refine ⟨⟨3 / 2, 3 / 2, isTightFrame_iff.mp isTightFrame_realMercedesBenzFrame⟩, ?_⟩
  let c : lp (fun _ : Fin 3 ↦ ℝ) ⊤ := √(2 / 3) • (1 : lp (fun _ : Fin 3 ↦ ℝ) ⊤)
  have hcj : ∀ j : Fin 3, c j = √(2 / 3) := fun j ↦ by simp [c]
  have hc_ne : ∀ j : Fin 3, c j ≠ 0 := fun j ↦ by
    rw [hcj j]; exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨c, hc_ne, isParsevalFrame_iff.mpr
    (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩)⟩
  have htight :=
    (isHilbertFrame_iff.mp (isTightFrame_iff.mp isTightFrame_realMercedesBenzFrame)).2.2 x
  have h32 : (∑' j : Fin 3, ‖⟪realMercedesBenzFrame j, x⟫_ℝ‖ ^ 2) = (3 / 2) * ‖x‖ ^ 2 :=
    le_antisymm htight.2.2 htight.2.1
  have htsum : (∑' j : Fin 3, ‖⟪scaledFamily c realMercedesBenzFrame j, x⟫_ℝ‖ ^ 2) = ‖x‖ ^ 2 := by
    have hterm : ∀ j : Fin 3, ‖⟪scaledFamily c realMercedesBenzFrame j, x⟫_ℝ‖ ^ 2 =
        (2 / 3 : ℝ) * ‖⟪realMercedesBenzFrame j, x⟫_ℝ‖ ^ 2 := fun j ↦ by
      rw [scaledFamily_apply, hcj j, inner_smul_left, RCLike.conj_to_real, norm_mul, mul_pow,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    simp_rw [hterm, tsum_mul_left, h32]
    ring
  exact ⟨by linarith, by linarith⟩

/-- `realMercedesBenzFrame` is a scalable frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isScalableFrame_realMercedesBenzFrame :
    IsScalableFrame realMercedesBenzFrame :=
  isStrictlyScalableFrame_realMercedesBenzFrame.isScalableFrame

/-- `realMercedesBenzFrame` is a piecewise scalable frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isPiecewiseScalableFrame_realMercedesBenzFrame :
    IsPiecewiseScalableFrame realMercedesBenzFrame :=
  isScalableFrame_realMercedesBenzFrame.isPiecewiseScalableFrame

end NonVacuityWitness

end Papers.arxiv_2212_01102

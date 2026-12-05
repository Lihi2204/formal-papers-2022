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

public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2212_01102.ScalableCharacterization
public import Papers.arxiv_2212_01102.MatrixFrameInversion

/-!
# Christensen's Tridiagonal Frame Example and `ℓ²(ℕ)` Principal-Submatrix Inversion

Formalization in Lean with standard axioms of Section 5, Example 1, and the leading principal
submatrix inverse-operator convergence reduction in Section 5.1 of Laura De Carli and Pierluigi
Vellucci, "Applications of Lax-Milgram theorem to problems in frame theory" (`arXiv:2212.01102v1`,
`main.tex`, lines 862–895).

## Main declarations

- Leading principal submatrix inverse approximation on `ℓ²(ℕ, ℝ)` (Section 5.1, lines 891–895):
  `leadingFrameSubmatrix`, `isSymm_leadingFrameSubmatrix`, `posDef_leadingFrameSubmatrix`,
  `isUnit_leadingFrameSubmatrix`, `coordRangeEquiv_compressedFrameEquiv`, `l2SubmatrixInvApprox`,
  `l2SubmatrixInvApprox_eq_coe_compressedFrameEquiv_symm`, `norm_sub_l2SubmatrixInvApprox_le`,
  `tendsto_l2SubmatrixInvApprox`, `tendsto_norm_sub_l2SubmatrixInvApprox`,
  `tendsto_inner_l2SubmatrixInvApprox`.
- Christensen's frame on `ℓ²(ℕ, ℝ)` and its symmetric tridiagonal frame operator (Section 5,
  Example 1, lines 871–884): `christensenVec`, `isHilbertFrame_christensenVec`,
  `inner_christensenFrameCLM_single_of_two_le_dist`, `inner_christensenFrameCLM_single_zero`,
  `inner_christensenFrameCLM_single_succ_diag`, `inner_christensenFrameCLM_single_offdiag`,
  `christensenSubmatrix`, `isSymm_christensenSubmatrix`, `posDef_christensenSubmatrix`,
  `isUnit_christensenSubmatrix`, `christensenSubmatrix_eq_zero_of_two_le_dist`,
  `christensenSubmatrix_zero_zero`, `christensenSubmatrix_succ_diag`,
  `christensenSubmatrix_offdiag`, `tendsto_l2SubmatrixInvApprox_christensenVec`,
  `tendsto_norm_sub_l2SubmatrixInvApprox_christensenVec`,
  `tendsto_inner_l2SubmatrixInvApprox_christensenVec`.
- Source erratum witness: `christensen_diag_erratum`.

## Source correspondence

From `main.tex` (Section 5, lines 862–895):

- Section 5.1 leading principal submatrix approximation `M_N⁻¹ (Π_N f) → S⁻¹ f` (lines 891–895):
  `leadingFrameSubmatrix`, `isUnit_leadingFrameSubmatrix`, `coordRangeEquiv_compressedFrameEquiv`,
  `l2SubmatrixInvApprox`, `l2SubmatrixInvApprox_eq_coe_compressedFrameEquiv_symm`,
  `tendsto_l2SubmatrixInvApprox`, `tendsto_norm_sub_l2SubmatrixInvApprox`,
  `tendsto_inner_l2SubmatrixInvApprox`.
- Section 5, Example 1 (`f_1 = e_1`, `f_k = e_{k-1} + (1 / k) e_k`, symmetric tridiagonal frame
  operator `M` and principal submatrices `M_N`, lines 871–884): `christensenVec`,
  `isHilbertFrame_christensenVec`, `inner_christensenFrameCLM_single_of_two_le_dist`,
  `inner_christensenFrameCLM_single_zero`, `inner_christensenFrameCLM_single_succ_diag`,
  `inner_christensenFrameCLM_single_offdiag`, `christensenSubmatrix`,
  `isSymm_christensenSubmatrix`, `isUnit_christensenSubmatrix`,
  `christensenSubmatrix_eq_zero_of_two_le_dist`,
  `tendsto_norm_sub_l2SubmatrixInvApprox_christensenVec`,
  `tendsto_inner_l2SubmatrixInvApprox_christensenVec`.

## Formalization Notes

- **Diagonal entry indexing slip in Section 5, Example 1 (`arXiv:2212.01102v1`, line 875)**:
  For the 1-indexed sequence `f_1 = e_1` and `f_k = e_{k-1} + (1 / k) e_k` (`k ≥ 2`) in line 872,
  line 875 states `m_{j,j} = 1 + 1 / (j + 1)^2` for all `j ≥ 1`. In fact,
  `m_{1,1} = ⟪S e_1, e_1⟫ = 2` and `m_{j,j} = ⟪S e_j, e_j⟫ = 1 + 1 / j^2` for all `j ≥ 2`
  (equivalently, in 0-indexed coordinates `n : ℕ`, `⟪S e_0, e_0⟫ = 2` and
  `⟪S e_{m+1}, e_{m+1}⟫ = 1 + 1 / (m + 2)^2`). Witnessed for all `j ≥ 1` by
  `christensen_diag_erratum`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal lp Matrix

namespace Papers.arxiv_2212_01102

/-! ### Section 5.1: Leading Principal Submatrix Inverse Convergence on `ℓ²(ℕ, ℝ)` -/

section L2SubmatrixInversion

private lemma norm_sub_coordProjL2_sq (x : lp (fun _ : ℕ ↦ ℝ) 2) (N : ℕ) :
    ‖x - coordProjL2 N x‖ ^ 2 = (∑' n : ℕ, ‖x n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖x n‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hlp_sub := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (x - coordProjL2 N x)
  rw [h2] at hlp_sub
  simp only [Real.rpow_two] at hlp_sub
  have hlp_x := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
  rw [h2] at hlp_x
  simp only [Real.rpow_two] at hlp_x
  have hsum : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
    simpa [h2] using (lp.memℓp x).summable (by rw [h2]; positivity)
  have hsplit := hsum.sum_add_tsum_nat_add N
  have htail : (∑' n : ℕ, ‖(x - coordProjL2 N x) n‖ ^ 2) = ∑' k : ℕ, ‖x (k + N)‖ ^ 2 := by
    have hsplit_sub :
        (∑ n ∈ Finset.range N, ‖(x - coordProjL2 N x) n‖ ^ 2) +
          ∑' k : ℕ, ‖(x - coordProjL2 N x) (k + N)‖ ^ 2 =
        ∑' n : ℕ, ‖(x - coordProjL2 N x) n‖ ^ 2 := by
      have hsum_sub : Summable fun n : ℕ ↦ ‖(x - coordProjL2 N x) n‖ ^ 2 := by
        simpa [h2] using (lp.memℓp (x - coordProjL2 N x)).summable (by rw [h2]; positivity)
      exact hsum_sub.sum_add_tsum_nat_add N
    have hhead : (∑ n ∈ Finset.range N, ‖(x - coordProjL2 N x) n‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hlt : n < N := Finset.mem_range.mp hn
      have hcoord : (x - coordProjL2 N x) n = 0 := by
        change x n - coordProjL2 N x n = 0
        rw [coordProjL2_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), sub_self]
      simp [hcoord]
    have htail_congr :
        (∑' k : ℕ, ‖(x - coordProjL2 N x) (k + N)‖ ^ 2) = ∑' k : ℕ, ‖x (k + N)‖ ^ 2 := by
      refine tsum_congr fun k ↦ ?_
      have hge : ¬ k + N < N := Nat.not_lt.mpr (Nat.le_add_left N k)
      have hcoord : (x - coordProjL2 N x) (k + N) = x (k + N) := by
        change x (k + N) - coordProjL2 N x (k + N) = x (k + N)
        rw [coordProjL2_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hge), sub_zero]
      rw [hcoord]
    linarith
  rw [hlp_sub, htail]
  linarith

private lemma tendsto_coordProjL2 (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun N ↦ coordProjL2 N x) atTop (nhds x) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
    simpa [h2] using (lp.memℓp x).summable (by rw [h2]; positivity)
  have hsq : Tendsto (fun N ↦ ‖coordProjL2 N x - x‖ ^ 2) atTop (nhds 0) := by
    simp_rw [norm_sub_rev (coordProjL2 _ x) x, norm_sub_coordProjL2_sq x]
    have hsub : Tendsto (fun N ↦ (∑' n : ℕ, ‖x n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖x n‖ ^ 2)
        atTop (nhds ((∑' n : ℕ, ‖x n‖ ^ 2) - ∑' n : ℕ, ‖x n‖ ^ 2)) :=
      tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
    rwa [sub_self] at hsub
  have hnorm : Tendsto (fun N ↦ ‖coordProjL2 N x - x‖) atTop (nhds 0) := by
    have hsqrt : Tendsto (fun N ↦ √(‖coordProjL2 N x - x‖ ^ 2)) atTop (nhds √0) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- The `N × N` leading principal submatrix `M_N` of the frame operator `S` of a Hilbert frame
`v` on `ℓ²(ℕ, ℝ)`, realized as the frame matrix of `coordProjectedEuclideanFamily N v`. -/
@[expose] def leadingFrameSubmatrix {J : Type*} {v : J → lp (fun _ : ℕ ↦ ℝ) 2} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  frameMatrix (isHilbertFrame_coordProjectedEuclideanFamily N hf).isBesselFamily

/-- Definitional unfolding of `leadingFrameSubmatrix`. -/
theorem leadingFrameSubmatrix_def {J : Type*} {v : J → lp (fun _ : ℕ ↦ ℝ) 2} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (N : ℕ) :
    leadingFrameSubmatrix hf N =
      frameMatrix (isHilbertFrame_coordProjectedEuclideanFamily N hf).isBesselFamily :=
  rfl

/-- Entry `(i, q)` of `leadingFrameSubmatrix hf N` equals `⟪S e_q, e_i⟫_ℝ`. -/
@[simp, grind =]
theorem leadingFrameSubmatrix_apply {J : Type*} {v : J → lp (fun _ : ℕ ↦ ℝ) 2} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (N : ℕ) (i q : Fin N) :
    leadingFrameSubmatrix hf N i q =
      ⟪hf.isBesselFamily.frameCLM (lp.single 2 q.1 1), lp.single 2 i.1 1⟫_ℝ :=
  (frameMatrix_coordProjectedEuclideanFamily_apply N hf i q).1.trans
    (frameMatrix_coordProjectedEuclideanFamily_apply N hf i q).2

/-- Symmetry of the `N × N` leading principal submatrix `leadingFrameSubmatrix hf N`. -/
theorem isSymm_leadingFrameSubmatrix {J : Type*} {v : J → lp (fun _ : ℕ ↦ ℝ) 2} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (N : ℕ) :
    (leadingFrameSubmatrix hf N).IsSymm :=
  isSymm_frameMatrix (isHilbertFrame_coordProjectedEuclideanFamily N hf).isBesselFamily

/-- Positive definiteness of the `N × N` leading principal submatrix
`leadingFrameSubmatrix hf N`. -/
theorem posDef_leadingFrameSubmatrix {J : Type*} {v : J → lp (fun _ : ℕ ↦ ℝ) 2} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (N : ℕ) :
    (leadingFrameSubmatrix hf N).PosDef :=
  posDef_frameMatrix_coordProjectedEuclideanFamily N hf

/-- Invertibility (`IsUnit`) of the `N × N` leading principal submatrix
`leadingFrameSubmatrix hf N`. -/
theorem isUnit_leadingFrameSubmatrix {J : Type*} {v : J → lp (fun _ : ℕ ↦ ℝ) 2} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (N : ℕ) :
    IsUnit (leadingFrameSubmatrix hf N) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (posDef_leadingFrameSubmatrix hf N).det_pos.ne')

/-- Under the coordinate-range isometry `coordRangeEquiv N`, the compressed frame operator
`compressedFrameEquiv (isStarProjection_coordProjL2 N) hf` acts as
`Matrix.toEuclideanLin (leadingFrameSubmatrix hf N)`. -/
theorem coordRangeEquiv_compressedFrameEquiv {J : Type*} {v : J → lp (fun _ : ℕ ↦ ℝ) 2}
    {A B : ℝ} (hf : IsHilbertFrame ℝ v A B) (N : ℕ)
    (y : LinearMap.range (coordProjL2 N : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)) :
    coordRangeEquiv N (compressedFrameEquiv (isStarProjection_coordProjL2 N) hf y) =
      Matrix.toEuclideanLin (leadingFrameSubmatrix hf N) (coordRangeEquiv N y) := by
  let hfN := isHilbertFrame_coordProjectedEuclideanFamily N hf
  let hP := isStarProjection_coordProjL2 N
  let _ : CompleteSpace (LinearMap.range (coordProjL2 N : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
      lp (fun _ : ℕ ↦ ℝ) 2)) := completeSpace_range_of_isStarProjection hP
  rw [leadingFrameSubmatrix_def, toEuclideanLin_frameMatrix hfN.isBesselFamily]
  ext i
  have hlhs : (coordRangeEquiv N (compressedFrameEquiv hP hf y)) i =
      (hf.isBesselFamily.frameCLM y.1) i.1 := by
    rw [coordRangeEquiv_apply, coe_compressedFrameEquiv_apply, coordProjL2_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd i.2 h]
  have hyP : coordProjL2 N y.1 = y.1 := by
    obtain ⟨z, hz⟩ := y.2
    calc coordProjL2 N y.1 = coordProjL2 N (coordProjL2 N z) := by rw [← hz]; rfl
      _ = coordProjL2 N z := DFunLike.congr_fun hP.isIdempotentElem.eq z
      _ = y.1 := hz
  have hrhs : (hfN.isBesselFamily.frameCLM (coordRangeEquiv N y)) i =
      (hf.isBesselFamily.frameCLM y.1) i.1 := by
    let bi := EuclideanSpace.basisFun (Fin N) ℝ i
    have h1 : (hfN.isBesselFamily.frameCLM (coordRangeEquiv N y)) i =
        ⟪hfN.isBesselFamily.frameCLM (coordRangeEquiv N y), bi⟫_ℝ :=
      (EuclideanSpace.inner_basisFun_real (Fin N) _ i).symm
    have h2 : (hf.isBesselFamily.frameCLM y.1) i.1 =
        ⟪hf.isBesselFamily.frameCLM y.1, lp.single 2 i.1 1⟫_ℝ := by
      simp [lp.inner_single_right]
    rw [h1, h2, hfN.isBesselFamily.inner_frameCLM_left, hf.isBesselFamily.inner_frameCLM_left,
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun j ↦ ?_
    have ha : (hfN.isBesselFamily.analysisCLM (coordRangeEquiv N y)) j =
        (hf.isBesselFamily.analysisCLM y.1) j := by
      simp only [IsBesselFamily.analysisCLM_apply, coordProjectedEuclideanFamily_def,
        LinearIsometryEquiv.inner_map_map]
      calc ⟪projectedFamily (coordProjL2 N) v j, y⟫_ℝ
          = ⟪(projectedFamily (coordProjL2 N) v j : lp (fun _ : ℕ ↦ ℝ) 2), y.1⟫_ℝ := rfl
        _ = ⟪coordProjL2 N (v j), y.1⟫_ℝ := by rw [coe_projectedFamily]
        _ = ⟪v j, coordProjL2 N y.1⟫_ℝ :=
              (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint) (v j) y.1
        _ = ⟪v j, y.1⟫_ℝ := by rw [hyP]
    have hb : (hfN.isBesselFamily.analysisCLM bi) j =
        (hf.isBesselFamily.analysisCLM (lp.single 2 i.1 1)) j := by
      simp [bi, IsBesselFamily.analysisCLM_apply, EuclideanSpace.inner_single_right,
        lp.inner_single_right]
    rw [ha, hb]
  exact hlhs.trans hrhs.symm

/-- Leading `N × N` principal-submatrix inverse approximation `M_N⁻¹ (Π_N f)` embedded into
`ℓ²(ℕ, ℝ)` via `(coordRangeEquiv N).symm`. -/
@[expose] def l2SubmatrixInvApprox {J : Type*} {v : J → lp (fun _ : ℕ ↦ ℝ) 2} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (N : ℕ) (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp (fun _ : ℕ ↦ ℝ) 2 :=
  (coordRangeEquiv N).symm
    ((Matrix.toEuclideanLin (leadingFrameSubmatrix hf N)⁻¹)
      (coordRangeEquiv N
        ⟨coordProjL2 N f,
          LinearMap.mem_range_self (coordProjL2 N : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
            lp (fun _ : ℕ ↦ ℝ) 2) f⟩))

/-- Definitional unfolding of `l2SubmatrixInvApprox`. -/
theorem l2SubmatrixInvApprox_def {J : Type*} {v : J → lp (fun _ : ℕ ↦ ℝ) 2} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (N : ℕ) (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2SubmatrixInvApprox hf N f =
      (coordRangeEquiv N).symm
        ((Matrix.toEuclideanLin (leadingFrameSubmatrix hf N)⁻¹)
          (coordRangeEquiv N
            ⟨coordProjL2 N f,
              LinearMap.mem_range_self (coordProjL2 N : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
                lp (fun _ : ℕ ↦ ℝ) 2) f⟩)) :=
  rfl

/-- `l2SubmatrixInvApprox hf N f` coincides with the compressed frame inverse
`(compressedFrameEquiv (isStarProjection_coordProjL2 N) hf).symm ⟨coordProjL2 N f, _⟩`. -/
theorem l2SubmatrixInvApprox_eq_coe_compressedFrameEquiv_symm {J : Type*}
    {v : J → lp (fun _ : ℕ ↦ ℝ) 2} {A B : ℝ} (hf : IsHilbertFrame ℝ v A B) (N : ℕ)
    (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2SubmatrixInvApprox hf N f =
      ((compressedFrameEquiv (isStarProjection_coordProjL2 N) hf).symm
        ⟨coordProjL2 N f,
          LinearMap.mem_range_self (coordProjL2 N : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
            lp (fun _ : ℕ ↦ ℝ) 2) f⟩ : lp (fun _ : ℕ ↦ ℝ) 2) := by
  let C := compressedFrameEquiv (isStarProjection_coordProjL2 N) hf
  let e := coordRangeEquiv N
  let M := leadingFrameSubmatrix hf N
  let z : LinearMap.range (coordProjL2 N : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :=
    ⟨coordProjL2 N f,
      LinearMap.mem_range_self (coordProjL2 N : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
        lp (fun _ : ℕ ↦ ℝ) 2) f⟩
  have hinter : e z = Matrix.toEuclideanLin M (e (C.symm z)) := by
    calc e z = e (C (C.symm z)) := by simp
      _ = Matrix.toEuclideanLin M (e (C.symm z)) :=
            coordRangeEquiv_compressedFrameEquiv hf N (C.symm z)
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_leadingFrameSubmatrix hf N)
  have hinv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hlin : Matrix.toEuclideanLin M⁻¹ (e z) = e (C.symm z) := by
    rw [hinter]
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hinv_mul]
  have heq : e.symm (Matrix.toEuclideanLin M⁻¹ (e z)) = C.symm z :=
    (e.symm_apply_eq).mpr hlin
  exact congrArg Subtype.val heq

/-- Céa-type quasi-optimality bound for `l2SubmatrixInvApprox hf N f` relative to
`u = hf.frameEquiv.symm f`. -/
theorem norm_sub_l2SubmatrixInvApprox_le {J : Type*} {v : J → lp (fun _ : ℕ ↦ ℝ) 2} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (N : ℕ) (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖hf.frameEquiv.symm f - l2SubmatrixInvApprox hf N f‖ ≤
      (‖hf.isBesselFamily.frameCLM‖ / A) *
        ‖hf.frameEquiv.symm f - coordProjL2 N (hf.frameEquiv.symm f)‖ := by
  let u := hf.frameEquiv.symm f
  let uN := l2SubmatrixInvApprox hf N f
  let P := coordProjL2 N
  let hP := isStarProjection_coordProjL2 N
  let S := hf.isBesselFamily.frameCLM
  have huN_eq : uN =
      ((compressedFrameEquiv hP hf).symm
        ⟨P f, LinearMap.mem_range_self P.toLinearMap f⟩ : lp (fun _ : ℕ ↦ ℝ) 2) :=
    l2SubmatrixInvApprox_eq_coe_compressedFrameEquiv_symm hf N f
  have hsubspace := compressedFrameEquiv_symm_eq_subspace_sol hP hf f
  rw [← huN_eq] at hsubspace
  have huN_mem : uN ∈ LinearMap.range P.toLinearMap := hsubspace.1.1
  have hPu_mem : P u ∈ LinearMap.range P.toLinearMap := LinearMap.mem_range_self P.toLinearMap u
  have hw_mem : uN - P u ∈ LinearMap.range P.toLinearMap :=
    (LinearMap.range P.toLinearMap).sub_mem huN_mem hPu_mem
  have horth : ⟪S (u - uN), uN - P u⟫_ℝ = 0 := by
    rw [map_sub, inner_sub_left, hsubspace.1.2 (uN - P u) hw_mem, hf.frameCLM_frameEquiv_symm f,
      sub_self]
  have hcoerc : A * ‖u - uN‖ ^ 2 ≤ ⟪S (u - uN), u - uN⟫_ℝ :=
    (frame_inner_eq_tsum_and_bounds hf (u - uN)).1
  have hinner_eq : ⟪S (u - uN), u - uN⟫_ℝ = ⟪S (u - uN), u - P u⟫_ℝ := by
    have hdecomp : u - uN = (u - P u) - (uN - P u) := by abel
    calc ⟪S (u - uN), u - uN⟫_ℝ
        = ⟪S (u - uN), (u - P u) - (uN - P u)⟫_ℝ := congrArg (⟪S (u - uN), ·⟫_ℝ) hdecomp
      _ = ⟪S (u - uN), u - P u⟫_ℝ - ⟪S (u - uN), uN - P u⟫_ℝ := inner_sub_right _ _ _
      _ = ⟪S (u - uN), u - P u⟫_ℝ := by rw [horth, sub_zero]
  have hcs : ⟪S (u - uN), u - P u⟫_ℝ ≤ ‖S‖ * ‖u - uN‖ * ‖u - P u‖ := by
    calc ⟪S (u - uN), u - P u⟫_ℝ ≤ ‖S (u - uN)‖ * ‖u - P u‖ := real_inner_le_norm _ _
      _ ≤ (‖S‖ * ‖u - uN‖) * ‖u - P u‖ :=
            mul_le_mul_of_nonneg_right (S.le_opNorm _) (norm_nonneg _)
  have hA : 0 < A := (isHilbertFrame_iff.mp hf).1
  by_cases h0 : ‖u - uN‖ = 0
  · rw [h0]
    exact mul_nonneg (div_nonneg (norm_nonneg _) hA.le) (norm_nonneg _)
  · have hpos : 0 < ‖u - uN‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : A * ‖u - uN‖ ≤ ‖S‖ * ‖u - P u‖ := by
      have hsq : (A * ‖u - uN‖) * ‖u - uN‖ ≤ (‖S‖ * ‖u - P u‖) * ‖u - uN‖ := by
        nlinarith [hcoerc, hinner_eq, hcs]
      exact le_of_mul_le_mul_right hsq hpos
    rw [div_mul_eq_mul_div, le_div_iff₀' hA]
    exact hmul

/-- Strong convergence `l2SubmatrixInvApprox hf N f → hf.frameEquiv.symm f` in `ℓ²(ℕ, ℝ)` as
`N → ∞` (Section 5.1, line 894). -/
theorem tendsto_l2SubmatrixInvApprox {J : Type*} {v : J → lp (fun _ : ℕ ↦ ℝ) 2} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun N ↦ l2SubmatrixInvApprox hf N f) atTop (nhds (hf.frameEquiv.symm f)) := by
  let u := hf.frameEquiv.symm f
  have hproj : Tendsto (fun N ↦ ‖u - coordProjL2 N u‖) atTop (nhds 0) := by
    simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_coordProjL2 u)
  have hupper : Tendsto (fun N ↦ (‖hf.isBesselFamily.frameCLM‖ / A) * ‖u - coordProjL2 N u‖)
      atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hproj
  have hnorm : Tendsto (fun N ↦ ‖l2SubmatrixInvApprox hf N f - u‖) atTop (nhds 0) := by
    simp_rw [norm_sub_rev (l2SubmatrixInvApprox hf _ f) u]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ norm_nonneg _) (fun N ↦ norm_sub_l2SubmatrixInvApprox_le hf N f)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Norm convergence `‖hf.frameEquiv.symm f - l2SubmatrixInvApprox hf N f‖ → 0` as `N → ∞`. -/
theorem tendsto_norm_sub_l2SubmatrixInvApprox {J : Type*} {v : J → lp (fun _ : ℕ ↦ ℝ) 2} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun N ↦ ‖hf.frameEquiv.symm f - l2SubmatrixInvApprox hf N f‖) atTop (nhds 0) := by
  simpa only [norm_sub_rev] using
    tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_l2SubmatrixInvApprox hf f)

/-- Frame-coefficient convergence `⟪l2SubmatrixInvApprox hf N f, v j⟫_ℝ → frameCoeff hf f j` as
`N → ∞` (Section 5, Example 1, line 878). -/
theorem tendsto_inner_l2SubmatrixInvApprox {J : Type*} {v : J → lp (fun _ : ℕ ↦ ℝ) 2} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (f : lp (fun _ : ℕ ↦ ℝ) 2) (j : J) :
    Tendsto (fun N ↦ ⟪l2SubmatrixInvApprox hf N f, v j⟫_ℝ) atTop (nhds (frameCoeff hf f j)) := by
  have hlim : ⟪hf.frameEquiv.symm f, v j⟫_ℝ = frameCoeff hf f j := by
    rw [frameCoeff_eq]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      hf.isSelfAdjoint_frameEquiv_symm) f (v j)
  rw [← hlim]
  exact ((Continuous.inner continuous_id continuous_const).tendsto _).comp
    (tendsto_l2SubmatrixInvApprox hf f)

end L2SubmatrixInversion

/-! ### Section 5, Example 1: Christensen's Frame on `ℓ²(ℕ, ℝ)` -/

section ChristensenFrameExample

/-- Christensen's frame sequence `{f_j}` on `ℓ²(ℕ, ℝ)` in 0-indexed coordinates (`k = 0` gives
`e_0`, and `k + 1` gives `e_k + (1 / (k + 2)) e_{k+1}`). -/
@[expose] def christensenVec : ℕ → lp (fun _ : ℕ ↦ ℝ) 2
  | 0 => lp.single 2 0 1
  | k + 1 => lp.single 2 k 1 + (1 / (k + 2 : ℝ)) • lp.single 2 (k + 1) 1

/-- Definitional value of `christensenVec 0`. -/
@[simp, grind =]
theorem christensenVec_zero : christensenVec 0 = lp.single 2 0 1 :=
  rfl

/-- Definitional value of `christensenVec (k + 1)`. -/
@[simp, grind =]
theorem christensenVec_succ (k : ℕ) :
    christensenVec (k + 1) = lp.single 2 k 1 + (1 / (k + 2 : ℝ)) • lp.single 2 (k + 1) 1 :=
  rfl

/-- Coordinate `n` of `christensenVec 0`. -/
theorem christensenVec_zero_apply (n : ℕ) :
    christensenVec 0 n = if n = 0 then 1 else 0 := by
  simp [christensenVec_zero, Pi.single_apply]

/-- Coordinate `n` of `christensenVec (k + 1)`. -/
theorem christensenVec_succ_apply (k n : ℕ) :
    christensenVec (k + 1) n =
      (if n = k then 1 else 0) + (1 / (k + 2 : ℝ)) * (if n = k + 1 then 1 else 0) := by
  rw [christensenVec_succ]
  change (lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)) n +
    (1 / (k + 2 : ℝ)) * (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (k + 1) (1 : ℝ)) n = _
  simp [Pi.single_apply]

/-- Inner product `⟪christensenVec 0, x⟫_ℝ = x 0`. -/
theorem inner_christensenVec_zero (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪christensenVec 0, x⟫_ℝ = x 0 := by
  simp [lp.inner_single_left]

/-- Inner product `⟪christensenVec (k + 1), x⟫_ℝ = x k + (1 / (k + 2)) * x (k + 1)`. -/
theorem inner_christensenVec_succ (k : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪christensenVec (k + 1), x⟫_ℝ = x k + (1 / (k + 2 : ℝ)) * x (k + 1) := by
  rw [christensenVec_succ, inner_add_left, inner_smul_left]
  simp [lp.inner_single_left]

private lemma christensen_term_upper (k : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖⟪christensenVec (k + 1), x⟫_ℝ‖ ^ 2 ≤ 2 * ‖x k‖ ^ 2 + (1 / 2 : ℝ) * ‖x (k + 1)‖ ^ 2 := by
  rw [inner_christensenVec_succ, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs,
    Real.norm_eq_abs, sq_abs]
  set a : ℝ := 1 / (k + 2 : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have ha_half : a ≤ 1 / 2 := by
    dsimp [a]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show (0 : ℝ) ≤ k by positivity]
  have ha_sq : a ^ 2 ≤ 1 / 4 := by nlinarith
  have h1 : (x k + a * x (k + 1)) ^ 2 ≤ 2 * (x k) ^ 2 + 2 * (a * x (k + 1)) ^ 2 := by
    nlinarith [sq_nonneg (x k - a * x (k + 1))]
  have h2 : 2 * (a * x (k + 1)) ^ 2 ≤ (1 / 2 : ℝ) * (x (k + 1)) ^ 2 := by
    nlinarith [sq_nonneg (x (k + 1))]
  linarith

private lemma christensen_term_lower (k : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (1 / 2 : ℝ) * ‖x k‖ ^ 2 ≤
      ‖⟪christensenVec (k + 1), x⟫_ℝ‖ ^ 2 + (1 / 4 : ℝ) * ‖x (k + 1)‖ ^ 2 := by
  rw [inner_christensenVec_succ, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs,
    Real.norm_eq_abs, sq_abs]
  set a : ℝ := 1 / (k + 2 : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have ha_half : a ≤ 1 / 2 := by
    dsimp [a]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show (0 : ℝ) ≤ k by positivity]
  have ha_sq : a ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [sq_nonneg (x k + 2 * a * x (k + 1)), sq_nonneg (x (k + 1))]

/-- Christensen's sequence `christensenVec` is a Hilbert frame on `ℓ²(ℕ, ℝ)` with frame bounds
`A = 1 / 4` and `B = 4`. -/
theorem isHilbertFrame_christensenVec : IsHilbertFrame ℝ christensenVec (1 / 4) 4 := by
  refine isHilbertFrame_iff.mpr ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hlp := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
  rw [h2] at hlp
  simp only [Real.rpow_two] at hlp
  have hx : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
    simpa [h2] using (lp.memℓp x).summable (by rw [h2]; positivity)
  have hx_shift : Summable fun k : ℕ ↦ ‖x (k + 1)‖ ^ 2 :=
    (summable_nat_add_iff 1).mpr hx
  have hmaj : Summable fun k : ℕ ↦ 2 * ‖x k‖ ^ 2 + (1 / 2 : ℝ) * ‖x (k + 1)‖ ^ 2 :=
    (hx.mul_left 2).add (hx_shift.mul_left (1 / 2))
  have htail_sum : Summable fun k : ℕ ↦ ‖⟪christensenVec (k + 1), x⟫_ℝ‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ christensen_term_upper k x) hmaj
  have hall_sum : Summable fun k : ℕ ↦ ‖⟪christensenVec k, x⟫_ℝ‖ ^ 2 :=
    (summable_nat_add_iff 1).mp htail_sum
  have hdecomp : (∑' k : ℕ, ‖⟪christensenVec k, x⟫_ℝ‖ ^ 2) =
      ‖x 0‖ ^ 2 + ∑' k : ℕ, ‖⟪christensenVec (k + 1), x⟫_ℝ‖ ^ 2 := by
    rw [hall_sum.tsum_eq_zero_add, inner_christensenVec_zero]
  refine ⟨hall_sum, ?_, ?_⟩
  · have hpartial : ∀ N : ℕ,
        (1 / 4 : ℝ) * (∑ k ∈ Finset.range N, ‖x k‖ ^ 2) + (1 / 4 : ℝ) * ‖x 0‖ ^ 2 ≤
          (∑' k : ℕ, ‖⟪christensenVec (k + 1), x⟫_ℝ‖ ^ 2) + (1 / 4 : ℝ) * ‖x N‖ ^ 2 := by
      intro N
      have hsum_step :
          (1 / 2 : ℝ) * (∑ k ∈ Finset.range N, ‖x k‖ ^ 2) ≤
            (∑ k ∈ Finset.range N, ‖⟪christensenVec (k + 1), x⟫_ℝ‖ ^ 2) +
              (1 / 4 : ℝ) * (∑ k ∈ Finset.range N, ‖x (k + 1)‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ ↦ christensen_term_lower k x
      have hshift_fin :
          (∑ k ∈ Finset.range N, ‖x (k + 1)‖ ^ 2) + ‖x 0‖ ^ 2 =
            (∑ k ∈ Finset.range N, ‖x k‖ ^ 2) + ‖x N‖ ^ 2 := by
        linarith [Finset.sum_range_succ' (fun k ↦ ‖x k‖ ^ 2) N,
          Finset.sum_range_succ (fun k ↦ ‖x k‖ ^ 2) N]
      have htail_le :
          (∑ k ∈ Finset.range N, ‖⟪christensenVec (k + 1), x⟫_ℝ‖ ^ 2) ≤
            ∑' k : ℕ, ‖⟪christensenVec (k + 1), x⟫_ℝ‖ ^ 2 :=
        htail_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
      linarith
    have hlim_lhs :
        Tendsto (fun N ↦ (1 / 4 : ℝ) * (∑ k ∈ Finset.range N, ‖x k‖ ^ 2) + (1 / 4 : ℝ) * ‖x 0‖ ^ 2)
          atTop (nhds ((1 / 4 : ℝ) * ‖x‖ ^ 2 + (1 / 4 : ℝ) * ‖x 0‖ ^ 2)) := by
      rw [hlp]
      exact (tendsto_const_nhds.mul hx.hasSum.tendsto_sum_nat).add tendsto_const_nhds
    have hlim_rhs :
        Tendsto (fun N ↦ (∑' k : ℕ, ‖⟪christensenVec (k + 1), x⟫_ℝ‖ ^ 2) + (1 / 4 : ℝ) * ‖x N‖ ^ 2)
          atTop (nhds (∑' k : ℕ, ‖⟪christensenVec (k + 1), x⟫_ℝ‖ ^ 2)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hx.tendsto_atTop_zero)
    have hlim := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hpartial)
    rw [hdecomp]
    nlinarith [sq_nonneg ‖x 0‖]
  · have htail_ub : (∑' k : ℕ, ‖⟪christensenVec (k + 1), x⟫_ℝ‖ ^ 2) ≤
        2 * (∑' i : ℕ, ‖x i‖ ^ 2) + (1 / 2 : ℝ) * (∑' k : ℕ, ‖x (k + 1)‖ ^ 2) := by
      calc (∑' k : ℕ, ‖⟪christensenVec (k + 1), x⟫_ℝ‖ ^ 2)
          ≤ ∑' k : ℕ, (2 * ‖x k‖ ^ 2 + (1 / 2 : ℝ) * ‖x (k + 1)‖ ^ 2) :=
              htail_sum.tsum_le_tsum (fun k ↦ christensen_term_upper k x) hmaj
        _ = (∑' k : ℕ, 2 * ‖x k‖ ^ 2) + ∑' k : ℕ, (1 / 2 : ℝ) * ‖x (k + 1)‖ ^ 2 :=
              (hx.mul_left 2).tsum_add (hx_shift.mul_left (1 / 2))
        _ = 2 * (∑' i : ℕ, ‖x i‖ ^ 2) + (1 / 2 : ℝ) * (∑' k : ℕ, ‖x (k + 1)‖ ^ 2) := by
              rw [hx.tsum_mul_left 2, hx_shift.tsum_mul_left (1 / 2)]
    have hx0_le : ‖x 0‖ ^ 2 ≤ ∑' i : ℕ, ‖x i‖ ^ 2 :=
      hx.le_tsum 0 fun _ _ ↦ sq_nonneg _
    have hshift_le : (∑' k : ℕ, ‖x (k + 1)‖ ^ 2) ≤ ∑' i : ℕ, ‖x i‖ ^ 2 := by
      have hz := hx.tsum_eq_zero_add
      linarith [sq_nonneg ‖x 0‖]
    have hS_nonneg : 0 ≤ ∑' i : ℕ, ‖x i‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    rw [hdecomp, hlp]
    linarith

private lemma christensenVec_apply_eq_zero_of_lt {k n : ℕ} (hkn : n + 1 < k) :
    christensenVec k n = 0 := by
  cases k with
  | zero => omega
  | succ m =>
      rw [christensenVec_succ_apply]
      have h1 : n ≠ m := by omega
      have h2 : n ≠ m + 1 := by omega
      simp [h1, h2]

private lemma christensenVec_apply_eq_zero_of_gt {k n : ℕ} (hkn : k < n) :
    christensenVec k n = 0 := by
  cases k with
  | zero =>
      rw [christensenVec_zero_apply]
      have h1 : n ≠ 0 := by omega
      simp [h1]
  | succ m =>
      rw [christensenVec_succ_apply]
      have h1 : n ≠ m := by omega
      have h2 : n ≠ m + 1 := by omega
      simp [h1, h2]

/-- Matrix element `⟪S e_i, e_j⟫_ℝ` of Christensen's frame operator reduced to a finite sum. -/
theorem inner_christensenFrameCLM_single_eq_sum (i j : ℕ) :
    ⟪isHilbertFrame_christensenVec.isBesselFamily.frameCLM (lp.single 2 i 1),
      lp.single 2 j 1⟫_ℝ =
      ∑ k ∈ Finset.range (max i j + 2), christensenVec k i * christensenVec k j := by
  rw [isHilbertFrame_christensenVec.isBesselFamily.inner_frameCLM_left, lp.inner_eq_tsum]
  have hterm : ∀ k : ℕ,
      ⟪(isHilbertFrame_christensenVec.isBesselFamily.analysisCLM (lp.single 2 i 1) : ℕ → ℝ) k,
        (isHilbertFrame_christensenVec.isBesselFamily.analysisCLM (lp.single 2 j 1) : ℕ → ℝ) k⟫_ℝ =
        christensenVec k i * christensenVec k j := by
    intro k
    simp [IsBesselFamily.analysisCLM_apply, lp.inner_single_right, mul_comm]
  simp_rw [hterm]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hge : max i j + 2 ≤ k := Nat.not_lt.mp (by simpa [Finset.mem_range] using hk)
  have h1 : i + 1 < k := by omega
  rw [christensenVec_apply_eq_zero_of_lt h1, zero_mul]

/-- Off-band entries `|i - j| ≥ 2` of Christensen's frame operator vanish (`m_{i,j} = 0`). -/
theorem inner_christensenFrameCLM_single_of_two_le_dist {i j : ℕ} (hij : 2 ≤ Nat.dist i j) :
    ⟪isHilbertFrame_christensenVec.isBesselFamily.frameCLM (lp.single 2 i 1),
      lp.single 2 j 1⟫_ℝ = 0 := by
  rw [inner_christensenFrameCLM_single_eq_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k < i
  · rw [christensenVec_apply_eq_zero_of_gt hki, zero_mul]
  · by_cases hkj : k < j
    · rw [christensenVec_apply_eq_zero_of_gt hkj, mul_zero]
    · by_cases hi : i + 1 < k
      · rw [christensenVec_apply_eq_zero_of_lt hi, zero_mul]
      · by_cases hj : j + 1 < k
        · rw [christensenVec_apply_eq_zero_of_lt hj, mul_zero]
        · exfalso
          simp only [Nat.dist] at hij
          omega

/-- Top-left diagonal entry `⟪S e_0, e_0⟫_ℝ = 2` (1-indexed `m_{1,1} = 2`). -/
theorem inner_christensenFrameCLM_single_zero :
    ⟪isHilbertFrame_christensenVec.isBesselFamily.frameCLM (lp.single 2 0 1),
      lp.single 2 0 1⟫_ℝ = 2 := by
  rw [inner_christensenFrameCLM_single_eq_sum, Nat.max_self, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, christensenVec_zero_apply,
    christensenVec_succ_apply]
  norm_num

/-- Diagonal entries `⟪S e_{j+1}, e_{j+1}⟫_ℝ = 1 + 1 / (j + 2)^2` for `j : ℕ`
(1-indexed `m_{k,k} = 1 + 1 / k^2` for `k = j + 2 ≥ 2`). -/
theorem inner_christensenFrameCLM_single_succ_diag (j : ℕ) :
    ⟪isHilbertFrame_christensenVec.isBesselFamily.frameCLM (lp.single 2 (j + 1) 1),
      lp.single 2 (j + 1) 1⟫_ℝ = 1 + 1 / ((j + 2 : ℝ) ^ 2) := by
  rw [inner_christensenFrameCLM_single_eq_sum]
  have hmax : max (j + 1) (j + 1) + 2 = j + 3 := by omega
  rw [hmax, Finset.sum_range_succ, Finset.sum_range_succ]
  have hhead : ∑ k ∈ Finset.range (j + 1),
      christensenVec k (j + 1) * christensenVec k (j + 1) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hlt : k < j + 1 := Finset.mem_range.mp hk
    rw [christensenVec_apply_eq_zero_of_gt hlt, zero_mul]
  rw [hhead, zero_add]
  simp only [christensenVec_succ_apply]
  have hne1 : j + 1 ≠ j := by omega
  have hne2 : j + 1 ≠ j + 1 + 1 := by omega
  simp only [hne1, hne2, ↓reduceIte, zero_add, mul_one, mul_zero, add_zero]
  field_simp
  ring

/-- Superdiagonal entry `⟪S e_j, e_{j+1}⟫_ℝ = 1 / (j + 2)` for `j : ℕ`
(1-indexed `m_{k, k+1} = 1 / (k + 1)` for `k = j + 1 ≥ 1`). -/
theorem inner_christensenFrameCLM_single_offdiag_right (j : ℕ) :
    ⟪isHilbertFrame_christensenVec.isBesselFamily.frameCLM (lp.single 2 j 1),
      lp.single 2 (j + 1) 1⟫_ℝ = 1 / (j + 2 : ℝ) := by
  rw [inner_christensenFrameCLM_single_eq_sum]
  have hmax : max j (j + 1) + 2 = j + 3 := by omega
  rw [hmax, Finset.sum_range_succ, Finset.sum_range_succ]
  have hhead : ∑ k ∈ Finset.range (j + 1),
      christensenVec k j * christensenVec k (j + 1) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hlt : k < j + 1 := Finset.mem_range.mp hk
    rw [christensenVec_apply_eq_zero_of_gt hlt, mul_zero]
  rw [hhead, zero_add]
  simp only [christensenVec_succ_apply]
  have hne1 : j ≠ j + 1 := by omega
  have hne2 : j ≠ j + 1 + 1 := by omega
  have hne3 : j + 1 ≠ j := by omega
  simp only [hne1, hne2, hne3, ↓reduceIte, mul_zero, add_zero, mul_one, zero_mul]
  ring

/-- Subdiagonal entry `⟪S e_{j+1}, e_j⟫_ℝ = 1 / (j + 2)` for `j : ℕ`
(1-indexed `m_{k+1, k} = 1 / (k + 1)` for `k = j + 1 ≥ 1`). -/
theorem inner_christensenFrameCLM_single_offdiag_left (j : ℕ) :
    ⟪isHilbertFrame_christensenVec.isBesselFamily.frameCLM (lp.single 2 (j + 1) 1),
      lp.single 2 j 1⟫_ℝ = 1 / (j + 2 : ℝ) := by
  rw [isHilbertFrame_christensenVec.isBesselFamily.inner_frameCLM_left, real_inner_comm,
    ← isHilbertFrame_christensenVec.isBesselFamily.inner_frameCLM_left]
  exact inner_christensenFrameCLM_single_offdiag_right j

/-- Off-diagonal entries `⟪S e_j, e_{j+1}⟫_ℝ = 1 / (j + 2)` and `⟪S e_{j+1}, e_j⟫_ℝ = 1 / (j + 2)`
for `j : ℕ`. -/
theorem inner_christensenFrameCLM_single_offdiag (j : ℕ) :
    ⟪isHilbertFrame_christensenVec.isBesselFamily.frameCLM (lp.single 2 j 1),
        lp.single 2 (j + 1) 1⟫_ℝ = 1 / (j + 2 : ℝ) ∧
      ⟪isHilbertFrame_christensenVec.isBesselFamily.frameCLM (lp.single 2 (j + 1) 1),
        lp.single 2 j 1⟫_ℝ = 1 / (j + 2 : ℝ) :=
  ⟨inner_christensenFrameCLM_single_offdiag_right j,
    inner_christensenFrameCLM_single_offdiag_left j⟩

/-- The `N × N` leading principal submatrix `M_N` of Christensen's frame operator on `ℓ²(ℕ, ℝ)`. -/
@[expose] def christensenSubmatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  leadingFrameSubmatrix isHilbertFrame_christensenVec N

/-- Definitional unfolding of `christensenSubmatrix`. -/
theorem christensenSubmatrix_def (N : ℕ) :
    christensenSubmatrix N = leadingFrameSubmatrix isHilbertFrame_christensenVec N :=
  rfl

/-- Entry `(i, j)` of `christensenSubmatrix N` equals `⟪S e_j, e_i⟫_ℝ`. -/
@[simp, grind =]
theorem christensenSubmatrix_apply (N : ℕ) (i j : Fin N) :
    christensenSubmatrix N i j =
      ⟪isHilbertFrame_christensenVec.isBesselFamily.frameCLM (lp.single 2 j.1 1),
        lp.single 2 i.1 1⟫_ℝ :=
  leadingFrameSubmatrix_apply isHilbertFrame_christensenVec N i j

/-- Symmetry of `christensenSubmatrix N`. -/
theorem isSymm_christensenSubmatrix (N : ℕ) : (christensenSubmatrix N).IsSymm :=
  isSymm_leadingFrameSubmatrix isHilbertFrame_christensenVec N

/-- Positive definiteness of `christensenSubmatrix N`. -/
theorem posDef_christensenSubmatrix (N : ℕ) : (christensenSubmatrix N).PosDef :=
  posDef_leadingFrameSubmatrix isHilbertFrame_christensenVec N

/-- Invertibility of `christensenSubmatrix N`. -/
theorem isUnit_christensenSubmatrix (N : ℕ) : IsUnit (christensenSubmatrix N) :=
  isUnit_leadingFrameSubmatrix isHilbertFrame_christensenVec N

/-- Tridiagonal vanishing of `christensenSubmatrix N`: entries with `|i - j| ≥ 2` vanish. -/
theorem christensenSubmatrix_eq_zero_of_two_le_dist (N : ℕ) {i j : Fin N}
    (hij : 2 ≤ Nat.dist i.1 j.1) :
    christensenSubmatrix N i j = 0 := by
  rw [christensenSubmatrix_apply]
  exact inner_christensenFrameCLM_single_of_two_le_dist (Nat.dist_comm i.1 j.1 ▸ hij)

/-- Top-left entry `(0, 0)` of `christensenSubmatrix N` (`N ≠ 0`) equals `2`. -/
theorem christensenSubmatrix_zero_zero (N : ℕ) [NeZero N] :
    christensenSubmatrix N 0 0 = 2 := by
  rw [christensenSubmatrix_apply]
  exact inner_christensenFrameCLM_single_zero

/-- Diagonal entry `(j + 1, j + 1)` of `christensenSubmatrix N` equals `1 + 1 / (j + 2)^2`. -/
theorem christensenSubmatrix_succ_diag (N : ℕ) (j : ℕ) (hj : j + 1 < N) :
    christensenSubmatrix N ⟨j + 1, hj⟩ ⟨j + 1, hj⟩ = 1 + 1 / ((j + 2 : ℝ) ^ 2) := by
  rw [christensenSubmatrix_apply]
  exact inner_christensenFrameCLM_single_succ_diag j

/-- Off-diagonal entries `(j, j + 1)` and `(j + 1, j)` of `christensenSubmatrix N` both equal
`1 / (j + 2)`. -/
theorem christensenSubmatrix_offdiag (N : ℕ) (j : ℕ) (hj : j + 1 < N) :
    christensenSubmatrix N ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨j + 1, hj⟩ = 1 / (j + 2 : ℝ) ∧
      christensenSubmatrix N ⟨j + 1, hj⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ = 1 / (j + 2 : ℝ) := by
  rw [christensenSubmatrix_apply, christensenSubmatrix_apply]
  exact ⟨inner_christensenFrameCLM_single_offdiag_left j,
    inner_christensenFrameCLM_single_offdiag_right j⟩

/-- Convergence of the tridiagonal principal-submatrix inverse approximation
`l2SubmatrixInvApprox isHilbertFrame_christensenVec N f` to `S⁻¹ f` in `ℓ²(ℕ, ℝ)` (Section 5,
Example 1, line 877). -/
theorem tendsto_l2SubmatrixInvApprox_christensenVec (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun N ↦ l2SubmatrixInvApprox isHilbertFrame_christensenVec N f) atTop
      (nhds (isHilbertFrame_christensenVec.frameEquiv.symm f)) :=
  tendsto_l2SubmatrixInvApprox isHilbertFrame_christensenVec f

/-- Norm convergence `‖S⁻¹ f - M_N⁻¹ (Π_N f)‖ → 0` for Christensen's frame (Section 5, Example 1,
line 877). -/
theorem tendsto_norm_sub_l2SubmatrixInvApprox_christensenVec (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto
      (fun N ↦
        ‖isHilbertFrame_christensenVec.frameEquiv.symm f -
          l2SubmatrixInvApprox isHilbertFrame_christensenVec N f‖)
      atTop (nhds 0) :=
  tendsto_norm_sub_l2SubmatrixInvApprox isHilbertFrame_christensenVec f

/-- Frame-coefficient convergence `⟪M_N⁻¹ (Π_N f), f_k⟫_ℝ → ⟪S⁻¹ f, f_k⟫_ℝ` for Christensen's
frame (Section 5, Example 1, line 878). -/
theorem tendsto_inner_l2SubmatrixInvApprox_christensenVec (f : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    Tendsto (fun N ↦ ⟪l2SubmatrixInvApprox isHilbertFrame_christensenVec N f, christensenVec k⟫_ℝ)
      atTop (nhds (frameCoeff isHilbertFrame_christensenVec f k)) :=
  tendsto_inner_l2SubmatrixInvApprox isHilbertFrame_christensenVec f k

/-- **Source erratum witness (`arXiv:2212.01102v1`, Section 5, Example 1, line 875)**:
In 1-indexed coordinates (`j ≥ 1`, corresponding to 0-indexed basis index `j - 1`), the paper's
diagonal formula `m_{j,j} = 1 + 1 / (j + 1)^2` fails for every `j ≥ 1`: for `j = 1` the true
diagonal entry is `2 ≠ 5 / 4`, and for `j ≥ 2` it is `1 + 1 / j^2 ≠ 1 + 1 / (j + 1)^2`. -/
theorem christensen_diag_erratum (j : ℕ) (hj : 1 ≤ j) :
    ⟪isHilbertFrame_christensenVec.isBesselFamily.frameCLM (lp.single 2 (j - 1) 1),
      lp.single 2 (j - 1) 1⟫_ℝ ≠ 1 + 1 / ((j + 1 : ℝ) ^ 2) := by
  rcases j with _ | m
  · omega
  · cases m with
    | zero =>
        simp only [zero_add, Nat.sub_self]
        rw [inner_christensenFrameCLM_single_zero]
        norm_num
    | succ k =>
        simp only [Nat.add_sub_cancel, inner_christensenFrameCLM_single_succ_diag]
        have hpos1 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
        have hlt : (k + 2 : ℝ) < ((k + 1 + 1 : ℕ) + 1 : ℝ) := by
          push_cast
          linarith
        have hsq : (k + 2 : ℝ) ^ 2 < (((k + 1 + 1 : ℕ) + 1 : ℝ) ^ 2) := by nlinarith
        have hdiv : 1 / (((k + 1 + 1 : ℕ) + 1 : ℝ) ^ 2) < 1 / ((k + 2 : ℝ) ^ 2) :=
          one_div_lt_one_div_of_lt (sq_pos_of_pos hpos1) hsq
        linarith

end ChristensenFrameExample

end Papers.arxiv_2212_01102

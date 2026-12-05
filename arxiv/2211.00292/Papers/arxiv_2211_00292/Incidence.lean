module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tran, Sansen Wei, Claire Donnat, "The
   Generalized Elastic Net for least squares regression with network-aligned signal and
   correlated design", arXiv:2211.00292 (v1), https://arxiv.org/abs/2211.00292, DOI:
   https://doi.org/10.1109/TSIPN.2025.3617171. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2211_00292.Defs

/-!
# Moore-Penrose Kernel Projectors, Scaling Factors, and Graph Incidence Matrices

This module formalizes Moore-Penrose kernel projectors `kerProj`, nullity `kerDim`, symmetric
projector decompositions and `(∞, 1)` inner-product bounds, pseudoinverse column scaling factors
`invScalingFactor` (`ρ(Γ)`) and `projInvScalingFactor`, positive compatibility factors
`compatibilityFactor` (`k_S`), oriented incidence matrices `graphIncMatrix` and `stdGraphIncMatrix`,
Laplacian factorization `Γᵀ Γ = L`, nullity `dim ker Γ = n_c`, and signed-permutation and
graph-isomorphism invariance of `invScalingFactor` from `arXiv:2211.00292v1`.

## Main declarations

- `Papers.arxiv_2211_00292.kerProj`, `Papers.arxiv_2211_00292.kerDim`,
  `Papers.arxiv_2211_00292.pinvCol`, `Papers.arxiv_2211_00292.invScalingFactor`,
  `Papers.arxiv_2211_00292.projInvScalingFactor`, `Papers.arxiv_2211_00292.compatibilityFactor`.
- `Papers.arxiv_2211_00292.norm_proj_toEuclideanLin_le`,
  `Papers.arxiv_2211_00292.eq_proj_add_sub_proj_pinv_of_mul_kerProj_eq_zero`,
  `Papers.arxiv_2211_00292.inner_le_proj_norm_add_pinv_linfty_mul_l1`.
- `Papers.arxiv_2211_00292.graphIncMatrix`, `Papers.arxiv_2211_00292.stdGraphIncMatrix`,
  `Papers.arxiv_2211_00292.invScalingFactor_graphIncMatrix_eq_of_iso`,
  `Papers.arxiv_2211_00292.invScalingFactor_comap_eq_of_iso`.

## Source correspondence

- `arXiv:2211.00292v1`, Section 1.5 `\label{subsection:def}`,
  `\label{eq:compatibility-factor}`: `kerProj`, `kerDim`, `pinvCol`, `invScalingFactor`,
  `projInvScalingFactor`, `compatibilityFactor`, `graphIncMatrix`, `stdGraphIncMatrix`,
  `transpose_mul_graphIncMatrix_eq_lapMatrix`, `kerDim_graphIncMatrix_eq_card_connectedComponent`,
  `edgeCount_le_sq`.
- `arXiv:2211.00292v1`, Appendix A `\label{eq:stopping-point}`, `\label{eq:chain2}`:
  `eq_proj_add_sub_proj_pinv_of_mul_kerProj_eq_zero`, `inner_le_proj_norm_add_pinv_linfty_mul_l1`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2211_00292
open scoped BigOperators InnerProductSpace Matrix
open Finset Matrix

/-! ### 1. Moore-Penrose Kernel Projection, Projectors, Inverse Scaling & Compatibility Factor -/

private lemma toEuclideanLin_mul {l m p : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Any symmetric idempotent matrix `Q` is nonexpansive on `EuclideanSpace ℝ (Fin p)`. -/
theorem norm_proj_toEuclideanLin_le {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQs : Q.IsSymm) (hQi : Q * Q = Q) (v : EuclideanSpace ℝ (Fin p)) :
    ‖Q.toEuclideanLin v‖ ≤ ‖v‖ := by
  let u := Q.toEuclideanLin v; let w := (1 - Q).toEuclideanLin v
  have hsum : u + w = v := by
    rw [show u + w = (Q + (1 - Q)).toEuclideanLin v by rw [map_add, LinearMap.add_apply],
      show Q + (1 - Q) = 1 by rw [add_comm, sub_add_cancel]]
    ext i; simp
  have horth : ⟪u, w⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_left, hQs.eq, ← toEuclideanLin_mul, Matrix.mul_sub, Matrix.mul_one,
      hQi, sub_self, map_zero, LinearMap.zero_apply, inner_zero_right]
  have hpyth : ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by rw [← hsum, norm_add_sq_real, horth]; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg v) (by linarith [sq_nonneg ‖w‖])

/-- Orthogonal projection matrix `Π = I - Γ† Γ` onto `ker Γ`. -/
noncomputable def kerProj {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  1 - Γ.pinv * Γ
theorem kerProj_def {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) : kerProj Γ = 1 - Γ.pinv * Γ := by
  unfold kerProj; rfl
theorem isHermitian_kerProj {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) :
    (kerProj Γ).IsHermitian := isHermitian_one.sub (Matrix.isHermitian_pinv_mul Γ)
@[simp] theorem isSymm_kerProj {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) :
    (kerProj Γ).IsSymm := (isHermitian_kerProj Γ).eq
@[simp] theorem transpose_kerProj {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) :
    (kerProj Γ)ᵀ = kerProj Γ := isSymm_kerProj Γ
@[simp] theorem kerProj_mul_self {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) :
    kerProj Γ * kerProj Γ = kerProj Γ := by
  rw [kerProj_def, show (1 - Γ.pinv * Γ) * (1 - Γ.pinv * Γ) =
    1 - Γ.pinv * Γ - (Γ.pinv * Γ - (Γ.pinv * Γ * Γ.pinv) * Γ) by
      simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]]
  simp [Matrix.pinv_mul_self_mul_pinv]
@[simp] theorem kerProj_add_pinv_mul {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) :
    kerProj Γ + Γ.pinv * Γ = 1 := by rw [kerProj_def]; exact sub_add_cancel 1 (Γ.pinv * Γ)
theorem one_sub_kerProj {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) :
    1 - kerProj Γ = Γ.pinv * Γ := by rw [kerProj_def]; exact sub_sub_cancel 1 (Γ.pinv * Γ)
@[simp] theorem mul_kerProj {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) : Γ * kerProj Γ = 0 := by
  rw [kerProj_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self,
    sub_self]
@[simp] theorem kerProj_mul_pinv {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) :
    kerProj Γ * Γ.pinv = 0 := by
  rw [kerProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.pinv_mul_self_mul_pinv, sub_self]
@[simp] theorem one_sub_kerProj_mul_kerProj {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) :
    (1 - kerProj Γ) * kerProj Γ = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, kerProj_mul_self, sub_self]
@[simp] theorem pinv_transpose_mul_one_sub_kerProj {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) :
    (Γ.pinv)ᵀ * (1 - kerProj Γ) = (Γ.pinv)ᵀ := by
  have hs : (Γ.pinv * Γ)ᵀ = Γ.pinv * Γ := (Matrix.isHermitian_pinv_mul Γ).eq
  rw [one_sub_kerProj, ← hs, ← Matrix.transpose_mul, Matrix.pinv_mul_self_mul_pinv]

/-- Fixed-point characterization `Π v = v ↔ Γ v = 0`. -/
@[simp] theorem toEuclideanLin_kerProj_eq_self_iff {m p : ℕ} {Γ : Matrix (Fin m) (Fin p) ℝ}
    {v : EuclideanSpace ℝ (Fin p)} :
    (kerProj Γ).toEuclideanLin v = v ↔ Γ.toEuclideanLin v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, ← toEuclideanLin_mul, mul_kerProj, map_zero, LinearMap.zero_apply]
  · rw [kerProj_def, map_sub, LinearMap.sub_apply, toEuclideanLin_mul, h, map_zero, sub_zero]
    ext i; simp

/-- Range of `(kerProj Γ).toEuclideanLin` equals `ker Γ.toEuclideanLin`. -/
theorem range_toEuclideanLin_kerProj {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) :
    LinearMap.range (kerProj Γ).toEuclideanLin = LinearMap.ker Γ.toEuclideanLin := by
  ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hv ↦ ⟨v, toEuclideanLin_kerProj_eq_self_iff.mpr hv⟩⟩
  rw [← hu, ← toEuclideanLin_mul, mul_kerProj, map_zero, LinearMap.zero_apply]

/-- Orthogonal projection `kerProj Γ` is nonexpansive in Euclidean norm. -/
theorem norm_kerProj_toEuclideanLin_le {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : ‖(kerProj Γ).toEuclideanLin v‖ ≤ ‖v‖ :=
  norm_proj_toEuclideanLin_le (isSymm_kerProj Γ) (kerProj_mul_self Γ) v

/-- Equivalence `(I - Q) Π = 0 ↔ I - Q = (I - Q) Γ† Γ` for any `p × p` matrix `Q`. -/
theorem mul_kerProj_eq_zero_iff_one_sub_eq {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) :
    (1 - Q) * kerProj Γ = 0 ↔ 1 - Q = (1 - Q) * Γ.pinv * Γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc 1 - Q = (1 - Q) * 1 - (1 - Q) * kerProj Γ := by rw [Matrix.mul_one, h, sub_zero]
      _ = (1 - Q) * Γ.pinv * Γ := by rw [← Matrix.mul_sub, one_sub_kerProj, Matrix.mul_assoc]
  · rw [show (1 - Q) * kerProj Γ = (1 - Q) * Γ.pinv * (Γ * kerProj Γ) by
      rw [← Matrix.mul_assoc, ← h], mul_kerProj, Matrix.mul_zero]

/-- Vector decomposition `v = Q v + ((I - Q) Γ†) (Γ v)` whenever `(I - Q) * kerProj Γ = 0`. -/
theorem eq_proj_add_sub_proj_pinv_of_mul_kerProj_eq_zero {m p : ℕ} {Γ : Matrix (Fin m) (Fin p) ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQker : (1 - Q) * kerProj Γ = 0)
    (v : EuclideanSpace ℝ (Fin p)) :
    v = Q.toEuclideanLin v + ((1 - Q) * Γ.pinv).toEuclideanLin (Γ.toEuclideanLin v) := by
  rw [← toEuclideanLin_mul ((1 - Q) * Γ.pinv) Γ v,
    ← (mul_kerProj_eq_zero_iff_one_sub_eq Γ Q).mp hQker, ← LinearMap.add_apply, ← map_add,
    show Q + (1 - Q) = 1 by rw [add_comm, sub_add_cancel]]
  ext i; simp

/-- Inner-product splitting bound `⟪w, v⟫ ≤ ‖Q w‖₂ ‖v‖₂ + ‖(Γ†)ᵀ (I - Q) w‖_∞ ‖Γ v‖₁` for any
symmetric matrix `Q` annihilating `kerProj Γ` on `(I - Q)`. -/
theorem inner_le_proj_norm_add_pinv_linfty_mul_l1 {m p : ℕ} {Γ : Matrix (Fin m) (Fin p) ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQs : Q.IsSymm) (hQker : (1 - Q) * kerProj Γ = 0)
    (w v : EuclideanSpace ℝ (Fin p)) :
    ⟪w, v⟫_ℝ ≤ ‖Q.toEuclideanLin w‖ * ‖v‖ +
      linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin ((1 - Q).toEuclideanLin w)) *
        EuclideanSpace.l1Norm (Γ.toEuclideanLin v) := by
  conv_lhs => rw [eq_proj_add_sub_proj_pinv_of_mul_kerProj_eq_zero hQker v]
  rw [inner_add_right]; refine add_le_add ?_ ?_
  · rw [real_inner_comm, inner_toEuclideanLin_left, hQs.eq, real_inner_comm]
    exact real_inner_le_norm (Q.toEuclideanLin w) v
  · have htr : ((1 - Q) * Γ.pinv)ᵀ = (Γ.pinv)ᵀ * (1 - Q) := by
      rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hQs.eq]
    rw [real_inner_comm, inner_toEuclideanLin_left, htr, toEuclideanLin_mul, real_inner_comm]
    exact inner_le_linftyNorm_mul_l1Norm _ (Γ.toEuclideanLin v)

/-- Kernel-projector specialization `⟪w, v⟫ ≤ ‖Π w‖₂ ‖v‖₂ + ‖(Γ†)ᵀ w‖_∞ ‖Γ v‖₁`. -/
theorem inner_le_kerProj_norm_add_pinv_linfty_mul_l1 {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (w v : EuclideanSpace ℝ (Fin p)) :
    ⟪w, v⟫_ℝ ≤ ‖(kerProj Γ).toEuclideanLin w‖ * ‖v‖ +
      linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin w) * EuclideanSpace.l1Norm (Γ.toEuclideanLin v) := by
  have h := inner_le_proj_norm_add_pinv_linfty_mul_l1 (isSymm_kerProj Γ)
    (one_sub_kerProj_mul_kerProj Γ) w v
  rwa [← toEuclideanLin_mul, pinv_transpose_mul_one_sub_kerProj] at h

/-- Nullity `n_c = dim ker Γ` of `Γ : Matrix (Fin m) (Fin p) ℝ`. -/
noncomputable def kerDim {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.ker Γ.toEuclideanLin)

theorem kerDim_def {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) :
    kerDim Γ = Module.finrank ℝ (LinearMap.ker Γ.toEuclideanLin) := by unfold kerDim; rfl

/-- The matrix rank of `kerProj Γ` equals `kerDim Γ`. -/
theorem rank_kerProj_eq_kerDim {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) :
    (kerProj Γ).rank = kerDim Γ := by
  rw [kerDim_def, ← range_toEuclideanLin_kerProj, Matrix.rank]
  let e := WithLp.linearEquiv 2 ℝ (Fin p → ℝ)
  have hrange : LinearMap.range (kerProj Γ).mulVecLin =
      Submodule.map e.toLinearMap (LinearMap.range (kerProj Γ).toEuclideanLin) := by
    ext x; simp only [LinearMap.mem_range, Submodule.mem_map]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨WithLp.toLp 2 ((kerProj Γ).mulVecLin u), ⟨WithLp.toLp 2 u, rfl⟩, hu⟩, ?_⟩
    rintro ⟨v, ⟨u, rfl⟩, rfl⟩; exact ⟨u.ofLp, rfl⟩
  rw [hrange]; exact LinearEquiv.finrank_map_eq e (LinearMap.range (kerProj Γ).toEuclideanLin)

/-- Gram Moore-Penrose identity `(Γᵀ * Γ)† = Γ† * (Γ†)ᵀ`. -/
theorem pinv_transpose_mul_self {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) :
    (Γᵀ * Γ).pinv = Γ.pinv * (Γ.pinv)ᵀ := by
  have hs1 : (Γ.pinv * Γ)ᵀ = Γ.pinv * Γ := (Matrix.isHermitian_pinv_mul Γ).eq
  have hnorm : Γᵀ * Γ * Γ.pinv = Γᵀ := Matrix.conjTranspose_mul_self_mul_pinv Γ
  have hLG : (Γᵀ * Γ) * (Γ.pinv * (Γ.pinv)ᵀ) = Γ.pinv * Γ := by
    rw [← Matrix.mul_assoc, hnorm, ← Matrix.transpose_mul, hs1]
  have hGL : (Γ.pinv * (Γ.pinv)ᵀ) * (Γᵀ * Γ) = Γ.pinv * Γ := by
    have htr := congrArg Matrix.transpose hLG
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, hs1] at htr
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hLG, ← Matrix.mul_assoc, ← hs1, ← Matrix.transpose_mul, ← Matrix.mul_assoc,
      Matrix.mul_pinv_mul_self]
  · rw [hGL, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
  · rw [hLG]; exact Matrix.isHermitian_pinv_mul Γ
  · rw [hGL]; exact Matrix.isHermitian_pinv_mul Γ

/-- Pseudoinverse factorization `Γ† = (Γᵀ * Γ)† * Γᵀ`. -/
theorem pinv_eq_pinv_transpose_mul_self_mul_transpose {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) :
    Γ.pinv = (Γᵀ * Γ).pinv * Γᵀ := by
  have hs2 : (Γ * Γ.pinv)ᵀ = Γ * Γ.pinv := (Matrix.isHermitian_mul_pinv Γ).eq
  rw [pinv_transpose_mul_self, Matrix.mul_assoc, ← Matrix.transpose_mul, hs2, ← Matrix.mul_assoc,
    Matrix.pinv_mul_self_mul_pinv]

/-- Column `j` (`s_j ∈ ℝ^p`) of the Moore-Penrose pseudoinverse `Γ†`. -/
noncomputable def pinvCol {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) (j : Fin m) :
    EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun k : Fin p ↦ Γ.pinv k j
theorem pinvCol_def {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) (j : Fin m) :
    pinvCol Γ j = WithLp.toLp 2 fun k : Fin p ↦ Γ.pinv k j := by unfold pinvCol; rfl
@[simp] theorem pinvCol_apply {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) (j : Fin m) (k : Fin p) :
    pinvCol Γ j k = Γ.pinv k j := by unfold pinvCol; rfl

/-- Coordinate `j` of `(Γ†)ᵀ v` equals `⟪s_j, v⟫`. -/
@[simp] theorem pinv_transpose_toEuclideanLin_apply {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) (j : Fin m) :
    (Γ.pinv)ᵀ.toEuclideanLin v j = ⟪pinvCol Γ j, v⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [pinvCol_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Inverse scaling factor `ρ(Γ) = max_j ‖s_j‖₂` (`0` when `m = 0`). -/
noncomputable def invScalingFactor {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) : ℝ :=
  if hm : 0 < m then Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j ↦ ‖pinvCol Γ j‖ else 0

/-- Projection-split inverse scaling factor `max_j ‖(I - Q) s_j‖₂` (`0` when `m = 0`). -/
noncomputable def projInvScalingFactor {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  if hm : 0 < m then Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    fun j ↦ ‖(1 - Q).toEuclideanLin (pinvCol Γ j)‖ else 0

theorem invScalingFactor_def {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) :
    invScalingFactor Γ = if hm : 0 < m then
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j ↦ ‖pinvCol Γ j‖ else 0 := by
  unfold invScalingFactor; rfl
theorem projInvScalingFactor_def {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) :
    projInvScalingFactor Γ Q = if hm : 0 < m then Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      fun j ↦ ‖(1 - Q).toEuclideanLin (pinvCol Γ j)‖ else 0 := by
  unfold projInvScalingFactor; rfl

/-- Every pseudoinverse column norm is bounded by `invScalingFactor Γ`. -/
theorem norm_pinvCol_le_invScalingFactor {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) (j : Fin m) :
    ‖pinvCol Γ j‖ ≤ invScalingFactor Γ := by
  have hm : 0 < m := j.pos; unfold invScalingFactor; split_ifs
  exact Finset.le_sup' (fun i : Fin m ↦ ‖pinvCol Γ i‖) (Finset.mem_univ j)

/-- Every projected pseudoinverse column norm is bounded by `projInvScalingFactor Γ Q`. -/
theorem norm_sub_proj_pinvCol_le_projInvScalingFactor {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (j : Fin m) :
    ‖(1 - Q).toEuclideanLin (pinvCol Γ j)‖ ≤ projInvScalingFactor Γ Q := by
  have hm : 0 < m := j.pos; unfold projInvScalingFactor; split_ifs
  exact Finset.le_sup' (fun i : Fin m ↦ ‖(1 - Q).toEuclideanLin (pinvCol Γ i)‖) (Finset.mem_univ j)

theorem invScalingFactor_nonneg {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) :
    0 ≤ invScalingFactor Γ := by
  by_cases hm : 0 < m
  · exact le_trans (norm_nonneg _) (norm_pinvCol_le_invScalingFactor Γ ⟨0, hm⟩)
  · simp [invScalingFactor, hm]
theorem projInvScalingFactor_nonneg {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ projInvScalingFactor Γ Q := by
  by_cases hm : 0 < m
  · exact le_trans (norm_nonneg _) (norm_sub_proj_pinvCol_le_projInvScalingFactor Γ Q ⟨0, hm⟩)
  · simp [projInvScalingFactor, hm]

/-- Upper-bound characterization of `invScalingFactor Γ` for `0 ≤ c`. -/
theorem invScalingFactor_le_iff {m p : ℕ} {Γ : Matrix (Fin m) (Fin p) ℝ} {c : ℝ} (hc : 0 ≤ c) :
    invScalingFactor Γ ≤ c ↔ ∀ j : Fin m, ‖pinvCol Γ j‖ ≤ c := by
  refine ⟨fun h j ↦ le_trans (norm_pinvCol_le_invScalingFactor Γ j) h, fun h ↦ ?_⟩
  unfold invScalingFactor; split_ifs with hm
  · exact Finset.sup'_le _ _ fun j _ ↦ h j
  · exact hc

/-- Upper-bound characterization of `projInvScalingFactor Γ Q` for `0 ≤ c`. -/
theorem projInvScalingFactor_le_iff {m p : ℕ} {Γ : Matrix (Fin m) (Fin p) ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {c : ℝ} (hc : 0 ≤ c) :
    projInvScalingFactor Γ Q ≤ c ↔ ∀ j : Fin m, ‖(1 - Q).toEuclideanLin (pinvCol Γ j)‖ ≤ c := by
  refine ⟨fun h j ↦ le_trans (norm_sub_proj_pinvCol_le_projInvScalingFactor Γ Q j) h, fun h ↦ ?_⟩
  unfold projInvScalingFactor; split_ifs with hm
  · exact Finset.sup'_le _ _ fun j _ ↦ h j
  · exact hc

@[simp] theorem kerProj_pinvCol {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) (j : Fin m) :
    (kerProj Γ).toEuclideanLin (pinvCol Γ j) = 0 := by
  ext k; have h := congrFun (congrFun (kerProj_mul_pinv Γ) k) j; rw [Matrix.mul_apply] at h
  simpa only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, pinvCol_apply, Matrix.zero_apply,
    PiLp.zero_apply] using h
theorem one_sub_kerProj_pinvCol {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) (j : Fin m) :
    (1 - kerProj Γ).toEuclideanLin (pinvCol Γ j) = pinvCol Γ j := by simp
@[simp] theorem projInvScalingFactor_kerProj {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) :
    projInvScalingFactor Γ (kerProj Γ) = invScalingFactor Γ := by
  unfold projInvScalingFactor invScalingFactor; simp only [one_sub_kerProj_pinvCol]

/-- Inverse scaling factor of the `p × p` identity matrix is `1` when `1 ≤ p`. -/
theorem invScalingFactor_one {p : ℕ} (hp : 1 ≤ p) :
    invScalingFactor (1 : Matrix (Fin p) (Fin p) ℝ) = 1 := by
  have hcol : ∀ j : Fin p, ‖pinvCol (1 : Matrix (Fin p) (Fin p) ℝ) j‖ = 1 := fun j ↦ by
    have hsq : ‖pinvCol (1 : Matrix (Fin p) (Fin p) ℝ) j‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [pinvCol, Matrix.pinv_one, Matrix.one_apply]
    nlinarith [norm_nonneg (pinvCol (1 : Matrix (Fin p) (Fin p) ℝ) j)]
  unfold invScalingFactor; split_ifs with hm
  · simp only [hcol]; exact Finset.sup'_const _ 1
  · omega

/-- Compatibility factor `k_S` of `Γ` for `S ⊆ Fin m` (`1` if `(Γ β)_S = 0` for all `β`). -/
noncomputable def compatibilityFactor {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (S : Finset (Fin m)) : ℝ :=
  @dite ℝ
    (∃ β : EuclideanSpace ℝ (Fin p), EuclideanSpace.l1Norm (vecRestrict S (Γ.toEuclideanLin β)) ≠ 0)
    (Classical.propDecidable _) (fun _ ↦ sInf { r : ℝ | ∃ β : EuclideanSpace ℝ (Fin p),
      EuclideanSpace.l1Norm (vecRestrict S (Γ.toEuclideanLin β)) ≠ 0 ∧
        r = Real.sqrt S.card * ‖β‖ /
          EuclideanSpace.l1Norm (vecRestrict S (Γ.toEuclideanLin β)) }) (fun _ ↦ 1)

theorem compatibilityFactor_eq_sInf {m p : ℕ} {Γ : Matrix (Fin m) (Fin p) ℝ} {S : Finset (Fin m)}
    (h : ∃ β : EuclideanSpace ℝ (Fin p),
      EuclideanSpace.l1Norm (vecRestrict S (Γ.toEuclideanLin β)) ≠ 0) :
    compatibilityFactor Γ S = sInf { r : ℝ | ∃ β : EuclideanSpace ℝ (Fin p),
      EuclideanSpace.l1Norm (vecRestrict S (Γ.toEuclideanLin β)) ≠ 0 ∧
        r = Real.sqrt S.card * ‖β‖ /
          EuclideanSpace.l1Norm (vecRestrict S (Γ.toEuclideanLin β)) } := by
  unfold compatibilityFactor; split_ifs with h'
  · rfl
  · exact False.elim (h' h)

private lemma exists_pos_lower_bound_compatibilitySet {m p : ℕ} {Γ : Matrix (Fin m) (Fin p) ℝ}
    {S : Finset (Fin m)}
    (h : ∃ β : EuclideanSpace ℝ (Fin p),
      EuclideanSpace.l1Norm (vecRestrict S (Γ.toEuclideanLin β)) ≠ 0) :
    ∃ c > 0, ∀ β : EuclideanSpace ℝ (Fin p),
      EuclideanSpace.l1Norm (vecRestrict S (Γ.toEuclideanLin β)) ≠ 0 →
      c ≤ Real.sqrt S.card * ‖β‖ /
        EuclideanSpace.l1Norm (vecRestrict S (Γ.toEuclideanLin β)) := by
  let L := Γ.toEuclideanLin.toContinuousLinearMap; obtain ⟨β₀, hβ₀⟩ := h
  have hLpos : 0 < ‖L‖ := by
    refine lt_of_le_of_ne (norm_nonneg L) (Ne.symm fun h0 ↦ hβ₀ ?_)
    have hle := L.le_opNorm β₀; rw [h0, zero_mul] at hle
    have hv0 : Γ.toEuclideanLin β₀ = 0 := norm_le_zero_iff.mp hle; simp [hv0]
  refine ⟨‖L‖⁻¹, inv_pos.mpr hLpos, fun β hβ ↦ ?_⟩
  rw [le_div_iff₀ (lt_of_le_of_ne (EuclideanSpace.l1Norm_nonneg _) (Ne.symm hβ))]
  calc ‖L‖⁻¹ * EuclideanSpace.l1Norm (vecRestrict S (Γ.toEuclideanLin β))
      ≤ ‖L‖⁻¹ * (Real.sqrt S.card * (‖L‖ * ‖β‖)) :=
        mul_le_mul_of_nonneg_left ((l1Norm_vecRestrict_le_sqrt_card_mul_norm S _).trans
          (mul_le_mul_of_nonneg_left (L.le_opNorm β) (Real.sqrt_nonneg _)))
          (inv_nonneg.mpr (le_of_lt hLpos))
    _ = Real.sqrt S.card * ‖β‖ := by
        rw [show ‖L‖⁻¹ * (Real.sqrt S.card * (‖L‖ * ‖β‖)) =
          Real.sqrt S.card * (‖L‖⁻¹ * ‖L‖) * ‖β‖ by ring, inv_mul_cancel₀ (ne_of_gt hLpos), mul_one]

/-- Strict positivity `0 < compatibilityFactor Γ S` for all `Γ` and `S`. -/
theorem compatibilityFactor_pos {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ) (S : Finset (Fin m)) :
    0 < compatibilityFactor Γ S := by
  by_cases h : ∃ β : EuclideanSpace ℝ (Fin p),
      EuclideanSpace.l1Norm (vecRestrict S (Γ.toEuclideanLin β)) ≠ 0
  · rw [compatibilityFactor_eq_sInf h]; obtain ⟨c, hcpos, hcle⟩ :=
      exists_pos_lower_bound_compatibilitySet h; obtain ⟨β₀, hβ₀⟩ := h
    exact lt_of_lt_of_le hcpos (le_csInf ⟨_, β₀, hβ₀, rfl⟩ fun _ ⟨β, hβ, hr⟩ ↦ hr ▸ hcle β hβ)
  · unfold compatibilityFactor; split_ifs with h'
    · exact False.elim (h h')
    · exact zero_lt_one

/-- Fundamental compatibility inequality `‖(Γ β)_S‖₁ ≤ (√|S| / k_S) ‖β‖₂`. -/
theorem l1Norm_vecRestrict_le_div_compatibilityFactor {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (S : Finset (Fin m)) (β : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace.l1Norm (vecRestrict S (Γ.toEuclideanLin β)) ≤
      Real.sqrt S.card / compatibilityFactor Γ S * ‖β‖ := by
  have hkpos := compatibilityFactor_pos Γ S
  by_cases hβ : EuclideanSpace.l1Norm (vecRestrict S (Γ.toEuclideanLin β)) = 0
  · rw [hβ]; exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hkpos)) (norm_nonneg β)
  · obtain ⟨c, _, hcle⟩ := exists_pos_lower_bound_compatibilitySet ⟨β, hβ⟩
    have hle : compatibilityFactor Γ S ≤
        Real.sqrt S.card * ‖β‖ /
          EuclideanSpace.l1Norm (vecRestrict S (Γ.toEuclideanLin β)) := by
      rw [compatibilityFactor_eq_sInf ⟨β, hβ⟩]
      exact csInf_le ⟨c, fun _ ⟨u, hu, hr⟩ ↦ hr ▸ hcle u hu⟩ ⟨β, hβ, rfl⟩
    rw [le_div_iff₀ (lt_of_le_of_ne (EuclideanSpace.l1Norm_nonneg _) (Ne.symm hβ))] at hle
    rw [div_mul_eq_mul_div, le_div_iff₀ hkpos, mul_comm]; exact hle

/-- Criterion for lower-bounding `compatibilityFactor Γ S` when `(Γ ·)_S` is nontrivial. -/
theorem le_compatibilityFactor_of_exists {m p : ℕ} {Γ : Matrix (Fin m) (Fin p) ℝ}
    {S : Finset (Fin m)}
    (h : ∃ β : EuclideanSpace ℝ (Fin p),
      EuclideanSpace.l1Norm (vecRestrict S (Γ.toEuclideanLin β)) ≠ 0) {c : ℝ}
    (hc : ∀ β : EuclideanSpace ℝ (Fin p),
      c * EuclideanSpace.l1Norm (vecRestrict S (Γ.toEuclideanLin β)) ≤ Real.sqrt S.card * ‖β‖) :
    c ≤ compatibilityFactor Γ S := by
  rw [compatibilityFactor_eq_sInf h]; obtain ⟨β₀, hβ₀⟩ := h
  exact le_csInf ⟨_, β₀, hβ₀, rfl⟩ fun _ ⟨β, hβ, hr⟩ ↦ hr ▸
    (le_div_iff₀ (lt_of_le_of_ne (EuclideanSpace.l1Norm_nonneg _) (Ne.symm hβ))).mpr (hc β)

/-- For the identity matrix `Γ = I_p`, `k_S⁻¹ ^ 2 ≤ 1`. -/
theorem inv_compatibilityFactor_one_sq_le {p : ℕ} (S : Finset (Fin p)) :
    (compatibilityFactor (1 : Matrix (Fin p) (Fin p) ℝ) S)⁻¹ ^ 2 ≤ 1 := by
  have h1le : 1 ≤ compatibilityFactor (1 : Matrix (Fin p) (Fin p) ℝ) S := by
    by_cases h : ∃ β : EuclideanSpace ℝ (Fin p),
        EuclideanSpace.l1Norm
          (vecRestrict S ((1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin β)) ≠ 0
    · refine le_compatibilityFactor_of_exists h fun β ↦ ?_
      have hid : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin β = β := by ext i; simp
      simpa [hid] using l1Norm_vecRestrict_le_sqrt_card_mul_norm S β
    · unfold compatibilityFactor; split_ifs with h'
      · exact False.elim (h h')
      · exact le_rfl
  nlinarith [inv_le_one_of_one_le₀ h1le,
    inv_nonneg.mpr (le_of_lt (compatibilityFactor_pos (1 : Matrix (Fin p) (Fin p) ℝ) S))]

/-! ### 2. Oriented Edge-Vertex Incidence Matrix & Isomorphism Invariance -/

/-- Oriented edge-vertex incidence matrix `Γ ∈ {-1, 0, 1}^{m × p}` of a simple graph `G` on `Fin p`,
with `+1` at `min(i, j)` and `-1` at `max(i, j)` for each enumerated edge `s(i, j)`. -/
def graphIncMatrix {p m : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (e : Fin m ≃ G.edgeFinset) : Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun r k ↦ Sym2.lift
    ⟨fun i j : Fin p ↦ if k = min i j then 1 else if k = max i j then -1 else 0,
      fun i j ↦ by simp only [min_comm i j, max_comm i j]⟩ (e r).1

/-- Canonical oriented incidence matrix indexed by `Fin #G.edgeFinset`. -/
noncomputable def stdGraphIncMatrix {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] :
    Matrix (Fin #G.edgeFinset) (Fin p) ℝ := graphIncMatrix G G.edgeFinset.equivFin.symm
theorem stdGraphIncMatrix_def {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] :
    stdGraphIncMatrix G = graphIncMatrix G G.edgeFinset.equivFin.symm := by
  unfold stdGraphIncMatrix; rfl
theorem graphIncMatrix_apply_of_eq_mk {p m : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (e : Fin m ≃ G.edgeFinset) {r : Fin m} {i j : Fin p} (hr : (e r).1 = s(i, j)) (k : Fin p) :
    graphIncMatrix G e r k = if k = min i j then 1 else if k = max i j then -1 else 0 := by
  simp [graphIncMatrix, hr]
private lemma sym2_min_max {α : Type*} [LinearOrder α] (i j : α) :
    s(min i j, max i j) = s(i, j) := by
  rcases le_total i j with h | h
  · simp [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap]
private lemma exists_eq_sym2 {α : Type*} (z : Sym2 α) : ∃ i j : α, z = s(i, j) := by
  induction z using Sym2.ind with | _ i j => exact ⟨i, j, rfl⟩

/-- Coordinate of `Γ β` at row `r` with `(e r).1 = s(i, j)` and `i < j` equals `β i - β j`. -/
theorem graphIncMatrix_toEuclideanLin_apply {p m : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] (e : Fin m ≃ G.edgeFinset) (β : EuclideanSpace ℝ (Fin p))
    {r : Fin m} {i j : Fin p} (hij : i < j) (hr : (e r).1 = s(i, j)) :
    (graphIncMatrix G e).toEuclideanLin β r = β i - β j := by
  have hne : i ≠ j := ne_of_lt hij
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, graphIncMatrix_apply_of_eq_mk G e hr,
    min_eq_left (le_of_lt hij), max_eq_right (le_of_lt hij)]
  have hterm : ∀ k : Fin p, (if k = i then (1 : ℝ) else if k = j then -1 else 0) * β k =
      (if k = i then β k else 0) + (if k = j then -β k else 0) := fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp [hne]
    · by_cases hkj : k = j
      · subst hkj; simp [hne.symm]
      · simp [hki, hkj]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    sub_eq_add_neg]

private lemma graphIncMatrix_row_apply_min_max {p m : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] (e : Fin m ≃ G.edgeFinset) (β : EuclideanSpace ℝ (Fin p))
    {r : Fin m} {i j : Fin p} (hr : (e r).1 = s(i, j)) :
    (graphIncMatrix G e).toEuclideanLin β r = β (min i j) - β (max i j) := by
  have hmem := (e r).2; rw [hr, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
  exact graphIncMatrix_toEuclideanLin_apply G e β (min_lt_max.mpr (G.ne_of_adj hmem))
    (hr.trans (sym2_min_max i j).symm)

/-- Edge-sum rewriting `‖Γ β‖₁ = ∑_{s(i,j) ∈ E} |β_i - β_j|` for `graphIncMatrix`. -/
theorem l1Norm_graphIncMatrix_eq_sum_edgeFinset {p m : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] (e : Fin m ≃ G.edgeFinset) (β : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace.l1Norm ((graphIncMatrix G e).toEuclideanLin β) = ∑ z ∈ G.edgeFinset,
      Sym2.lift ⟨fun i j : Fin p ↦ |β i - β j|, fun i j ↦ abs_sub_comm (β i) (β j)⟩ z := by
  let g : Sym2 (Fin p) → ℝ :=
    Sym2.lift ⟨fun i j : Fin p ↦ |β i - β j|, fun i j ↦ abs_sub_comm (β i) (β j)⟩
  rw [EuclideanSpace.l1Norm_def,
    Fintype.sum_equiv e _ (fun z : G.edgeFinset ↦ g z.1) fun r ↦ ?_]
  · rw [Finset.univ_eq_attach]; exact Finset.sum_attach G.edgeFinset g
  · obtain ⟨i, j, hr⟩ := exists_eq_sym2 (e r).1
    rw [graphIncMatrix_row_apply_min_max G e β hr, hr]; rcases le_total i j with h | h
    · simp [g, min_eq_left h, max_eq_right h]
    · simp [g, min_eq_right h, max_eq_left h, abs_sub_comm]

/-- Quadratic edge-sum rewriting `‖Γ β‖₂² = ∑_{s(i,j) ∈ E} (β_i - β_j)²` for `graphIncMatrix`. -/
theorem norm_sq_graphIncMatrix_eq_sum_edgeFinset {p m : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] (e : Fin m ≃ G.edgeFinset) (β : EuclideanSpace ℝ (Fin p)) :
    ‖(graphIncMatrix G e).toEuclideanLin β‖ ^ 2 = ∑ z ∈ G.edgeFinset,
      Sym2.lift ⟨fun i j : Fin p ↦ (β i - β j) ^ 2, fun i j ↦ by ring⟩ z := by
  let g : Sym2 (Fin p) → ℝ := Sym2.lift ⟨fun i j : Fin p ↦ (β i - β j) ^ 2, fun i j ↦ by ring⟩
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_equiv e _ (fun z : G.edgeFinset ↦ g z.1) fun r ↦ ?_]
  · rw [Finset.univ_eq_attach]; exact Finset.sum_attach G.edgeFinset g
  · obtain ⟨i, j, hr⟩ := exists_eq_sym2 (e r).1
    rw [Real.norm_eq_abs, sq_abs, graphIncMatrix_row_apply_min_max G e β hr, hr]
    rcases le_total i j with h | h
    · simp [g, min_eq_left h, max_eq_right h]
    · simp only [g, min_eq_right h, max_eq_left h, Sym2.lift_mk]; ring

/-- Factorization `Γᵀ * Γ = L` of the graph Laplacian via `graphIncMatrix`. -/
theorem transpose_mul_graphIncMatrix_eq_lapMatrix {p m : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] (e : Fin m ≃ G.edgeFinset) :
    (graphIncMatrix G e)ᵀ * graphIncMatrix G e = G.lapMatrix ℝ := by
  ext u v
  let g : Sym2 (Fin p) → ℝ := Sym2.lift ⟨fun i j : Fin p ↦
    (if u = min i j then (1 : ℝ) else if u = max i j then -1 else 0) *
      (if v = min i j then (1 : ℝ) else if v = max i j then -1 else 0),
    fun i j ↦ by simp only [min_comm i j, max_comm i j]⟩
  rw [Matrix.mul_apply, Fintype.sum_equiv e _ (fun z : G.edgeFinset ↦ g z.1) fun r ↦ ?_]
  · rw [Finset.univ_eq_attach]; by_cases huv : u = v
    · subst huv
      have hdiag : ∀ z : G.edgeFinset, g z.1 = if u ∈ z.1 then 1 else 0 := by
        rintro ⟨z, hz⟩; induction z using Sym2.ind with | _ i j =>
        have hab := ne_of_lt (min_lt_max.mpr (G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp hz)))
        have hmem : u ∈ s(i, j) ↔ u = min i j ∨ u = max i j := by
          rw [← sym2_min_max i j, Sym2.mem_iff]
        change (if u = min i j then (1 : ℝ) else if u = max i j then -1 else 0) *
          (if u = min i j then (1 : ℝ) else if u = max i j then -1 else 0) =
          if u ∈ s(i, j) then 1 else 0
        simp only [hmem]; set a := min i j; set b := max i j
        by_cases h1 : u = a
        · simp [h1]
        · by_cases h2 : u = b
          · simp [h2, hab.symm]
          · simp [h1, h2]
      simp_rw [hdiag, Finset.sum_attach G.edgeFinset (fun z ↦ if u ∈ z then (1 : ℝ) else 0),
        ← Finset.sum_filter, ← G.incidenceFinset_eq_filter u, Finset.sum_const, nsmul_eq_mul,
        mul_one, G.card_incidenceFinset_eq_degree u]
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
    · have hoff : ∀ z : G.edgeFinset, g z.1 = if z.1 = s(u, v) then -1 else 0 := by
        rintro ⟨z, hz⟩; induction z using Sym2.ind with | _ i j =>
        have hab := ne_of_lt (min_lt_max.mpr (G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp hz)))
        have hpair : s(i, j) = s(u, v) ↔
            (u = min i j ∧ v = max i j) ∨ (u = max i j ∧ v = min i j) := by
          rw [← sym2_min_max i j, eq_comm, Sym2.eq_iff]
        change (if u = min i j then (1 : ℝ) else if u = max i j then -1 else 0) *
          (if v = min i j then (1 : ℝ) else if v = max i j then -1 else 0) =
          if s(i, j) = s(u, v) then -1 else 0
        simp only [hpair]; set a := min i j; set b := max i j
        by_cases h1 : u = a
        · by_cases h2 : v = b
          · simp [h1, h2, hab.symm]
          · simp [h1, h2, show v ≠ a from fun hv ↦ huv (h1.trans hv.symm)]
        · by_cases h2 : u = b
          · by_cases h3 : v = a
            · simp [h2, h3, hab, hab.symm]
            · simp [h2, h3, hab.symm, show v ≠ b from fun hv ↦ huv (h2.trans hv.symm)]
          · simp [h1, h2]
      simp_rw [hoff, Finset.sum_attach G.edgeFinset (fun z ↦ if z = s(u, v) then (-1 : ℝ) else 0),
        Finset.sum_ite_eq', SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      by_cases hadj : G.Adj u v <;>
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, huv, hadj]
  · simp only [Matrix.transpose_apply, graphIncMatrix, Matrix.of_apply]
    exact Sym2.ind (fun _ _ ↦ rfl) (e r).1

/-- Equality of kernels `ker Γ = ker L` on `EuclideanSpace ℝ (Fin p)`. -/
theorem ker_graphIncMatrix_eq_ker_lapMatrix {p m : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] (e : Fin m ≃ G.edgeFinset) :
    LinearMap.ker (graphIncMatrix G e).toEuclideanLin =
      LinearMap.ker (G.lapMatrix ℝ).toEuclideanLin := by
  rw [← transpose_mul_graphIncMatrix_eq_lapMatrix G e]; ext v; simp only [LinearMap.mem_ker]
  refine ⟨fun h ↦ by rw [toEuclideanLin_mul, h, map_zero], fun h ↦ ?_⟩
  have h0 : ‖(graphIncMatrix G e).toEuclideanLin v‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, ← toEuclideanLin_mul, h,
      inner_zero_right]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- Nullity `kerDim (graphIncMatrix G e)` equals the connected-component count `n_c` of `G`. -/
theorem kerDim_graphIncMatrix_eq_card_connectedComponent {p m : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] (e : Fin m ≃ G.edgeFinset) :
    kerDim (graphIncMatrix G e) = Fintype.card G.ConnectedComponent := by
  classical
  rw [kerDim_def, ker_graphIncMatrix_eq_ker_lapMatrix G e,
    G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
  let eqv := WithLp.linearEquiv 2 ℝ (Fin p → ℝ)
  have hker : LinearMap.ker (G.lapMatrix ℝ).toLin' =
      Submodule.map eqv.toLinearMap (LinearMap.ker (G.lapMatrix ℝ).toEuclideanLin) := by
    ext x; simp only [LinearMap.mem_ker, Submodule.mem_map]
    refine ⟨fun hx ↦ ⟨WithLp.toLp 2 x, by ext i; exact congrFun hx i, rfl⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩; ext i; exact congrArg (fun w : EuclideanSpace ℝ (Fin p) ↦ w i) hv
  rw [hker]
  exact (LinearEquiv.finrank_map_eq eqv (LinearMap.ker (G.lapMatrix ℝ).toEuclideanLin)).symm

/-- Every simple graph on `Fin p` has at most `p ^ 2` edges (`m ≤ p²`). -/
theorem card_edgeFinset_le_sq {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] :
    #G.edgeFinset ≤ p ^ 2 := by
  refine le_trans (by simpa [Fintype.card_fin] using G.card_edgeFinset_le_card_choose_two) ?_
  rw [Nat.choose_two_right, sq]
  exact Nat.le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left p (Nat.sub_le p 1))

/-- Under an edge enumeration `e : Fin m ≃ G.edgeFinset`, `m ≤ p ^ 2`. -/
theorem edgeCount_le_sq {p m : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (e : Fin m ≃ G.edgeFinset) : m ≤ p ^ 2 := by
  have hm : m = #G.edgeFinset := by
    rw [← Fintype.card_fin m, Fintype.card_congr e, Fintype.card_coe]
  exact hm ▸ card_edgeFinset_le_sq G

/-- Moore-Penrose pseudoinverse under row sign flips `s r = ±1` and equivalences `(π, σ)`. -/
theorem pinv_diagonal_sign_mul_submatrix {m m' p p' : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (π : Fin m' ≃ Fin m) (σ : Fin p' ≃ Fin p) {s : Fin m' → ℝ}
    (hs : ∀ r : Fin m', s r = 1 ∨ s r = -1) :
    (Matrix.diagonal s * Γ.submatrix π σ).pinv = Γ.pinv.submatrix σ π * Matrix.diagonal s := by
  let D : Matrix (Fin m') (Fin m') ℝ := Matrix.diagonal s
  have hDD : D * D = 1 := by
    ext i j; rw [Matrix.diagonal_mul_diagonal]; by_cases hij : i = j
    · subst hij; rcases hs i with h | h <;> simp [h]
    · simp [hij]
  have hDH : D.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hAG : (D * Γ.submatrix π σ) * (Γ.pinv.submatrix σ π * D) =
      D * (Γ * Γ.pinv).submatrix π π * D := by
    rw [Matrix.mul_assoc D, ← Matrix.mul_assoc (Γ.submatrix π σ), Matrix.submatrix_mul_equiv,
      ← Matrix.mul_assoc]
  have hGA : (Γ.pinv.submatrix σ π * D) * (D * Γ.submatrix π σ) = (Γ.pinv * Γ).submatrix σ σ := by
    rw [Matrix.mul_assoc (Γ.pinv.submatrix σ π), ← Matrix.mul_assoc D, hDD, Matrix.one_mul,
      Matrix.submatrix_mul_equiv]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hAG, Matrix.mul_assoc (D * _), ← Matrix.mul_assoc D, hDD, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.submatrix_mul_equiv, Matrix.mul_pinv_mul_self]
  · rw [hGA, ← Matrix.mul_assoc, Matrix.submatrix_mul_equiv, Matrix.pinv_mul_self_mul_pinv]
  · rw [hAG]; have hsub := (Matrix.isHermitian_mul_pinv Γ).submatrix π
    change (D * (Γ * Γ.pinv).submatrix π π * D)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hDH.eq, hsub.eq, Matrix.mul_assoc]
  · rw [hGA]; exact (Matrix.isHermitian_pinv_mul Γ).submatrix σ

/-- Invariance of `invScalingFactor` under row sign flips `s r = ±1` and equivalences `(π, σ)`. -/
theorem invScalingFactor_diagonal_sign_mul_submatrix {m m' p p' : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (π : Fin m' ≃ Fin m) (σ : Fin p' ≃ Fin p) {s : Fin m' → ℝ}
    (hs : ∀ r : Fin m', s r = 1 ∨ s r = -1) :
    invScalingFactor (Matrix.diagonal s * Γ.submatrix π σ) = invScalingFactor Γ := by
  let Γ' := Matrix.diagonal s * Γ.submatrix π σ
  have hcol : ∀ r : Fin m', ‖pinvCol Γ' r‖ = ‖pinvCol Γ (π r)‖ := fun r ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hpinv := pinv_diagonal_sign_mul_submatrix Γ π σ hs
    have hsr : s r ^ 2 = 1 := by rcases hs r with h | h <;> simp [h]
    refine Fintype.sum_equiv σ _ _ fun k ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, pinvCol_apply, Γ', hpinv, Matrix.mul_diagonal,
      Matrix.submatrix_apply, mul_pow, hsr, mul_one]
  exact le_antisymm ((invScalingFactor_le_iff (invScalingFactor_nonneg Γ)).mpr fun r ↦
    (hcol r).trans_le (norm_pinvCol_le_invScalingFactor Γ (π r)))
    ((invScalingFactor_le_iff (invScalingFactor_nonneg Γ')).mpr fun j ↦ by
      simpa [hcol (π.symm j)] using norm_pinvCol_le_invScalingFactor Γ' (π.symm j))

private def edgeFinsetIsoEquiv {p₁ p₂ : ℕ} {G₁ : SimpleGraph (Fin p₁)} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph (Fin p₂)} [DecidableRel G₂.Adj] (φ : G₁ ≃g G₂) :
    G₁.edgeFinset ≃ G₂.edgeFinset where
  toFun z := ⟨Sym2.map φ z.1,
    SimpleGraph.mem_edgeFinset.mpr (φ.map_mem_edgeSet_iff.mpr (SimpleGraph.mem_edgeFinset.mp z.2))⟩
  invFun z := ⟨Sym2.map φ.symm z.1, SimpleGraph.mem_edgeFinset.mpr
    (φ.symm.map_mem_edgeSet_iff.mpr (SimpleGraph.mem_edgeFinset.mp z.2))⟩
  left_inv z := Subtype.ext <| by simp [Sym2.map_map]
  right_inv z := Subtype.ext <| by simp [Sym2.map_map]

/-- **Graph isomorphism invariance of `invScalingFactor`.** If `φ : G₁ ≃g G₂` is an isomorphism of
simple graphs on `Fin p₁` and `Fin p₂`, then for any edge enumerations `e₁` and `e₂`,
`invScalingFactor (graphIncMatrix G₁ e₁) = invScalingFactor (graphIncMatrix G₂ e₂)`. -/
theorem invScalingFactor_graphIncMatrix_eq_of_iso {p₁ p₂ m₁ m₂ : ℕ}
    {G₁ : SimpleGraph (Fin p₁)} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph (Fin p₂)} [DecidableRel G₂.Adj]
    (φ : G₁ ≃g G₂) (e₁ : Fin m₁ ≃ G₁.edgeFinset) (e₂ : Fin m₂ ≃ G₂.edgeFinset) :
    invScalingFactor (graphIncMatrix G₁ e₁) = invScalingFactor (graphIncMatrix G₂ e₂) := by
  let π : Fin m₁ ≃ Fin m₂ := (e₁.trans (edgeFinsetIsoEquiv φ)).trans e₂.symm
  let s : Fin m₁ → ℝ := fun r ↦
    Sym2.lift ⟨fun i j : Fin p₁ ↦ if φ (min i j) ≤ φ (max i j) then (1 : ℝ) else -1,
      fun i j ↦ by simp only [min_comm i j, max_comm i j]⟩ (e₁ r).1
  have hs : ∀ r : Fin m₁, s r = 1 ∨ s r = -1 := fun r ↦ by
    dsimp only [s]; refine Sym2.ind (fun i j ↦ ?_) (e₁ r).1; dsimp only [Sym2.lift_mk]
    split_ifs <;> simp
  have hmat : graphIncMatrix G₁ e₁ =
      Matrix.diagonal s * (graphIncMatrix G₂ e₂).submatrix π φ.toEquiv := by
    ext r k; rw [Matrix.diagonal_mul, Matrix.submatrix_apply]
    change _ = s r * graphIncMatrix G₂ e₂ (π r) (φ k)
    have hπ : (e₂ (π r)).1 = Sym2.map φ (e₁ r).1 := by simp [π, edgeFinsetIsoEquiv]
    obtain ⟨i, j, hr⟩ := exists_eq_sym2 (e₁ r).1
    have hmem := (e₁ r).2; rw [hr, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
    have hab : min i j ≠ max i j := ne_of_lt (min_lt_max.mpr (G₁.ne_of_adj hmem))
    have hπ' : (e₂ (π r)).1 = s(φ (min i j), φ (max i j)) := by
      rw [hπ, hr, ← sym2_min_max i j]; rfl
    rw [graphIncMatrix_apply_of_eq_mk G₁ e₁ hr, graphIncMatrix_apply_of_eq_mk G₂ e₂ hπ',
      show s r = if φ (min i j) ≤ φ (max i j) then 1 else -1 by simp [s, hr]]
    set a := min i j; set b := max i j
    rcases le_total (φ a) (φ b) with hle | hle
    · simp only [hle, ite_true, min_eq_left hle, max_eq_right hle, one_mul, φ.injective.eq_iff]
    · have hnot : ¬ φ a ≤ φ b := fun h ↦ hab (φ.injective (le_antisymm h hle))
      simp only [hnot, ite_false, min_eq_right hle, max_eq_left hle, φ.injective.eq_iff]
      by_cases hka : k = a
      · subst hka; simp [hab]
      · by_cases hkb : k = b <;> simp [hka, hkb, hab.symm]
  rw [hmat]; exact invScalingFactor_diagonal_sign_mul_submatrix _ π φ.toEquiv hs

@[simp] theorem invScalingFactor_graphIncMatrix_eq_stdGraphIncMatrix {p m : ℕ}
    (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (e : Fin m ≃ G.edgeFinset) :
    invScalingFactor (graphIncMatrix G e) = invScalingFactor (stdGraphIncMatrix G) :=
  invScalingFactor_graphIncMatrix_eq_of_iso SimpleGraph.Iso.refl e G.edgeFinset.equivFin.symm

/-- Transporting `H : SimpleGraph V` along `ψ : Fin p ≃ V` reindexes `lapMatrix` by `ψ`. -/
theorem lapMatrix_comap_equiv {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (ψ : Fin p ≃ V) [DecidableRel (H.comap ψ).Adj] :
    (H.comap ψ).lapMatrix ℝ = (H.lapMatrix ℝ).submatrix ψ ψ := by
  have hdeg : ∀ u : Fin p, (H.comap ψ).degree u = H.degree (ψ u) := fun u ↦ by
    rw [← (H.comap ψ).card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
    exact Fintype.card_congr ((SimpleGraph.Iso.comap ψ H).mapNeighborSet u)
  ext u v; by_cases huv : u = v
  · subst huv; simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hdeg]
  · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, huv,
      ψ.injective.ne huv]

/-- Isomorphic graphs `H₁ ≃g H₂` transported to `Fin p₁`, `Fin p₂` via `comap` share `ρ(Γ)`. -/
theorem invScalingFactor_comap_eq_of_iso {V₁ V₂ : Type*} {p₁ p₂ m₁ m₂ : ℕ}
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (φ : H₁ ≃g H₂) (ψ₁ : Fin p₁ ≃ V₁) (ψ₂ : Fin p₂ ≃ V₂)
    [DecidableRel (H₁.comap ψ₁).Adj] [DecidableRel (H₂.comap ψ₂).Adj]
    (e₁ : Fin m₁ ≃ (H₁.comap ψ₁).edgeFinset) (e₂ : Fin m₂ ≃ (H₂.comap ψ₂).edgeFinset) :
    invScalingFactor (graphIncMatrix (H₁.comap ψ₁) e₁) =
      invScalingFactor (graphIncMatrix (H₂.comap ψ₂) e₂) :=
  invScalingFactor_graphIncMatrix_eq_of_iso
    ((SimpleGraph.Iso.comap ψ₁ H₁).trans (φ.trans (SimpleGraph.Iso.comap ψ₂ H₂).symm)) e₁ e₂
end Papers.arxiv_2211_00292

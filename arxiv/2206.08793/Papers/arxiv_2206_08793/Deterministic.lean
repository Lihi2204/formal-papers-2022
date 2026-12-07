module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Youssef Diouane, Selime Gürol, Alexandre Scotto Di Perrotolo, Xavier Vasseur,
"A general error analysis for randomized low-rank approximation methods",
arXiv:2206.08793 (2022-06-17 source), https://arxiv.org/abs/2206.08793v2.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_08793.Defs

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.Projection.Gap

/-!
# Deterministic Low-Rank Approximation Error Bounds

Formalizes the deterministic subspace-projection and low-rank approximation error bounds of
Section `\label{sec:2:sub:1}` of Diouane, Gürol, Scotto di Perrotolo, and Vasseur
(`arXiv:2206.08793v2`), together with the equal-rank orthogonal-projector perturbation inequality of
Drineas–Ipsen used in Section `\label{sec:2:sub:2}`.

## Main declarations

* `Papers.arxiv_2206_08793.spectralNorm_rangeProjector_sub_eq_compl_mul` and
  `Papers.arxiv_2206_08793.spectralNorm_rangeProjector_sub_le`: Drineas–Ipsen equal-rank
  projector gap identity `‖π(W) - π(Z)‖₂ = ‖(I - π(Z)) π(W)‖₂` and bound
  `‖π(W) - π(Z)‖₂ ≤ ‖W - Z‖₂ ‖W†‖₂`.
* `Papers.arxiv_2206_08793.lemma_1`: Loewner sandwich
  `U_kᵀ (I - π(Z)) U_k ≤ S_kᵀ S_k ≤ T_kᵀ T_k`.
* `Papers.arxiv_2206_08793.thm_1_spectral`, `Papers.arxiv_2206_08793.thm_1_frob`,
  `Papers.arxiv_2206_08793.thm_1_spectral_non_sq`,
  `Papers.arxiv_2206_08793.thm_1_frob_non_sq`,
  `Papers.arxiv_2206_08793.thm_1_sharper_spectral`,
  `Papers.arxiv_2206_08793.thm_1_sharper_frob`, and
  `Papers.arxiv_2206_08793.thm_1_additive_frob`: unified squared, non-squared, and sharper
  deterministic bounds in spectral and Frobenius norms.
* `Papers.arxiv_2206_08793.thm_2` and `Papers.arxiv_2206_08793.thm_2_non_sq`: improved
  deterministic spectral-norm bound with shifted singular values `Σ̂_k`.

## Source correspondence

* `main.tex`, Section `\label{sec:2:sub:1}`:
  `\label{lem:1}`, and `\label{thm:2}` (generalizing the paper's stated bounds by
  requiring only `k ≤ m ≤ n` and `rank(U_kᵀ Z) = k`, without needing `1 ≤ k`, `p ≤ A.rank`, or
  `Z.rank = p`), plus the cited equal-rank projector gap bound `[DrineasIpsen 2019, Lemma 1.5,
  Theorem 2.2]`.

## Formalization Notes

None in Section `\label{sec:2:sub:1}`.
-/

public section

noncomputable section

open Matrix Real
open scoped BigOperators MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2206_08793

/-! ### 1. Equal-Rank Projector Gap (Drineas–Ipsen Lemma 1.5 & Theorem 2.2) -/

section ProjectorGap

private lemma mul_toEuclideanLin_eq_comp {l m n : ℕ} (M : Matrix (Fin l) (Fin m) ℝ)
    (N : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp M N) i).symm

private lemma inner_toEuclideanLin_transpose_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪M.toEuclideanLin x, y⟫ = ⟪x, Mᵀ.toEuclideanLin y⟫ := by
  have hconj : Mᵀ = Mᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- For any real matrix `M`, `(M.rangeProjector).toEuclideanLin` is the orthogonal projection onto
`LinearMap.range M.toEuclideanLin`. -/
theorem toEuclideanLin_rangeProjector {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) :
    LinearMap.toContinuousLinearMap M.rangeProjector.toEuclideanLin =
      (LinearMap.range M.toEuclideanLin).starProjection := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range M.toEuclideanLin
  have hS : ∀ x ∈ S, M.rangeProjector.toEuclideanLin x = x := by
    rintro _ ⟨y, rfl⟩
    rw [← mul_toEuclideanLin_eq_comp, Matrix.rangeProjector_mul_eq_self]
  have hP_mem : ∀ z : EuclideanSpace ℝ (Fin n), M.rangeProjector.toEuclideanLin z ∈ S := fun z ↦
    ⟨M.pinv.toEuclideanLin z, by
      rw [← mul_toEuclideanLin_eq_comp, Matrix.rangeProjector_def]⟩
  have hSorth : ∀ y ∈ Sᗮ, M.rangeProjector.toEuclideanLin y = 0 := fun y hy ↦ by
    have h0 : ⟪M.rangeProjector.toEuclideanLin y, y⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (hP_mem y) hy
    have hid : ‖M.rangeProjector.toEuclideanLin y‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose_eq,
        Matrix.transpose_rangeProjector, ← mul_toEuclideanLin_eq_comp,
        Matrix.rangeProjector_mul_self, real_inner_comm]
      exact h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hid)
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hx : S.starProjection x + Sᗮ.starProjection x = x :=
    Submodule.starProjection_add_starProjection_orthogonal x
  change M.rangeProjector.toEuclideanLin x = S.starProjection x
  conv_lhs => rw [← hx]
  rw [map_add, hS _ (S.starProjection_apply_mem x), hSorth _ (Sᗮ.starProjection_apply_mem x),
    add_zero]

/-- For any real matrix `M`, `(M.complRangeProjector).toEuclideanLin` is the orthogonal projection
onto `(LinearMap.range M.toEuclideanLin)ᗮ`. -/
theorem toEuclideanLin_complRangeProjector {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) :
    LinearMap.toContinuousLinearMap M.complRangeProjector.toEuclideanLin =
      (LinearMap.range M.toEuclideanLin)ᗮ.starProjection := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h1 := ContinuousLinearMap.ext_iff.mp (toEuclideanLin_rangeProjector M) x
  have h2 := Submodule.starProjection_orthogonal_val (K := LinearMap.range M.toEuclideanLin) x
  change M.complRangeProjector.toEuclideanLin x = _
  rw [Matrix.complRangeProjector_eq_one_sub, map_sub, LinearMap.sub_apply]
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
    ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i
  rw [hone, h2]
  exact congrArg (x - ·) h1

/-- **Drineas–Ipsen equal-rank projector gap identity**: if `W` and `Z` have the same rank, then
`‖π(W) - π(Z)‖₂ = ‖(I - π(Z)) π(W)‖₂`. -/
theorem spectralNorm_rangeProjector_sub_eq_compl_mul {n p₁ p₂ : ℕ}
    {W : Matrix (Fin n) (Fin p₁) ℝ} {Z : Matrix (Fin n) (Fin p₂) ℝ}
    (hrank : W.rank = Z.rank) :
    Matrix.spectralNorm (W.rangeProjector - Z.rangeProjector) =
      Matrix.spectralNorm (Z.complRangeProjector * W.rangeProjector) := by
  let SW := LinearMap.range W.toEuclideanLin
  let SZ := LinearMap.range Z.toEuclideanLin
  have hfin : Module.finrank ℝ SW = Module.finrank ℝ SZ := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank]
  have hgap := Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq SW SZ hfin
  rw [Submodule.projectionGap_def, Submodule.directedProjectionGap_def] at hgap
  have hsub : LinearMap.toContinuousLinearMap (W.rangeProjector - Z.rangeProjector).toEuclideanLin =
      LinearMap.toContinuousLinearMap W.rangeProjector.toEuclideanLin -
        LinearMap.toContinuousLinearMap Z.rangeProjector.toEuclideanLin :=
    ContinuousLinearMap.ext fun x ↦ by simp
  rw [Matrix.spectralNorm_def, Matrix.spectralNorm_def, hsub,
    toEuclideanLin_rangeProjector W, toEuclideanLin_rangeProjector Z, hgap]
  congr 1
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change _ = (Z.complRangeProjector * W.rangeProjector).toEuclideanLin x
  rw [mul_toEuclideanLin_eq_comp]
  have h1 := ContinuousLinearMap.ext_iff.mp (toEuclideanLin_rangeProjector W) x
  have h2 := ContinuousLinearMap.ext_iff.mp (toEuclideanLin_complRangeProjector Z)
    (W.rangeProjector.toEuclideanLin x)
  exact (h2.trans (congrArg SZᗮ.starProjection h1)).symm

/-- **Drineas–Ipsen equal-rank projector perturbation bound**: if `W` and `Z` have the same rank,
then `‖π(W) - π(Z)‖₂ ≤ ‖W - Z‖₂ * ‖W†‖₂`. -/
theorem spectralNorm_rangeProjector_sub_le {n p : ℕ} {W Z : Matrix (Fin n) (Fin p) ℝ}
    (hrank : W.rank = Z.rank) :
    Matrix.spectralNorm (W.rangeProjector - Z.rangeProjector) ≤
      Matrix.spectralNorm (W - Z) * Matrix.spectralNorm W.pinv := by
  rw [spectralNorm_rangeProjector_sub_eq_compl_mul hrank]
  have hfac : Z.complRangeProjector * W.rangeProjector =
      Z.complRangeProjector * (W - Z) * W.pinv := by
    calc Z.complRangeProjector * W.rangeProjector
        = Z.complRangeProjector * ((W - Z) + Z) * W.pinv := by
            rw [Matrix.rangeProjector_def, sub_add_cancel, Matrix.mul_assoc]
      _ = (Z.complRangeProjector * (W - Z) + Z.complRangeProjector * Z) * W.pinv := by
            rw [Matrix.mul_add]
      _ = Z.complRangeProjector * (W - Z) * W.pinv := by
            rw [Matrix.complRangeProjector_mul_eq_zero, add_zero]
  rw [hfac]
  calc Matrix.spectralNorm (Z.complRangeProjector * (W - Z) * W.pinv)
      ≤ Matrix.spectralNorm Z.complRangeProjector * Matrix.spectralNorm (W - Z) *
          Matrix.spectralNorm W.pinv := spectralNorm_mul_mul_le _ _ _
    _ ≤ 1 * Matrix.spectralNorm (W - Z) * Matrix.spectralNorm W.pinv :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (spectralNorm_complRangeProjector_le_one Z)
              (Matrix.spectralNorm_nonneg _))
            (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm (W - Z) * Matrix.spectralNorm W.pinv := by rw [one_mul]

end ProjectorGap

/-! ### 2. Lemma 1, Theorem 1, and Theorem 2 -/

section DeterministicBounds

private lemma fullRowRank_mul_pinv {k p : ℕ} {Ω : Matrix (Fin k) (Fin p) ℝ}
    (hΩ : Ω.rank = k) : Ω * Ω.pinv = 1 := by
  have hinj : Function.Injective Ω.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective Ω).mp
      ((Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card Ω).mpr
        (by simpa only [Fintype.card_fin] using hΩ))
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hu : IsUnit (Ω * Ωᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp <| by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective Ω).mpr hinj
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu]

private lemma push_through_tangent {r k : ℕ} (T : Matrix (Fin r) (Fin k) ℝ) :
    Tᵀ * (1 + T * Tᵀ)⁻¹ * T = 1 - (1 + Tᵀ * T)⁻¹ := by
  have h1 : (1 + T * Tᵀ).PosDef :=
    Matrix.PosDef.one.add_posSemidef (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose T)
  have h2 : (1 + Tᵀ * T).PosDef :=
    Matrix.PosDef.one.add_posSemidef (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self T)
  have hdet1 : IsUnit (1 + T * Tᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp h1.isUnit
  have hdet2 : IsUnit (1 + Tᵀ * T).det := (Matrix.isUnit_iff_isUnit_det _).mp h2.isUnit
  have hinter : Tᵀ * (1 + T * Tᵀ) = (1 + Tᵀ * T) * Tᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have hpush : (1 + Tᵀ * T)⁻¹ * Tᵀ = Tᵀ * (1 + T * Tᵀ)⁻¹ := by
    calc (1 + Tᵀ * T)⁻¹ * Tᵀ
        = (1 + Tᵀ * T)⁻¹ * (Tᵀ * (1 + T * Tᵀ)) * (1 + T * Tᵀ)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet1,
              Matrix.mul_one]
      _ = ((1 + Tᵀ * T)⁻¹ * (1 + Tᵀ * T)) * Tᵀ * (1 + T * Tᵀ)⁻¹ := by
            rw [hinter, ← Matrix.mul_assoc]
      _ = Tᵀ * (1 + T * Tᵀ)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hdet2, Matrix.one_mul]
  calc Tᵀ * (1 + T * Tᵀ)⁻¹ * T
      = (1 + Tᵀ * T)⁻¹ * (Tᵀ * T) := by rw [← hpush, Matrix.mul_assoc]
    _ = (1 + Tᵀ * T)⁻¹ * ((1 + Tᵀ * T) - 1) := by rw [add_sub_cancel_left]
    _ = 1 - (1 + Tᵀ * T)⁻¹ := by
          rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet2, Matrix.mul_one]

private lemma sineMatrix_transpose_mul_self {r k : ℕ} (T : Matrix (Fin r) (Fin k) ℝ) :
    (sineMatrix T)ᵀ * sineMatrix T = Tᵀ * (1 + T * Tᵀ)⁻¹ * T := by
  have hpos : (1 + T * Tᵀ).PosDef :=
    Matrix.PosDef.one.add_posSemidef (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose T)
  have hinv_psd : ((1 + T * Tᵀ)⁻¹).PosSemidef := hpos.inv.posSemidef
  have hH_herm : (CFC.sqrt (1 + T * Tᵀ)⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 + T * Tᵀ)⁻¹)).isHermitian
  have hH_symm : (CFC.sqrt (1 + T * Tᵀ)⁻¹)ᵀ = CFC.sqrt (1 + T * Tᵀ)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hH_herm.eq
  have hH_sq : CFC.sqrt (1 + T * Tᵀ)⁻¹ * CFC.sqrt (1 + T * Tᵀ)⁻¹ = (1 + T * Tᵀ)⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ hinv_psd.nonneg
  rw [sineMatrix_def, Matrix.transpose_mul, hH_symm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (CFC.sqrt (1 + T * Tᵀ)⁻¹), hH_sq, ← Matrix.mul_assoc]

/-- **Lemma 1**: if `U_kᵀ * Z` has full row rank `k` (`k ≤ m ≤ n`), then
`U_kᵀ * (I - π(Z)) * U_k ≤ S_kᵀ * S_k ≤ T_kᵀ * T_k`, where `T_k = U_⊥ᵀ * Z * (U_kᵀ * Z)†` and
`S_k = (I + T_k * T_kᵀ)^{-1/2} * T_k`. -/
theorem lemma_1 {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (Z : Matrix (Fin n) (Fin p) ℝ)
    (hOm : ((svdLeftTop D k (hkm.trans hnm))ᵀ * Z).rank = k) :
    let Ω_k := (svdLeftTop D k (hkm.trans hnm))ᵀ * Z
    let Ω_perp := (svdLeftBot D k (hkm.trans hnm))ᵀ * Z
    let T_k := tangentMatrix Ω_k Ω_perp
    let S_k := sineMatrix T_k
    (svdLeftTop D k (hkm.trans hnm))ᵀ * Z.complRangeProjector *
        svdLeftTop D k (hkm.trans hnm) ≤ S_kᵀ * S_k ∧
      S_kᵀ * S_k ≤ T_kᵀ * T_k := by
  intro Ω_k Ω_perp T_k S_k
  let U_k := svdLeftTop D k (hkm.trans hnm)
  let U_perp := svdLeftBot D k (hkm.trans hnm)
  have hOm_pinv : Ω_k * Ω_k.pinv = 1 := fullRowRank_mul_pinv hOm
  let Zbar : Matrix (Fin n) (Fin k) ℝ := Z * Ω_k.pinv
  have hU_Zbar : U_kᵀ * Zbar = 1 := by
    calc U_kᵀ * (Z * Ω_k.pinv) = (U_kᵀ * Z) * Ω_k.pinv := (Matrix.mul_assoc _ _ _).symm
      _ = 1 := hOm_pinv
  have hUp_Zbar : U_perpᵀ * Zbar = T_k := by
    change U_perpᵀ * (Z * Ω_k.pinv) = tangentMatrix Ω_k Ω_perp
    rw [tangentMatrix_def]
    exact (Matrix.mul_assoc _ _ _).symm
  have hZbar_gram : Zbarᵀ * Zbar = 1 + T_kᵀ * T_k := by
    have hId := svdLeftTop_mul_transpose_add_svdLeftBot_mul_transpose hD (hkm.trans hnm)
    calc Zbarᵀ * Zbar = Zbarᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * Zbar := by rw [Matrix.mul_one]
      _ = Zbarᵀ * (U_k * U_kᵀ + U_perp * U_perpᵀ) * Zbar := by rw [hId]
      _ = (Zbarᵀ * U_k) * (U_kᵀ * Zbar) + (Zbarᵀ * U_perp) * (U_perpᵀ * Zbar) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = (U_kᵀ * Zbar)ᵀ * (U_kᵀ * Zbar) + (U_perpᵀ * Zbar)ᵀ * (U_perpᵀ * Zbar) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = 1 + T_kᵀ * T_k := by rw [hU_Zbar, hUp_Zbar, Matrix.transpose_one, Matrix.one_mul]
  have hgram_pos : (1 + T_kᵀ * T_k).PosDef :=
    Matrix.PosDef.one.add_posSemidef (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self T_k)
  have hZbar_inj : Function.Injective Zbar.mulVec := by
    rw [← Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective,
      Matrix.conjTranspose_eq_transpose_of_trivial, hZbar_gram]
    exact hgram_pos.isUnit
  have hZbar_pinv : Zbar.pinv = (1 + T_kᵀ * T_k)⁻¹ * Zbarᵀ := by
    rw [Matrix.pinv_eq_of_mulVec_injective hZbar_inj, Matrix.conjTranspose_eq_transpose_of_trivial,
      hZbar_gram]
  have hcompl_le := Matrix.complRangeProjector_le_complRangeProjector_mul Z Ω_k.pinv
  have hconj : U_kᵀ * Z.complRangeProjector * U_k ≤ U_kᵀ * Zbar.complRangeProjector * U_k := by
    rw [Matrix.le_iff]
    have hdiff : U_kᵀ * Zbar.complRangeProjector * U_k - U_kᵀ * Z.complRangeProjector * U_k =
        U_kᴴ * (Zbar.complRangeProjector - Z.complRangeProjector) * U_k := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff]
    exact (Matrix.le_iff.mp hcompl_le).conjTranspose_mul_mul_same U_k
  have hZbar_eq : U_kᵀ * Zbar.complRangeProjector * U_k = 1 - (1 + T_kᵀ * T_k)⁻¹ := by
    have hUkUk : U_kᵀ * U_k = 1 :=
      Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_svdLeftTop hD (hkm.trans hnm))
    have hZbarT_Uk : Zbarᵀ * U_k = 1 := by
      have h := congrArg Matrix.transpose hU_Zbar
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using h
    rw [Matrix.complRangeProjector_eq_one_sub, Matrix.rangeProjector_def, hZbar_pinv,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUkUk]
    congr 1
    calc U_kᵀ * (Zbar * ((1 + T_kᵀ * T_k)⁻¹ * Zbarᵀ)) * U_k
        = (U_kᵀ * Zbar) * (1 + T_kᵀ * T_k)⁻¹ * (Zbarᵀ * U_k) := by
            simp only [Matrix.mul_assoc]
      _ = (1 + T_kᵀ * T_k)⁻¹ := by rw [hU_Zbar, hZbarT_Uk, Matrix.one_mul, Matrix.mul_one]
  have hS_eq : S_kᵀ * S_k = 1 - (1 + T_kᵀ * T_k)⁻¹ :=
    (sineMatrix_transpose_mul_self T_k).trans (push_through_tangent T_k)
  refine ⟨?_, ?_⟩
  · exact hconj.trans_eq (hZbar_eq.trans hS_eq.symm)
  · rw [sineMatrix_transpose_mul_self]
    have h1le : (1 : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) ≤ 1 + T_k * T_kᵀ := by
      rw [Matrix.le_iff, add_sub_cancel_left]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose T_k
    have hinv_le : (1 + T_k * T_kᵀ)⁻¹ ≤ 1 := by
      simpa only [inv_one] using Matrix.PosDef.one.inv_le_inv h1le
    rw [Matrix.le_iff]
    have hdiff : T_kᵀ * T_k - T_kᵀ * (1 + T_k * T_kᵀ)⁻¹ * T_k =
        T_kᴴ * (1 - (1 + T_k * T_kᵀ)⁻¹) * T_k := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one]
    rw [hdiff]
    exact (Matrix.le_iff.mp hinv_le).conjTranspose_mul_mul_same T_k

private lemma loewner_proj_svdLeftTop_mul {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {D : FullSVD n m} (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m)
    (Z : Matrix (Fin n) (Fin p) ℝ)
    (hOm : ((svdLeftTop D k (hkm.trans hnm))ᵀ * Z).rank = k)
    (M : Matrix (Fin k) (Fin k) ℝ) :
    let P := Z.complRangeProjector
    let U_k := svdLeftTop D k (hkm.trans hnm)
    let T_k := tangentMatrix (U_kᵀ * Z) ((svdLeftBot D k (hkm.trans hnm))ᵀ * Z)
    let S_k := sineMatrix T_k
    (P * U_k * M)ᵀ * (P * U_k * M) ≤ (S_k * M)ᵀ * (S_k * M) ∧
      (S_k * M)ᵀ * (S_k * M) ≤ (T_k * M)ᵀ * (T_k * M) := by
  intro P U_k T_k S_k
  obtain ⟨h1, h2⟩ := lemma_1 hD hnm hkm Z hOm
  have hP_gram : Pᵀ * P = P := by
    rw [Matrix.transpose_complRangeProjector, Matrix.complRangeProjector_mul_self]
  have hgram_eq : (P * U_k * M)ᵀ * (P * U_k * M) = Mᵀ * (U_kᵀ * P * U_k) * M := by
    calc (P * U_k * M)ᵀ * (P * U_k * M)
        = Mᵀ * U_kᵀ * (Pᵀ * P) * U_k * M := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Mᵀ * (U_kᵀ * P * U_k) * M := by
            rw [hP_gram]; simp only [Matrix.mul_assoc]
  have hS_eq : (S_k * M)ᵀ * (S_k * M) = Mᵀ * (S_kᵀ * S_k) * M := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hT_eq : (T_k * M)ᵀ * (T_k * M) = Mᵀ * (T_kᵀ * T_k) * M := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hgram_eq, hS_eq, Matrix.le_iff]
    have hdiff : Mᵀ * (S_kᵀ * S_k) * M - Mᵀ * (U_kᵀ * P * U_k) * M =
        Mᴴ * (S_kᵀ * S_k - U_kᵀ * P * U_k) * M := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff]
    exact (Matrix.le_iff.mp h1).conjTranspose_mul_mul_same M
  · rw [hS_eq, hT_eq, Matrix.le_iff]
    have hdiff : Mᵀ * (T_kᵀ * T_k) * M - Mᵀ * (S_kᵀ * S_k) * M =
        Mᴴ * (T_kᵀ * T_k - S_kᵀ * S_k) * M := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff]
    exact (Matrix.le_iff.mp h2).conjTranspose_mul_mul_same M

/-- Spectral norm chain for `P * U_k * M` from Lemma 1:
`‖(I - π(Z)) U_k M‖₂ ≤ ‖S_k M‖₂ ≤ ‖T_k M‖₂` and
`‖(I - π(Z)) U_k M‖₂ ≤ min (‖S_k‖₂ * ‖M‖₂) ‖T_k M‖₂`. -/
theorem spectralNorm_complRangeProjector_svdLeftTop_mul_le {n m p k : ℕ}
    {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m} (hD : D.IsFullSVD A) (hnm : m ≤ n)
    (hkm : k ≤ m) (Z : Matrix (Fin n) (Fin p) ℝ)
    (hOm : ((svdLeftTop D k (hkm.trans hnm))ᵀ * Z).rank = k)
    (M : Matrix (Fin k) (Fin k) ℝ) :
    let P := Z.complRangeProjector
    let U_k := svdLeftTop D k (hkm.trans hnm)
    let T_k := tangentMatrix (U_kᵀ * Z) ((svdLeftBot D k (hkm.trans hnm))ᵀ * Z)
    let S_k := sineMatrix T_k
    Matrix.spectralNorm (P * U_k * M) ≤ Matrix.spectralNorm (S_k * M) ∧
      Matrix.spectralNorm (S_k * M) ≤ Matrix.spectralNorm (T_k * M) ∧
      Matrix.spectralNorm (P * U_k * M) ≤
        min (Matrix.spectralNorm S_k * Matrix.spectralNorm M) (Matrix.spectralNorm (T_k * M)) := by
  intro P U_k T_k S_k
  obtain ⟨h1, h2⟩ := loewner_proj_svdLeftTop_mul hD hnm hkm Z hOm M
  have hPS := spectralNorm_le_of_transpose_mul_self_le h1
  have hST := spectralNorm_le_of_transpose_mul_self_le h2
  refine ⟨hPS, hST, le_min (hPS.trans (Matrix.spectralNorm_mul_le S_k M)) (hPS.trans hST)⟩

/-- Frobenius norm chain for `P * U_k * M` from Lemma 1:
`‖(I - π(Z)) U_k M‖_F ≤ ‖S_k M‖_F ≤ ‖T_k M‖_F` and
`‖(I - π(Z)) U_k M‖_F ≤ min (‖S_k‖_F * ‖M‖₂) ‖T_k M‖_F`. -/
theorem frobNorm_complRangeProjector_svdLeftTop_mul_le {n m p k : ℕ}
    {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m} (hD : D.IsFullSVD A) (hnm : m ≤ n)
    (hkm : k ≤ m) (Z : Matrix (Fin n) (Fin p) ℝ)
    (hOm : ((svdLeftTop D k (hkm.trans hnm))ᵀ * Z).rank = k)
    (M : Matrix (Fin k) (Fin k) ℝ) :
    let P := Z.complRangeProjector
    let U_k := svdLeftTop D k (hkm.trans hnm)
    let T_k := tangentMatrix (U_kᵀ * Z) ((svdLeftBot D k (hkm.trans hnm))ᵀ * Z)
    let S_k := sineMatrix T_k
    frobNorm (P * U_k * M) ≤ frobNorm (S_k * M) ∧
      frobNorm (S_k * M) ≤ frobNorm (T_k * M) ∧
      frobNorm (P * U_k * M) ≤
        min (frobNorm S_k * Matrix.spectralNorm M) (frobNorm (T_k * M)) := by
  intro P U_k T_k S_k
  obtain ⟨h1, h2⟩ := loewner_proj_svdLeftTop_mul hD hnm hkm Z hOm M
  have hPS := frobNorm_le_of_transpose_mul_self_le h1
  have hST := frobNorm_le_of_transpose_mul_self_le h2
  refine ⟨hPS, hST, le_min (hPS.trans (frobNorm_mul_le_mul_spectralNorm S_k M)) (hPS.trans hST)⟩

private lemma spectralNorm_complRangeProjector_svdTrunc_eq {n m p k : ℕ}
    {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m} (hD : D.IsFullSVD A) (hkm : k ≤ m)
    (hnm : m ≤ n) (Z : Matrix (Fin n) (Fin p) ℝ) :
    Matrix.spectralNorm (Z.complRangeProjector * svdTrunc D k hkm hnm) =
      Matrix.spectralNorm (Z.complRangeProjector * svdLeftTop D k (hkm.trans hnm) *
        svdSigmaTop D k (le_min (hkm.trans hnm) hkm)) := by
  rw [svdTrunc_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    (isOrthonormalCols_svdRightTop hD hkm).spectralNorm_mul_transpose_right]

private lemma frobNorm_complRangeProjector_svdTrunc_eq {n m p k : ℕ}
    {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m} (hD : D.IsFullSVD A) (hkm : k ≤ m)
    (hnm : m ≤ n) (Z : Matrix (Fin n) (Fin p) ℝ) :
    frobNorm (Z.complRangeProjector * svdTrunc D k hkm hnm) =
      frobNorm (Z.complRangeProjector * svdLeftTop D k (hkm.trans hnm) *
        svdSigmaTop D k (le_min (hkm.trans hnm) hkm)) := by
  rw [svdTrunc_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    isOrthonormalCols_frobNorm_mul_transpose_right (isOrthonormalCols_svdRightTop hD hkm)]

private lemma non_sq_sub_le_of_sq_sub_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 2 - b ^ 2 ≤ c ^ 2) : a - b ≤ c := by
  have hsq : a ^ 2 ≤ (b + c) ^ 2 := by nlinarith [mul_nonneg hb hc]
  have hle : a ≤ b + c := (sq_le_sq₀ ha (add_nonneg hb hc)).mp hsq
  linarith

/-- **Theorem 1 (spectral norm)**:
`‖(I - π(Z)) A‖₂² - ‖(I - π(Z)) A_⊥‖₂² ≤ ‖(I - π(Z)) A_k‖₂² ≤ min (‖S_k‖₂² ‖Σ_k‖₂², ‖T_k Σ_k‖₂²)`.
-/
theorem thm_1_spectral {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (Z : Matrix (Fin n) (Fin p) ℝ)
    (hOm : ((svdLeftTop D k (hkm.trans hnm))ᵀ * Z).rank = k) :
    let P := Z.complRangeProjector
    let U_k := svdLeftTop D k (hkm.trans hnm)
    let Sig_k := svdSigmaTop D k (le_min (hkm.trans hnm) hkm)
    let T_k := tangentMatrix (U_kᵀ * Z) ((svdLeftBot D k (hkm.trans hnm))ᵀ * Z)
    let S_k := sineMatrix T_k
    let A_k := svdTrunc D k hkm hnm
    let A_perp := svdResidual D k hkm hnm
    Matrix.spectralNorm (P * A) ^ 2 - Matrix.spectralNorm (P * A_perp) ^ 2 ≤
        Matrix.spectralNorm (P * A_k) ^ 2 ∧
      Matrix.spectralNorm (P * A_k) ^ 2 ≤
        min (Matrix.spectralNorm S_k ^ 2 * Matrix.spectralNorm Sig_k ^ 2)
          (Matrix.spectralNorm (T_k * Sig_k) ^ 2) := by
  intro P U_k Sig_k T_k S_k A_k A_perp
  have hP_symm : Pᵀ = P := Matrix.transpose_complRangeProjector Z
  have hAA : A * Aᵀ = A_k * A_kᵀ + A_perp * A_perpᵀ :=
    mul_transpose_eq_svdTrunc_add_svdResidual hD hkm hnm
  have hsq_le : Matrix.spectralNorm (P * A) ^ 2 ≤
      Matrix.spectralNorm (P * A_k) ^ 2 + Matrix.spectralNorm (P * A_perp) ^ 2 := by
    calc Matrix.spectralNorm (P * A) ^ 2
        = Matrix.spectralNorm ((P * A) * (P * A)ᵀ) :=
            (Matrix.spectralNorm_mul_transpose_self _).symm
      _ = Matrix.spectralNorm (P * (A * Aᵀ) * P) := by
            rw [Matrix.transpose_mul, hP_symm]; simp only [Matrix.mul_assoc]
      _ = Matrix.spectralNorm (P * A_k * A_kᵀ * P + P * A_perp * A_perpᵀ * P) := by
            rw [hAA, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ ≤ Matrix.spectralNorm (P * A_k * A_kᵀ * P) +
            Matrix.spectralNorm (P * A_perp * A_perpᵀ * P) := Matrix.spectralNorm_add_le _ _
      _ = Matrix.spectralNorm ((P * A_k) * (P * A_k)ᵀ) +
            Matrix.spectralNorm ((P * A_perp) * (P * A_perp)ᵀ) := by
            simp only [Matrix.transpose_mul, hP_symm, Matrix.mul_assoc]
      _ = Matrix.spectralNorm (P * A_k) ^ 2 + Matrix.spectralNorm (P * A_perp) ^ 2 := by
            rw [Matrix.spectralNorm_mul_transpose_self, Matrix.spectralNorm_mul_transpose_self]
  have hchain := (spectralNorm_complRangeProjector_svdLeftTop_mul_le hD hnm hkm Z hOm Sig_k).2.2
  rw [← spectralNorm_complRangeProjector_svdTrunc_eq hD hkm hnm Z] at hchain
  have hbound : Matrix.spectralNorm (P * A_k) ^ 2 ≤
      min (Matrix.spectralNorm S_k ^ 2 * Matrix.spectralNorm Sig_k ^ 2)
        (Matrix.spectralNorm (T_k * Sig_k) ^ 2) := by
    refine le_min ?_ ?_
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _)
        (hchain.trans (min_le_left _ _)) 2
    · exact pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _)
        (hchain.trans (min_le_right _ _)) 2
  exact ⟨sub_le_iff_le_add.mpr hsq_le, hbound⟩

/-- **Theorem 1 (Frobenius norm)**:
`‖(I - π(Z)) A‖_F² - ‖(I - π(Z)) A_⊥‖_F² = ‖(I - π(Z)) A_k‖_F² ≤`
`min (‖S_k‖_F² ‖Σ_k‖₂², ‖T_k Σ_k‖_F²)`. -/
theorem thm_1_frob {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (Z : Matrix (Fin n) (Fin p) ℝ)
    (hOm : ((svdLeftTop D k (hkm.trans hnm))ᵀ * Z).rank = k) :
    let U_k := svdLeftTop D k (hkm.trans hnm)
    let Sig_k := svdSigmaTop D k (le_min (hkm.trans hnm) hkm)
    let T_k := tangentMatrix (U_kᵀ * Z) ((svdLeftBot D k (hkm.trans hnm))ᵀ * Z)
    let S_k := sineMatrix T_k
    frobNorm (Z.complRangeProjector * A) ^ 2 -
        frobNorm (Z.complRangeProjector * svdResidual D k hkm hnm) ^ 2 =
        frobNorm (Z.complRangeProjector * svdTrunc D k hkm hnm) ^ 2 ∧
      frobNorm (Z.complRangeProjector * svdTrunc D k hkm hnm) ^ 2 ≤
        min (frobNorm S_k ^ 2 * Matrix.spectralNorm Sig_k ^ 2) (frobNorm (T_k * Sig_k) ^ 2) := by
  intro U_k Sig_k T_k S_k
  set P := Z.complRangeProjector
  set A_k := svdTrunc D k hkm hnm
  set A_perp := svdResidual D k hkm hnm
  have hP_symm : Pᵀ = P := Matrix.transpose_complRangeProjector Z
  have hAA : A * Aᵀ = A_k * A_kᵀ + A_perp * A_perpᵀ :=
    mul_transpose_eq_svdTrunc_add_svdResidual hD hkm hnm
  have hsq_eq : frobNorm (P * A) ^ 2 = frobNorm (P * A_k) ^ 2 + frobNorm (P * A_perp) ^ 2 := by
    calc frobNorm (P * A) ^ 2
        = ((P * A) * (P * A)ᵀ).trace := frobNorm_sq_eq_trace_mul_transpose _
      _ = (P * (A * Aᵀ) * P).trace := by
            rw [Matrix.transpose_mul, hP_symm]; simp only [Matrix.mul_assoc]
      _ = (P * A_k * A_kᵀ * P + P * A_perp * A_perpᵀ * P).trace := by
            rw [hAA, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = (P * A_k * A_kᵀ * P).trace + (P * A_perp * A_perpᵀ * P).trace := Matrix.trace_add _ _
      _ = ((P * A_k) * (P * A_k)ᵀ).trace + ((P * A_perp) * (P * A_perp)ᵀ).trace := by
            simp only [Matrix.transpose_mul, hP_symm, Matrix.mul_assoc]
      _ = frobNorm (P * A_k) ^ 2 + frobNorm (P * A_perp) ^ 2 := by
            rw [frobNorm_sq_eq_trace_mul_transpose, frobNorm_sq_eq_trace_mul_transpose]
  have hchain := (frobNorm_complRangeProjector_svdLeftTop_mul_le hD hnm hkm Z hOm Sig_k).2.2
  rw [← frobNorm_complRangeProjector_svdTrunc_eq hD hkm hnm Z] at hchain
  have hbound : frobNorm (P * A_k) ^ 2 ≤
      min (frobNorm S_k ^ 2 * Matrix.spectralNorm Sig_k ^ 2) (frobNorm (T_k * Sig_k) ^ 2) := by
    refine le_min ?_ ?_
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (frobNorm_nonneg _) (hchain.trans (min_le_left _ _)) 2
    · exact pow_le_pow_left₀ (frobNorm_nonneg _) (hchain.trans (min_le_right _ _)) 2
  exact ⟨by linarith, hbound⟩

/-- Sharper intermediate deterministic bound (Remark after Theorem 1) in spectral norm:
`‖(I - π(Z)) A‖₂² - ‖(I - π(Z)) A_⊥‖₂² ≤ ‖S_k Σ_k‖₂² ≤ ‖T_k Σ_k‖₂²`. -/
theorem thm_1_sharper_spectral {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (Z : Matrix (Fin n) (Fin p) ℝ)
    (hOm : ((svdLeftTop D k (hkm.trans hnm))ᵀ * Z).rank = k) :
    let U_k := svdLeftTop D k (hkm.trans hnm)
    let Sig_k := svdSigmaTop D k (le_min (hkm.trans hnm) hkm)
    let T_k := tangentMatrix (U_kᵀ * Z) ((svdLeftBot D k (hkm.trans hnm))ᵀ * Z)
    let S_k := sineMatrix T_k
    Matrix.spectralNorm (Z.complRangeProjector * A) ^ 2 -
        Matrix.spectralNorm (Z.complRangeProjector * svdResidual D k hkm hnm) ^ 2 ≤
        Matrix.spectralNorm (S_k * Sig_k) ^ 2 ∧
      Matrix.spectralNorm (S_k * Sig_k) ^ 2 ≤ Matrix.spectralNorm (T_k * Sig_k) ^ 2 := by
  intro U_k Sig_k T_k S_k
  have h1 := (thm_1_spectral hD hnm hkm Z hOm).1
  have hc := spectralNorm_complRangeProjector_svdLeftTop_mul_le hD hnm hkm Z hOm Sig_k
  dsimp only at h1 hc
  rw [← spectralNorm_complRangeProjector_svdTrunc_eq hD hkm hnm Z] at hc
  refine ⟨h1.trans ?_, ?_⟩
  · exact pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hc.1 2
  · exact pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hc.2.1 2

/-- Sharper intermediate deterministic bound (Remark after Theorem 1) in Frobenius norm:
`‖(I - π(Z)) A‖_F² - ‖(I - π(Z)) A_⊥‖_F² ≤ ‖S_k Σ_k‖_F² ≤ ‖T_k Σ_k‖_F²`. -/
theorem thm_1_sharper_frob {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (Z : Matrix (Fin n) (Fin p) ℝ)
    (hOm : ((svdLeftTop D k (hkm.trans hnm))ᵀ * Z).rank = k) :
    let U_k := svdLeftTop D k (hkm.trans hnm)
    let Sig_k := svdSigmaTop D k (le_min (hkm.trans hnm) hkm)
    let T_k := tangentMatrix (U_kᵀ * Z) ((svdLeftBot D k (hkm.trans hnm))ᵀ * Z)
    let S_k := sineMatrix T_k
    frobNorm (Z.complRangeProjector * A) ^ 2 -
        frobNorm (Z.complRangeProjector * svdResidual D k hkm hnm) ^ 2 ≤
        frobNorm (S_k * Sig_k) ^ 2 ∧
      frobNorm (S_k * Sig_k) ^ 2 ≤ frobNorm (T_k * Sig_k) ^ 2 := by
  intro U_k Sig_k T_k S_k
  have h1 := (thm_1_frob hD hnm hkm Z hOm).1
  have hc := frobNorm_complRangeProjector_svdLeftTop_mul_le hD hnm hkm Z hOm Sig_k
  dsimp only at h1 hc
  rw [← frobNorm_complRangeProjector_svdTrunc_eq hD hkm hnm Z] at hc
  refine ⟨h1.symm ▸ ?_, ?_⟩
  · exact pow_le_pow_left₀ (frobNorm_nonneg _) hc.1 2
  · exact pow_le_pow_left₀ (frobNorm_nonneg _) hc.2.1 2

/-- Non-squared deterministic bound (spectral norm):
`‖(I - π(Z)) A‖₂ - ‖(I - π(Z)) A_⊥‖₂ ≤ ‖(I - π(Z)) A_k‖₂ ≤ min (‖S_k‖₂ ‖Σ_k‖₂, ‖T_k Σ_k‖₂)`. -/
theorem thm_1_spectral_non_sq {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (Z : Matrix (Fin n) (Fin p) ℝ)
    (hOm : ((svdLeftTop D k (hkm.trans hnm))ᵀ * Z).rank = k) :
    let U_k := svdLeftTop D k (hkm.trans hnm)
    let Sig_k := svdSigmaTop D k (le_min (hkm.trans hnm) hkm)
    let T_k := tangentMatrix (U_kᵀ * Z) ((svdLeftBot D k (hkm.trans hnm))ᵀ * Z)
    let S_k := sineMatrix T_k
    Matrix.spectralNorm (Z.complRangeProjector * A) -
        Matrix.spectralNorm (Z.complRangeProjector * svdResidual D k hkm hnm) ≤
        Matrix.spectralNorm (Z.complRangeProjector * svdTrunc D k hkm hnm) ∧
      Matrix.spectralNorm (Z.complRangeProjector * svdTrunc D k hkm hnm) ≤
        min (Matrix.spectralNorm S_k * Matrix.spectralNorm Sig_k)
          (Matrix.spectralNorm (T_k * Sig_k)) := by
  intro U_k Sig_k T_k S_k
  have h1 := (thm_1_spectral hD hnm hkm Z hOm).1
  have h2 := (spectralNorm_complRangeProjector_svdLeftTop_mul_le hD hnm hkm Z hOm Sig_k).2.2
  rw [← spectralNorm_complRangeProjector_svdTrunc_eq hD hkm hnm Z] at h2
  exact ⟨non_sq_sub_le_of_sq_sub_le (Matrix.spectralNorm_nonneg _)
    (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _) h1, h2⟩

/-- Non-squared deterministic bound (Frobenius norm):
`‖(I - π(Z)) A‖_F - ‖(I - π(Z)) A_⊥‖_F ≤ ‖(I - π(Z)) A_k‖_F ≤ min (‖S_k‖_F ‖Σ_k‖₂, ‖T_k Σ_k‖_F)`.
-/
theorem thm_1_frob_non_sq {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (Z : Matrix (Fin n) (Fin p) ℝ)
    (hOm : ((svdLeftTop D k (hkm.trans hnm))ᵀ * Z).rank = k) :
    let U_k := svdLeftTop D k (hkm.trans hnm)
    let Sig_k := svdSigmaTop D k (le_min (hkm.trans hnm) hkm)
    let T_k := tangentMatrix (U_kᵀ * Z) ((svdLeftBot D k (hkm.trans hnm))ᵀ * Z)
    let S_k := sineMatrix T_k
    frobNorm (Z.complRangeProjector * A) -
        frobNorm (Z.complRangeProjector * svdResidual D k hkm hnm) ≤
        frobNorm (Z.complRangeProjector * svdTrunc D k hkm hnm) ∧
      frobNorm (Z.complRangeProjector * svdTrunc D k hkm hnm) ≤
        min (frobNorm S_k * Matrix.spectralNorm Sig_k) (frobNorm (T_k * Sig_k)) := by
  intro U_k Sig_k T_k S_k
  have h1 := (thm_1_frob hD hnm hkm Z hOm).1
  have h2 := (frobNorm_complRangeProjector_svdLeftTop_mul_le hD hnm hkm Z hOm Sig_k).2.2
  rw [← frobNorm_complRangeProjector_svdTrunc_eq hD hkm hnm Z] at h2
  exact ⟨non_sq_sub_le_of_sq_sub_le (frobNorm_nonneg _) (frobNorm_nonneg _) (frobNorm_nonneg _)
    h1.le, h2⟩

/-- Additive Drineas–Ipsen form in Frobenius norm (Remark 3 after Theorem 1):
`‖(I - π(Z)) A‖_F ≤ ‖A_⊥‖_F + min (‖S_k‖_F ‖Σ_k‖₂, ‖T_k Σ_k‖_F)`. -/
theorem thm_1_additive_frob {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (Z : Matrix (Fin n) (Fin p) ℝ)
    (hOm : ((svdLeftTop D k (hkm.trans hnm))ᵀ * Z).rank = k) :
    let U_k := svdLeftTop D k (hkm.trans hnm)
    let Sig_k := svdSigmaTop D k (le_min (hkm.trans hnm) hkm)
    let T_k := tangentMatrix (U_kᵀ * Z) ((svdLeftBot D k (hkm.trans hnm))ᵀ * Z)
    let S_k := sineMatrix T_k
    frobNorm (Z.complRangeProjector * A) ≤ frobNorm (svdResidual D k hkm hnm) +
      min (frobNorm S_k * Matrix.spectralNorm Sig_k) (frobNorm (T_k * Sig_k)) := by
  obtain ⟨hsub, hmin⟩ := thm_1_frob_non_sq hD hnm hkm Z hOm
  have hperp := frobNorm_complRangeProjector_mul_le Z (svdResidual D k hkm hnm)
  linarith

private lemma svd_mul_transpose_le_svdSigmaHat {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {D : FullSVD n m} (hD : D.IsFullSVD A) (hkm : k ≤ m) (hnm : m ≤ n) :
    A * Aᵀ ≤ svdLeftTop D k (hkm.trans hnm) *
      (svdSigmaHat D k (le_min (hkm.trans hnm) hkm) *
        svdSigmaHat D k (le_min (hkm.trans hnm) hkm)) *
      (svdLeftTop D k (hkm.trans hnm))ᵀ + A.singularValue k ^ 2 • 1 := by
  let U_k := svdLeftTop D k (hkm.trans hnm)
  let U_perp := svdLeftBot D k (hkm.trans hnm)
  let Sig_k := svdSigmaTop D k (le_min (hkm.trans hnm) hkm)
  let SigHat_k := svdSigmaHat D k (le_min (hkm.trans hnm) hkm)
  let σ_next := A.singularValue k
  have hUp_orth : U_perpᵀ * U_perp = 1 :=
    Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_svdLeftBot hD (hkm.trans hnm))
  have hVk_orth : (svdRightTop D k hkm)ᵀ * svdRightTop D k hkm = 1 :=
    Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_svdRightTop hD hkm)
  have hAk_gram : svdTrunc D k hkm hnm * (svdTrunc D k hkm hnm)ᵀ =
      U_k * (Sig_k * Sig_k) * U_kᵀ := by
    have hSig_symm : Sig_kᵀ = Sig_k := by
      rw [show Sig_k = svdSigmaTop D k (le_min (hkm.trans hnm) hkm) from rfl,
        svdSigmaTop_def, Matrix.diagonal_transpose]
    rw [svdTrunc_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc (U_k * Sig_k * (svdRightTop D k hkm)ᵀ) * (svdRightTop D k hkm * (Sig_kᵀ * U_kᵀ))
        = U_k * Sig_k * ((svdRightTop D k hkm)ᵀ * svdRightTop D k hkm) * Sig_k * U_kᵀ := by
            rw [hSig_symm]; simp only [Matrix.mul_assoc]
      _ = U_k * (Sig_k * Sig_k) * U_kᵀ := by
            rw [hVk_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  let P_perp := U_perp * U_perpᵀ
  have hP_symm : P_perpᵀ = P_perp := by
    dsimp [P_perp]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hP_sq : P_perp * P_perp = P_perp := by
    dsimp [P_perp]
    calc (U_perp * U_perpᵀ) * (U_perp * U_perpᵀ)
        = U_perp * (U_perpᵀ * U_perp) * U_perpᵀ := by simp only [Matrix.mul_assoc]
      _ = U_perp * U_perpᵀ := by rw [hUp_orth, Matrix.mul_one]
  have hAperp_proj : P_perp * svdResidual D k hkm hnm = svdResidual D k hkm hnm := by
    dsimp [P_perp]; rw [svdResidual_def]
    calc (U_perp * U_perpᵀ) * (U_perp * svdSigmaBot D k (hkm.trans hnm) hkm *
          (svdRightBot D k hkm)ᵀ)
        = U_perp * (U_perpᵀ * U_perp) * svdSigmaBot D k (hkm.trans hnm) hkm *
            (svdRightBot D k hkm)ᵀ := by simp only [Matrix.mul_assoc]
      _ = U_perp * svdSigmaBot D k (hkm.trans hnm) hkm * (svdRightBot D k hkm)ᵀ := by
            rw [hUp_orth, Matrix.mul_one]
  have hAperp_psd : (σ_next ^ 2 • P_perp -
      svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ).PosSemidef := by
    have hres_psd : (σ_next ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) -
        svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ).PosSemidef :=
      Matrix.le_iff.mp (svdResidual_mul_transpose_le hD hkm hnm)
    have hconj_psd := hres_psd.conjTranspose_mul_mul_same P_perp
    have htr_eq : P_perpᴴ = P_perp := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hP_symm]
    have hdiff : P_perpᴴ * (σ_next ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) -
          svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ) * P_perp =
        σ_next ^ 2 • P_perp - svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ := by
      rw [htr_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hP_sq]
      congr 1
      calc P_perp * (svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ) * P_perp
          = (P_perp * svdResidual D k hkm hnm) * (P_perp * svdResidual D k hkm hnm)ᵀ := by
              rw [Matrix.transpose_mul, hP_symm]; simp only [Matrix.mul_assoc]
        _ = svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ := by rw [hAperp_proj]
    rwa [hdiff] at hconj_psd
  have hAA := mul_transpose_eq_svdTrunc_add_svdResidual hD hkm hnm
  have hId := svdLeftTop_mul_transpose_add_svdLeftBot_mul_transpose hD (hkm.trans hnm)
  have hhat : SigHat_k * SigHat_k = Sig_k * Sig_k - σ_next ^ 2 • 1 :=
    svdSigmaHat_mul_self hD hkm hnm
  have hrhs_eq : U_k * (Sig_k * Sig_k) * U_kᵀ + σ_next ^ 2 • P_perp =
      U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • 1 := by
    have h1 : U_k * (Sig_k * Sig_k) * U_kᵀ =
        U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • (U_k * U_kᵀ) := by
      calc U_k * (Sig_k * Sig_k) * U_kᵀ
          = U_k * (SigHat_k * SigHat_k + σ_next ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ)) * U_kᵀ := by
              rw [hhat, sub_add_cancel]
        _ = U_k * (SigHat_k * SigHat_k) * U_kᵀ +
              U_k * (σ_next ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ)) * U_kᵀ := by
              rw [Matrix.mul_add, Matrix.add_mul]
        _ = U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • (U_k * U_kᵀ) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    calc U_k * (Sig_k * Sig_k) * U_kᵀ + σ_next ^ 2 • P_perp
        = U_k * (SigHat_k * SigHat_k) * U_kᵀ +
            (σ_next ^ 2 • (U_k * U_kᵀ) + σ_next ^ 2 • P_perp) := by rw [h1, add_assoc]
      _ = U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • (U_k * U_kᵀ + P_perp) := by
            rw [← smul_add]
      _ = U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • 1 := by rw [hId]
  have hdiff_mat : (U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • 1) - A * Aᵀ =
      σ_next ^ 2 • P_perp - svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ := by
    rw [← hrhs_eq, hAA, hAk_gram, add_sub_add_left_eq_sub]
  rw [Matrix.le_iff]
  change ((U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • 1) - A * Aᵀ).PosSemidef
  rw [hdiff_mat]
  exact hAperp_psd

/-- **Theorem 2** (`\label{thm:2}`, improved deterministic spectral-norm bound):
`‖(I - π(Z)) A‖₂² - ‖A_⊥‖₂² ≤ min (‖S_k‖₂² ‖Σ̂_k‖₂², ‖T_k Σ̂_k‖₂²)`. -/
theorem thm_2 {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (Z : Matrix (Fin n) (Fin p) ℝ)
    (hOm : ((svdLeftTop D k (hkm.trans hnm))ᵀ * Z).rank = k) :
    let P := Z.complRangeProjector
    let U_k := svdLeftTop D k (hkm.trans hnm)
    let SigHat_k := svdSigmaHat D k (le_min (hkm.trans hnm) hkm)
    let T_k := tangentMatrix (U_kᵀ * Z) ((svdLeftBot D k (hkm.trans hnm))ᵀ * Z)
    let S_k := sineMatrix T_k
    Matrix.spectralNorm (P * A) ^ 2 - Matrix.spectralNorm (svdResidual D k hkm hnm) ^ 2 ≤
      min (Matrix.spectralNorm S_k ^ 2 * Matrix.spectralNorm SigHat_k ^ 2)
        (Matrix.spectralNorm (T_k * SigHat_k) ^ 2) := by
  intro P U_k SigHat_k T_k S_k
  let σ_next := A.singularValue k
  have hP_symm : Pᵀ = P := Matrix.transpose_complRangeProjector Z
  have hP_sq : P * P = P := Matrix.complRangeProjector_mul_self Z
  have hAA_le := svd_mul_transpose_le_svdSigmaHat hD hkm hnm
  have hP_le :
      P * (A * Aᵀ) * P ≤ (P * U_k * SigHat_k) * (P * U_k * SigHat_k)ᵀ + σ_next ^ 2 • P := by
    have hconj :
        Pᴴ * (A * Aᵀ) * P ≤ Pᴴ * (U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • 1) * P := by
      rw [Matrix.le_iff] at hAA_le ⊢
      have hdiff :
          Pᴴ * (U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • 1) * P - Pᴴ * (A * Aᵀ) * P =
          Pᴴ * (U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • 1 - A * Aᵀ) * P := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [hdiff]
      exact hAA_le.conjTranspose_mul_mul_same P
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hP_symm] at hconj
    have hSigH_symm : SigHat_kᵀ = SigHat_k := svdSigmaHat_transpose k _
    have hrhs : P * (U_k * (SigHat_k * SigHat_k) * U_kᵀ + σ_next ^ 2 • 1) * P =
        (P * U_k * SigHat_k) * (P * U_k * SigHat_k)ᵀ + σ_next ^ 2 • P := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP_sq,
        Matrix.transpose_mul, Matrix.transpose_mul, hP_symm, hSigH_symm]
      simp only [Matrix.mul_assoc]
    rwa [← hrhs]
  have hPAA_psd : (P * (A * Aᵀ) * P).PosSemidef := by
    have heq : P * (A * Aᵀ) * P = (P * A) * (P * A)ᵀ := by
      rw [Matrix.transpose_mul, hP_symm]; simp only [Matrix.mul_assoc]
    rw [heq]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (P * A)
  have hRHS_psd :
      ((P * U_k * SigHat_k) * (P * U_k * SigHat_k)ᵀ + σ_next ^ 2 • P).PosSemidef := by
    have h1 : ((P * U_k * SigHat_k) * (P * U_k * SigHat_k)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose (P * U_k * SigHat_k)
    have h2 : (σ_next ^ 2 • P).PosSemidef :=
      (Matrix.posSemidef_complRangeProjector Z).smul (sq_nonneg _)
    exact h1.add h2
  have hmax : hPAA_psd.isHermitian.isSymm.maxEigenvalue ≤
      hRHS_psd.isHermitian.isSymm.maxEigenvalue :=
    Matrix.IsSymm.maxEigenvalue_le_of_le _ _ hP_le
  rw [hPAA_psd.maxEigenvalue_eq_l2_opNorm, hRHS_psd.maxEigenvalue_eq_l2_opNorm,
    ← Matrix.spectralNorm_def, ← Matrix.spectralNorm_def] at hmax
  have hlhs_norm : Matrix.spectralNorm (P * (A * Aᵀ) * P) = Matrix.spectralNorm (P * A) ^ 2 := by
    have heq : P * (A * Aᵀ) * P = (P * A) * (P * A)ᵀ := by
      rw [Matrix.transpose_mul, hP_symm]; simp only [Matrix.mul_assoc]
    rw [heq, Matrix.spectralNorm_mul_transpose_self]
  have hrhs_le :
      Matrix.spectralNorm ((P * U_k * SigHat_k) * (P * U_k * SigHat_k)ᵀ + σ_next ^ 2 • P) ≤
      Matrix.spectralNorm (P * U_k * SigHat_k) ^ 2 + σ_next ^ 2 := by
    calc Matrix.spectralNorm ((P * U_k * SigHat_k) * (P * U_k * SigHat_k)ᵀ + σ_next ^ 2 • P)
        ≤ Matrix.spectralNorm ((P * U_k * SigHat_k) * (P * U_k * SigHat_k)ᵀ) +
            Matrix.spectralNorm (σ_next ^ 2 • P) := Matrix.spectralNorm_add_le _ _
      _ = Matrix.spectralNorm (P * U_k * SigHat_k) ^ 2 + σ_next ^ 2 * Matrix.spectralNorm P := by
            rw [Matrix.spectralNorm_mul_transpose_self, Matrix.spectralNorm_smul,
              abs_of_nonneg (sq_nonneg _)]
      _ ≤ Matrix.spectralNorm (P * U_k * SigHat_k) ^ 2 + σ_next ^ 2 * 1 := by
            gcongr
            exact spectralNorm_complRangeProjector_le_one Z
      _ = Matrix.spectralNorm (P * U_k * SigHat_k) ^ 2 + σ_next ^ 2 := by rw [mul_one]
  have hdiff_le :
      Matrix.spectralNorm (P * A) ^ 2 - Matrix.spectralNorm (svdResidual D k hkm hnm) ^ 2 ≤
      Matrix.spectralNorm (P * U_k * SigHat_k) ^ 2 := by
    rw [spectralNorm_svdResidual hD hkm hnm]
    linarith [hlhs_norm, hmax, hrhs_le]
  have hchain := (spectralNorm_complRangeProjector_svdLeftTop_mul_le hD hnm hkm Z hOm SigHat_k).2.2
  refine hdiff_le.trans (le_min ?_ ?_)
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) (hchain.trans (min_le_left _ _)) 2
  · exact pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) (hchain.trans (min_le_right _ _)) 2

/-- Non-squared improved deterministic bound:
`‖(I - π(Z)) A‖₂ - ‖A_⊥‖₂ ≤ min (‖S_k‖₂ ‖Σ̂_k‖₂, ‖T_k Σ̂_k‖₂)`. -/
theorem thm_2_non_sq {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (Z : Matrix (Fin n) (Fin p) ℝ)
    (hOm : ((svdLeftTop D k (hkm.trans hnm))ᵀ * Z).rank = k) :
    let U_k := svdLeftTop D k (hkm.trans hnm)
    let SigHat_k := svdSigmaHat D k (le_min (hkm.trans hnm) hkm)
    let T_k := tangentMatrix (U_kᵀ * Z) ((svdLeftBot D k (hkm.trans hnm))ᵀ * Z)
    let S_k := sineMatrix T_k
    Matrix.spectralNorm (Z.complRangeProjector * A) -
        Matrix.spectralNorm (svdResidual D k hkm hnm) ≤
      min (Matrix.spectralNorm S_k * Matrix.spectralNorm SigHat_k)
        (Matrix.spectralNorm (T_k * SigHat_k)) := by
  have h2 := thm_2 hD hnm hkm Z hOm
  refine le_min ?_ ?_
  · exact non_sq_sub_le_of_sq_sub_le (Matrix.spectralNorm_nonneg _)
      (Matrix.spectralNorm_nonneg _) (mul_nonneg (Matrix.spectralNorm_nonneg _)
        (Matrix.spectralNorm_nonneg _))
      (by convert h2.trans (min_le_left _ _) using 1; ring)
  · exact non_sq_sub_le_of_sq_sub_le (Matrix.spectralNorm_nonneg _)
      (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)
      (h2.trans (min_le_right _ _))

end DeterministicBounds

end Papers.arxiv_2206_08793

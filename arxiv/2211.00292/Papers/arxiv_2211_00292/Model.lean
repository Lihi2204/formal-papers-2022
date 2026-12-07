module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tran, Sansen Wei, Claire Donnat, "The
   Generalized Elastic Net for least squares regression with network-aligned signal and
   correlated design", arXiv:2211.00292 (v2), https://arxiv.org/abs/2211.00292, DOI:
   https://doi.org/10.1109/TSIPN.2025.3617171. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2211_00292.Incidence
public import TauCeti.Probability.Distributions.MatrixNormal.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Generalized Elastic Net Objective, Augmented Formulation, and Gaussian Design Model

This module formalizes the Generalized Elastic Net (GEN) estimator objective, global minimizer
predicate, augmented Generalized Lasso representation `(augResponse, augDesign, augNoise)`,
unconditional existence of a global GEN minimizer on `ℝ^p`, the half-scaled computational objective
`halfGenObjective` with its augmented matrix `halfAugDesign` and hyperparameter rescaling
equivalence, related GLM/trend-filtering/Generalized-Lasso/Elastic-Net objectives, and the Gaussian
random-design linear regression model `IsGaussianDesignModel` with its canonical product
realization from `arXiv:2211.00292v2`.

## Main declarations

- `Papers.arxiv_2211_00292.genObjective`, `Papers.arxiv_2211_00292.IsGENMinimizer`,
  `Papers.arxiv_2211_00292.augResponse`, `Papers.arxiv_2211_00292.augDesign`,
  `Papers.arxiv_2211_00292.augNoise`, `Papers.arxiv_2211_00292.genObjective_eq_aug`,
  `Papers.arxiv_2211_00292.exists_isGENMinimizer`: GEN objective, augmented least-squares
  system, and unconditional global minimizer existence.
- `Papers.arxiv_2211_00292.halfGenObjective`, `Papers.arxiv_2211_00292.IsHalfGENMinimizer`,
  `Papers.arxiv_2211_00292.halfAugDesign`,
  `Papers.arxiv_2211_00292.halfGenObjective_eq_halfAug`,
  `Papers.arxiv_2211_00292.isHalfGENMinimizer_iff_isGENMinimizer`: half-scaled computational
  objective, augmented design, and `(2 / n)` scaling equivalence.
- `Papers.arxiv_2211_00292.logisticGenObjective`,
  `Papers.arxiv_2211_00292.trendFilteringObjective`,
  `Papers.arxiv_2211_00292.genLassoObjective`,
  `Papers.arxiv_2211_00292.elasticNetObjective`: related penalized regression objectives and
  specializations of `genObjective`.
- `Papers.arxiv_2211_00292.IsGaussianDesignModel`,
  `Papers.arxiv_2211_00292.canonicalGaussianDesignMeasure`,
  `Papers.arxiv_2211_00292.exists_isGaussianDesignModel`: Gaussian random-design linear model and
  canonical product probability space realization.

## Source correspondence

- `arXiv:2211.00292v2`, Section 1.1 `\label{eq:1}`: `IsGaussianDesignModel`,
  `IsGaussianDesignModel.hasLaw_row`, `canonicalGaussianDesignMeasure`,
  `isGaussianDesignModel_canonical`, `exists_isGaussianDesignModel`.
- `arXiv:2211.00292v2`, Section 1.1 `\label{eq:4}`, `\label{eq:6}` and Section 1.3 `\label{eq: 7}`,
  `\label{eq:8}`: `genObjective`, `IsGENMinimizer`, `exists_isGENMinimizer`,
  `logisticGenObjective`, `trendFilteringObjective`, `genLassoObjective`, `elasticNetObjective`.
- `arXiv:2211.00292v2`, Section 1.5 `\label{subsection:def}`: `augResponse`, `augDesign`,
  `augNoise`, `augResponse_linear_eq`, `genObjective_eq_aug`.
- `arXiv:2211.00292v2`, Section 3 `\label{eq:28}`, `\label{eq:29}` and Appendix B `\label{eq:A29}`:
  `halfGenObjective`, `IsHalfGENMinimizer`, `halfGenObjective_eq_mul_genObjective`,
  `isHalfGENMinimizer_iff_isGENMinimizer`, `halfAugDesign`, `halfGenObjective_eq_halfAug`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_00292

open scoped BigOperators InnerProductSpace Matrix
open Finset Matrix MeasureTheory ProbabilityTheory

/-! ### 1. GEN Estimator, Augmented Formulation & Unconditional Minimizer Existence -/

/-- Generalized Elastic Net objective `(1 / n) ‖Y - X β‖₂² + λ₁ ‖Γ β‖₁ + λ₂ ‖Γ β‖₂²`. -/
noncomputable def genObjective {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ) (lam1 lam2 : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (n : ℝ)) * ‖Y - X.toEuclideanLin β‖ ^ 2 +
    lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin β) + lam2 * ‖Γ.toEuclideanLin β‖ ^ 2

theorem genObjective_def {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ) (lam1 lam2 : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    genObjective Y X Γ lam1 lam2 β =
      (1 / (n : ℝ)) * ‖Y - X.toEuclideanLin β‖ ^ 2 +
        lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin β) +
        lam2 * ‖Γ.toEuclideanLin β‖ ^ 2 := by unfold genObjective; rfl

/-- Predicate stating that `βHat` globally minimizes `genObjective Y X Γ lam1 lam2`. -/
def IsGENMinimizer {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ) (lam1 lam2 : ℝ)
    (βHat : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ β : EuclideanSpace ℝ (Fin p),
    genObjective Y X Γ lam1 lam2 βHat ≤ genObjective Y X Γ lam1 lam2 β

theorem isGENMinimizer_def {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ) (lam1 lam2 : ℝ)
    (βHat : EuclideanSpace ℝ (Fin p)) :
    IsGENMinimizer Y X Γ lam1 lam2 βHat ↔
      ∀ β : EuclideanSpace ℝ (Fin p),
        genObjective Y X Γ lam1 lam2 βHat ≤ genObjective Y X Γ lam1 lam2 β := by
  unfold IsGENMinimizer; rfl

/-- Augmented response vector `Ỹ = (Y, 0) ∈ ℝ^{n + m}`. -/
noncomputable def augResponse {n m : ℕ} (Y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + m)) :=
  WithLp.toLp 2 (Fin.addCases (m := n) (n := m) (fun i ↦ Y i) (fun _ ↦ 0))

/-- Augmented design matrix `X̃ ∈ ℝ^{(n + m) × p}` stacking `X` above `√(λ₂ n) • Γ`. -/
noncomputable def augDesign {n m p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Γ : Matrix (Fin m) (Fin p) ℝ) (lam2 : ℝ) : Matrix (Fin (n + m)) (Fin p) ℝ :=
  Matrix.of fun i k ↦
    Fin.addCases (m := n) (n := m) (fun r ↦ X r k) (fun r ↦ Real.sqrt (lam2 * n) * Γ r k) i

/-- Augmented noise vector `ε̃ = (ε, -√(λ₂ n) Γ β*) ∈ ℝ^{n + m}`. -/
noncomputable def augNoise {n m p : ℕ} (ε : EuclideanSpace ℝ (Fin n))
    (Γ : Matrix (Fin m) (Fin p) ℝ) (βStar : EuclideanSpace ℝ (Fin p)) (lam2 : ℝ) :
    EuclideanSpace ℝ (Fin (n + m)) :=
  WithLp.toLp 2 (Fin.addCases (m := n) (n := m)
    (fun i ↦ ε i) (fun j ↦ -Real.sqrt (lam2 * n) * Γ.toEuclideanLin βStar j))

@[simp] theorem augResponse_castAdd {n m : ℕ} (Y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    augResponse (m := m) Y (Fin.castAdd m i) = Y i := by simp [augResponse]
@[simp] theorem augResponse_natAdd {n m : ℕ} (Y : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    augResponse (m := m) Y (Fin.natAdd n j) = 0 := by simp [augResponse]

@[simp] theorem augDesign_castAdd {n m p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Γ : Matrix (Fin m) (Fin p) ℝ) (lam2 : ℝ) (i : Fin n) (k : Fin p) :
    augDesign X Γ lam2 (Fin.castAdd m i) k = X i k := by simp [augDesign]
@[simp] theorem augDesign_natAdd {n m p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Γ : Matrix (Fin m) (Fin p) ℝ) (lam2 : ℝ) (j : Fin m) (k : Fin p) :
    augDesign X Γ lam2 (Fin.natAdd n j) k = Real.sqrt (lam2 * n) * Γ j k := by simp [augDesign]

@[simp] theorem augDesign_toEuclideanLin_castAdd {n m p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Γ : Matrix (Fin m) (Fin p) ℝ) (lam2 : ℝ) (β : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    (augDesign X Γ lam2).toEuclideanLin β (Fin.castAdd m i) = X.toEuclideanLin β i := by
  simp [augDesign, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

@[simp] theorem augDesign_toEuclideanLin_natAdd {n m p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Γ : Matrix (Fin m) (Fin p) ℝ) (lam2 : ℝ) (β : EuclideanSpace ℝ (Fin p)) (j : Fin m) :
    (augDesign X Γ lam2).toEuclideanLin β (Fin.natAdd n j) =
      Real.sqrt (lam2 * n) * Γ.toEuclideanLin β j := by
  simp [augDesign, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

@[simp] theorem augNoise_castAdd {n m p : ℕ} (ε : EuclideanSpace ℝ (Fin n))
    (Γ : Matrix (Fin m) (Fin p) ℝ) (βStar : EuclideanSpace ℝ (Fin p)) (lam2 : ℝ) (i : Fin n) :
    augNoise ε Γ βStar lam2 (Fin.castAdd m i) = ε i := by simp [augNoise]
@[simp] theorem augNoise_natAdd {n m p : ℕ} (ε : EuclideanSpace ℝ (Fin n))
    (Γ : Matrix (Fin m) (Fin p) ℝ) (βStar : EuclideanSpace ℝ (Fin p)) (lam2 : ℝ) (j : Fin m) :
    augNoise ε Γ βStar lam2 (Fin.natAdd n j) =
      -Real.sqrt (lam2 * n) * Γ.toEuclideanLin βStar j := by simp [augNoise]

/-- Exact augmented linear model identity `Ỹ = X̃ β* + ε̃`. -/
theorem augResponse_linear_eq {n m p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Γ : Matrix (Fin m) (Fin p) ℝ) (βStar : EuclideanSpace ℝ (Fin p))
    (ε : EuclideanSpace ℝ (Fin n)) (lam2 : ℝ) :
    augResponse (m := m) (X.toEuclideanLin βStar + ε) =
      (augDesign X Γ lam2).toEuclideanLin βStar + augNoise ε Γ βStar lam2 := by
  ext idx; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;> simp

/-- Quadratic norm decomposition `‖X̃ β‖₂² = ‖X β‖₂² + (λ₂ n) ‖Γ β‖₂²` for `0 ≤ lam2`. -/
theorem norm_sq_augDesign_toEuclideanLin {n m p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Γ : Matrix (Fin m) (Fin p) ℝ) {lam2 : ℝ} (hlam2 : 0 ≤ lam2)
    (β : EuclideanSpace ℝ (Fin p)) :
    ‖(augDesign X Γ lam2).toEuclideanLin β‖ ^ 2 =
      ‖X.toEuclideanLin β‖ ^ 2 + lam2 * n * ‖Γ.toEuclideanLin β‖ ^ 2 := by
  have hnn : 0 ≤ lam2 * (n : ℝ) := mul_nonneg hlam2 (Nat.cast_nonneg n)
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_add]
  simp only [augDesign_toEuclideanLin_castAdd, augDesign_toEuclideanLin_natAdd, mul_pow,
    Real.sq_sqrt hnn, ← Finset.mul_sum]

/-- Inner product decomposition `⟪ε̃, X̃ v⟫ = ⟪ε, X v⟫ - (λ₂ n) ⟪Γ β*, Γ v⟫` for `0 ≤ lam2`. -/
theorem inner_augNoise_augDesign {n m p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Γ : Matrix (Fin m) (Fin p) ℝ) (βStar v : EuclideanSpace ℝ (Fin p))
    (ε : EuclideanSpace ℝ (Fin n)) {lam2 : ℝ} (hlam2 : 0 ≤ lam2) :
    ⟪augNoise ε Γ βStar lam2, (augDesign X Γ lam2).toEuclideanLin v⟫_ℝ =
      ⟪ε, X.toEuclideanLin v⟫_ℝ - lam2 * n * ⟪Γ.toEuclideanLin βStar, Γ.toEuclideanLin v⟫_ℝ := by
  have hnn : 0 ≤ lam2 * (n : ℝ) := mul_nonneg hlam2 (Nat.cast_nonneg n)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_add]
  simp only [augNoise_castAdd, augDesign_toEuclideanLin_castAdd, augNoise_natAdd,
    augDesign_toEuclideanLin_natAdd]
  have hbot : ∑ j : Fin m,
      Real.sqrt (lam2 * n) * Γ.toEuclideanLin v j *
        (-Real.sqrt (lam2 * n) * Γ.toEuclideanLin βStar j) =
      -(lam2 * n * ∑ j : Fin m, Γ.toEuclideanLin v j * Γ.toEuclideanLin βStar j) := by
    calc ∑ j : Fin m,
        Real.sqrt (lam2 * n) * Γ.toEuclideanLin v j *
          (-Real.sqrt (lam2 * n) * Γ.toEuclideanLin βStar j)
        = ∑ j : Fin m, -(Real.sqrt (lam2 * n) ^ 2 *
            (Γ.toEuclideanLin v j * Γ.toEuclideanLin βStar j)) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
      _ = -(lam2 * n * ∑ j : Fin m, Γ.toEuclideanLin v j * Γ.toEuclideanLin βStar j) := by
            rw [Finset.sum_neg_distrib, Real.sq_sqrt hnn, ← Finset.mul_sum]
  rw [hbot, sub_eq_add_neg]

/-- Augmented Generalized Lasso representation of `genObjective` for `1 ≤ n` and `0 ≤ lam2`. -/
theorem genObjective_eq_aug {n m p : ℕ} (hn : 1 ≤ n) (Y : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ) (lam1 : ℝ) {lam2 : ℝ}
    (hlam2 : 0 ≤ lam2) (β : EuclideanSpace ℝ (Fin p)) :
    genObjective Y X Γ lam1 lam2 β =
      (1 / (n : ℝ)) * ‖augResponse (m := m) Y - (augDesign X Γ lam2).toEuclideanLin β‖ ^ 2 +
        lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin β) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hnn : 0 ≤ lam2 * (n : ℝ) := mul_nonneg hlam2 (Nat.cast_nonneg n)
  have hsq : ‖augResponse (m := m) Y - (augDesign X Γ lam2).toEuclideanLin β‖ ^ 2 =
      ‖Y - X.toEuclideanLin β‖ ^ 2 + lam2 * n * ‖Γ.toEuclideanLin β‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_add]
    simp only [PiLp.sub_apply, augResponse_castAdd, augDesign_toEuclideanLin_castAdd,
      augResponse_natAdd, augDesign_toEuclideanLin_natAdd, zero_sub, neg_sq, mul_pow,
      Real.sq_sqrt hnn, ← Finset.mul_sum]
  rw [genObjective_def, hsq]
  field_simp [hn0]; ring

private lemma norm_sub_pinv_toEuclideanLin_sq_le {q p : ℕ} (y : EuclideanSpace ℝ (Fin q))
    (A : Matrix (Fin q) (Fin p) ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    ‖y - A.toEuclideanLin (A.pinv.toEuclideanLin y)‖ ^ 2 ≤ ‖y - A.toEuclideanLin β‖ ^ 2 := by
  let βHat := A.pinv.toEuclideanLin y
  let r := y - A.toEuclideanLin βHat
  let d := A.toEuclideanLin (βHat - β)
  have hdecomp : y - A.toEuclideanLin β = r + d := by simp [r, d, map_sub]
  have horth : ⟪r, d⟫_ℝ = 0 := by
    have hr : r = (1 - A * A.pinv).toEuclideanLin y := by
      ext i; simp [r, βHat, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hAs : (A * A.pinv)ᵀ = A * A.pinv := (Matrix.isHermitian_mul_pinv A).eq
    have hAt : (1 - A * A.pinv)ᵀ = 1 - A * A.pinv := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, hAs]
    have hmul : (1 - A * A.pinv).toEuclideanLin (A.toEuclideanLin (βHat - β)) =
        ((1 - A * A.pinv) * A).toEuclideanLin (βHat - β) := by
      ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hr, inner_toEuclideanLin_left, hAt, hmul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_pinv_mul_self, sub_self, map_zero, LinearMap.zero_apply, inner_zero_right]
  rw [hdecomp, norm_add_sq_real, horth]
  linarith [sq_nonneg ‖d‖]

/-- **Unconditional existence of a GEN minimizer.** For any `1 ≤ n`, data `(Y, X, Γ)`, and
nonnegative tuning parameters `0 ≤ lam1`, `0 ≤ lam2`, the GEN objective attains a global minimum on
`EuclideanSpace ℝ (Fin p)`. -/
theorem exists_isGENMinimizer {n m p : ℕ} (hn : 1 ≤ n) (Y : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) :
    ∃ βHat : EuclideanSpace ℝ (Fin p), IsGENMinimizer Y X Γ lam1 lam2 βHat := by
  rcases eq_or_lt_of_le hlam1 with rfl | hlam1_pos
  · refine ⟨(augDesign X Γ lam2).pinv.toEuclideanLin (augResponse (m := m) Y), fun β ↦ ?_⟩
    simp only [genObjective_eq_aug hn Y X Γ 0 hlam2, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left
      (norm_sub_pinv_toEuclideanLin_sq_le (augResponse (m := m) Y) (augDesign X Γ lam2) β)
      (by positivity)
  · let K : Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
      LinearMap.ker X.toEuclideanLin ⊓ LinearMap.ker Γ.toEuclideanLin
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin p)) := Kᗮ
    let f := genObjective Y X Γ lam1 lam2
    have hf_inv : ∀ β : EuclideanSpace ℝ (Fin p), f (W.starProjection β) = f β := fun β ↦ by
      have hk : β - W.starProjection β ∈ K := by
        simp [W, Submodule.starProjection_orthogonal_val]
      have hX : X.toEuclideanLin (W.starProjection β) = X.toEuclideanLin β := by
        rw [← sub_eq_zero, ← map_sub, ← neg_eq_zero, ← map_neg, neg_sub]; exact hk.1
      have hΓ : Γ.toEuclideanLin (W.starProjection β) = Γ.toEuclideanLin β := by
        rw [← sub_eq_zero, ← map_sub, ← neg_eq_zero, ← map_neg, neg_sub]; exact hk.2
      simp [f, genObjective_def, hX, hΓ]
    let φ : EuclideanSpace ℝ (Fin p) → ℝ :=
      fun w ↦ ‖X.toEuclideanLin w‖ + EuclideanSpace.l1Norm (Γ.toEuclideanLin w)
    have hφ_cont : Continuous φ :=
      (X.toEuclideanLin.toContinuousLinearMap.continuous.norm).add
        (EuclideanSpace.continuous_l1Norm.comp Γ.toEuclideanLin.toContinuousLinearMap.continuous)
    let S_W : Set (EuclideanSpace ℝ (Fin p)) := (W : Set (EuclideanSpace ℝ (Fin p))) ∩
      Metric.sphere 0 1
    by_cases hSW : S_W.Nonempty
    · have hSW_comp : IsCompact S_W :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin p)) 1).inter_left
          W.isClosed_of_finiteDimensional
      obtain ⟨w₀, hw₀S, hw₀min⟩ := hSW_comp.exists_isMinOn hSW hφ_cont.continuousOn
      have hc_pos : 0 < φ w₀ := by
        refine lt_of_le_of_ne (add_nonneg (norm_nonneg _) (EuclideanSpace.l1Norm_nonneg _))
          (Ne.symm fun h0 ↦ ?_)
        dsimp only [φ] at h0
        have hnn1 := norm_nonneg (X.toEuclideanLin w₀)
        have hnn2 := EuclideanSpace.l1Norm_nonneg (Γ.toEuclideanLin w₀)
        have hX0 : X.toEuclideanLin w₀ = 0 := norm_eq_zero.mp (by linarith)
        have hΓ0 : Γ.toEuclideanLin w₀ = 0 :=
          (EuclideanSpace.l1Norm_eq_zero_iff _).mp (by linarith)
        have hw0K : w₀ ∈ K := ⟨hX0, hΓ0⟩
        have hw00 : w₀ = 0 := Submodule.mem_bot ℝ |>.mp (K.inf_orthogonal_eq_bot ▸ ⟨hw0K, hw₀S.1⟩)
        simpa [hw00] using hw₀S.2
      have hcoerc : ∀ w ∈ W, φ w₀ * ‖w‖ ≤ φ w := fun w hw ↦ by
        by_cases hw0 : w = 0
        · simp [hw0, φ]
        · have hnpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
          have huS : ‖w‖⁻¹ • w ∈ S_W :=
            ⟨W.smul_mem ‖w‖⁻¹ hw, by simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hnpos)]⟩
          have hmin : φ w₀ ≤ φ (‖w‖⁻¹ • w) := hw₀min huS
          have hhom : φ (‖w‖⁻¹ • w) = ‖w‖⁻¹ * φ w := by
            simp [φ, norm_smul, abs_of_pos (inv_pos.mpr hnpos), mul_add]
          rwa [hhom, le_inv_mul_iff₀ hnpos, mul_comm] at hmin
      have hf0_nn : 0 ≤ f 0 := by
        simp only [f, genObjective_def, map_zero, sub_zero, EuclideanSpace.l1Norm_zero, norm_zero,
          mul_zero, add_zero]
        positivity
      let R : ℝ := (‖Y‖ + Real.sqrt ((n : ℝ) * f 0) + f 0 / lam1) / φ w₀
      have hR_nn : 0 ≤ R :=
        div_nonneg (add_nonneg (add_nonneg (norm_nonneg Y) (Real.sqrt_nonneg _))
          (div_nonneg hf0_nn (le_of_lt hlam1_pos))) (le_of_lt hc_pos)
      let C : Set (EuclideanSpace ℝ (Fin p)) :=
        (W : Set (EuclideanSpace ℝ (Fin p))) ∩ Metric.closedBall 0 R
      have h0C : (0 : EuclideanSpace ℝ (Fin p)) ∈ C :=
        ⟨W.zero_mem, Metric.mem_closedBall_self hR_nn⟩
      have hC_comp : IsCompact C :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) R).inter_left
          W.isClosed_of_finiteDimensional
      have hf_cont : Continuous f := by
        unfold f genObjective
        have hXcont := X.toEuclideanLin.toContinuousLinearMap.continuous
        have hΓcont := Γ.toEuclideanLin.toContinuousLinearMap.continuous
        exact (((continuous_const.sub hXcont).norm.pow 2).const_mul _).add
          ((EuclideanSpace.continuous_l1Norm.comp hΓcont).const_mul lam1) |>.add
          ((hΓcont.norm.pow 2).const_mul lam2)
      obtain ⟨βHat, hβHatC, hβHatMin⟩ := hC_comp.exists_isMinOn ⟨0, h0C⟩ hf_cont.continuousOn
      refine ⟨βHat, fun β ↦ ?_⟩
      change f βHat ≤ f β; rw [← hf_inv β]
      let w := W.starProjection β
      have hwW : w ∈ W := Submodule.starProjection_apply_mem W β
      by_cases hfw : f w ≤ f 0
      · have hfw_eq : f w = (1 / (n : ℝ)) * ‖Y - X.toEuclideanLin w‖ ^ 2 +
            lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin w) + lam2 * ‖Γ.toEuclideanLin w‖ ^ 2 :=
          genObjective_def Y X Γ lam1 lam2 w
        have hl1_le : EuclideanSpace.l1Norm (Γ.toEuclideanLin w) ≤ f 0 / lam1 := by
          rw [le_div_iff₀ hlam1_pos, mul_comm]
          have h1 : 0 ≤ (1 / (n : ℝ)) * ‖Y - X.toEuclideanLin w‖ ^ 2 := by positivity
          have h2 : 0 ≤ lam2 * ‖Γ.toEuclideanLin w‖ ^ 2 := mul_nonneg hlam2 (sq_nonneg _)
          linarith
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hXw_le : ‖X.toEuclideanLin w‖ ≤ ‖Y‖ + Real.sqrt ((n : ℝ) * f 0) := by
          have hsq : ‖Y - X.toEuclideanLin w‖ ^ 2 ≤ (n : ℝ) * f 0 := by
            have h1 : 0 ≤ lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin w) :=
              mul_nonneg (le_of_lt hlam1_pos) (EuclideanSpace.l1Norm_nonneg _)
            have h2 : 0 ≤ lam2 * ‖Γ.toEuclideanLin w‖ ^ 2 := mul_nonneg hlam2 (sq_nonneg _)
            have hdiv : (1 / (n : ℝ)) * ‖Y - X.toEuclideanLin w‖ ^ 2 ≤ f 0 := by linarith
            rwa [one_div, inv_mul_eq_div, div_le_iff₀' hn_pos] at hdiv
          have hsub : ‖Y - X.toEuclideanLin w‖ ≤ Real.sqrt ((n : ℝ) * f 0) :=
            Real.le_sqrt_of_sq_le hsq
          have htri : ‖X.toEuclideanLin w‖ ≤ ‖Y‖ + ‖Y - X.toEuclideanLin w‖ := by
            simpa [sub_eq_add_neg, norm_neg] using norm_sub_le Y (Y - X.toEuclideanLin w)
          linarith
        have hwR : ‖w‖ ≤ R := by
          rw [le_div_iff₀ hc_pos, mul_comm]; linarith [hcoerc w hwW]
        exact hβHatMin ⟨hwW, by simpa [Metric.mem_closedBall] using hwR⟩
      · exact le_trans (hβHatMin h0C) (le_of_not_ge hfw)
    · refine ⟨0, fun β ↦ ?_⟩
      change f 0 ≤ f β; rw [← hf_inv β]
      have hw0 : W.starProjection β = 0 := by
        by_contra hne
        have hn' : 0 < ‖W.starProjection β‖ := norm_pos_iff.mpr hne
        refine hSW ⟨‖W.starProjection β‖⁻¹ • W.starProjection β,
          W.smul_mem _ (Submodule.starProjection_apply_mem W β), ?_⟩
        simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hn')]
      rw [hw0]

/-! ### 2. Half-Scaled Computational Objective & Related Estimators -/

/-- Half-scaled GEN objective `(1 / 2) ‖Y - X β‖₂² + λ₁ ‖Γ β‖₁ + λ₂ ‖Γ β‖₂²` used in coordinate
descent and interior-point dual algorithms. -/
noncomputable def halfGenObjective {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ) (lam1 lam2 : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * ‖Y - X.toEuclideanLin β‖ ^ 2 +
    lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin β) + lam2 * ‖Γ.toEuclideanLin β‖ ^ 2

theorem halfGenObjective_def {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ) (lam1 lam2 : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    halfGenObjective Y X Γ lam1 lam2 β =
      (1 / 2 : ℝ) * ‖Y - X.toEuclideanLin β‖ ^ 2 +
        lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin β) +
        lam2 * ‖Γ.toEuclideanLin β‖ ^ 2 := by unfold halfGenObjective; rfl

/-- Global minimizer predicate for `halfGenObjective`. -/
def IsHalfGENMinimizer {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ) (lam1 lam2 : ℝ)
    (βHat : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ β : EuclideanSpace ℝ (Fin p),
    halfGenObjective Y X Γ lam1 lam2 βHat ≤ halfGenObjective Y X Γ lam1 lam2 β

theorem isHalfGENMinimizer_def {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ) (lam1 lam2 : ℝ)
    (βHat : EuclideanSpace ℝ (Fin p)) :
    IsHalfGENMinimizer Y X Γ lam1 lam2 βHat ↔
      ∀ β : EuclideanSpace ℝ (Fin p),
        halfGenObjective Y X Γ lam1 lam2 βHat ≤ halfGenObjective Y X Γ lam1 lam2 β := by
  unfold IsHalfGENMinimizer; rfl

/-- Augmented design matrix `X̃ ∈ ℝ^{(n + m) × p}` stacking `X` above `√(2 λ₂) • Γ` for the
half-scaled computational objective. -/
noncomputable def halfAugDesign {n m p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Γ : Matrix (Fin m) (Fin p) ℝ) (lam2 : ℝ) : Matrix (Fin (n + m)) (Fin p) ℝ :=
  Matrix.of fun i k ↦
    Fin.addCases (m := n) (n := m) (fun r ↦ X r k) (fun r ↦ Real.sqrt (2 * lam2) * Γ r k) i

@[simp] theorem halfAugDesign_castAdd {n m p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Γ : Matrix (Fin m) (Fin p) ℝ) (lam2 : ℝ) (i : Fin n) (k : Fin p) :
    halfAugDesign X Γ lam2 (Fin.castAdd m i) k = X i k := by simp [halfAugDesign]
@[simp] theorem halfAugDesign_natAdd {n m p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Γ : Matrix (Fin m) (Fin p) ℝ) (lam2 : ℝ) (j : Fin m) (k : Fin p) :
    halfAugDesign X Γ lam2 (Fin.natAdd n j) k = Real.sqrt (2 * lam2) * Γ j k := by
  simp [halfAugDesign]

@[simp] theorem halfAugDesign_toEuclideanLin_castAdd {n m p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Γ : Matrix (Fin m) (Fin p) ℝ) (lam2 : ℝ) (β : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    (halfAugDesign X Γ lam2).toEuclideanLin β (Fin.castAdd m i) = X.toEuclideanLin β i := by
  simp [halfAugDesign, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

@[simp] theorem halfAugDesign_toEuclideanLin_natAdd {n m p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Γ : Matrix (Fin m) (Fin p) ℝ) (lam2 : ℝ) (β : EuclideanSpace ℝ (Fin p)) (j : Fin m) :
    (halfAugDesign X Γ lam2).toEuclideanLin β (Fin.natAdd n j) =
      Real.sqrt (2 * lam2) * Γ.toEuclideanLin β j := by
  simp [halfAugDesign, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Augmented Generalized Lasso representation of `halfGenObjective` for `0 ≤ lam2`. -/
theorem halfGenObjective_eq_halfAug {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ) (lam1 : ℝ) {lam2 : ℝ}
    (hlam2 : 0 ≤ lam2) (β : EuclideanSpace ℝ (Fin p)) :
    halfGenObjective Y X Γ lam1 lam2 β =
      (1 / 2 : ℝ) * ‖augResponse (m := m) Y - (halfAugDesign X Γ lam2).toEuclideanLin β‖ ^ 2 +
        lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin β) := by
  have hnn : 0 ≤ 2 * lam2 := mul_nonneg zero_le_two hlam2
  have hsq : ‖augResponse (m := m) Y - (halfAugDesign X Γ lam2).toEuclideanLin β‖ ^ 2 =
      ‖Y - X.toEuclideanLin β‖ ^ 2 + 2 * lam2 * ‖Γ.toEuclideanLin β‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_add]
    simp only [PiLp.sub_apply, augResponse_castAdd, halfAugDesign_toEuclideanLin_castAdd,
      augResponse_natAdd, halfAugDesign_toEuclideanLin_natAdd, zero_sub, neg_sq, mul_pow,
      Real.sq_sqrt hnn, ← Finset.mul_sum]
  rw [halfGenObjective_def, hsq]; ring

/-- Exact hyperparameter-rescaling relation between `halfGenObjective` and `genObjective`. -/
theorem halfGenObjective_eq_mul_genObjective {n m p : ℕ} (hn : 1 ≤ n)
    (Y : EuclideanSpace ℝ (Fin n)) (X : Matrix (Fin n) (Fin p) ℝ)
    (Γ : Matrix (Fin m) (Fin p) ℝ) (lam1 lam2 : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    halfGenObjective Y X Γ lam1 lam2 β =
      ((n : ℝ) / 2) * genObjective Y X Γ (2 / (n : ℝ) * lam1) (2 / (n : ℝ) * lam2) β := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [halfGenObjective_def, genObjective_def]
  field_simp [hn0]

/-- Equivalence of `IsHalfGENMinimizer` and `IsGENMinimizer` under `(2 / n)` scaling of
`(lam1, lam2)` when `1 ≤ n`. -/
theorem isHalfGENMinimizer_iff_isGENMinimizer {n m p : ℕ} (hn : 1 ≤ n)
    (Y : EuclideanSpace ℝ (Fin n)) (X : Matrix (Fin n) (Fin p) ℝ)
    (Γ : Matrix (Fin m) (Fin p) ℝ) (lam1 lam2 : ℝ) (βHat : EuclideanSpace ℝ (Fin p)) :
    IsHalfGENMinimizer Y X Γ lam1 lam2 βHat ↔
      IsGENMinimizer Y X Γ (2 / (n : ℝ) * lam1) (2 / (n : ℝ) * lam2) βHat := by
  have hpos : (0 : ℝ) < (n : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hn) two_pos
  simp only [isHalfGENMinimizer_def, isGENMinimizer_def, halfGenObjective_eq_mul_genObjective hn]
  exact forall_congr' fun _ ↦ mul_le_mul_iff_right₀ hpos

/-- Logistic GLM Generalized Elastic Net objective for binary classification responses. -/
noncomputable def logisticGenObjective {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ) (lam1 lam2 : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + Real.exp ⟪WithLp.toLp 2 (X i), β⟫_ℝ) -
    ⟪(1 / (n : ℝ)) • ∑ i : Fin n, Y i • WithLp.toLp 2 (X i), β⟫_ℝ +
    lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin β) + lam2 * ‖Γ.toEuclideanLin β‖ ^ 2

/-- Graph trend filtering objective `(1 / n) ‖Y - β‖₂² + λ₁ ‖Γ β‖₁` (`X = I_n`, `λ₂ = 0`). -/
noncomputable def trendFilteringObjective {n m : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (Γ : Matrix (Fin m) (Fin n) ℝ) (lam1 : ℝ) (β : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (n : ℝ)) * ‖Y - β‖ ^ 2 + lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin β)

/-- Generalized Lasso objective `(1 / n) ‖Y - X β‖₂² + λ₁ ‖Γ β‖₁` (`λ₂ = 0`). -/
noncomputable def genLassoObjective {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ) (lam1 : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (n : ℝ)) * ‖Y - X.toEuclideanLin β‖ ^ 2 + lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin β)

/-- Standard Elastic Net objective `(1 / n) ‖Y - X β‖₂² + λ₁ ‖β‖₁ + λ₂ ‖β‖₂²` (`Γ = I_p`). -/
noncomputable def elasticNetObjective {n p : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) (lam1 lam2 : ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (n : ℝ)) * ‖Y - X.toEuclideanLin β‖ ^ 2 +
    lam1 * EuclideanSpace.l1Norm β + lam2 * ‖β‖ ^ 2

@[simp] theorem genObjective_lam2_zero {n m p : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ) (lam1 : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    genObjective Y X Γ lam1 0 β = genLassoObjective Y X Γ lam1 β := by
  simp [genObjective, genLassoObjective]

@[simp] theorem genLassoObjective_one {n m : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (Γ : Matrix (Fin m) (Fin n) ℝ) (lam1 : ℝ) (β : EuclideanSpace ℝ (Fin n)) :
    genLassoObjective Y (1 : Matrix (Fin n) (Fin n) ℝ) Γ lam1 β =
      trendFilteringObjective Y Γ lam1 β := by
  simp [genLassoObjective, trendFilteringObjective]

theorem genObjective_one_zero {n m : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (Γ : Matrix (Fin m) (Fin n) ℝ) (lam1 : ℝ) (β : EuclideanSpace ℝ (Fin n)) :
    genObjective Y (1 : Matrix (Fin n) (Fin n) ℝ) Γ lam1 0 β =
      trendFilteringObjective Y Γ lam1 β := by simp

@[simp] theorem genObjective_one_gamma {n p : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) (lam1 lam2 : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    genObjective Y X (1 : Matrix (Fin p) (Fin p) ℝ) lam1 lam2 β =
      elasticNetObjective Y X lam1 lam2 β := by
  simp [genObjective, elasticNetObjective]

/-! ### 3. Gaussian Random-Design Linear Regression Model -/

/-- Gaussian random-design linear regression model `Y = X β* + ε`, where `X` has i.i.d.
`N(0, covMat)` rows (`matrixNormalMeasure 0 1 covMat`), `ε ~ N(0, σ² I_n)` independently of `X`,
`covMat` is positive semidefinite, and `0 ≤ σ`. -/
structure IsGaussianDesignModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n p : ℕ} (X : Ω → Matrix (Fin n) (Fin p) ℝ) (ε Y : Ω → EuclideanSpace ℝ (Fin n))
    (βStar : EuclideanSpace ℝ (Fin p)) (covMat : Matrix (Fin p) (Fin p) ℝ) (σ : ℝ) : Prop where
  /-- `P` is a probability measure on `Ω`. -/
  isProbability : IsProbabilityMeasure P
  /-- Feature covariance matrix `covMat` is positive semidefinite. -/
  posSemidef_cov : covMat.PosSemidef
  /-- Noise standard deviation `σ` is nonnegative. -/
  sigma_nonneg : 0 ≤ σ
  /-- Random design matrix `X` has matrix-normal law `MN(0, I_n, covMat)` (i.i.d. `N(0, covMat)`
  rows). -/
  hasLaw_design :
    ProbabilityTheory.HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 covMat) P
  /-- Noise vector `ε` has isotropic Gaussian law `N(0, σ² I_n)`. -/
  hasLaw_noise : ProbabilityTheory.HasLaw ε
    (ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) P
  /-- Design matrix `X` and noise vector `ε` are stochastically independent under `P`. -/
  indep_design_noise : ProbabilityTheory.IndepFun X ε P
  /-- Pointwise linear regression identity `Y = X β* + ε`. -/
  response_eq : ∀ ω, Y ω = (X ω).toEuclideanLin βStar + ε ω

/-- Each row `i` of `X` in `IsGaussianDesignModel` has marginal law `N(0, covMat)`. -/
theorem IsGaussianDesignModel.hasLaw_row {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ} {σ : ℝ}
    (h : IsGaussianDesignModel P X ε Y βStar covMat σ) (i : Fin n) :
    ProbabilityTheory.HasLaw (fun ω ↦ WithLp.toLp 2 (X ω i))
      (ProbabilityTheory.multivariateGaussian 0 covMat) P := by
  have hmeas : Measurable (fun M : Matrix (Fin n) (Fin p) ℝ ↦ WithLp.toLp 2 (M i)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j |>.comp (measurable_pi_apply i))
  have hmap := TauCeti.Probability.map_row_matrixNormalMeasure
    (0 : Matrix (Fin n) (Fin p) ℝ) Matrix.PosSemidef.one h.posSemidef_cov i
  simp only [Matrix.one_apply_eq, one_smul] at hmap
  have hmp : MeasurePreserving (fun M : Matrix (Fin n) (Fin p) ℝ ↦ WithLp.toLp 2 (M i))
      (TauCeti.Probability.matrixNormalMeasure 0 1 covMat)
      (ProbabilityTheory.multivariateGaussian 0 covMat) := ⟨hmeas, hmap⟩
  exact hmp.fun_comp_hasLaw h.hasLaw_design

/-- Canonical product probability measure realizing `IsGaussianDesignModel` on
`Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)`. -/
noncomputable def canonicalGaussianDesignMeasure (n p : ℕ) (covMat : Matrix (Fin p) (Fin p) ℝ)
    (σ : ℝ) : Measure (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) :=
  (TauCeti.Probability.matrixNormalMeasure 0 1 covMat).prod
    (ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))

/-- The canonical product space satisfies `IsGaussianDesignModel` for any `covMat.PosSemidef` and
`0 ≤ σ`. -/
theorem isGaussianDesignModel_canonical {n p : ℕ} (βStar : EuclideanSpace ℝ (Fin p))
    {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosSemidef) {σ : ℝ} (hσ : 0 ≤ σ) :
    IsGaussianDesignModel (canonicalGaussianDesignMeasure n p covMat σ)
      Prod.fst Prod.snd (fun ω ↦ ω.1.toEuclideanLin βStar + ω.2) βStar covMat σ where
  isProbability := by unfold canonicalGaussianDesignMeasure; infer_instance
  posSemidef_cov := hCov
  sigma_nonneg := hσ
  hasLaw_design := by
    unfold canonicalGaussianDesignMeasure; exact MeasureTheory.measurePreserving_fst.hasLaw
  hasLaw_noise := by
    unfold canonicalGaussianDesignMeasure; exact MeasureTheory.measurePreserving_snd.hasLaw
  indep_design_noise := ProbabilityTheory.indepFun_prod measurable_id measurable_id
  response_eq := fun _ ↦ rfl

/-- **Universal inhabitation of `IsGaussianDesignModel`.** For any dimensions `n, p`, parameter
`βStar`, positive semidefinite covariance `covMat`, and noise level `0 ≤ σ`, there exists a
probability space realizing the Gaussian random-design model. -/
theorem exists_isGaussianDesignModel (n p : ℕ) (βStar : EuclideanSpace ℝ (Fin p))
    {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosSemidef) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : Ω → Matrix (Fin n) (Fin p) ℝ) (ε Y : Ω → EuclideanSpace ℝ (Fin n)),
      IsGaussianDesignModel P X ε Y βStar covMat σ :=
  ⟨Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n), inferInstance,
    canonicalGaussianDesignMeasure n p covMat σ, Prod.fst, Prod.snd,
    fun ω ↦ ω.1.toEuclideanLin βStar + ω.2,
    isGaussianDesignModel_canonical βStar hCov hσ⟩

end Papers.arxiv_2211_00292

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter L. Bartlett, Philip M. Long, Olivier
   Bousquet, "The Dynamics of Sharpness-Aware Minimization: Bouncing Across Ravines and Drifting
   Towards Wide Minima", arXiv:2210.01513 (v2), https://arxiv.org/abs/2210.01513. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Papers.arxiv_2210_01513.OneStep

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Drifting Towards Wide Minima on Smooth Non-Quadratic Objectives

This module formalizes Section 4 (`\label{s:nonquad}`) of Bartlett, Long, and Bousquet
(`arXiv:2210.01513v2`), analyzing Sharpness-Aware Minimization (SAM) near a critical point `w_z` of
a `C^3` objective `ℓ : EuclideanSpace ℝ (Fin d) → ℝ` with `∇² ℓ(w_z) = diag(λ_1, …, λ_d)`.

1. **Local quadratic approximation and subspace invariance**: `localQuadApprox` defines
   `ℓ_q(w) = ℓ(w_z) + (1/2) ⟪w - w_z, diag(λ)(w - w_z)⟫`, conjugating SAM iterates on `ℓ_q` to
   `quadLoss lam` (`samIter_localQuadApprox_sub_eq`) and preserving zero coordinates in flat
   directions (`samIter_localQuadApprox_zero_coords`).
2. **Differentiability of the top Hessian eigenvalue**: when `∇² ℓ(w_z)` is diagonal with a simple
   top eigenvalue `λ_1 > λ_i` (`i ≠ 1`), `w ↦ (hessianMatrix ℓ w).lambdaMax` has gradient
   `∑ i, D^3 ℓ(w_z)(e_1, e_1, e_i) e_i` at `w_z` (`hasGradientAt_lambdaMax_hessianMatrix`,
   `gradient_lambdaMax_hessianMatrix`).
3. **One-step wide-minima drift theorem**: from `w_t = w_z + (s_t β_1 / λ_1) e_1` (`s_t ∈ {-1, 1}`),
   one SAM step on `ℓ` decomposes into the period-2 bounce along `e_1`, a second-order drift along
   `-∇ λ_max(∇² ℓ(w_z))`, and a third-order remainder (`sam_drift_two_lipschitz`, `sam_drift`),
   paired with `sam_drift_cubic_counterexample` and `exists_sam_drift_witness`.

## Main declarations

* `Papers.«arxiv-2210.01513».localQuadApprox`,
  `Papers.«arxiv-2210.01513».samStep_localQuadApprox_sub_eq`,
  `Papers.«arxiv-2210.01513».samIter_localQuadApprox_sub_eq`,
  `Papers.«arxiv-2210.01513».samIter_localQuadApprox_zero_coords`.
* `Papers.«arxiv-2210.01513».hasGradientAt_lambdaMax_hessianMatrix`,
  `Papers.«arxiv-2210.01513».gradient_lambdaMax_hessianMatrix`.
* `Papers.«arxiv-2210.01513».sam_drift_two_lipschitz`, `Papers.«arxiv-2210.01513».sam_drift`,
  `Papers.«arxiv-2210.01513».sam_drift_cubic_counterexample`,
  `Papers.«arxiv-2210.01513».exists_sam_drift_witness`.

## Source correspondence

* Local quadratic objective `ℓ_q` and flat-subspace invariance (`paper.tex:1584-1594`):
  `localQuadApprox`, `samIter_localQuadApprox_sub_eq`, `samIter_localQuadApprox_zero_coords`.
* Gradient of `λ_max(∇² ℓ(w))` at `w_z` (`paper.tex:1618, 1725-1730`):
  `hasGradientAt_lambdaMax_hessianMatrix`, `gradient_lambdaMax_hessianMatrix`.
* Theorem `\label{t:drift}` (`paper.tex:1600-1837`): `sam_drift_two_lipschitz`, `sam_drift`,
  `sam_drift_cubic_counterexample`, `exists_sam_drift_witness`.

## Formalization notes

* In Theorem `\label{t:drift}` (`paper.tex:1600-1628`, `arXiv:2210.01513v2`), the statement assumes
  only that `D^3 ℓ` is `B`-Lipschitz, whereas the proof (`paper.tex:1746-1750, 1770-1774`) also uses
  `B` as an upper bound on `‖D^3 ℓ(w)‖` on `Metric.closedBall w_z (β_1 / λ_1 + ρ)`. For a cubic
  polynomial objective, `D^3 ℓ` is constant (`0`-Lipschitz, `B = 0`), yet `D^3 ℓ(w_z) ≠ 0` deflects
  `∇ℓ(w_t)` away from `e_1` and produces a nonzero remainder when `B = 0`. Refuted on `d = 2` in
  `sam_drift_cubic_counterexample` and repaired in `sam_drift_two_lipschitz` and `sam_drift`; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_01513

open Filter Metric Set Topology
open scoped ContDiff InnerProductSpace Matrix.Norms.L2Operator NNReal

/-! ### Overparameterized Local Quadratic Subspace Invariance -/

section LocalQuadApprox

variable {d : ℕ}

/-- Local second-order diagonal quadratic model
`ℓ_q(w) = ℓ(w_z) + (1 / 2) ⟪w - w_z, diag(λ_1, …, λ_d) (w - w_z)⟫` around `w_z`. -/
noncomputable def localQuadApprox (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w_z : EuclideanSpace ℝ (Fin d)) (lam : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ℓ w_z + (1 / 2 : ℝ) * ⟪w - w_z, diagCLM lam (w - w_z)⟫_ℝ

/-- Definitional expansion of `localQuadApprox`. -/
theorem localQuadApprox_def (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w_z : EuclideanSpace ℝ (Fin d)) (lam : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    localQuadApprox ℓ w_z lam w = ℓ w_z + (1 / 2 : ℝ) * ⟪w - w_z, diagCLM lam (w - w_z)⟫_ℝ := by
  rw [localQuadApprox]

/-- Decomposition of `localQuadApprox` as `ℓ(w_z)` plus `quadLoss lam (w - w_z)`. -/
theorem localQuadApprox_eq_add_quadLoss (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w_z : EuclideanSpace ℝ (Fin d)) (lam : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    localQuadApprox ℓ w_z lam w = ℓ w_z + quadLoss lam (w - w_z) := by
  rw [localQuadApprox_def, quadLoss_def]

/-- Exact gradient `HasGradientAt (localQuadApprox ℓ w_z lam) (diagCLM lam (w - w_z)) w`. -/
theorem hasGradientAt_localQuadApprox (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w_z : EuclideanSpace ℝ (Fin d)) (lam : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (localQuadApprox ℓ w_z lam) (diagCLM lam (w - w_z)) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hq := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_quadLoss lam (w - w_z))
  have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ x - w_z)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) w := (hasFDerivAt_id w).sub_const w_z
  have hcomp := (hq.comp w hsub).const_add (ℓ w_z)
  have hfun : (fun x ↦ ℓ w_z + (quadLoss lam ∘ fun x ↦ x - w_z) x) = localQuadApprox ℓ w_z lam :=
    funext fun x ↦ (localQuadApprox_eq_add_quadLoss ℓ w_z lam x).symm
  rw [hfun] at hcomp; exact hcomp.congr_fderiv (by ext v; simp)

/-- Exact gradient formula `gradient (localQuadApprox ℓ w_z lam) w = diagCLM lam (w - w_z)`. -/
@[simp]
theorem gradient_localQuadApprox (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w_z : EuclideanSpace ℝ (Fin d)) (lam : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    gradient (localQuadApprox ℓ w_z lam) w = diagCLM lam (w - w_z) :=
  (hasGradientAt_localQuadApprox ℓ w_z lam w).gradient

/-- Translation conjugacy for a single SAM step on `localQuadApprox`:
`samStep (localQuadApprox ℓ w_z lam) η ρ w - w_z = samStep (quadLoss lam) η ρ (w - w_z)`. -/
theorem samStep_localQuadApprox_sub_eq (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w_z : EuclideanSpace ℝ (Fin d)) (lam : Fin d → ℝ) (η ρ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    samStep (localQuadApprox ℓ w_z lam) η ρ w - w_z = samStep (quadLoss lam) η ρ (w - w_z) := by
  rw [samStep_def, samStep_def]
  simp only [gradient_localQuadApprox, gradient_quadLoss]
  rw [add_sub_right_comm w _ w_z, sub_right_comm]

/-- Translation conjugacy across all SAM iterations on `localQuadApprox`:
`samIter (localQuadApprox ℓ w_z lam) η ρ w₀ t - w_z = samIter (quadLoss lam) η ρ (w₀ - w_z) t`. -/
theorem samIter_localQuadApprox_sub_eq (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w_z : EuclideanSpace ℝ (Fin d)) (lam : Fin d → ℝ) (η ρ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    samIter (localQuadApprox ℓ w_z lam) η ρ w₀ t - w_z =
      samIter (quadLoss lam) η ρ (w₀ - w_z) t := by
  induction t with
  | zero => simp
  | succ t ih => rw [samIter_succ, samIter_succ, samStep_localQuadApprox_sub_eq, ih]

/-- Invariance of every zero-curvature coordinate `lam i = 0` under SAM on `localQuadApprox`. -/
theorem samIter_localQuadApprox_apply_of_lam_eq_zero (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w_z : EuclideanSpace ℝ (Fin d)) {lam : Fin d → ℝ} (η ρ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) {i : Fin d} (hlam : lam i = 0) (t : ℕ) :
    samIter (localQuadApprox ℓ w_z lam) η ρ w₀ t i = w₀ i := by
  induction t with
  | zero => simp
  | succ t ih => rw [samIter_succ, samStep_def]; simp [gradient_localQuadApprox, hlam, ih]

/-- Overparameterized flat-subspace invariance: if `lam i = 0` and `(w₀ - w_z) i = 0` for all
coordinates `i` with `k ≤ i.val`, then `(samIter (localQuadApprox ℓ w_z lam) η ρ w₀ t - w_z) i = 0`
for all iterations `t : ℕ` and all `i` with `k ≤ i.val`. -/
theorem samIter_localQuadApprox_zero_coords (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w_z : EuclideanSpace ℝ (Fin d)) {lam : Fin d → ℝ} (η ρ : ℝ)
    {w₀ : EuclideanSpace ℝ (Fin d)} {k : ℕ} (hlam : ∀ i : Fin d, k ≤ i.val → lam i = 0)
    (hw₀ : ∀ i : Fin d, k ≤ i.val → (w₀ - w_z) i = 0) (t : ℕ) {i : Fin d} (hi : k ≤ i.val) :
    (samIter (localQuadApprox ℓ w_z lam) η ρ w₀ t - w_z) i = 0 := by
  change samIter (localQuadApprox ℓ w_z lam) η ρ w₀ t i - w_z i = 0
  rw [samIter_localQuadApprox_apply_of_lam_eq_zero ℓ w_z η ρ w₀ (hlam i hi) t]
  exact hw₀ i hi

end LocalQuadApprox

/-! ### Rayleigh-Quotient Differentiability of the Top Hessian Eigenvalue -/

section LambdaMaxGradient

private lemma isSymm_hessianMatrix {d : ℕ} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC2 : ContDiff ℝ 2 ℓ) (w : EuclideanSpace ℝ (Fin d)) : (hessianMatrix ℓ w).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, hessianMatrix_apply, hessianMatrix_apply]
  exact (hC2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _

private lemma inner_single_toEuclideanLin_single {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    ⟪EuclideanSpace.single i (1 : ℝ), A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
      A i j := by
  rw [← Matrix.toEuclideanCLM_apply, EuclideanSpace.inner_single_left]
  simp only [conj_trivial, one_mul]
  change Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single j (1 : ℝ)) i = A i j
  rw [Matrix.toEuclideanCLM_apply_apply]; simp [EuclideanSpace.single]

private lemma norm_toEuclideanLin_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [← Matrix.toEuclideanCLM_apply]
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x).trans_eq
    (by rw [Matrix.l2_opNorm_toEuclideanCLM])

private lemma lambdaMax_diagonal_add_bounds {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    (E : Matrix (Fin d) (Fin d) ℝ) (hE : E.IsSymm) :
    lam 0 + E 0 0 ≤ (Matrix.diagonal lam + E).lambdaMax ∧
      ((∀ i : Fin d, i ≠ 0 → lam i < lam 0) →
        ((Finset.univ.erase (0 : Fin d)) = ∅ →
          (Matrix.diagonal lam + E).lambdaMax ≤ lam 0 + E 0 0) ∧
        (∀ hne : (Finset.univ.erase (0 : Fin d)).Nonempty,
          let δ := (Finset.univ.erase (0 : Fin d)).inf' hne (fun i ↦ lam 0 - lam i)
          ‖E‖ ≤ δ / 4 →
            (Matrix.diagonal lam + E).lambdaMax ≤ lam 0 + E 0 0 + (2 / δ) * ‖E‖ ^ 2)) := by
  let A := Matrix.diagonal lam + E
  have hA : A.IsHermitian :=
    (Matrix.isHermitian_diagonal lam).add (Matrix.isHermitian_iff_isSymm.mpr hE)
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hlow : lam 0 + E 0 0 ≤ A.lambdaMax := by
    have hray := hA.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e₀
    rw [← hA.lambdaMax_eq_eigenvalues₀, he₀_norm, one_pow, mul_one,
      inner_single_toEuclideanLin_single] at hray
    simpa [A] using hray
  refine ⟨hlow, fun hgap ↦ ?_⟩
  obtain ⟨k, hk⟩ := hA.exists_eigenvalues_eq_lambdaMax
  let v : EuclideanSpace ℝ (Fin d) := hA.eigenvectorBasis k
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one k
  have hv_sq : ∑ i : Fin d, (v i) ^ 2 = 1 := by
    have hn := EuclideanSpace.norm_sq_eq v
    simp only [hv_norm, one_pow, Real.norm_eq_abs, sq_abs] at hn
    exact hn.symm
  have hv_eig : A.toEuclideanLin v = hA.eigenvalues k • v := by
    ext i; rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
    simpa [v, Matrix.mulVec, dotProduct] using congr_fun (hA.mulVec_eigenvectorBasis k) i
  have hv_ray : A.lambdaMax = ⟪v, A.toEuclideanLin v⟫_ℝ := by
    rw [hv_eig, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, hk]
  let w : EuclideanSpace ℝ (Fin d) := v - (v 0) • e₀
  have hw0 : w 0 = 0 := by simp [w, e₀]
  have hwi : ∀ i : Fin d, i ≠ 0 → w i = v i := fun i hi ↦ by
    simp [w, e₀, EuclideanSpace.single, hi.symm]
  have hw_sq : ‖w‖ ^ 2 = ∑ i ∈ Finset.univ.erase (0 : Fin d), (v i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
    simp only [Real.norm_eq_abs, sq_abs, hw0, zero_pow two_ne_zero, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hwi i (Finset.ne_of_mem_erase hi)]
  have hv0_sq : (v 0) ^ 2 = 1 - ‖w‖ ^ 2 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ (v i) ^ 2) (Finset.mem_univ 0)
    linarith [hv_sq, hw_sq]
  have hv0_abs : |v 0| ≤ 1 := by
    simpa using sq_le_sq.mp (by nlinarith [sq_nonneg ‖w‖, hv0_sq] : (v 0) ^ 2 ≤ 1 ^ 2)
  have hlin_add : ⟪v, A.toEuclideanLin v⟫_ℝ =
      ⟪v, (Matrix.diagonal lam).toEuclideanLin v⟫_ℝ + ⟪v, E.toEuclideanLin v⟫_ℝ := by
    have hmap : A.toEuclideanLin v = (Matrix.diagonal lam).toEuclideanLin v + E.toEuclideanLin v :=
      by simp [A, ← Matrix.toEuclideanCLM_apply]
    rw [hmap, inner_add_right]
  have hdiag_part : ⟪v, (Matrix.diagonal lam).toEuclideanLin v⟫_ℝ =
      lam 0 - ∑ i ∈ Finset.univ.erase (0 : Fin d), (lam 0 - lam i) * (v i) ^ 2 := by
    have h1 : ⟪v, (Matrix.diagonal lam).toEuclideanLin v⟫_ℝ = ∑ i : Fin d, lam i * (v i) ^ 2 := by
      rw [← Matrix.toEuclideanCLM_apply, ← diagCLM_def, inner_diagCLM_right]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1]
    have hsum1 := Finset.add_sum_erase Finset.univ (fun i ↦ lam i * (v i) ^ 2) (Finset.mem_univ 0)
    have hsum2 := Finset.add_sum_erase Finset.univ (fun i ↦ (v i) ^ 2) (Finset.mem_univ 0)
    have hlam0_sum :
        lam 0 * (v 0) ^ 2 + lam 0 * ∑ i ∈ Finset.univ.erase 0, (v i) ^ 2 = lam 0 := by
      linear_combination lam 0 * (hsum2.trans hv_sq)
    have hsub :
        lam 0 * ∑ i ∈ Finset.univ.erase 0, (v i) ^ 2 -
            ∑ i ∈ Finset.univ.erase 0, lam i * (v i) ^ 2 =
          ∑ i ∈ Finset.univ.erase 0, (lam 0 - lam i) * (v i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hE_part : ⟪v, E.toEuclideanLin v⟫_ℝ ≤ E 0 0 + 2 * ‖E‖ * ‖w‖ ^ 2 + 2 * ‖E‖ * ‖w‖ := by
    have hv_decomp : v = (v 0) • e₀ + w := by simp [w]
    have he00 : ⟪e₀, E.toEuclideanLin e₀⟫_ℝ = E 0 0 := inner_single_toEuclideanLin_single E 0 0
    have hE_expand : ⟪v, E.toEuclideanLin v⟫_ℝ =
        (v 0) ^ 2 * E 0 0 + v 0 * ⟪e₀, E.toEuclideanLin w⟫_ℝ +
          v 0 * ⟪w, E.toEuclideanLin e₀⟫_ℝ + ⟪w, E.toEuclideanLin w⟫_ℝ := by
      conv_lhs => rw [hv_decomp]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, he00]
      ring
    have hb1 : (v 0) ^ 2 * E 0 0 - E 0 0 ≤ ‖E‖ * ‖w‖ ^ 2 := by
      have hid : (v 0) ^ 2 * E 0 0 - E 0 0 = -(E 0 0) * ‖w‖ ^ 2 := by
        linear_combination E 0 0 * hv0_sq
      have hE00 : |E 0 0| ≤ ‖E‖ := by simpa [Real.norm_eq_abs] using E.norm_apply_le_l2_opNorm 0 0
      rw [hid]
      exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hE00) (sq_nonneg _)
    have hcross : ∀ x y : EuclideanSpace ℝ (Fin d),
        v 0 * ⟪x, E.toEuclideanLin y⟫_ℝ ≤ ‖E‖ * ‖x‖ * ‖y‖ := fun x y ↦ by
      calc v 0 * ⟪x, E.toEuclideanLin y⟫_ℝ
          ≤ |v 0| * |⟪x, E.toEuclideanLin y⟫_ℝ| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ 1 * (‖x‖ * ‖E.toEuclideanLin y‖) :=
            mul_le_mul hv0_abs (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
        _ ≤ 1 * (‖x‖ * (‖E‖ * ‖y‖)) := by gcongr; exact norm_toEuclideanLin_le E y
        _ = ‖E‖ * ‖x‖ * ‖y‖ := by ring
    have hb2 : v 0 * ⟪e₀, E.toEuclideanLin w⟫_ℝ ≤ ‖E‖ * ‖w‖ :=
      (hcross e₀ w).trans_eq (by rw [he₀_norm]; ring)
    have hb3 : v 0 * ⟪w, E.toEuclideanLin e₀⟫_ℝ ≤ ‖E‖ * ‖w‖ :=
      (hcross w e₀).trans_eq (by rw [he₀_norm]; ring)
    have hb4 : ⟪w, E.toEuclideanLin w⟫_ℝ ≤ ‖E‖ * ‖w‖ ^ 2 :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le E w) (norm_nonneg w)).trans_eq
          (by ring))
    linarith
  refine ⟨fun hemp ↦ ?_, fun hne hE_small ↦ ?_⟩
  · have hw_zero : ‖w‖ = 0 := sq_eq_zero_iff.mp (by simp [hw_sq, hemp])
    have hsum0 : ∑ i ∈ Finset.univ.erase (0 : Fin d), (lam 0 - lam i) * (v i) ^ 2 = 0 := by
      simp [hemp]
    have hE0 : ⟪v, E.toEuclideanLin v⟫_ℝ ≤ E 0 0 := by simpa [hw_zero] using hE_part
    linarith
  · let δ := (Finset.univ.erase (0 : Fin d)).inf' hne (fun i ↦ lam 0 - lam i)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i hi ↦
      sub_pos.mpr (hgap i (Finset.ne_of_mem_erase hi))
    have hsum_ge :
        δ * ‖w‖ ^ 2 ≤ ∑ i ∈ Finset.univ.erase (0 : Fin d), (lam 0 - lam i) * (v i) ^ 2 := by
      rw [hw_sq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ hi) (sq_nonneg _)
    have hquad_bound : -(δ - 2 * ‖E‖) * ‖w‖ ^ 2 + 2 * ‖E‖ * ‖w‖ ≤ (2 / δ) * ‖E‖ ^ 2 := by
      have hstep1 : -(δ - 2 * ‖E‖) * ‖w‖ ^ 2 ≤ -(δ / 2) * ‖w‖ ^ 2 := by nlinarith [sq_nonneg ‖w‖]
      have hstep2 : -(δ / 2) * ‖w‖ ^ 2 + 2 * ‖E‖ * ‖w‖ ≤ 2 * ‖E‖ ^ 2 / δ := by
        rw [le_div_iff₀ hδ_pos]; nlinarith [sq_nonneg (δ * ‖w‖ - 2 * ‖E‖)]
      linarith [show 2 * ‖E‖ ^ 2 / δ = (2 / δ) * ‖E‖ ^ 2 by ring]
    linarith [hv_ray, hlin_add, hdiag_part, hE_part, hsum_ge, hquad_bound]

private lemma iteratedFDeriv_three_apply_eq {d : ℕ} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d)} (u₁ u₂ u₃ : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 3 ℓ w ![u₁, u₂, u₃] = fderiv ℝ (fderiv ℝ (fderiv ℝ ℓ)) w u₁ u₂ u₃ := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]; rfl

private lemma inner_fderiv_hessianOperator_eq_iteratedFDeriv {d : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hC3 : ContDiff ℝ 3 ℓ)
    (w u v z : EuclideanSpace ℝ (Fin d)) :
    ⟪fderiv ℝ (TauCeti.hessianOperator ℓ) w u v, z⟫_ℝ = iteratedFDeriv ℝ 3 ℓ w ![v, z, u] := by
  rw [hC3.contDiffAt.fderiv_hessianOperator_apply u, TauCeti.inner_hessianOperator_left,
    TauCeti.fderiv_fderiv_fderiv_apply hC3.contDiffAt u v z, iteratedFDeriv_three_apply_eq]

/-- Differentiability and exact gradient of `w ↦ (hessianMatrix ℓ w).lambdaMax` at a point `w_z`
where `hessianMatrix ℓ w_z = Matrix.diagonal lam` has a simple largest eigenvalue at index `0`. -/
theorem hasGradientAt_lambdaMax_hessianMatrix {d : ℕ} [NeZero d]
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hC3 : ContDiff ℝ 3 ℓ)
    {w_z : EuclideanSpace ℝ (Fin d)} {lam : Fin d → ℝ}
    (hhess : hessianMatrix ℓ w_z = Matrix.diagonal lam)
    (hlam_gap : ∀ i : Fin d, i ≠ 0 → lam i < lam 0) :
    HasGradientAt (fun w ↦ (hessianMatrix ℓ w).lambdaMax)
      (WithLp.toLp 2 fun i ↦ iteratedFDeriv ℝ 3 ℓ w_z
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, EuclideanSpace.single i 1])
      w_z := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  let g : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦
    iteratedFDeriv ℝ 3 ℓ w_z ![e₀, e₀, EuclideanSpace.single i 1]
  have hC2 : ContDiff ℝ 2 ℓ := hC3.of_le (by norm_num)
  have hH_diff : DifferentiableAt ℝ (TauCeti.hessianOperator ℓ) w_z :=
    (hC3.contDiffAt.contDiffAt_hessianOperator (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h00_eq : ∀ w, hessianMatrix ℓ w 0 0 = ⟪TauCeti.hessianOperator ℓ w e₀, e₀⟫_ℝ := fun w ↦ by
    rw [hessianMatrix_apply, TauCeti.inner_hessianOperator_left]
  have h00_fderiv : HasFDerivAt (fun w ↦ hessianMatrix ℓ w 0 0)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g) w_z := by
    have hcurve :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) e₀).hasFDerivAt.comp w_z
        hH_diff.hasFDerivAt).inner ℝ (hasFDerivAt_const e₀ w_z)
    simp only [funext h00_eq]; refine hcurve.congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply, inner_zero_right, zero_add,
      ContinuousLinearMap.apply_apply, InnerProductSpace.toDual_apply_apply]
    rw [inner_fderiv_hessianOperator_eq_iteratedFDeriv hC3 w_z v e₀ e₀,
      iteratedFDeriv_three_apply_eq]
    have hv_sum : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
    conv_lhs => rw [hv_sum]
    rw [map_sum, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, ← iteratedFDeriv_three_apply_eq]; simp [g]
  let E : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun w ↦ hessianMatrix ℓ w - Matrix.diagonal lam
  have hE_norm : ∀ w, ‖E w‖ = ‖TauCeti.hessianOperator ℓ w - TauCeti.hessianOperator ℓ w_z‖ := by
    intro w; rw [← Matrix.l2_opNorm_toEuclideanCLM (E w), map_sub, toEuclideanCLM_hessianMatrix,
      ← hhess, toEuclideanCLM_hessianMatrix]
  have hH_bigO := hH_diff.isBigO_sub
  have hrem_littleO :
      (fun w ↦ (hessianMatrix ℓ w).lambdaMax - hessianMatrix ℓ w 0 0) =o[𝓝 w_z]
        (fun w ↦ w - w_z) := by
    have hdecomp : ∀ w, hessianMatrix ℓ w = Matrix.diagonal lam + E w := fun w ↦ by simp [E]
    have h00_w : ∀ w, lam 0 + E w 0 0 = hessianMatrix ℓ w 0 0 := fun w ↦ by simp [E]
    have hbounds := fun w ↦
      lambdaMax_diagonal_add_bounds (lam := lam) (E w)
        ((isSymm_hessianMatrix hC2 w).sub (Matrix.isSymm_diagonal lam))
    by_cases hemp : Finset.univ.erase (0 : Fin d) = ∅
    · refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ Filter.Eventually.of_forall fun w ↦ ?_
      obtain ⟨hlow, hup⟩ := hbounds w
      have hup0 := (hup hlam_gap).1 hemp
      rw [← hdecomp w, h00_w w] at hlow hup0
      rw [show (hessianMatrix ℓ w).lambdaMax - hessianMatrix ℓ w 0 0 = 0 by linarith, norm_zero]
      positivity
    · have hne := Finset.nonempty_iff_ne_empty.mpr hemp
      let δ := (Finset.univ.erase (0 : Fin d)).inf' hne (fun i ↦ lam 0 - lam i)
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i hi ↦
        sub_pos.mpr (hlam_gap i (Finset.ne_of_mem_erase hi))
      have hH_cont :
          Tendsto (fun w ↦ ‖TauCeti.hessianOperator ℓ w - TauCeti.hessianOperator ℓ w_z‖)
            (𝓝 w_z) (𝓝 0) := by
        simpa using (tendsto_sub_nhds_zero_iff.mpr hH_diff.continuousAt).norm
      have hev_small : ∀ᶠ w in 𝓝 w_z, ‖E w‖ ≤ δ / 4 := by
        simpa only [hE_norm] using hH_cont.eventually (Iic_mem_nhds (by positivity))
      have hbigO_sq :
          (fun w ↦ (hessianMatrix ℓ w).lambdaMax - hessianMatrix ℓ w 0 0) =O[𝓝 w_z]
            (fun w ↦ ‖TauCeti.hessianOperator ℓ w - TauCeti.hessianOperator ℓ w_z‖ ^ 2) := by
        refine Asymptotics.IsBigO.of_bound (2 / δ) (hev_small.mono fun w hw ↦ ?_)
        obtain ⟨hlow, hup⟩ := hbounds w
        have hup_δ := (hup hlam_gap).2 hne hw
        rw [← hdecomp w, h00_w w] at hlow hup_δ
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith), Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _), ← hE_norm w]
        linarith
      have h1 :
          (fun w ↦ ‖TauCeti.hessianOperator ℓ w - TauCeti.hessianOperator ℓ w_z‖ ^ 2) =O[𝓝 w_z]
            (fun w ↦ ‖w - w_z‖ ^ 2) := by simpa [sq] using hH_bigO.norm_norm.mul hH_bigO.norm_norm
      have h2 : (fun w ↦ ‖w - w_z‖ ^ 2) =o[𝓝 w_z] (fun w ↦ w - w_z) := by
        refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
        have htend : Tendsto (fun w ↦ ‖w - w_z‖) (𝓝 w_z) (𝓝 0) := by
          simpa using (tendsto_sub_nhds_zero_iff.mpr (continuousAt_id (x := w_z))).norm
        filter_upwards [htend.eventually (Iic_mem_nhds hε)] with w hw
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
        exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      exact hbigO_sq.trans_isLittleO (h1.trans_isLittleO h2)
  have hbase_eq : (hessianMatrix ℓ w_z).lambdaMax = hessianMatrix ℓ w_z 0 0 := by
    have h0 : ‖(hessianMatrix ℓ w_z).lambdaMax - hessianMatrix ℓ w_z 0 0‖ ≤ 1 * ‖w_z - w_z‖ :=
      mem_of_mem_nhds (Asymptotics.isLittleO_iff.mp hrem_littleO one_pos)
    simp only [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h0
    exact h0
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO]
  refine (hrem_littleO.add (hasFDerivAt_iff_isLittleO.mp h00_fderiv)).congr_left fun w ↦ ?_
  rw [hbase_eq]; ring

/-- Explicit coordinate formula for `gradient (fun w ↦ (hessianMatrix ℓ w).lambdaMax) w_z` at a
point `w_z` where `hessianMatrix ℓ w_z = Matrix.diagonal lam` has a simple largest eigenvalue at
index `0`. -/
theorem gradient_lambdaMax_hessianMatrix {d : ℕ} [NeZero d]
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hC3 : ContDiff ℝ 3 ℓ)
    {w_z : EuclideanSpace ℝ (Fin d)} {lam : Fin d → ℝ}
    (hhess : hessianMatrix ℓ w_z = Matrix.diagonal lam)
    (hlam_gap : ∀ i : Fin d, i ≠ 0 → lam i < lam 0) :
    gradient (fun w ↦ (hessianMatrix ℓ w).lambdaMax) w_z =
      WithLp.toLp 2 fun i ↦ iteratedFDeriv ℝ 3 ℓ w_z
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, EuclideanSpace.single i 1] :=
  (hasGradientAt_lambdaMax_hessianMatrix hC3 hhess hlam_gap).gradient

end LambdaMaxGradient

/-! ### Wide-Minima Drift Theorem -/

section WideMinimaDrift

private lemma norm_le_of_inner_eq_multilinear {d : ℕ} {y u v : EuclideanSpace ℝ (Fin d)}
    {M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin d)) ℝ}
    (h : ∀ z, ⟪y, z⟫_ℝ = M ![v, z, u]) : ‖y‖ ≤ ‖M‖ * ‖u‖ * ‖v‖ := by
  by_cases hy : y = 0
  · rw [hy, norm_zero]; positivity
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hsq : ‖y‖ ^ 2 ≤ (‖M‖ * ‖u‖ * ‖v‖) * ‖y‖ := by
      calc ‖y‖ ^ 2 = ⟪y, y⟫_ℝ := (real_inner_self_eq_norm_sq y).symm
        _ = M ![v, y, u] := h y
        _ ≤ ‖M ![v, y, u]‖ := Real.le_norm_self _
        _ ≤ ‖M‖ * ∏ k : Fin 3, ‖![v, y, u] k‖ := M.le_opNorm ![v, y, u]
        _ = (‖M‖ * ‖u‖ * ‖v‖) * ‖y‖ := by
            rw [Fin.prod_univ_three]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    nlinarith

private lemma norm_fderiv_hessianOperator_apply_le {d : ℕ} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC3 : ContDiff ℝ 3 ℓ) (w u v : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (TauCeti.hessianOperator ℓ) w u v‖ ≤ ‖iteratedFDeriv ℝ 3 ℓ w‖ * ‖u‖ * ‖v‖ :=
  norm_le_of_inner_eq_multilinear fun z ↦ inner_fderiv_hessianOperator_eq_iteratedFDeriv hC3 w u v z

private lemma norm_fderiv_hessianOperator_le {d : ℕ} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC3 : ContDiff ℝ 3 ℓ) (w : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (TauCeti.hessianOperator ℓ) w‖ ≤ ‖iteratedFDeriv ℝ 3 ℓ w‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      norm_fderiv_hessianOperator_apply_le hC3 w u v

private lemma norm_fderiv_hessianOperator_sub_apply_le {d : ℕ} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC3 : ContDiff ℝ 3 ℓ) (w₁ w₂ u v : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (TauCeti.hessianOperator ℓ) w₁ u v -
        fderiv ℝ (TauCeti.hessianOperator ℓ) w₂ u v‖ ≤
      ‖iteratedFDeriv ℝ 3 ℓ w₁ - iteratedFDeriv ℝ 3 ℓ w₂‖ * ‖u‖ * ‖v‖ :=
  norm_le_of_inner_eq_multilinear fun z ↦ by
    rw [inner_sub_left, sub_apply, inner_fderiv_hessianOperator_eq_iteratedFDeriv hC3 w₁ u v z,
      inner_fderiv_hessianOperator_eq_iteratedFDeriv hC3 w₂ u v z]

private lemma fderiv_hessianOperator_single_zero_eq_gradient_lambdaMax {d : ℕ} [NeZero d]
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hC3 : ContDiff ℝ 3 ℓ)
    {w_z : EuclideanSpace ℝ (Fin d)} {lam : Fin d → ℝ}
    (hhess : hessianMatrix ℓ w_z = Matrix.diagonal lam)
    (hlam_gap : ∀ i : Fin d, i ≠ 0 → lam i < lam 0) :
    fderiv ℝ (TauCeti.hessianOperator ℓ) w_z
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      gradient (fun w ↦ (hessianMatrix ℓ w).lambdaMax) w_z := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  rw [gradient_lambdaMax_hessianMatrix hC3 hhess hlam_gap]
  ext i
  have hi_inner : (fderiv ℝ (TauCeti.hessianOperator ℓ) w_z e₀ e₀) i =
      ⟪fderiv ℝ (TauCeti.hessianOperator ℓ) w_z e₀ e₀, EuclideanSpace.single i 1⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  rw [hi_inner, inner_fderiv_hessianOperator_eq_iteratedFDeriv hC3 w_z e₀ e₀
    (EuclideanSpace.single i 1)]
  change iteratedFDeriv ℝ 3 ℓ w_z ![e₀, EuclideanSpace.single i 1, e₀] =
    iteratedFDeriv ℝ 3 ℓ w_z ![e₀, e₀, EuclideanSpace.single i 1]
  rw [iteratedFDeriv_three_apply_eq, iteratedFDeriv_three_apply_eq]
  exact TauCeti.fderiv_fderiv_fderiv_apply_comm hC3.contDiffAt (by norm_num) e₀
    (EuclideanSpace.single i 1) e₀

private lemma norm_diagCLM_le {d : ℕ} [NeZero d] {lam : Fin d → ℝ} (hlam0 : 0 ≤ lam 0)
    (hlam_abs : ∀ i : Fin d, |lam i| ≤ lam 0) : ‖diagCLM lam‖ ≤ lam 0 := by
  refine ContinuousLinearMap.opNorm_le_bound _ hlam0 fun x ↦ ?_
  have hsq : ‖diagCLM lam x‖ ^ 2 ≤ (lam 0 * ‖x‖) ^ 2 := by
    rw [norm_diagCLM_sq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    have hi_sq : (lam i) ^ 2 ≤ (lam 0) ^ 2 := by
      have := hlam_abs i; rwa [← sq_abs, sq_le_sq, abs_abs, abs_of_nonneg hlam0]
    exact mul_le_mul_of_nonneg_right hi_sq (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hlam0 (norm_nonneg x)) hsq

private lemma norm_curve_le_of_second_deriv_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F F' F'' : ℝ → E} {r a b : ℝ} (hr : 0 ≤ r)
    (hF0 : F 0 = 0) (hF'0 : F' 0 = 0)
    (hF' : ∀ t : ℝ, HasDerivAt F (F' t) t) (hF'' : ∀ t : ℝ, HasDerivAt F' (F'' t) t)
    (hbound : ∀ t ∈ Icc 0 r, ‖F'' t‖ ≤ a + b * t) :
    ‖F r‖ ≤ a * r ^ 2 / 2 + b * r ^ 3 / 6 := by
  have hB₁ : ∀ t : ℝ, HasDerivAt (fun s ↦ a * s + b * s ^ 2 / 2) (a + b * t) t := fun t ↦
    (((hasDerivAt_id' t).const_mul a).add
      (((hasDerivAt_pow 2 t).const_mul b).div_const 2)).congr_deriv (by ring)
  have hstep1 : ∀ ⦃t : ℝ⦄, t ∈ Icc 0 r → ‖F' t‖ ≤ a * t + b * t ^ 2 / 2 :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t _ ↦ (hF'' t).continuousAt.continuousWithinAt) (fun t _ ↦ (hF'' t).hasDerivWithinAt)
      (by simp [hF'0]) hB₁ (fun t ht ↦ hbound t ⟨ht.1, ht.2.le⟩)
  have hB₂ :
      ∀ t : ℝ, HasDerivAt (fun s ↦ a * s ^ 2 / 2 + b * s ^ 3 / 6) (a * t + b * t ^ 2 / 2) t :=
    fun t ↦
      ((((hasDerivAt_pow 2 t).const_mul a).div_const 2).add
        (((hasDerivAt_pow 3 t).const_mul b).div_const 6)).congr_deriv (by ring)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hF' t).continuousAt.continuousWithinAt) (fun t _ ↦ (hF' t).hasDerivWithinAt)
    (by simp [hF0]) hB₂ (fun t ht ↦ hstep1 ⟨ht.1, ht.2.le⟩) ⟨hr, le_rfl⟩

private lemma hasDerivAt_ray_gradient_hessian {d : ℕ} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC3 : ContDiff ℝ 3 ℓ) (w_z v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gradient ℓ (w_z + s • v))
        (TauCeti.hessianOperator ℓ (w_z + t • v) v) t ∧
      HasDerivAt (fun s : ℝ ↦ TauCeti.hessianOperator ℓ (w_z + s • v) v)
        (fderiv ℝ (TauCeti.hessianOperator ℓ) (w_z + t • v) v v) t := by
  have hC2 : ContDiff ℝ 2 ℓ := hC3.of_le (by norm_num)
  have hH_diff : Differentiable ℝ (TauCeti.hessianOperator ℓ) :=
    (hC3.contDiff_hessianOperator (m := 1) (by norm_num)).differentiable one_ne_zero
  have hγ : HasDerivAt (fun s : ℝ ↦ w_z + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add w_z
  refine ⟨hC2.contDiffAt.hasDerivAt_gradient_comp hγ, ?_⟩
  exact ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).hasFDerivAt.comp (w_z + t • v)
    (hH_diff (w_z + t • v)).hasFDerivAt).comp_hasDerivAt t hγ

private lemma gradient_ray_taylor_three {d : ℕ} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC3 : ContDiff ℝ 3 ℓ) {B₃ : NNReal} (hLip₃ : LipschitzWith B₃ (iteratedFDeriv ℝ 3 ℓ))
    {w_z v : EuclideanSpace ℝ (Fin d)} (hgrad0 : gradient ℓ w_z = 0) (hv : ‖v‖ = 1)
    {R : ℝ} (hR : 0 ≤ R) :
    ‖gradient ℓ (w_z + R • v) - R • TauCeti.hessianOperator ℓ w_z v -
        (R ^ 2 / 2) • fderiv ℝ (TauCeti.hessianOperator ℓ) w_z v v‖ ≤
      (B₃ : ℝ) * R ^ 3 / 6 := by
  let g₂ := fderiv ℝ (TauCeti.hessianOperator ℓ) w_z v v
  have hF' : ∀ t : ℝ,
      HasDerivAt
        (fun s ↦ gradient ℓ (w_z + s • v) - s • TauCeti.hessianOperator ℓ w_z v - (s ^ 2 / 2) • g₂)
        (TauCeti.hessianOperator ℓ (w_z + t • v) v - TauCeti.hessianOperator ℓ w_z v - t • g₂) t :=
    fun t ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ s • TauCeti.hessianOperator ℓ w_z v)
          (TauCeti.hessianOperator ℓ w_z v) t := by
        simpa only [one_smul] using (hasDerivAt_id' t).smul_const (TauCeti.hessianOperator ℓ w_z v)
      have hd2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) • g₂) (t • g₂) t :=
        (((hasDerivAt_pow 2 t).div_const 2).smul_const g₂).congr_deriv (by congr 1; ring)
      exact (((hasDerivAt_ray_gradient_hessian hC3 w_z v t).1).fun_sub hd1).fun_sub hd2
  have hF'' : ∀ t : ℝ,
      HasDerivAt
        (fun s ↦ TauCeti.hessianOperator ℓ (w_z + s • v) v - TauCeti.hessianOperator ℓ w_z v -
          s • g₂)
        (fderiv ℝ (TauCeti.hessianOperator ℓ) (w_z + t • v) v v - g₂) t := fun t ↦ by
    have hd2 : HasDerivAt (fun s : ℝ ↦ s • g₂) g₂ t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const g₂
    exact (((hasDerivAt_ray_gradient_hessian hC3 w_z v t).2).sub_const _).fun_sub hd2
  have hbound : ∀ t ∈ Icc 0 R,
      ‖fderiv ℝ (TauCeti.hessianOperator ℓ) (w_z + t • v) v v - g₂‖ ≤ 0 + (B₃ : ℝ) * t := by
    intro t ht; rw [zero_add]
    calc ‖fderiv ℝ (TauCeti.hessianOperator ℓ) (w_z + t • v) v v -
            fderiv ℝ (TauCeti.hessianOperator ℓ) w_z v v‖
        ≤ ‖iteratedFDeriv ℝ 3 ℓ (w_z + t • v) - iteratedFDeriv ℝ 3 ℓ w_z‖ * ‖v‖ * ‖v‖ :=
          norm_fderiv_hessianOperator_sub_apply_le hC3 (w_z + t • v) w_z v v
      _ ≤ ((B₃ : ℝ) * ‖(w_z + t • v) - w_z‖) * 1 * 1 := by
          rw [hv]; gcongr; simpa [dist_eq_norm] using hLip₃.dist_le_mul (w_z + t • v) w_z
      _ = (B₃ : ℝ) * t := by simp [norm_smul, hv, abs_of_nonneg ht.1]
  have hb := norm_curve_le_of_second_deriv_bound hR (by simp [hgrad0]) (by simp) hF' hF'' hbound
  linarith

private lemma gradient_ray_taylor_two {d : ℕ} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC3 : ContDiff ℝ 3 ℓ) {B₂ R r : ℝ} {w_z v : EuclideanSpace ℝ (Fin d)}
    (hgrad0 : gradient ℓ w_z = 0) (hv : ‖v‖ = 1) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hbound₃ : ∀ w ∈ Metric.closedBall w_z R, ‖iteratedFDeriv ℝ 3 ℓ w‖ ≤ B₂) :
    ‖gradient ℓ (w_z + r • v) - r • TauCeti.hessianOperator ℓ w_z v‖ ≤ B₂ * r ^ 2 / 2 := by
  have hF' : ∀ t : ℝ,
      HasDerivAt (fun s ↦ gradient ℓ (w_z + s • v) - s • TauCeti.hessianOperator ℓ w_z v)
        (TauCeti.hessianOperator ℓ (w_z + t • v) v - TauCeti.hessianOperator ℓ w_z v) t :=
    fun t ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ s • TauCeti.hessianOperator ℓ w_z v)
          (TauCeti.hessianOperator ℓ w_z v) t := by
        simpa only [one_smul] using (hasDerivAt_id' t).smul_const (TauCeti.hessianOperator ℓ w_z v)
      exact ((hasDerivAt_ray_gradient_hessian hC3 w_z v t).1).fun_sub hd1
  have hF'' : ∀ t : ℝ,
      HasDerivAt
        (fun s ↦ TauCeti.hessianOperator ℓ (w_z + s • v) v - TauCeti.hessianOperator ℓ w_z v)
        (fderiv ℝ (TauCeti.hessianOperator ℓ) (w_z + t • v) v v) t :=
    fun t ↦ ((hasDerivAt_ray_gradient_hessian hC3 w_z v t).2).sub_const _
  have hbound : ∀ t ∈ Icc 0 r,
      ‖fderiv ℝ (TauCeti.hessianOperator ℓ) (w_z + t • v) v v‖ ≤ B₂ + 0 * t := by
    intro t ht; rw [zero_mul, add_zero]
    have hmem : w_z + t • v ∈ Metric.closedBall w_z R := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hn : ‖(w_z + t • v) - w_z‖ = t := by simp [norm_smul, hv, abs_of_nonneg ht.1]
      linarith [ht.2]
    calc ‖fderiv ℝ (TauCeti.hessianOperator ℓ) (w_z + t • v) v v‖
        ≤ ‖iteratedFDeriv ℝ 3 ℓ (w_z + t • v)‖ * ‖v‖ * ‖v‖ :=
          norm_fderiv_hessianOperator_apply_le hC3 (w_z + t • v) v v
      _ = ‖iteratedFDeriv ℝ 3 ℓ (w_z + t • v)‖ := by rw [hv]; ring
      _ ≤ B₂ := hbound₃ (w_z + t • v) hmem
  have hb := norm_curve_le_of_second_deriv_bound hr (by simp [hgrad0]) (by simp) hF' hF'' hbound
  linarith

private lemma unit_gradient_perturbation_bound {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)} {β q : ℝ}
    (hv : ‖v‖ = 1) (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q < 1) (herr : ‖u - β • v‖ ≤ q * β) :
    0 < ‖u‖ ∧ ‖(1 / ‖u‖) • u - v‖ ≤ 2 * q / (1 - q) := by
  have h1q_pos : 0 < 1 - q := by linarith
  have hβv_norm : ‖β • v‖ = β := by rw [norm_smul, hv, Real.norm_eq_abs, abs_of_pos hβ, mul_one]
  have hnorm_diff : |‖u‖ - β| ≤ q * β := by
    have htri := abs_norm_sub_norm_le u (β • v); rw [hβv_norm] at htri; exact htri.trans herr
  have hu_lower : β * (1 - q) ≤ ‖u‖ := by linarith [(abs_le.mp hnorm_diff).1]
  have hu_pos : 0 < ‖u‖ := (mul_pos hβ h1q_pos).trans_le hu_lower
  refine ⟨hu_pos, ?_⟩
  let ξ := u - β • v
  have hvec_id : (1 / ‖u‖) • u - v = (β / ‖u‖ - 1) • v + (1 / ‖u‖) • ξ := by
    ext i; simp only [ξ, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hu_pos.ne']; ring
  rw [hvec_id]
  have htri := norm_add_le ((β / ‖u‖ - 1) • v) ((1 / ‖u‖) • ξ)
  have ht1 : ‖(β / ‖u‖ - 1) • v‖ = |β - ‖u‖| / ‖u‖ := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs,
      show β / ‖u‖ - 1 = (β - ‖u‖) / ‖u‖ by field_simp [hu_pos.ne'], abs_div, abs_of_pos hu_pos]
  have ht2 : ‖(1 / ‖u‖) • ξ‖ = ‖ξ‖ / ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hu_pos), one_div_mul_eq_div]
  have hsum_num : |β - ‖u‖| / ‖u‖ + ‖ξ‖ / ‖u‖ ≤ 2 * q * β / ‖u‖ := by
    rw [← add_div, div_le_div_iff_of_pos_right hu_pos, abs_sub_comm]; dsimp [ξ]; linarith
  have hden_step : 2 * q * β / ‖u‖ ≤ 2 * q * β / (β * (1 - q)) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hβ h1q_pos) hu_lower
  have hcancel : 2 * q * β / (β * (1 - q)) = 2 * q / (1 - q) := by field_simp [hβ.ne', h1q_pos.ne']
  linarith

/-- **Wide-minima drift theorem (two-constant formulation)**: for a `C^3` objective `ℓ` on
`EuclideanSpace ℝ (Fin d)` whose third Fréchet derivative is `B₃`-Lipschitz and bounded in norm by
`B₂` on `Metric.closedBall w_z (samBeta lam η ρ 0 / lam 0 + ρ)` around a critical point `w_z` with
diagonal Hessian `Matrix.diagonal lam` (`0 < lam 0`, `lam i < lam 0` for `i ≠ 0`,
`|lam i| ≤ lam 0`), if `0 < ρ`, `0 < η`, `η * lam 0 < 1`, `B₂ * η * ρ ≤ 1`, and
`s_t ∈ {-1, 1}`, then a single SAM step from `w_t = w_z + (s_t β_1 / λ_1) e_1` decomposes into the
period-2 bounce along `e_1`, a second-order drift along `-∇ λ_max(∇² ℓ(w_z))`, and a remainder of
norm at most `η ρ² (((1 + η λ_1)³ / 6) ρ B₃ + 2 (2 λ_1 + B₂ ρ) η B₂)`. -/
theorem sam_drift_two_lipschitz {d : ℕ} [NeZero d]
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hC3 : ContDiff ℝ 3 ℓ)
    {B₃ : NNReal} (hLip₃ : LipschitzWith B₃ (iteratedFDeriv ℝ 3 ℓ))
    {B₂ : ℝ} (hB₂_nonneg : 0 ≤ B₂) {w_z : EuclideanSpace ℝ (Fin d)} {lam : Fin d → ℝ} {η ρ s_t : ℝ}
    (hbound₃ : ∀ w ∈ Metric.closedBall w_z (samBeta lam η ρ 0 / lam 0 + ρ),
      ‖iteratedFDeriv ℝ 3 ℓ w‖ ≤ B₂)
    (hgrad0 : gradient ℓ w_z = 0) (hhess : hessianMatrix ℓ w_z = Matrix.diagonal lam)
    (hlam0_pos : 0 < lam 0) (hlam_gap : ∀ i : Fin d, i ≠ 0 → lam i < lam 0)
    (hlam_abs : ∀ i : Fin d, |lam i| ≤ lam 0) (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η * lam 0 < 1) (hB₂ : B₂ * η * ρ ≤ 1) (hs : s_t = -1 ∨ s_t = 1) :
    let w_t : EuclideanSpace ℝ (Fin d) :=
      w_z + (s_t * samBeta lam η ρ 0 / lam 0) • EuclideanSpace.single 0 1
    ∃ ζ : EuclideanSpace ℝ (Fin d), ‖ζ‖ ≤ 1 ∧
      samStep ℓ η ρ w_t - w_t =
        -(2 * (η * ρ * lam 0 * s_t / (2 - η * lam 0))) • EuclideanSpace.single 0 1 -
          (η * ρ ^ 2 / 2 * (1 + η * lam 0 / (2 - η * lam 0)) ^ 2) •
            gradient (fun w ↦ (hessianMatrix ℓ w).lambdaMax) w_z +
          (η * ρ ^ 2 *
            ((1 + η * lam 0) ^ 3 / 6 * ρ * (B₃ : ℝ) + 2 * (2 * lam 0 + B₂ * ρ) * η * B₂)) • ζ := by
  intro w_t
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  let β₁ : ℝ := samBeta lam η ρ 0
  let r_t : ℝ := β₁ / lam 0
  let R : ℝ := r_t + ρ
  let v : EuclideanSpace ℝ (Fin d) := s_t • e₀
  let g_max : EuclideanSpace ℝ (Fin d) := gradient (fun w ↦ (hessianMatrix ℓ w).lambdaMax) w_z
  have hH_diff : Differentiable ℝ (TauCeti.hessianOperator ℓ) :=
    (hC3.contDiff_hessianOperator (m := 1) (by norm_num)).differentiable one_ne_zero
  have hgrad_diff : Differentiable ℝ (gradient ℓ) :=
    (hC3.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hd2_pos : 0 < 2 - η * lam 0 := by linarith
  have hβ₁_pos : 0 < β₁ := by dsimp [β₁]; rw [samBeta_def]; positivity
  have hr_t_pos : 0 < r_t := div_pos hβ₁_pos hlam0_pos
  have hR_pos : 0 < R := add_pos hr_t_pos hρ
  have hs_sq : s_t ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_abs : |s_t| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hv_norm : ‖v‖ = 1 := by simp [v, e₀, norm_smul, hs_abs]
  have hH_wz : TauCeti.hessianOperator ℓ w_z = diagCLM lam := by
    rw [← toEuclideanCLM_hessianMatrix, hhess, ← diagCLM_def]
  have hH_wz_v : TauCeti.hessianOperator ℓ w_z v = lam 0 • v := by
    rw [hH_wz]; ext i
    simp only [v, e₀, map_smul, diagCLM_single, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply]
    split_ifs <;> ring
  have hfderivH_wz_v : fderiv ℝ (TauCeti.hessianOperator ℓ) w_z v v = g_max := by
    have hbilin : fderiv ℝ (TauCeti.hessianOperator ℓ) w_z v v =
        (s_t ^ 2) • fderiv ℝ (TauCeti.hessianOperator ℓ) w_z e₀ e₀ := by
      simp [v, map_smul, smul_smul, sq]
    rw [hbilin, hs_sq, one_smul]
    exact fderiv_hessianOperator_single_zero_eq_gradient_lambdaMax hC3 hhess hlam_gap
  let w_tilde : EuclideanSpace ℝ (Fin d) := w_z + R • v
  let rem_tilde :=
    gradient ℓ w_tilde - R • TauCeti.hessianOperator ℓ w_z v - (R ^ 2 / 2) • g_max
  have hrem_tilde : ‖rem_tilde‖ ≤ (B₃ : ℝ) * R ^ 3 / 6 := by
    dsimp only [rem_tilde, w_tilde]; rw [← hfderivH_wz_v]
    exact gradient_ray_taylor_three hC3 hLip₃ hgrad0 hv_norm hR_pos.le
  have hw_t_eq : w_t = w_z + r_t • v := by
    ext i; simp only [w_t, r_t, β₁, v, e₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  let q : ℝ := B₂ * β₁ / (2 * (lam 0) ^ 2)
  have hB₂_β₁_le : B₂ * β₁ ≤ (lam 0) ^ 2 := by
    dsimp [β₁]; rw [samBeta_def, ← mul_div_assoc, div_le_iff₀ hd2_pos]
    have h1 : B₂ * (η * ρ * (lam 0) ^ 2) ≤ 1 * (lam 0) ^ 2 := by
      rw [show B₂ * (η * ρ * (lam 0) ^ 2) = (B₂ * η * ρ) * (lam 0) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hB₂ (sq_nonneg _)
    nlinarith
  have hq_le_half : q ≤ 1 / 2 := by
    dsimp [q]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hwt_err : ‖gradient ℓ w_t - β₁ • v‖ ≤ q * β₁ := by
    have hraw := gradient_ray_taylor_two hC3 hgrad0 hv_norm hr_t_pos.le
      (le_add_of_nonneg_right hρ.le) hbound₃
    have hrv : r_t • TauCeti.hessianOperator ℓ w_z v = β₁ • v := by
      rw [hH_wz_v, smul_smul]; congr 1; exact div_mul_cancel₀ β₁ hlam0_pos.ne'
    have hqβ : B₂ * r_t ^ 2 / 2 = q * β₁ := by dsimp [r_t, q]; ring
    rwa [← hw_t_eq, hrv, hqβ] at hraw
  obtain ⟨hgrad_wt_pos, hunit_diff⟩ :=
    unit_gradient_perturbation_bound hv_norm hβ₁_pos (by positivity) (by linarith) hwt_err
  let w_u : EuclideanSpace ℝ (Fin d) := w_t + (ρ / ‖gradient ℓ w_t‖) • gradient ℓ w_t
  have hw_u_ball : w_u ∈ Metric.closedBall w_z R := by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show w_u - w_z = r_t • v + (ρ / ‖gradient ℓ w_t‖) • gradient ℓ w_t by
        simp [w_u, hw_t_eq, add_sub_right_comm]]
    calc ‖r_t • v + (ρ / ‖gradient ℓ w_t‖) • gradient ℓ w_t‖
        ≤ ‖r_t • v‖ + ‖(ρ / ‖gradient ℓ w_t‖) • gradient ℓ w_t‖ := norm_add_le _ _
      _ = R := by
          rw [norm_smul, hv_norm, Real.norm_eq_abs, abs_of_pos hr_t_pos, mul_one, norm_smul,
            Real.norm_eq_abs, abs_of_pos (div_pos hρ hgrad_wt_pos),
            div_mul_cancel₀ _ hgrad_wt_pos.ne']
  have hw_tilde_ball : w_tilde ∈ Metric.closedBall w_z R := by
    rw [Metric.mem_closedBall, dist_eq_norm]; simp [w_tilde, norm_smul, hv_norm, abs_of_pos hR_pos]
  have hgrad_lip : ‖gradient ℓ w_tilde - gradient ℓ w_u‖ ≤ (lam 0 + B₂ * R) * ‖w_tilde - w_u‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hgrad_diff x) ?_
      (convex_closedBall w_z R) hw_u_ball hw_tilde_ball
    intro x hx; rw [TauCeti.fderiv_gradient]
    have hdiff_le :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hH_diff z)
        (fun z hz ↦ (norm_fderiv_hessianOperator_le hC3 z).trans (hbound₃ z hz))
        (convex_closedBall w_z R) (Metric.mem_closedBall_self hR_pos.le) hx
    have hwz_norm : ‖TauCeti.hessianOperator ℓ w_z‖ ≤ lam 0 := by
      rw [hH_wz]; exact norm_diagCLM_le hlam0_pos.le hlam_abs
    have hx_dist : ‖x - w_z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have htri := norm_add_le (TauCeti.hessianOperator ℓ w_z)
      (TauCeti.hessianOperator ℓ x - TauCeti.hessianOperator ℓ w_z)
    simp only [add_sub_cancel] at htri; nlinarith
  have hw_diff : ‖w_tilde - w_u‖ ≤ ρ * (2 * q / (1 - q)) := by
    have hdiff_eq : w_tilde - w_u = -(ρ • ((1 / ‖gradient ℓ w_t‖) • gradient ℓ w_t - v)) := by
      simp only [w_tilde, w_u, hw_t_eq, R, add_smul, smul_sub, smul_smul, mul_one_div]; abel
    rw [hdiff_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left hunit_diff hρ.le
  have herr1 : η * ‖rem_tilde‖ ≤ η * ρ ^ 2 * ((1 + η * lam 0) ^ 3 / 6 * ρ * (B₃ : ℝ)) := by
    have hR_le : R ≤ ρ * (1 + η * lam 0) := by
      have hR_eq : R = 2 * ρ / (2 - η * lam 0) := by
        dsimp [R, r_t, β₁]; rw [samBeta_def]; field_simp [hlam0_pos.ne', hd2_pos.ne']; ring
      rw [hR_eq, div_le_iff₀ hd2_pos]
      have hdiff : ρ * (1 + η * lam 0) * (2 - η * lam 0) - 2 * ρ =
          ρ * (η * lam 0) * (1 - η * lam 0) := by ring
      have hpos_prod : 0 < ρ * (η * lam 0) * (1 - η * lam 0) :=
        mul_pos (mul_pos hρ (mul_pos hη_pos hlam0_pos)) (by linarith)
      linarith
    have hR3 : R ^ 3 ≤ (ρ * (1 + η * lam 0)) ^ 3 := pow_le_pow_left₀ hR_pos.le hR_le 3
    have hB₃_nn : 0 ≤ (B₃ : ℝ) := NNReal.coe_nonneg B₃
    calc η * ‖rem_tilde‖
        ≤ η * ((B₃ : ℝ) * R ^ 3 / 6) := mul_le_mul_of_nonneg_left hrem_tilde hη_pos.le
      _ ≤ η * ((B₃ : ℝ) * (ρ * (1 + η * lam 0)) ^ 3 / 6) := by gcongr
      _ = η * ρ ^ 2 * ((1 + η * lam 0) ^ 3 / 6 * ρ * (B₃ : ℝ)) := by ring
  have herr2 :
      η * ‖gradient ℓ w_tilde - gradient ℓ w_u‖ ≤
        η * ρ ^ 2 * (2 * (2 * lam 0 + B₂ * ρ) * η * B₂) := by
    have h1q_pos : 0 < 1 - q := by linarith
    have hq_le : q ≤ B₂ * η * ρ / 2 := by
      dsimp [q, β₁]; rw [samBeta_def]
      have hrew : B₂ * (η * ρ * (lam 0) ^ 2 / (2 - η * lam 0)) / (2 * (lam 0) ^ 2) =
          (B₂ * η * ρ / 2) / (2 - η * lam 0) := by field_simp [hlam0_pos.ne', hd2_pos.ne']
      rw [hrew, div_le_iff₀ hd2_pos]
      have hdiff : B₂ * η * ρ / 2 * (2 - η * lam 0) - B₂ * η * ρ / 2 =
          (B₂ * η * ρ / 2) * (1 - η * lam 0) := by ring
      have hnn_prod : 0 ≤ (B₂ * η * ρ / 2) * (1 - η * lam 0) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have h2q_div : 2 * q / (1 - q) ≤ 2 * B₂ * η * ρ := by
      rw [div_le_iff₀ h1q_pos]
      have h1q_ge : 1 / 2 ≤ 1 - q := by linarith
      linarith [mul_le_mul_of_nonneg_left h1q_ge (by positivity : 0 ≤ 2 * B₂ * η * ρ)]
    have hB₂_rt : B₂ * r_t ≤ lam 0 := by
      change B₂ * (β₁ / lam 0) ≤ lam 0; rw [← mul_div_assoc, div_le_iff₀ hlam0_pos]
      simpa [sq] using hB₂_β₁_le
    have hH_cap : lam 0 + B₂ * R ≤ 2 * lam 0 + B₂ * ρ := by
      change lam 0 + B₂ * (r_t + ρ) ≤ _; linarith
    have hdist_cap : ‖w_tilde - w_u‖ ≤ ρ * (2 * B₂ * η * ρ) :=
      hw_diff.trans (mul_le_mul_of_nonneg_left h2q_div hρ.le)
    have hprod_cap := mul_le_mul hH_cap hdist_cap (norm_nonneg _) (by positivity)
    calc η * ‖gradient ℓ w_tilde - gradient ℓ w_u‖
        ≤ η * ((lam 0 + B₂ * R) * ‖w_tilde - w_u‖) := mul_le_mul_of_nonneg_left hgrad_lip hη_pos.le
      _ ≤ η * ((2 * lam 0 + B₂ * ρ) * (ρ * (2 * B₂ * η * ρ))) :=
          mul_le_mul_of_nonneg_left hprod_cap hη_pos.le
      _ = η * ρ ^ 2 * (2 * (2 * lam 0 + B₂ * ρ) * η * B₂) := by ring
  let main₁ : EuclideanSpace ℝ (Fin d) := -(2 * (η * ρ * lam 0 * s_t / (2 - η * lam 0))) • e₀
  let main₂ : EuclideanSpace ℝ (Fin d) :=
    (η * ρ ^ 2 / 2 * (1 + η * lam 0 / (2 - η * lam 0)) ^ 2) • g_max
  let M : ℝ :=
    η * ρ ^ 2 * ((1 + η * lam 0) ^ 3 / 6 * ρ * (B₃ : ℝ) + 2 * (2 * lam 0 + B₂ * ρ) * η * B₂)
  have hM_nonneg : 0 ≤ M := by have := NNReal.coe_nonneg B₃; positivity
  have hmain₁_eq : -η • (R • TauCeti.hessianOperator ℓ w_z v) = main₁ := by
    rw [hH_wz_v]; dsimp only [v, main₁]; simp only [smul_smul]; congr 1
    dsimp [R, r_t, β₁]; rw [samBeta_def]; field_simp [hlam0_pos.ne', hd2_pos.ne']; ring
  have hmain₂_eq : η • ((R ^ 2 / 2) • g_max) = main₂ := by
    dsimp only [main₂]; rw [smul_smul]; congr 1
    dsimp [R, r_t, β₁]; rw [samBeta_def]; field_simp [hlam0_pos.ne', hd2_pos.ne']; ring
  let rem : EuclideanSpace ℝ (Fin d) := -η • rem_tilde + η • (gradient ℓ w_tilde - gradient ℓ w_u)
  have hstep_decomp : samStep ℓ η ρ w_t - w_t = main₁ - main₂ + rem := by
    rw [samStep_sub_self]; change -η • gradient ℓ w_u = main₁ - main₂ + rem
    rw [← hmain₁_eq, ← hmain₂_eq]; dsimp only [rem, rem_tilde]; simp only [neg_smul, smul_sub]; abel
  have hrem_norm : ‖rem‖ ≤ M := by
    calc ‖rem‖
        ≤ ‖(-η) • rem_tilde‖ + ‖η • (gradient ℓ w_tilde - gradient ℓ w_u)‖ := norm_add_le _ _
      _ = η * ‖rem_tilde‖ + η * ‖gradient ℓ w_tilde - gradient ℓ w_u‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos]
      _ ≤ M := by
          have hM_split : M = η * ρ ^ 2 * ((1 + η * lam 0) ^ 3 / 6 * ρ * (B₃ : ℝ)) +
              η * ρ ^ 2 * (2 * (2 * lam 0 + B₂ * ρ) * η * B₂) := by dsimp [M]; ring
          linarith
  by_cases hM0 : M = 0
  · refine ⟨0, by simp, ?_⟩
    rw [hstep_decomp, norm_le_zero_iff.mp (by linarith : ‖rem‖ ≤ 0), smul_zero, add_zero]
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
    refine ⟨M⁻¹ • rem, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos)]
      exact (inv_mul_le_iff₀ hM_pos).mpr (by linarith)
    · rw [hstep_decomp, smul_smul, mul_inv_cancel₀ hM0, one_smul]

/-- **Wide-minima drift theorem (single-constant `B` formulation)**: when `B : NNReal` satisfies
both `LipschitzWith B (iteratedFDeriv ℝ 3 ℓ)` and `‖iteratedFDeriv ℝ 3 ℓ w‖ ≤ B` on
`Metric.closedBall w_z (samBeta lam η ρ 0 / lam 0 + ρ)` with `B * η * ρ ≤ 1`, one SAM step from
`w_t = w_z + (s_t β_1 / λ_1) e_1` satisfies the factored drift expansion with remainder bounded by
`η ρ² (((1 + η λ_1)³ / 6) ρ + 2 (2 λ_1 + B ρ) η) B`. -/
theorem sam_drift {d : ℕ} [NeZero d]
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hC3 : ContDiff ℝ 3 ℓ)
    {B : NNReal} (hLip₃ : LipschitzWith B (iteratedFDeriv ℝ 3 ℓ))
    {w_z : EuclideanSpace ℝ (Fin d)} {lam : Fin d → ℝ} {η ρ s_t : ℝ}
    (hbound₃ : ∀ w ∈ Metric.closedBall w_z (samBeta lam η ρ 0 / lam 0 + ρ),
      ‖iteratedFDeriv ℝ 3 ℓ w‖ ≤ (B : ℝ))
    (hgrad0 : gradient ℓ w_z = 0) (hhess : hessianMatrix ℓ w_z = Matrix.diagonal lam)
    (hlam0_pos : 0 < lam 0) (hlam_gap : ∀ i : Fin d, i ≠ 0 → lam i < lam 0)
    (hlam_abs : ∀ i : Fin d, |lam i| ≤ lam 0) (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η * lam 0 < 1) (hB : (B : ℝ) * η * ρ ≤ 1) (hs : s_t = -1 ∨ s_t = 1) :
    let w_t : EuclideanSpace ℝ (Fin d) :=
      w_z + (s_t * samBeta lam η ρ 0 / lam 0) • EuclideanSpace.single 0 1
    ∃ ζ : EuclideanSpace ℝ (Fin d), ‖ζ‖ ≤ 1 ∧
      samStep ℓ η ρ w_t - w_t =
        -(2 * (η * ρ * lam 0 * s_t / (2 - η * lam 0))) • EuclideanSpace.single 0 1 -
          (η * ρ ^ 2 / 2 * (1 + η * lam 0 / (2 - η * lam 0)) ^ 2) •
            gradient (fun w ↦ (hessianMatrix ℓ w).lambdaMax) w_z +
          (η * ρ ^ 2 *
            ((1 + η * lam 0) ^ 3 / 6 * ρ + 2 * (2 * lam 0 + (B : ℝ) * ρ) * η) * (B : ℝ)) • ζ := by
  intro w_t
  obtain ⟨ζ, hζ_norm, hζ_eq⟩ :=
    sam_drift_two_lipschitz hC3 hLip₃ (NNReal.coe_nonneg B) hbound₃ hgrad0 hhess hlam0_pos
      hlam_gap hlam_abs hρ hη_pos hη_lt hB hs
  refine ⟨ζ, hζ_norm, ?_⟩
  have hfac :
      η * ρ ^ 2 * ((1 + η * lam 0) ^ 3 / 6 * ρ * (B : ℝ) +
          2 * (2 * lam 0 + (B : ℝ) * ρ) * η * (B : ℝ)) =
        η * ρ ^ 2 *
          ((1 + η * lam 0) ^ 3 / 6 * ρ + 2 * (2 * lam 0 + (B : ℝ) * ρ) * η) * (B : ℝ) := by ring
  simpa [w_t, hfac] using hζ_eq

end WideMinimaDrift

/-! ### Cubic Counterexample and Non-Degenerate `C^4` Witness -/

section CounterexampleAndWitness

@[simp]
private lemma euclideanSpace_proj_apply {d : ℕ} (i : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace.proj (𝕜 := ℝ) i u = u i := rfl

private noncomputable def cubicDriftLoss (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (w 0) ^ 2 + (1 / 2 : ℝ) * (w 1) ^ 2 + (5 / 2 : ℝ) * (w 0) ^ 2 * w 1

private lemma hasFDerivAt_cubicDriftLoss (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt cubicDriftLoss
      ((2 * w 0 + 5 * w 0 * w 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (w 1 + (5 / 2 : ℝ) * (w 0) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  refine (((p₀.hasFDerivAt.pow 2).add ((p₁.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ))).add
    (((p₀.hasFDerivAt.pow 2).const_mul (5 / 2 : ℝ)).mul p₁.hasFDerivAt)).congr_fderiv ?_
  ext u; simp only [add_apply, smul_apply, euclideanSpace_proj_apply, smul_eq_mul, p₀, p₁]; ring

private lemma gradient_cubicDriftLoss (w : EuclideanSpace ℝ (Fin 2)) :
    gradient cubicDriftLoss w =
      WithLp.toLp 2 ![2 * w 0 + 5 * w 0 * w 1, w 1 + (5 / 2 : ℝ) * (w 0) ^ 2] := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr
    ((hasFDerivAt_cubicDriftLoss w).congr_fderiv ?_)).gradient
  ext u; rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [add_apply, smul_apply, euclideanSpace_proj_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (2 * w 0 + 5 * w 0 * w 1) * u 0 + (w 1 + 5 / 2 * (w 0) ^ 2) * u 1 =
    u 0 * (2 * w 0 + 5 * w 0 * w 1) + u 1 * (w 1 + 5 / 2 * (w 0) ^ 2); ring

private lemma hasFDerivAt_fderiv_cubicDriftLoss (w : EuclideanSpace ℝ (Fin 2)) :
    let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    HasFDerivAt (fderiv ℝ cubicDriftLoss)
      ((2 : ℝ) • p₀.smulRight p₀ + p₁.smulRight p₁ + w 1 • ((5 : ℝ) • p₀.smulRight p₀) +
        w 0 • ((5 : ℝ) • p₁.smulRight p₀ + (5 : ℝ) • p₀.smulRight p₁)) w := by
  intro p₀ p₁
  rw [show fderiv ℝ cubicDriftLoss =
      fun x ↦ (2 * x 0 + 5 * (x 0 * x 1)) • p₀ + (x 1 + (5 / 2 : ℝ) * (x 0) ^ 2) • p₁ by
    ext x u; rw [(hasFDerivAt_cubicDriftLoss x).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, p₀, p₁]; ring]
  have hc₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0 + 5 * (x 0 * x 1))
      ((2 + 5 * w 1) • p₀ + (5 * w 0) • p₁) w := by
    refine ((p₀.hasFDerivAt.const_mul 2).add
      ((p₀.hasFDerivAt.mul p₁.hasFDerivAt).const_mul 5)).congr_fderiv ?_
    ext u; simp only [add_apply, smul_apply, euclideanSpace_proj_apply, smul_eq_mul, p₀, p₁]; ring
  have hc₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 + (5 / 2 : ℝ) * (x 0) ^ 2)
      (p₁ + (5 * w 0) • p₀) w := by
    refine (p₁.hasFDerivAt.add ((p₀.hasFDerivAt.pow 2).const_mul (5 / 2 : ℝ))).congr_fderiv ?_
    ext u; simp only [add_apply, smul_apply, euclideanSpace_proj_apply, smul_eq_mul, p₀, p₁]; ring
  refine ((hc₀.smul_const p₀).add (hc₁.smul_const p₁)).congr_fderiv ?_; ext u v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    euclideanSpace_proj_apply, smul_eq_mul, p₀, p₁]; ring

/-- Counterexample to the literal single-constant wide-minima drift statement assuming only that
`D^3 ℓ` is `B`-Lipschitz without bounding `‖D^3 ℓ‖`: on `d = 2`, the smooth cubic objective
`ℓ(w) = w_0² + (1/2) w_1² + (5/2) w_0² w_1` has a strict local minimum at `w_z = 0` with
`∇ℓ(0) = 0`, `∇²ℓ(0) = diag(2, 1)`, and constant third derivative (`0`-Lipschitz, `B = 0`,
`0 * η * ρ ≤ 1`), yet at `η = 1/10`, `ρ = 1`, `s_t = 1` there is no vector `ζ` (`‖ζ‖ ≤ 1`)
satisfying the `B = 0` identity. -/
theorem sam_drift_cubic_counterexample :
    ∃ (ℓ : EuclideanSpace ℝ (Fin 2) → ℝ) (w_z : EuclideanSpace ℝ (Fin 2))
      (lam : Fin 2 → ℝ) (η ρ s_t : ℝ) (B : NNReal),
      ContDiff ℝ 3 ℓ ∧ B = 0 ∧ LipschitzWith B (iteratedFDeriv ℝ 3 ℓ) ∧
      IsLocalMin ℓ w_z ∧ gradient ℓ w_z = 0 ∧ hessianMatrix ℓ w_z = Matrix.diagonal lam ∧
      Antitone lam ∧ (∀ i : Fin 2, 0 < lam i) ∧ lam 1 < lam 0 ∧
      (∀ i : Fin 2, |lam i| ≤ lam 0) ∧ 0 < ρ ∧ 0 < η ∧ η < 1 / (2 * lam 0) ∧
      η * lam 0 < 1 ∧ (B : ℝ) * η * ρ ≤ 1 ∧ (s_t = -1 ∨ s_t = 1) ∧
      (let w_t : EuclideanSpace ℝ (Fin 2) :=
        w_z + (s_t * samBeta lam η ρ 0 / lam 0) • EuclideanSpace.single 0 1
      ¬ ∃ ζ : EuclideanSpace ℝ (Fin 2), ‖ζ‖ ≤ 1 ∧
        samStep ℓ η ρ w_t - w_t =
          -(2 * (η * ρ * lam 0 * s_t / (2 - η * lam 0))) • EuclideanSpace.single 0 1 -
            (η * ρ ^ 2 / 2 * (1 + η * lam 0 / (2 - η * lam 0)) ^ 2) •
              gradient (fun w ↦ (hessianMatrix ℓ w).lambdaMax) w_z +
            (η * ρ ^ 2 *
              ((1 + η * lam 0) ^ 3 / 6 * ρ + 2 * (2 * lam 0 + (B : ℝ) * ρ) * η) * (B : ℝ)) •
              ζ) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let lam : Fin 2 → ℝ := ![2, 1]
  have hC3 : ContDiff ℝ 3 cubicDriftLoss := by
    change ContDiff ℝ 3 (fun w : EuclideanSpace ℝ (Fin 2) ↦
      (p₀ w) ^ 2 + (1 / 2 : ℝ) * (p₁ w) ^ 2 + (5 / 2 : ℝ) * (p₀ w) ^ 2 * p₁ w); fun_prop
  let C₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (5 : ℝ) • p₀.smulRight p₀
  let C₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (5 : ℝ) • p₁.smulRight p₀ + (5 : ℝ) • p₀.smulRight p₁
  have hfderiv3_eq : ∀ w : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fderiv ℝ (fderiv ℝ cubicDriftLoss)) w = p₁.smulRight C₁ + p₀.smulRight C₂ := by
    intro w
    rw [show fderiv ℝ (fderiv ℝ cubicDriftLoss) =
        fun x ↦ (2 : ℝ) • p₀.smulRight p₀ + p₁.smulRight p₁ + x 1 • C₁ + x 0 • C₂ from
      funext fun x ↦ (hasFDerivAt_fderiv_cubicDriftLoss x).fderiv]
    have hd0 := hasFDerivAt_const (𝕜 := ℝ) ((2 : ℝ) • p₀.smulRight p₀ + p₁.smulRight p₁) w
    exact (((hd0.add ((p₁.hasFDerivAt (x := w)).smul_const C₁)).add
      ((p₀.hasFDerivAt (x := w)).smul_const C₂)).congr_fderiv (by simp)).fderiv
  have hLip0 : LipschitzWith 0 (iteratedFDeriv ℝ 3 cubicDriftLoss) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    have hconst : iteratedFDeriv ℝ 3 cubicDriftLoss x = iteratedFDeriv ℝ 3 cubicDriftLoss y := by
      ext m; have hm : m = ![m 0, m 1, m 2] := by ext k; fin_cases k <;> rfl
      rw [hm, iteratedFDeriv_three_apply_eq, iteratedFDeriv_three_apply_eq,
        hfderiv3_eq x, hfderiv3_eq y]
    rw [hconst, dist_self]; simp
  have hloc_min : IsLocalMin cubicDriftLoss 0 := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 5)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw1_abs : |w 1| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 1
    have hw1_low : -1 / 5 ≤ w 1 := by linarith [(abs_le.mp (hw1_abs.trans hw.le)).1]
    have hprod_nn : 0 ≤ (w 0) ^ 2 * (1 + (5 / 2 : ℝ) * w 1) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    rw [show cubicDriftLoss 0 = 0 by simp [cubicDriftLoss]]; dsimp [cubicDriftLoss]
    nlinarith [sq_nonneg (w 1)]
  have hgrad0 : gradient cubicDriftLoss 0 = 0 := by
    ext i; fin_cases i <;> simp [gradient_cubicDriftLoss]
  have hhess0 : hessianMatrix cubicDriftLoss 0 = Matrix.diagonal lam := by
    ext i j; rw [hessianMatrix_apply, (hasFDerivAt_fderiv_cubicDriftLoss 0).fderiv]
    fin_cases i <;> fin_cases j <;> simp [lam, EuclideanSpace.single]
  refine ⟨cubicDriftLoss, 0, lam, 1 / 10, 1, 1, 0, hC3, rfl, hLip0, hloc_min, hgrad0, hhess0,
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [lam] at hab ⊢,
    fun i ↦ by fin_cases i <;> simp [lam], by simp [lam],
    fun i ↦ by fin_cases i <;> simp [lam], by norm_num, by norm_num, by simp [lam]; norm_num,
    by simp [lam]; norm_num, by norm_num, Or.inr rfl, ?_⟩
  dsimp only; rintro ⟨ζ, _, hζ_eq⟩
  let w_t : EuclideanSpace ℝ (Fin 2) :=
    0 + ((1 : ℝ) * samBeta lam (1 / 10) 1 0 / lam 0) • EuclideanSpace.single 0 1
  have hβ0 : samBeta lam (1 / 10) 1 0 = 2 / 9 := by rw [samBeta_def]; simp [lam]; norm_num
  have hwt0 : w_t 0 = 1 / 9 := by dsimp [w_t]; rw [hβ0]; simp [lam]; norm_num
  have hwt1 : w_t 1 = 0 := by simp [w_t, EuclideanSpace.single]
  have hgt0 : gradient cubicDriftLoss w_t 0 = 2 / 9 := by
    rw [gradient_cubicDriftLoss]; change 2 * w_t 0 + 5 * w_t 0 * w_t 1 = 2 / 9
    rw [hwt0, hwt1]; norm_num
  have hgt1 : gradient cubicDriftLoss w_t 1 = 5 / 162 := by
    rw [gradient_cubicDriftLoss]; change w_t 1 + 5 / 2 * (w_t 0) ^ 2 = 5 / 162
    rw [hwt0, hwt1]; norm_num
  let N : ℝ := ‖gradient cubicDriftLoss w_t‖
  have hN_sq : N ^ 2 = 1321 / 26244 := by
    dsimp [N]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hgt0, hgt1]; norm_num
  have hN_gt : 2 / 9 < N := by
    have hsq_lt : (2 / 9 : ℝ) ^ 2 < N ^ 2 := by rw [hN_sq]; norm_num
    nlinarith [norm_nonneg (gradient cubicDriftLoss w_t)]
  have hN_pos : 0 < N := by linarith
  have hgap : ∀ i : Fin 2, i ≠ 0 → lam i < lam 0 := fun i hi ↦ by
    fin_cases i
    · exact absurd rfl hi
    · simp [lam]
  have hgmax0 : gradient (fun w ↦ (hessianMatrix cubicDriftLoss w).lambdaMax) 0 0 = 0 := by
    rw [gradient_lambdaMax_hessianMatrix hC3 hhess0 hgap]
    change iteratedFDeriv ℝ 3 cubicDriftLoss 0
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1] = 0
    rw [iteratedFDeriv_three_apply_eq, hfderiv3_eq 0]; simp [C₁, C₂, p₀, p₁, EuclideanSpace.single]
  have hcoord0 : (samStep cubicDriftLoss (1 / 10) 1 w_t - w_t) 0 = -2 / 9 :=
    (congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hζ_eq).trans
      (by simp [lam, hgmax0, EuclideanSpace.single]; norm_num)
  let w_u : EuclideanSpace ℝ (Fin 2) := w_t + (1 / N) • gradient cubicDriftLoss w_t
  have hwu0 : w_u 0 = 1 / 9 + (2 / 9) / N := by simp [w_u, hwt0, hgt0]; ring
  have hwu1 : w_u 1 = 5 / (162 * N) := by simp [w_u, hwt1, hgt1]; ring
  have hg_wu0_gt : 20 / 9 < gradient cubicDriftLoss w_u 0 := by
    have hg_wu0 : gradient cubicDriftLoss w_u 0 = (1 / 9 + (2 / 9) / N) * (2 + 25 / (162 * N)) := by
      rw [gradient_cubicDriftLoss]; change 2 * w_u 0 + 5 * w_u 0 * w_u 1 = _
      rw [hwu0, hwu1]; field_simp [hN_pos.ne']; ring
    rw [hg_wu0]; have hpos_den : 0 < 162 * N ^ 2 := by positivity
    have hmul_pos :
        0 < ((1 / 9 + (2 / 9) / N) * (2 + 25 / (162 * N)) - 20 / 9) * (162 * N ^ 2) := by
      have hexpand : ((1 / 9 + (2 / 9) / N) * (2 + 25 / (162 * N)) - 20 / 9) * (162 * N ^ 2) =
          -2916 / 9 * N ^ 2 + 673 / 9 * N + 50 / 9 := by field_simp [hN_pos.ne']; ring
      rw [hexpand, hN_sq]; linarith
    nlinarith
  have hlhs_eq : (samStep cubicDriftLoss (1 / 10) 1 w_t - w_t) 0 =
      -(1 / 10 : ℝ) * gradient cubicDriftLoss w_u 0 := by rw [samStep_sub_self]; simp [w_u, N]
  linarith

private noncomputable def sinDriftWitnessLoss (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (w 0) ^ 2 + (1 / 2 : ℝ) * (w 1) ^ 2 + (Real.sin (w 0) - w 0)

private lemma hasFDerivAt_sinDriftWitnessLoss (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt sinDriftWitnessLoss
      ((2 * w 0 + Real.cos (w 0) - 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (w 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hsin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (x 0))
      (Real.cos (w 0) • p₀) w :=
    HasDerivAt.comp_hasFDerivAt (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) w
      (Real.hasDerivAt_sin (w 0)) p₀.hasFDerivAt
  refine (((p₀.hasFDerivAt.pow 2).add ((p₁.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ))).add
    (hsin.sub p₀.hasFDerivAt)).congr_fderiv ?_
  ext u
  simp only [add_apply, sub_apply, smul_apply, euclideanSpace_proj_apply, smul_eq_mul, p₀, p₁]; ring

private lemma hasFDerivAt_fderiv_sinDriftWitnessLoss (w : EuclideanSpace ℝ (Fin 2)) :
    let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    HasFDerivAt (fderiv ℝ sinDriftWitnessLoss)
      ((2 : ℝ) • p₀.smulRight p₀ + p₁.smulRight p₁ + (-Real.sin (w 0)) • p₀.smulRight p₀) w := by
  intro p₀ p₁
  rw [show fderiv ℝ sinDriftWitnessLoss =
      fun x ↦ (2 * x 0 + Real.cos (x 0) - 1) • p₀ + (x 1) • p₁ from
    funext fun x ↦ (hasFDerivAt_sinDriftWitnessLoss x).fderiv]
  have hcos : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 0))
      ((-Real.sin (w 0)) • p₀) w :=
    HasDerivAt.comp_hasFDerivAt (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) w
      (Real.hasDerivAt_cos (w 0)) p₀.hasFDerivAt
  have hc₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0 + Real.cos (x 0) - 1)
      ((2 - Real.sin (w 0)) • p₀) w := by
    refine (((p₀.hasFDerivAt.const_mul 2).add hcos).sub_const 1).congr_fderiv ?_
    ext u; simp only [add_apply, smul_apply, euclideanSpace_proj_apply, smul_eq_mul, p₀]; ring
  refine ((hc₀.smul_const p₀).add ((p₁.hasFDerivAt (x := w)).smul_const p₁)).congr_fderiv ?_
  ext u v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    euclideanSpace_proj_apply, smul_eq_mul, p₀, p₁]; ring

/-- Concrete non-quadratic `C^4` witness on `EuclideanSpace ℝ (Fin 2)` satisfying all hypotheses of
`sam_drift` together with `gradient (fun w ↦ (hessianMatrix ℓ w).lambdaMax) w_z ≠ 0`. -/
theorem exists_sam_drift_witness :
    ∃ (ℓ : EuclideanSpace ℝ (Fin 2) → ℝ) (B : NNReal) (w_z : EuclideanSpace ℝ (Fin 2))
      (lam : Fin 2 → ℝ) (η ρ s_t : ℝ),
      ContDiff ℝ 4 ℓ ∧ LipschitzWith B (iteratedFDeriv ℝ 3 ℓ) ∧
      (∀ w ∈ Metric.closedBall w_z (samBeta lam η ρ 0 / lam 0 + ρ),
        ‖iteratedFDeriv ℝ 3 ℓ w‖ ≤ (B : ℝ)) ∧
      gradient ℓ w_z = 0 ∧ hessianMatrix ℓ w_z = Matrix.diagonal lam ∧ 0 < lam 0 ∧
      (∀ i : Fin 2, i ≠ 0 → lam i < lam 0) ∧ (∀ i : Fin 2, |lam i| ≤ lam 0) ∧
      0 < ρ ∧ 0 < η ∧ η * lam 0 < 1 ∧ (B : ℝ) * η * ρ ≤ 1 ∧ (s_t = -1 ∨ s_t = 1) ∧
      gradient (fun w ↦ (hessianMatrix ℓ w).lambdaMax) w_z ≠ 0 := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let lam : Fin 2 → ℝ := ![2, 1]
  have hC4 : ContDiff ℝ 4 sinDriftWitnessLoss := by
    change ContDiff ℝ 4 (fun w : EuclideanSpace ℝ (Fin 2) ↦
      (p₀ w) ^ 2 + (1 / 2 : ℝ) * (p₁ w) ^ 2 + (Real.sin (p₀ w) - p₀ w)); fun_prop
  have hC3 : ContDiff ℝ 3 sinDriftWitnessLoss := hC4.of_le (by norm_num)
  let M₀ : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) ℝ :=
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin 3) (1 : ℝ)).compContinuousLinearMap fun _ ↦ p₀
  have hM₀_apply : ∀ m : Fin 3 → EuclideanSpace ℝ (Fin 2), M₀ m = m 0 0 * m 1 0 * m 2 0 :=
    fun m ↦ by simp only [M₀, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_univ_three, euclideanSpace_proj_apply,
      smul_eq_mul, mul_one, p₀]
  have hM₀_norm : ‖M₀‖ ≤ 1 := by
    refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m ↦ ?_
    rw [one_mul, hM₀_apply, Fin.prod_univ_three, Real.norm_eq_abs, abs_mul, abs_mul]
    have hc : ∀ k : Fin 3, |m k 0| ≤ ‖m k‖ := fun k ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (m k) 0
    exact mul_le_mul (mul_le_mul (hc 0) (hc 1) (abs_nonneg _) (norm_nonneg _)) (hc 2)
      (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hfderiv3_eq : ∀ w : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fderiv ℝ (fderiv ℝ sinDriftWitnessLoss)) w =
        ((-Real.cos (w 0)) • p₀).smulRight (p₀.smulRight p₀) := by
    intro w
    rw [show fderiv ℝ (fderiv ℝ sinDriftWitnessLoss) = fun x ↦
        (2 : ℝ) • p₀.smulRight p₀ + p₁.smulRight p₁ + (-Real.sin (x 0)) • p₀.smulRight p₀ from
      funext fun x ↦ (hasFDerivAt_fderiv_sinDriftWitnessLoss x).fderiv]
    have hnsin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ -Real.sin (x 0))
        ((-Real.cos (w 0)) • p₀) w :=
      (HasDerivAt.comp_hasFDerivAt (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) w
        (Real.hasDerivAt_sin (w 0)) p₀.hasFDerivAt).fun_neg.congr_fderiv (by simp [neg_smul])
    have hd0 := hasFDerivAt_const (𝕜 := ℝ) ((2 : ℝ) • p₀.smulRight p₀ + p₁.smulRight p₁) w
    exact ((hd0.add (hnsin.smul_const (p₀.smulRight p₀))).congr_fderiv (by simp)).fderiv
  have hiter3_eq : ∀ w : EuclideanSpace ℝ (Fin 2),
      iteratedFDeriv ℝ 3 sinDriftWitnessLoss w = (-Real.cos (w 0)) • M₀ := by
    intro w; ext m; have hm : m = ![m 0, m 1, m 2] := by ext k; fin_cases k <;> rfl
    rw [smul_apply, smul_eq_mul, hM₀_apply]; conv_lhs => rw [hm]
    rw [iteratedFDeriv_three_apply_eq, hfderiv3_eq w]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, euclideanSpace_proj_apply,
      smul_eq_mul, p₀]; ring
  have hLip1 : LipschitzWith 1 (iteratedFDeriv ℝ 3 sinDriftWitnessLoss) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hiter3_eq x, hiter3_eq y, ← sub_smul,
      norm_smul, Real.norm_eq_abs]
    have hcos_lip : |-Real.cos (x 0) - -Real.cos (y 0)| ≤ |x 0 - y 0| := by
      rw [show -Real.cos (x 0) - -Real.cos (y 0) = Real.cos (y 0) - Real.cos (x 0) by ring,
        abs_sub_comm]
      simpa [NNReal.coe_one, one_mul, Real.dist_eq] using
        Real.lipschitzWith_cos.dist_le_mul (x 0) (y 0)
    have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    exact (mul_le_mul hcos_lip hM₀_norm (norm_nonneg _) (abs_nonneg _)).trans (by linarith)
  have hbound1 :
      ∀ w : EuclideanSpace ℝ (Fin 2), ‖iteratedFDeriv ℝ 3 sinDriftWitnessLoss w‖ ≤ 1 := fun w ↦ by
    rw [hiter3_eq w, norm_smul, Real.norm_eq_abs, abs_neg]
    exact (mul_le_mul (Real.abs_cos_le_one (w 0)) hM₀_norm (norm_nonneg _) zero_le_one).trans_eq
      (mul_one 1)
  have hgrad0 : gradient sinDriftWitnessLoss 0 = 0 :=
    (hasGradientAt_iff_hasFDerivAt.mpr
      ((hasFDerivAt_sinDriftWitnessLoss 0).congr_fderiv (by ext u; simp))).gradient
  have hhess0 : hessianMatrix sinDriftWitnessLoss 0 = Matrix.diagonal lam := by
    ext i j; rw [hessianMatrix_apply, (hasFDerivAt_fderiv_sinDriftWitnessLoss 0).fderiv]
    fin_cases i <;> fin_cases j <;> simp [lam, EuclideanSpace.single]
  have hgap : ∀ i : Fin 2, i ≠ 0 → lam i < lam 0 := fun i hi ↦ by
    fin_cases i
    · exact absurd rfl hi
    · simp [lam]
  refine ⟨sinDriftWitnessLoss, 1, 0, lam, 1 / 10, 1, 1, hC4, hLip1,
    fun w _ ↦ by simpa using hbound1 w, hgrad0, hhess0, by simp [lam], hgap,
    fun i ↦ by fin_cases i <;> simp [lam],
    by norm_num, by norm_num, by simp [lam]; norm_num, by norm_num, Or.inr rfl, ?_⟩
  intro hg0
  have hc0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hg0
  rw [gradient_lambdaMax_hessianMatrix hC3 hhess0 hgap] at hc0
  change iteratedFDeriv ℝ 3 sinDriftWitnessLoss 0
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1] = 0 at hc0
  rw [hiter3_eq 0, smul_apply, hM₀_apply] at hc0; simp [EuclideanSpace.single] at hc0

end CounterexampleAndWitness

end Papers.arxiv_2210_01513

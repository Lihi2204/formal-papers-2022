module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, and Tao Zhang, "Alternating
   direction method of multipliers for convex programming: a lift-and-permute scheme",
   arXiv:2203.16271 (v1), https://arxiv.org/abs/2203.16271. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16271.Core

import PaperLib.Optimization.VariationalAnalysis.ProximalStepSize
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Accelerated Balanced ALM (`arXiv:2203.16271v1`, Section 4.1)

Formalization of Section 4.1 of Shiru Li, Yong Xia, and Tao Zhang, *Alternating direction method
of multipliers for convex programming: a lift-and-permute scheme* (`arXiv:2203.16271v1`), under
standard Lean axioms:

- **Accelerated Balanced ALM (Algorithm 7)**:
  - Extrapolated primal update `aa1ExtrapX`, subproblem updates `aa1StepX`, `aa1StepLam`,
    step relation `IsAa1Step`, trajectory predicate `IsAa1Sequence`, and explicit sequence
    generator `aa1IterX` / `aa1IterLam`.
  - One-step variational inequality `aa1_one_step_bound` (Lemma 3, Eq. (67)).
  - Ergodic $O(1/K)$ convergence rate `balm_ergodic_rate` and `balmIter_ergodic_rate` for
    Balanced ALM Eq. (1) in the convex ($\mu = 0$) case.
  - Weighted ergodic $O(1/K^2)$ convergence rate `aa1_weighted_ergodic_rate` (Theorem 8)
    and explicit $C / (K + 1)^2$ bounds `aa1_quadratic_rate_schedule` ($r^k = \mu(k+1)/3$) and
    `aa1_quadratic_rate_schedule_shift1` ($r^k = \mu(k+1)/3$ for $k \ge 0$, $r^{-1} = \mu/3$) in
    the $\mu$-strongly convex ($\mu > 0$) case.
  - Equivalence `aa1_equiv_accelDualProxAdmm` (Remark 1) between Algorithm 7 with
    $\theta^k = r^k / r^{k+1}$ and the accelerated proximal ADMM for Eq. (66).
-/

public section

noncomputable section

open Matrix Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace Papers.arxiv_2203_16271

/-! ### Private algebraic, strong-convexity, telescoping, and variational helpers -/

section PrivateHelpers

private lemma balmPrecond_inv_r_toEuclideanLin {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r δ' : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    (balmPrecond A r⁻¹ (δ' / r)).toEuclideanLin v =
      r⁻¹ • (balmPrecond A 1 δ').toEuclideanLin v := by
  rw [balmPrecond_toEuclideanLin_apply, balmPrecond_toEuclideanLin_apply, one_smul,
    smul_add, smul_smul, div_eq_inv_mul]

private lemma strongConvex_subgradient_le {n : ℕ} {fReal : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : ℝ} (hsc : VariationalAnalysis.IsStronglyConvexWith μ (fun z ↦ ((fReal z : ℝ) : EReal)))
    {y x g : EuclideanSpace ℝ (Fin n)}
    (hg : g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ ((fReal z : ℝ) : EReal)) y) :
    fReal y + ⟪x - y, g⟫_ℝ + (μ / 2) * ‖x - y‖ ^ 2 ≤ fReal x := by
  simpa only [EReal.toReal_coe] using hsc.toReal_add_inner_add_sq_le hg (EReal.coe_ne_top (fReal x))

private lemma telescoping_int_shift (g : ℤ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (g ((k : ℤ) - 1) - g (k : ℤ)) = g (-1) - g (K : ℤ) := by
  simpa only [Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
    Finset.sum_range_sub' (fun k : ℕ ↦ g ((k : ℤ) - 1)) (K + 1)

private lemma telescoping_int_succ (g : ℤ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (g (k : ℤ) - g ((k : ℤ) + 1)) = g 0 - g ((K : ℤ) + 1) := by
  simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] using
    Finset.sum_range_sub' (fun k : ℕ ↦ g (k : ℤ)) (K + 1)

private lemma telescoping_int_pair (a b : ℤ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1),
      (a (k : ℤ) - a ((k : ℤ) + 1) + b ((k : ℤ) - 1) - b (k : ℤ)) =
    (a 0 - a ((K : ℤ) + 1)) + (b (-1) - b (K : ℤ)) := by
  rw [← telescoping_int_succ a K, ← telescoping_int_shift b K, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_le_half_weightedNorm_div {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {δ' r : ℝ} (hδ' : 0 < δ') (hr : 0 < r)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ ≤
      (1 / (2 * r)) * Matrix.weightedNorm (balmPrecond A 1 δ') u ^ 2 + (r / 2) * ‖v‖ ^ 2 := by
  have h := mul_le_mul_of_nonneg_left
    (mul_inner_toEuclideanLin_le_half_weightedNorm_sq A hδ' r u v) (inv_nonneg.mpr hr.le)
  have hl : r⁻¹ * (r * ⟪u, A.toEuclideanLin v⟫_ℝ) = ⟪u, A.toEuclideanLin v⟫_ℝ := by
    field_simp [hr.ne']
  have hr_eq : r⁻¹ * ((1 / 2 : ℝ) * Matrix.weightedNorm (balmPrecond A 1 δ') u ^ 2 +
      (r ^ 2 / 2) * ‖v‖ ^ 2) =
      (1 / (2 * r)) * Matrix.weightedNorm (balmPrecond A 1 δ') u ^ 2 + (r / 2) * ‖v‖ ^ 2 := by
    field_simp [hr.ne']
  linarith

private lemma primal_dual_one_step_core {n m : ℕ} {fReal : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ rₖ δ' : ℝ}
    (hsc : VariationalAnalysis.IsStronglyConvexWith μ (fun z ↦ ((fReal z : ℝ) : EReal)))
    (hrₖ : 0 < rₖ) (hδ' : 0 < δ') (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xₖ xNext x : EuclideanSpace ℝ (Fin n))
    (uDual : EuclideanSpace ℝ (Fin m)) (yRes : EuclideanSpace ℝ (Fin n))
    (lamA lamB lam : EuclideanSpace ℝ (Fin m))
    (hx : -(rₖ • (xNext - xₖ) + Aᵀ.toEuclideanLin uDual) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ ((fReal z : ℝ) : EReal)) xNext)
    (hlam : (balmPrecond A rₖ⁻¹ (δ' / rₖ)).toEuclideanLin (lamB - lamA) =
      A.toEuclideanLin yRes - b) :
    let H := balmPrecond A 1 δ'
    fReal xNext + ⟪lam, A.toEuclideanLin xNext - b⟫_ℝ - fReal x -
        ⟪lamB, A.toEuclideanLin x - b⟫_ℝ ≤
      (rₖ / 2) * ‖xₖ - x‖ ^ 2 - ((rₖ + μ) / 2) * ‖xNext - x‖ ^ 2 -
        (rₖ / 2) * ‖xₖ - xNext‖ ^ 2 +
        (1 / (2 * rₖ)) *
          (Matrix.weightedNorm H (lamA - lam) ^ 2 - Matrix.weightedNorm H (lamB - lam) ^ 2 -
            Matrix.weightedNorm H (lamA - lamB) ^ 2) +
        ⟪lamB - lam, A.toEuclideanLin (yRes - xNext)⟫_ℝ +
        ⟪lamB - uDual, A.toEuclideanLin (xNext - x)⟫_ℝ := by
  dsimp only; set H := balmPrecond A 1 δ'
  have hH : H.PosDef := balmPrecond_posDef A zero_le_one hδ'
  have hf_sub := strongConvex_subgradient_le hsc (x := x) hx
  rw [norm_sub_rev x xNext] at hf_sub
  have hinner_x : ⟪x - xNext, -(rₖ • (xNext - xₖ) + Aᵀ.toEuclideanLin uDual)⟫_ℝ =
      -rₖ * ⟪xₖ - xNext, xNext - x⟫_ℝ - ⟪uDual, A.toEuclideanLin (x - xNext)⟫_ℝ := by
    rw [inner_neg_right, inner_add_right, real_inner_smul_right,
      Matrix.inner_toEuclideanLin_eq_inner_transpose, Matrix.transpose_transpose,
      real_inner_comm (A.toEuclideanLin (x - xNext)) uDual,
      show ⟪x - xNext, xNext - xₖ⟫_ℝ = ⟪xₖ - xNext, xNext - x⟫_ℝ by
        rw [show x - xNext = -(xNext - x) by abel, show xNext - xₖ = -(xₖ - xNext) by abel,
          inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]]; ring
  have hmul3 := congrArg (rₖ * ·) (norm_sq_three_point xₖ xNext x)
  have hf_est : fReal xNext - fReal x ≤
      (rₖ / 2) * ‖xₖ - x‖ ^ 2 - ((rₖ + μ) / 2) * ‖xNext - x‖ ^ 2 -
        (rₖ / 2) * ‖xₖ - xNext‖ ^ 2 + ⟪uDual, A.toEuclideanLin (x - xNext)⟫_ℝ := by
    rw [hinner_x] at hf_sub; rw [add_div, add_mul]; linarith [hf_sub, hmul3]
  have hlam_eq : A.toEuclideanLin yRes - b = rₖ⁻¹ • H.toEuclideanLin (lamB - lamA) := by
    rw [← hlam, balmPrecond_inv_r_toEuclideanLin]
  have hlam_3pt := weightedNorm_sq_three_point hH.posSemidef lamA lamB lam
  have hsymm_inner : ⟪lamB - lam, H.toEuclideanLin (lamA - lamB)⟫_ℝ =
      ⟪lamA - lamB, H.toEuclideanLin (lamB - lam)⟫_ℝ := by
    rw [Matrix.inner_toEuclideanLin_eq_inner_transpose,
      show Hᵀ = H from by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq,
      real_inner_comm]
  have hlam_inner : ⟪lamB - lam, A.toEuclideanLin yRes - b⟫_ℝ =
      -(1 / (2 * rₖ)) *
        (Matrix.weightedNorm H (lamA - lam) ^ 2 - Matrix.weightedNorm H (lamB - lam) ^ 2 -
          Matrix.weightedNorm H (lamA - lamB) ^ 2) := by
    rw [hlam_eq, real_inner_smul_right,
      show lamB - lamA = -(lamA - lamB) by abel, map_neg, inner_neg_right, hsymm_inner]
    field_simp [hrₖ.ne']; linarith [hlam_3pt]
  have hcross : ⟪lam, A.toEuclideanLin xNext - b⟫_ℝ - ⟪lamB, A.toEuclideanLin x - b⟫_ℝ +
      ⟪uDual, A.toEuclideanLin (x - xNext)⟫_ℝ =
      -(⟪lamB - lam, A.toEuclideanLin yRes - b⟫_ℝ) +
        ⟪lamB - lam, A.toEuclideanLin (yRes - xNext)⟫_ℝ +
        ⟪lamB - uDual, A.toEuclideanLin (xNext - x)⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]; ring
  linarith [hf_est, hlam_inner, hcross]

private lemma weighted_lagrangian_gap_le_sum {n m : ℕ}
    {fReal : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hsc : VariationalAnalysis.IsStronglyConvexWith μ (fun z ↦ ((fReal z : ℝ) : EReal)))
    (hμ : 0 ≤ μ) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (N : ℕ) (w : ℕ → ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (lamSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (hw_nonneg : ∀ k ∈ Finset.range N, 0 ≤ w k) (hW_pos : 0 < ∑ k ∈ Finset.range N, w k)
    (xTarget : EuclideanSpace ℝ (Fin n)) (lamTarget : EuclideanSpace ℝ (Fin m)) :
    let W := ∑ k ∈ Finset.range N, w k
    let xHat := W⁻¹ • ∑ k ∈ Finset.range N, w k • xSeq k
    let lamHat := W⁻¹ • ∑ k ∈ Finset.range N, w k • lamSeq k
    W * (fReal xHat + ⟪lamTarget, A.toEuclideanLin xHat - b⟫_ℝ - fReal xTarget -
        ⟪lamHat, A.toEuclideanLin xTarget - b⟫_ℝ) ≤
      ∑ k ∈ Finset.range N,
        w k * (fReal (xSeq k) + ⟪lamTarget, A.toEuclideanLin (xSeq k) - b⟫_ℝ -
          fReal xTarget - ⟪lamSeq k, A.toEuclideanLin xTarget - b⟫_ℝ) := by
  dsimp only; set W := ∑ k ∈ Finset.range N, w k
  set xHat := W⁻¹ • ∑ k ∈ Finset.range N, w k • xSeq k
  set lamHat := W⁻¹ • ∑ k ∈ Finset.range N, w k • lamSeq k
  have hconv : ConvexOn ℝ Set.univ fReal :=
    (VariationalAnalysis.isStronglyConvexWith_coe_iff.mp (hsc.mono hμ)).convexOn
      (fun _ ↦ by positivity)
  have hjensen : fReal xHat ≤ W⁻¹ * ∑ k ∈ Finset.range N, w k * fReal (xSeq k) := by
    have h := hconv.map_sum_le (t := Finset.range N) (w := fun k ↦ W⁻¹ * w k) (p := xSeq)
      (fun k hk ↦ mul_nonneg (inv_nonneg.mpr hW_pos.le) (hw_nonneg k hk))
      (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hW_pos.ne') (fun _ _ ↦ Set.mem_univ _)
    have hxHat_eq : xHat = ∑ k ∈ Finset.range N, (W⁻¹ * w k) • xSeq k := by
      dsimp only [xHat]; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (mul_smul _ _ _).symm
    simp only [smul_eq_mul] at h; rw [hxHat_eq, Finset.mul_sum]
    exact h.trans_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hf_avg : W * fReal xHat ≤ ∑ k ∈ Finset.range N, w k * fReal (xSeq k) := by
    have hmul := mul_le_mul_of_nonneg_left hjensen hW_pos.le
    have hcancel : W * (W⁻¹ * ∑ k ∈ Finset.range N, w k * fReal (xSeq k)) =
        ∑ k ∈ Finset.range N, w k * fReal (xSeq k) := by field_simp [hW_pos.ne']
    linarith
  have hA_hat : W * ⟪lamTarget, A.toEuclideanLin xHat - b⟫_ℝ =
      ∑ k ∈ Finset.range N, w k * ⟪lamTarget, A.toEuclideanLin (xSeq k) - b⟫_ℝ := by
    dsimp only [xHat]; rw [map_smul, map_sum, inner_sub_right, inner_smul_right, inner_sum]
    simp only [map_smul, real_inner_smul_right, inner_sub_right, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hcancel : W * (W⁻¹ * ∑ k ∈ Finset.range N,
        w k * ⟪lamTarget, A.toEuclideanLin (xSeq k)⟫_ℝ) =
        ∑ k ∈ Finset.range N, w k * ⟪lamTarget, A.toEuclideanLin (xSeq k)⟫_ℝ := by
      field_simp [hW_pos.ne']
    linarith
  have hlam_hat : W * ⟪lamHat, A.toEuclideanLin xTarget - b⟫_ℝ =
      ∑ k ∈ Finset.range N, w k * ⟪lamSeq k, A.toEuclideanLin xTarget - b⟫_ℝ := by
    dsimp only [lamHat]; rw [inner_smul_left, RCLike.conj_to_real, sum_inner]
    simp only [real_inner_smul_left]; field_simp [hW_pos.ne']
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  linarith

private lemma ergodic_unweighted_tail {n m : ℕ} {fReal : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : VariationalAnalysis.IsStronglyConvexWith 0 (fun z ↦ ((fReal z : ℝ) : EReal)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (K : ℕ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (lamSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (xTarget : EuclideanSpace ℝ (Fin n)) (lamTarget : EuclideanSpace ℝ (Fin m)) {B : ℝ}
    (hsum_le : ∑ k ∈ Finset.range (K + 1),
      (fReal (xSeq k) + ⟪lamTarget, A.toEuclideanLin (xSeq k) - b⟫_ℝ -
        fReal xTarget - ⟪lamSeq k, A.toEuclideanLin xTarget - b⟫_ℝ) ≤ B) :
    let xHat := ((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1), xSeq k
    let lamHat := ((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1), lamSeq k
    fReal xHat + ⟪lamTarget, A.toEuclideanLin xHat - b⟫_ℝ - fReal xTarget -
        ⟪lamHat, A.toEuclideanLin xTarget - b⟫_ℝ ≤ ((K : ℝ) + 1)⁻¹ * B := by
  dsimp only; have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hW_eq : (∑ _ ∈ Finset.range (K + 1), (1 : ℝ)) = (K : ℝ) + 1 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have havg := weighted_lagrangian_gap_le_sum hconv le_rfl A b (K + 1) (fun _ ↦ 1)
    xSeq lamSeq (fun _ _ ↦ zero_le_one) (by rw [hW_eq]; exact hK1) xTarget lamTarget
  dsimp only at havg; rw [hW_eq] at havg; simp only [one_smul, one_mul] at havg
  rw [← div_eq_inv_mul, le_div_iff₀ hK1, mul_comm]; exact havg.trans hsum_le

private lemma quadratic_rate_of_weighted_bound {μ W B gap : ℝ} (hμ : 0 < μ) (K : ℕ)
    (hW_lb : (μ / 6) * ((K : ℝ) + 1) ^ 2 ≤ W) (hbase : W * gap ≤ B) :
    gap ≤ ((6 / μ) * max B 0) / ((K : ℝ) + 1) ^ 2 := by
  have hdenom_pos : (0 : ℝ) < (μ / 6) * ((K : ℝ) + 1) ^ 2 := by positivity
  have hW_pos : 0 < W := lt_of_lt_of_le hdenom_pos hW_lb
  have hgap_le : gap ≤ max B 0 / W := by
    rw [le_div_iff₀ hW_pos, mul_comm]; exact hbase.trans (le_max_left B 0)
  calc gap ≤ max B 0 / W := hgap_le
    _ ≤ max B 0 / ((μ / 6) * ((K : ℝ) + 1) ^ 2) :=
        div_le_div_of_nonneg_left (le_max_right B 0) hdenom_pos hW_lb
    _ = ((6 / μ) * max B 0) / ((K : ℝ) + 1) ^ 2 := by field_simp [hμ.ne']

private lemma isMinOn_add_half_sq_iff_mem_subdiff {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : IsClosedProperConvex φ)
    {τ : ℝ} (hτ : 0 < τ) (c p : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun z : EuclideanSpace ℝ (Fin n) ↦
      φ z + (((τ / 2) * ‖z - c‖ ^ 2 : ℝ) : EReal)) Set.univ p ↔
      τ • (c - p) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) φ p := by
  have hτ_inv : 0 < τ⁻¹ := inv_pos.mpr hτ
  have hnn : (0 : ℝ≥0) < Real.toNNReal τ⁻¹ := by simpa [Real.toNNReal_pos] using hτ_inv
  have hnn_coe : ((Real.toNNReal τ⁻¹ : ℝ≥0) : ℝ) = τ⁻¹ := Real.coe_toNNReal τ⁻¹ hτ_inv.le
  have hmin_iff : IsMinOn (fun z : EuclideanSpace ℝ (Fin n) ↦
      φ z + (((τ / 2) * ‖z - c‖ ^ 2 : ℝ) : EReal)) Set.univ p ↔
      p = VariationalAnalysis.proximalOp φ (Real.toNNReal τ⁻¹) c := by
    rw [VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent hφ.1 hφ.2.1 hφ.2.2 hnn,
      TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
    refine forall_congr' fun z ↦ ?_
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hnn c p,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hnn c z, hnn_coe,
      dist_comm c p, dist_comm c z, dist_eq_norm, dist_eq_norm]
    have hdiv : ∀ t : ℝ, t / (2 * τ⁻¹) = (τ / 2) * t := fun t ↦ by field_simp [hτ.ne']
    simp_rw [hdiv]
  rw [hmin_iff, VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hφ.1 hφ.2.1 hφ.2.2 hnn,
    hnn_coe, inv_inv]

private lemma isMinOn_dualUObj_iff_mem_subdiff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    (A : Matrix (Fin m) (Fin n) ℝ) {rₖ : ℝ} (hrₖ : 0 < rₖ)
    (uNext xBarₖ xNext : EuclideanSpace ℝ (Fin n)) (lamₖ : EuclideanSpace ℝ (Fin m))
    (hcu : -(Aᵀ.toEuclideanLin lamₖ + rₖ • xBarₖ) - uNext = rₖ • xNext) :
    let fConj := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f
    IsMinOn (fun u : EuclideanSpace ℝ (Fin n) ↦
        fConj u + ((⟪xBarₖ, u⟫_ℝ + (rₖ⁻¹ / 2) * ‖u + Aᵀ.toEuclideanLin lamₖ‖ ^ 2 : ℝ) : EReal))
      Set.univ uNext ↔
      uNext ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext := by
  dsimp only; set fConj := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f
  have hfConj : IsClosedProperConvex fConj := fenchelConjugate_isClosedProperConvex hf
  set c := -(Aᵀ.toEuclideanLin lamₖ + rₖ • xBarₖ)
  let d : ℝ := -⟪xBarₖ, Aᵀ.toEuclideanLin lamₖ⟫_ℝ - (rₖ / 2) * ‖xBarₖ‖ ^ 2
  have hobj : ∀ u : EuclideanSpace ℝ (Fin n),
      ⟪xBarₖ, u⟫_ℝ + (rₖ⁻¹ / 2) * ‖u + Aᵀ.toEuclideanLin lamₖ‖ ^ 2 =
        (rₖ⁻¹ / 2) * ‖u - c‖ ^ 2 + d := fun u ↦ by
    rw [show u - c = (u + Aᵀ.toEuclideanLin lamₖ) + rₖ • xBarₖ by dsimp only [c]; module]
    simp only [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hrₖ.le,
      inner_add_left]
    dsimp only [d]; rw [real_inner_comm xBarₖ u, real_inner_comm (Aᵀ.toEuclideanLin lamₖ) xBarₖ]
    field_simp [hrₖ.ne']; ring
  have hmin_shift : IsMinOn (fun u : EuclideanSpace ℝ (Fin n) ↦
      fConj u + ((⟪xBarₖ, u⟫_ℝ + (rₖ⁻¹ / 2) * ‖u + Aᵀ.toEuclideanLin lamₖ‖ ^ 2 : ℝ) : EReal))
      Set.univ uNext ↔
      IsMinOn (fun u : EuclideanSpace ℝ (Fin n) ↦
        fConj u + (((rₖ⁻¹ / 2) * ‖u - c‖ ^ 2 : ℝ) : EReal)) Set.univ uNext := by
    simp_rw [isMinOn_univ_iff, hobj, EReal.coe_add]
    refine forall_congr' fun u ↦
      ⟨fun h ↦ ?_, fun h ↦ by simpa only [← add_assoc] using add_le_add_left h (d : EReal)⟩
    have h' := add_le_add_left h ((-d : ℝ) : EReal)
    simp only [add_assoc, ← EReal.coe_add, add_neg_cancel, add_zero] at h'
    exact h'
  rw [hmin_shift, isMinOn_add_half_sq_iff_mem_subdiff hfConj (inv_pos.mpr hrₖ) c uNext,
    show rₖ⁻¹ • (c - uNext) = xNext by
      rw [show c - uNext = rₖ • xNext from hcu, smul_smul, inv_mul_cancel₀ hrₖ.ne', one_smul],
    ← mem_subdifferential_iff_mem_subdifferential_conjugate hf]

private lemma isMinOn_quad_iff_grad_eq_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (g lam₀ lamNext : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun lam : EuclideanSpace ℝ (Fin m) ↦
      ((⟪g, lam⟫_ℝ + (1 / 2 : ℝ) * ⟪lam - lam₀, M.toEuclideanLin (lam - lam₀)⟫_ℝ : ℝ) : EReal))
      Set.univ lamNext ↔ g + M.toEuclideanLin (lamNext - lam₀) = 0 := by
  have hsymm : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hcomm : ∀ u v : EuclideanSpace ℝ (Fin m),
      ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪v, M.toEuclideanLin u⟫_ℝ := fun u v ↦ by
    rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, hsymm, real_inner_comm]
  rw [isMinOn_univ_iff]; simp_rw [EReal.coe_le_coe_iff]
  refine ⟨fun hmin ↦ ?_, fun hgrad lam ↦ ?_⟩
  · set grad := g + M.toEuclideanLin (lamNext - lam₀); by_contra hne
    have hgrad_pos : 0 < ‖grad‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hMgrad_nonneg : 0 ≤ ⟪grad, M.toEuclideanLin grad⟫_ℝ := by
      rw [← Matrix.weightedNorm_sq_of_posSemidef hM.posSemidef]; exact sq_nonneg _
    set t : ℝ := ‖grad‖ ^ 2 / (⟪grad, M.toEuclideanLin grad⟫_ℝ + 1)
    have ht_pos : 0 < t := div_pos hgrad_pos (by linarith)
    have hspec := hmin (lamNext - t • grad)
    have hgrad_norm : ⟪g, grad⟫_ℝ + ⟪lamNext - lam₀, M.toEuclideanLin grad⟫_ℝ = ‖grad‖ ^ 2 := by
      rw [real_inner_comm grad g, hcomm (lamNext - lam₀) grad, ← inner_add_right,
        real_inner_self_eq_norm_sq]
    have hexp : ⟪g, lamNext - t • grad⟫_ℝ +
        (1 / 2 : ℝ) * ⟪(lamNext - t • grad) - lam₀,
          M.toEuclideanLin ((lamNext - t • grad) - lam₀)⟫_ℝ -
        (⟪g, lamNext⟫_ℝ + (1 / 2) * ⟪lamNext - lam₀, M.toEuclideanLin (lamNext - lam₀)⟫_ℝ) =
        -t * ‖grad‖ ^ 2 + (t ^ 2 / 2) * ⟪grad, M.toEuclideanLin grad⟫_ℝ := by
      rw [show (lamNext - t • grad) - lam₀ = (lamNext - lam₀) - t • grad by abel,
        inner_sub_right, inner_smul_right, map_sub, map_smul, inner_sub_left,
        inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, hcomm grad (lamNext - lam₀), ← hgrad_norm]
      ring
    have h1 : t * (⟪grad, M.toEuclideanLin grad⟫_ℝ + 1) = ‖grad‖ ^ 2 :=
      div_mul_cancel₀ _ (by linarith)
    nlinarith [sq_nonneg t]
  · have h2 : ⟪lam - lam₀, M.toEuclideanLin (lam - lam₀)⟫_ℝ -
        ⟪lamNext - lam₀, M.toEuclideanLin (lamNext - lam₀)⟫_ℝ =
        2 * ⟪M.toEuclideanLin (lamNext - lam₀), lam - lamNext⟫_ℝ +
          ⟪lam - lamNext, M.toEuclideanLin (lam - lamNext)⟫_ℝ := by
      rw [show lam - lam₀ = (lam - lamNext) + (lamNext - lam₀) by abel, map_add, inner_add_left]
      simp only [inner_add_right, hcomm (lam - lamNext) (lamNext - lam₀),
        real_inner_comm (lam - lamNext) (M.toEuclideanLin (lamNext - lam₀))]; ring
    have h3 : ⟪g, lam - lamNext⟫_ℝ + ⟪M.toEuclideanLin (lamNext - lam₀), lam - lamNext⟫_ℝ = 0 := by
      rw [← inner_add_left, hgrad, inner_zero_left]
    have hquad : 0 ≤ (1 / 2 : ℝ) * ⟪lam - lamNext, M.toEuclideanLin (lam - lamNext)⟫_ℝ := by
      rw [← Matrix.weightedNorm_sq_of_posSemidef hM.posSemidef]; positivity
    have hlam_g : ⟪g, lam⟫_ℝ = ⟪g, lamNext⟫_ℝ + ⟪g, lam - lamNext⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    linarith [hlam_g, h2, h3, hquad]

private lemma isMinOn_dualLamObj_iff {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {ρ δₖ : ℝ} (hρ : 0 < ρ) (hδₖ : 0 < δₖ)
    (uNext xBar : EuclideanSpace ℝ (Fin n)) (lamCurr lamNext : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun lam : EuclideanSpace ℝ (Fin m) ↦
      ((⟪b, lam⟫_ℝ + ⟪A.toEuclideanLin xBar, lam⟫_ℝ +
        (ρ / 2) * ‖uNext + Aᵀ.toEuclideanLin lam‖ ^ 2 +
        (δₖ / 2) * ‖lam - lamCurr‖ ^ 2 : ℝ) : EReal)) Set.univ lamNext ↔
      b + A.toEuclideanLin xBar +
        ρ • A.toEuclideanLin (uNext + Aᵀ.toEuclideanLin lamNext) +
        δₖ • (lamNext - lamCurr) = 0 := by
  set M := balmPrecond A ρ δₖ; have hM : M.PosDef := balmPrecond_posDef A hρ.le hδₖ
  set g : EuclideanSpace ℝ (Fin m) :=
    b + A.toEuclideanLin xBar + ρ • A.toEuclideanLin (uNext + Aᵀ.toEuclideanLin lamCurr)
  let c : ℝ := ⟪b, lamCurr⟫_ℝ + ⟪A.toEuclideanLin xBar, lamCurr⟫_ℝ +
      (ρ / 2) * ‖uNext + Aᵀ.toEuclideanLin lamCurr‖ ^ 2 - ⟪g, lamCurr⟫_ℝ
  have hobj_eq : ∀ lam : EuclideanSpace ℝ (Fin m),
      ⟪b, lam⟫_ℝ + ⟪A.toEuclideanLin xBar, lam⟫_ℝ +
        (ρ / 2) * ‖uNext + Aᵀ.toEuclideanLin lam‖ ^ 2 +
        (δₖ / 2) * ‖lam - lamCurr‖ ^ 2 =
      ⟪g, lam⟫_ℝ + (1 / 2 : ℝ) * ⟪lam - lamCurr, M.toEuclideanLin (lam - lamCurr)⟫_ℝ + c :=
    fun lam ↦ by
      rw [show uNext + Aᵀ.toEuclideanLin lam =
          (uNext + Aᵀ.toEuclideanLin lamCurr) + Aᵀ.toEuclideanLin (lam - lamCurr) by
        rw [map_sub]; abel, norm_add_sq_real, inner_balmPrecond_toEuclideanLin]
      have hinner_g_sub : ⟪g, lam - lamCurr⟫_ℝ =
          ⟪b, lam - lamCurr⟫_ℝ + ⟪A.toEuclideanLin xBar, lam - lamCurr⟫_ℝ +
            ρ * ⟪uNext + Aᵀ.toEuclideanLin lamCurr, Aᵀ.toEuclideanLin (lam - lamCurr)⟫_ℝ := by
        dsimp only [g]; rw [inner_add_left, inner_add_left, real_inner_smul_left,
          Matrix.inner_toEuclideanLin_eq_inner_transpose, Matrix.transpose_transpose]
      rw [show lam = lamCurr + (lam - lamCurr) by abel, add_sub_cancel_left,
        inner_add_right, inner_add_right, inner_add_right, hinner_g_sub]
      dsimp only [c]; ring
  have hmin_shift : IsMinOn (fun lam : EuclideanSpace ℝ (Fin m) ↦
      ((⟪b, lam⟫_ℝ + ⟪A.toEuclideanLin xBar, lam⟫_ℝ +
        (ρ / 2) * ‖uNext + Aᵀ.toEuclideanLin lam‖ ^ 2 +
        (δₖ / 2) * ‖lam - lamCurr‖ ^ 2 : ℝ) : EReal)) Set.univ lamNext ↔
      IsMinOn (fun lam : EuclideanSpace ℝ (Fin m) ↦
        ((⟪g, lam⟫_ℝ + (1 / 2 : ℝ) * ⟪lam - lamCurr, M.toEuclideanLin (lam - lamCurr)⟫_ℝ : ℝ) :
          EReal)) Set.univ lamNext := by
    simp_rw [isMinOn_univ_iff, EReal.coe_le_coe_iff, hobj_eq]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hmin_shift, isMinOn_quad_iff_grad_eq_zero hM g lamCurr lamNext,
    show g + M.toEuclideanLin (lamNext - lamCurr) =
      b + A.toEuclideanLin xBar + ρ • A.toEuclideanLin (uNext + Aᵀ.toEuclideanLin lamNext) +
        δₖ • (lamNext - lamCurr) by
    rw [show uNext + Aᵀ.toEuclideanLin lamNext =
        (uNext + Aᵀ.toEuclideanLin lamCurr) + Aᵀ.toEuclideanLin (lamNext - lamCurr) by
      rw [map_sub]; abel, map_add, smul_add]
    dsimp only [g, M]; rw [balmPrecond_toEuclideanLin_apply]; abel]

private lemma sum_range_nat_add (c : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ((k : ℝ) + c) = (((K : ℝ) + 1) * ((K : ℝ) + 2 * c)) / 2 := by
  induction K with | zero => simp | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma quadratic_schedule_lb {μ c : ℝ} (hμ : 0 < μ) (hc : 1 ≤ c) (K : ℕ) :
    (μ / 6) * ((K : ℝ) + 1) ^ 2 ≤ ∑ k ∈ Finset.range (K + 1), (μ * ((k : ℝ) + c) / 3) := by
  have hW_eq : ∑ k ∈ Finset.range (K + 1), (μ * ((k : ℝ) + c) / 3) =
      (μ / 3) * ∑ k ∈ Finset.range (K + 1), ((k : ℝ) + c) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hW_eq, sum_range_nat_add c K]
  have h1 : 0 ≤ (μ / 3) * ((K : ℝ) + 1) := by positivity
  nlinarith

private lemma quadratic_schedule_step_ineq {μ c : ℝ} (hc : 1 ≤ c) (k : ℕ) :
    (μ * ((k : ℝ) + c) / 3 + μ) * (μ * ((k : ℝ) + c) / 3) ≥
      (μ * (((k : ℤ) + 1 : ℤ) + c) / 3) ^ 2 := by
  push_cast
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; have hμsq : 0 ≤ μ ^ 2 := sq_nonneg μ
  have hid : (μ * ((k : ℝ) + c) / 3 + μ) * (μ * ((k : ℝ) + c) / 3) -
      (μ * ((k : ℝ) + 1 + c) / 3) ^ 2 = (μ ^ 2 / 9) * ((k : ℝ) + c - 1) := by ring
  nlinarith

end PrivateHelpers

/-! ### Section 4.1: Accelerated Balanced ALM (Algorithm 7) -/

section AcceleratedBalm

variable {n m : ℕ}

/-- Primal extrapolation $\widetilde{x}^{k+1} = x^{k+1} + \theta^k (x^{k+1} - x^k)$ in
Algorithm 7. -/
def aa1ExtrapX (θₖ : ℝ) (xₖ xNext : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  xNext + θₖ • (xNext - xₖ)

/-- Definitional unfolding of `aa1ExtrapX`. -/
theorem aa1ExtrapX_def (θₖ : ℝ) (xₖ xNext : EuclideanSpace ℝ (Fin n)) :
    aa1ExtrapX θₖ xₖ xNext = xNext + θₖ • (xNext - xₖ) := by
  rfl

@[simp, grind =]
theorem aa1ExtrapX_self (θₖ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : aa1ExtrapX θₖ x x = x := by
  rw [aa1ExtrapX_def, sub_self, smul_zero, add_zero]

@[simp, grind =]
theorem aa1ExtrapX_one (xₖ xNext : EuclideanSpace ℝ (Fin n)) :
    aa1ExtrapX 1 xₖ xNext = (2 : ℝ) • xNext - xₖ := by
  rw [aa1ExtrapX_def, one_smul]; module

/-- Primal proximal update
$x^{k+1} = \mathrm{prox}_{(1/r^k) f}(x^k - \frac{1}{r^k} A^\top \lambda^k)$
of Algorithm 7. -/
def aa1StepX (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (rₖ : ℝ) (xₖ : EuclideanSpace ℝ (Fin n)) (lamₖ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  VariationalAnalysis.proximalOp f (Real.toNNReal rₖ⁻¹) (xₖ - rₖ⁻¹ • Aᵀ.toEuclideanLin lamₖ)

/-- Definitional unfolding of `aa1StepX`. -/
theorem aa1StepX_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (rₖ : ℝ) (xₖ : EuclideanSpace ℝ (Fin n)) (lamₖ : EuclideanSpace ℝ (Fin m)) :
    aa1StepX f A rₖ xₖ lamₖ =
      VariationalAnalysis.proximalOp f (Real.toNNReal rₖ⁻¹)
        (xₖ - rₖ⁻¹ • Aᵀ.toEuclideanLin lamₖ) := by
  rfl

/-- Dual preconditioned update
$\lambda^{k+1} = \lambda^k + (\frac{1}{r^{k+1}} A A^\top + \delta^k I_m)^{-1}
(A \widetilde{x}^{k+1} - b)$ of Algorithm 7. -/
def aa1StepLam (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (rNext δₖ : ℝ) (xTildeNext : EuclideanSpace ℝ (Fin n)) (lamₖ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  lamₖ + (balmPrecondInv A rNext⁻¹ δₖ).toEuclideanLin (A.toEuclideanLin xTildeNext - b)

/-- Definitional unfolding of `aa1StepLam`. -/
theorem aa1StepLam_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (rNext δₖ : ℝ) (xTildeNext : EuclideanSpace ℝ (Fin n)) (lamₖ : EuclideanSpace ℝ (Fin m)) :
    aa1StepLam A b rNext δₖ xTildeNext lamₖ =
      lamₖ + (balmPrecondInv A rNext⁻¹ δₖ).toEuclideanLin (A.toEuclideanLin xTildeNext - b) := by
  rfl

/-- First-order optimality and linear-system relation characterizing a single step
$(x^k, \lambda^k) \mapsto (x^{k+1}, \lambda^{k+1})$ of Algorithm 7. -/
def IsAa1Step (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rₖ rNext δₖ θₖ : ℝ)
    (xₖ xNext : EuclideanSpace ℝ (Fin n)) (lamₖ lamNext : EuclideanSpace ℝ (Fin m)) : Prop :=
  -(rₖ • (xNext - xₖ) + Aᵀ.toEuclideanLin lamₖ) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext ∧
    (balmPrecond A rNext⁻¹ δₖ).toEuclideanLin (lamNext - lamₖ) =
      A.toEuclideanLin (aa1ExtrapX θₖ xₖ xNext) - b

/-- Definitional unfolding of `IsAa1Step`. -/
theorem isAa1Step_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rₖ rNext δₖ θₖ : ℝ)
    (xₖ xNext : EuclideanSpace ℝ (Fin n)) (lamₖ lamNext : EuclideanSpace ℝ (Fin m)) :
    IsAa1Step f A b rₖ rNext δₖ θₖ xₖ xNext lamₖ lamNext =
      (-(rₖ • (xNext - xₖ) + Aᵀ.toEuclideanLin lamₖ) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext ∧
        (balmPrecond A rNext⁻¹ δₖ).toEuclideanLin (lamNext - lamₖ) =
          A.toEuclideanLin (aa1ExtrapX θₖ xₖ xNext) - b) := by
  rfl

/-- Equivalence between explicit `(aa1StepX, aa1StepLam)` updates and `IsAa1Step` for closed proper
convex `f` with `0 < rₖ`, `0 < rNext`, and `0 < δₖ`. -/
theorem aa1Step_eq_iff {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {rₖ rNext δₖ : ℝ} (hrₖ : 0 < rₖ) (hrNext : 0 < rNext) (hδₖ : 0 < δₖ) (θₖ : ℝ)
    (xₖ xNext : EuclideanSpace ℝ (Fin n)) (lamₖ lamNext : EuclideanSpace ℝ (Fin m)) :
    (xNext, lamNext) =
        (aa1StepX f A rₖ xₖ lamₖ,
          aa1StepLam A b rNext δₖ (aa1ExtrapX θₖ xₖ xNext) lamₖ) ↔
      IsAa1Step f A b rₖ rNext δₖ θₖ xₖ xNext lamₖ lamNext := by
  have hrNext_inv : 0 < rNext⁻¹ := inv_pos.mpr hrNext
  rw [Prod.mk.injEq, isAa1Step_def, aa1StepLam_def, aa1StepX_def, ← balmStepX_def]
  have hx_iff := eq_balmStepX_iff hf A hrₖ xₖ xNext lamₖ
  refine ⟨fun ⟨hx, hlam⟩ ↦ ⟨hx_iff.mp hx, ?_⟩,
    fun ⟨hx_sub, hlam⟩ ↦ ⟨hx_iff.mpr hx_sub, ?_⟩⟩
  · have hdiff : lamNext - lamₖ = (balmPrecondInv A rNext⁻¹ δₖ).toEuclideanLin
        (A.toEuclideanLin (aa1ExtrapX θₖ xₖ xNext) - b) := by rw [hlam]; module
    exact (balmPrecond_toEuclideanLin_eq_iff A hrNext_inv.le hδₖ _ _).mpr hdiff
  · have hdiff := (balmPrecond_toEuclideanLin_eq_iff A hrNext_inv.le hδₖ (lamNext - lamₖ)
      (A.toEuclideanLin (aa1ExtrapX θₖ xₖ xNext) - b)).mp hlam
    rw [← hdiff]; module

/-- Trajectory predicate for a $\mathbb{Z}$-indexed sequence `{(x^k, \lambda^k)}_{k \ge -1}`
generated by Algorithm 7 with $\delta^k = \delta' / r^{k+1}$: satisfies `IsAa1Step` for
every $k \ge 0$ together with the initial multiplier relation
$(\frac{1}{r^0} A A^\top + \frac{\delta'}{r^0} I_m)(\lambda^0 - \lambda^{-1}) =
A \widetilde{x}^0 - b$. -/
def IsAa1Sequence (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (x : ℤ → EuclideanSpace ℝ (Fin n)) (lam : ℤ → EuclideanSpace ℝ (Fin m)) : Prop :=
  (balmPrecond A (r 0)⁻¹ (δ' / r 0)).toEuclideanLin (lam 0 - lam (-1)) =
      A.toEuclideanLin (aa1ExtrapX (θ (-1)) (x (-1)) (x 0)) - b ∧
    ∀ k : ℕ, IsAa1Step f A b (r (k : ℤ)) (r ((k : ℤ) + 1)) (δ' / r ((k : ℤ) + 1))
      (θ (k : ℤ)) (x (k : ℤ)) (x ((k : ℤ) + 1)) (lam (k : ℤ)) (lam ((k : ℤ) + 1))

/-- Definitional unfolding of `IsAa1Sequence`. -/
theorem isAa1Sequence_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (x : ℤ → EuclideanSpace ℝ (Fin n)) (lam : ℤ → EuclideanSpace ℝ (Fin m)) :
    IsAa1Sequence f A b r δ' θ x lam =
      ((balmPrecond A (r 0)⁻¹ (δ' / r 0)).toEuclideanLin (lam 0 - lam (-1)) =
          A.toEuclideanLin (aa1ExtrapX (θ (-1)) (x (-1)) (x 0)) - b ∧
        ∀ k : ℕ, IsAa1Step f A b (r (k : ℤ)) (r ((k : ℤ) + 1)) (δ' / r ((k : ℤ) + 1))
          (θ (k : ℤ)) (x (k : ℤ)) (x ((k : ℤ) + 1)) (lam (k : ℤ)) (lam ((k : ℤ) + 1))) := by
  rfl

/-- Auxiliary $\mathbb{N}$-indexed recursion generating $(x^k, \lambda^k)_{k \ge 0}$ in
Algorithm 7 from $(x^{-1}, x^0, \lambda^{-1})$. -/
def aa1IterAux (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (xNeg1 x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 : EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  | 0 => (x₀, aa1StepLam A b (r 0) (δ' / r 0) (aa1ExtrapX (θ (-1)) xNeg1 x₀) lamNeg1)
  | k + 1 =>
    let p := aa1IterAux f A b r δ' θ xNeg1 x₀ lamNeg1 k
    let xNext := aa1StepX f A (r (k : ℤ)) p.1 p.2
    let lamNext := aa1StepLam A b (r ((k : ℤ) + 1)) (δ' / r ((k : ℤ) + 1))
      (aa1ExtrapX (θ (k : ℤ)) p.1 xNext) p.2
    (xNext, lamNext)

/-- Base case of `aa1IterAux` at $k = 0$. -/
theorem aa1IterAux_eq_zero (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (xNeg1 x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 : EuclideanSpace ℝ (Fin m)) :
    aa1IterAux f A b r δ' θ xNeg1 x₀ lamNeg1 0 =
      (x₀, aa1StepLam A b (r 0) (δ' / r 0) (aa1ExtrapX (θ (-1)) xNeg1 x₀) lamNeg1) := by
  rfl

/-- Recursive step of `aa1IterAux` at $k + 1$. -/
theorem aa1IterAux_eq_succ (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (xNeg1 x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    aa1IterAux f A b r δ' θ xNeg1 x₀ lamNeg1 (k + 1) =
      let p := aa1IterAux f A b r δ' θ xNeg1 x₀ lamNeg1 k
      let xNext := aa1StepX f A (r (k : ℤ)) p.1 p.2
      let lamNext := aa1StepLam A b (r ((k : ℤ) + 1)) (δ' / r ((k : ℤ) + 1))
        (aa1ExtrapX (θ (k : ℤ)) p.1 xNext) p.2
      (xNext, lamNext) := by
  rfl

/-- $\mathbb{Z}$-indexed primal sequence generated by Algorithm 7 (`-1 ↦ xNeg1`,
`k : ℕ ↦ (aa1IterAux k).1`). -/
def aa1IterX (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (xNeg1 x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 : EuclideanSpace ℝ (Fin m)) :
    ℤ → EuclideanSpace ℝ (Fin n)
  | Int.ofNat k => (aa1IterAux f A b r δ' θ xNeg1 x₀ lamNeg1 k).1
  | Int.negSucc 0 => xNeg1
  | Int.negSucc (_ + 1) => 0

/-- Evaluation of `aa1IterX` on nonnegative indices. -/
theorem aa1IterX_eq_ofNat (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (xNeg1 x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    aa1IterX f A b r δ' θ xNeg1 x₀ lamNeg1 (k : ℤ) =
      (aa1IterAux f A b r δ' θ xNeg1 x₀ lamNeg1 k).1 := by
  rfl

/-- Evaluation of `aa1IterX` at index `-1`. -/
theorem aa1IterX_eq_negOne (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (xNeg1 x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 : EuclideanSpace ℝ (Fin m)) :
    aa1IterX f A b r δ' θ xNeg1 x₀ lamNeg1 (-1) = xNeg1 := by
  rfl

/-- Evaluation of `aa1IterX` on negative indices `< -1`. -/
theorem aa1IterX_eq_negSucc (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (xNeg1 x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    aa1IterX f A b r δ' θ xNeg1 x₀ lamNeg1 (Int.negSucc (k + 1)) = 0 := by
  rfl

/-- $\mathbb{Z}$-indexed dual sequence generated by Algorithm 7 (`-1 ↦ lamNeg1`,
`k : ℕ ↦ (aa1IterAux k).2`). -/
def aa1IterLam (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (xNeg1 x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 : EuclideanSpace ℝ (Fin m)) :
    ℤ → EuclideanSpace ℝ (Fin m)
  | Int.ofNat k => (aa1IterAux f A b r δ' θ xNeg1 x₀ lamNeg1 k).2
  | Int.negSucc 0 => lamNeg1
  | Int.negSucc (_ + 1) => 0

/-- Evaluation of `aa1IterLam` on nonnegative indices. -/
theorem aa1IterLam_eq_ofNat (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (xNeg1 x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    aa1IterLam f A b r δ' θ xNeg1 x₀ lamNeg1 (k : ℤ) =
      (aa1IterAux f A b r δ' θ xNeg1 x₀ lamNeg1 k).2 := by
  rfl

/-- Evaluation of `aa1IterLam` at index `-1`. -/
theorem aa1IterLam_eq_negOne (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (xNeg1 x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 : EuclideanSpace ℝ (Fin m)) :
    aa1IterLam f A b r δ' θ xNeg1 x₀ lamNeg1 (-1) = lamNeg1 := by
  rfl

/-- Evaluation of `aa1IterLam` on negative indices `< -1`. -/
theorem aa1IterLam_eq_negSucc (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ)
    (θ : ℤ → ℝ) (xNeg1 x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 : EuclideanSpace ℝ (Fin m))
    (k : ℕ) :
    aa1IterLam f A b r δ' θ xNeg1 x₀ lamNeg1 (Int.negSucc (k + 1)) = 0 := by
  rfl

/-- The explicit recursive trajectory `(aa1IterX, aa1IterLam)` satisfies `IsAa1Sequence` for every
closed proper convex `f`, `δ' > 0`, and positive schedule `r : ℤ → ℝ` on `ℕ`. -/
theorem isAa1Sequence_aa1Iter {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {r : ℤ → ℝ} (hr : ∀ k : ℕ, 0 < r (k : ℤ)) {δ' : ℝ} (hδ' : 0 < δ') (θ : ℤ → ℝ)
    (xNeg1 x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 : EuclideanSpace ℝ (Fin m)) :
    IsAa1Sequence f A b r δ' θ
      (aa1IterX f A b r δ' θ xNeg1 x₀ lamNeg1) (aa1IterLam f A b r δ' θ xNeg1 x₀ lamNeg1) := by
  rw [isAa1Sequence_def]
  refine ⟨?_, fun k ↦ ?_⟩
  · have hdiff : aa1IterLam f A b r δ' θ xNeg1 x₀ lamNeg1 0 -
        aa1IterLam f A b r δ' θ xNeg1 x₀ lamNeg1 (-1) =
        (balmPrecondInv A (r 0)⁻¹ (δ' / r 0)).toEuclideanLin
          (A.toEuclideanLin (aa1ExtrapX (θ (-1)) xNeg1 x₀) - b) := by
      change (aa1StepLam A b (r 0) (δ' / r 0) (aa1ExtrapX (θ (-1)) xNeg1 x₀) lamNeg1) - lamNeg1 = _
      rw [aa1StepLam_def]; module
    exact (balmPrecond_toEuclideanLin_eq_iff A (inv_nonneg.mpr (hr 0).le)
      (div_pos hδ' (hr 0)) _ _).mpr hdiff
  · have hk1 : 0 < r ((k : ℤ) + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hr (k + 1)
    exact (aa1Step_eq_iff hf A b (hr k) hk1 (div_pos hδ' hk1) (θ (k : ℤ)) _ _ _ _).mp rfl

/-- **One-step variational inequality for Accelerated Balanced ALM (Lemma 3, Eq. (67))**:
for $\mu$-strongly convex $f$ ($\mu \in \mathbb{R}$), $r^k > 0$, $\delta' > 0$,
$\delta^{k-1} = \delta' / r^k$, $H = A A^\top + \delta' I_m$, and any $x \in \mathbb{R}^n$,
$\lambda \in \mathbb{R}^m$,
$$f(x^{k+1}) + \langle \lambda, A x^{k+1} - b \rangle - f(x) - \langle \lambda^k, A x - b \rangle
\le \frac{r^k}{2}\|x^k - x\|^2 - \frac{r^k + \mu}{2}\|x^{k+1} - x\|^2 -
\frac{r^k}{2}\|x^k - x^{k+1}\|^2 +
\frac{1}{2r^k}\left(\|\lambda^{k-1} - \lambda\|_H^2 - \|\lambda^k - \lambda\|_H^2 -
\|\lambda^{k-1} - \lambda^k\|_H^2\right) + \langle \lambda^k - \lambda, A(\widetilde{x}^k -
x^{k+1})\rangle.$$ -/
theorem aa1_one_step_bound {fReal : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ rₖ δ' θPrev : ℝ}
    (hsc : VariationalAnalysis.IsStronglyConvexWith μ (fun z ↦ ((fReal z : ℝ) : EReal)))
    (hrₖ : 0 < rₖ) (hδ' : 0 < δ') (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xPrev xₖ xNext x : EuclideanSpace ℝ (Fin n))
    (lamPrev lamₖ lam : EuclideanSpace ℝ (Fin m))
    (hx : -(rₖ • (xNext - xₖ) + Aᵀ.toEuclideanLin lamₖ) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ ((fReal z : ℝ) : EReal)) xNext)
    (hlamPrev : (balmPrecond A rₖ⁻¹ (δ' / rₖ)).toEuclideanLin (lamₖ - lamPrev) =
      A.toEuclideanLin (aa1ExtrapX θPrev xPrev xₖ) - b) :
    fReal xNext + ⟪lam, A.toEuclideanLin xNext - b⟫_ℝ - fReal x -
        ⟪lamₖ, A.toEuclideanLin x - b⟫_ℝ ≤
      (rₖ / 2) * ‖xₖ - x‖ ^ 2 - ((rₖ + μ) / 2) * ‖xNext - x‖ ^ 2 -
        (rₖ / 2) * ‖xₖ - xNext‖ ^ 2 +
        (1 / (2 * rₖ)) *
          (Matrix.weightedNorm (balmPrecond A 1 δ') (lamPrev - lam) ^ 2 -
            Matrix.weightedNorm (balmPrecond A 1 δ') (lamₖ - lam) ^ 2 -
            Matrix.weightedNorm (balmPrecond A 1 δ') (lamPrev - lamₖ) ^ 2) +
        ⟪lamₖ - lam, A.toEuclideanLin (aa1ExtrapX θPrev xPrev xₖ - xNext)⟫_ℝ := by
  have hcore := primal_dual_one_step_core hsc hrₖ hδ' A b xₖ xNext x lamₖ
    (aa1ExtrapX θPrev xPrev xₖ) lamPrev lamₖ lam hx hlamPrev
  dsimp only at hcore ⊢
  rw [sub_self, inner_zero_left, add_zero] at hcore
  exact hcore

private lemma aa1_seq_lamPrev {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {r : ℤ → ℝ} {δ' : ℝ} {θ : ℤ → ℝ}
    {x : ℤ → EuclideanSpace ℝ (Fin n)} {lam : ℤ → EuclideanSpace ℝ (Fin m)}
    (hseq : IsAa1Sequence f A b r δ' θ x lam) (k : ℕ) :
    (balmPrecond A (r (k : ℤ))⁻¹ (δ' / r (k : ℤ))).toEuclideanLin
        (lam (k : ℤ) - lam ((k : ℤ) - 1)) =
      A.toEuclideanLin (aa1ExtrapX (θ ((k : ℤ) - 1)) (x ((k : ℤ) - 1)) (x (k : ℤ))) - b := by
  cases k with
  | zero => exact hseq.1
  | succ k => simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using (hseq.2 k).2

private lemma aa1_cross_id (A : Matrix (Fin m) (Fin n) ℝ) (θPrev : ℝ)
    (xPrev xₖ xNext : EuclideanSpace ℝ (Fin n))
    (lamPrev lamₖ lamTarget : EuclideanSpace ℝ (Fin m)) :
    ⟪lamₖ - lamTarget, A.toEuclideanLin (aa1ExtrapX θPrev xPrev xₖ - xNext)⟫_ℝ =
      -⟪lamₖ - lamTarget, A.toEuclideanLin (xNext - xₖ)⟫_ℝ +
        θPrev * ⟪lamPrev - lamTarget, A.toEuclideanLin (xₖ - xPrev)⟫_ℝ +
        θPrev * ⟪lamPrev - lamₖ, A.toEuclideanLin (xPrev - xₖ)⟫_ℝ := by
  rw [aa1ExtrapX_def,
    show xₖ + θPrev • (xₖ - xPrev) - xNext = -(xNext - xₖ) - θPrev • (xPrev - xₖ) by module,
    show lamₖ - lamTarget = (lamPrev - lamTarget) - (lamPrev - lamₖ) by abel,
    show xPrev - xₖ = -(xₖ - xPrev) by abel]
  simp only [map_sub, map_neg, map_smul, inner_sub_left, inner_sub_right,
    inner_neg_right, inner_smul_right]; ring

private lemma aa1_scale_rhs {rₖ rPrev μ a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ} (hrₖ : rₖ ≠ 0) :
    rₖ * ((rₖ / 2) * a1 - ((rₖ + μ) / 2) * a2 - (rₖ / 2) * a3 +
      (1 / (2 * rₖ)) * (b1 - b2 - b3) + (-c1 + (rPrev / rₖ) * c2 + (rPrev / rₖ) * c3)) =
    (rₖ ^ 2 / 2) * a1 - (rₖ * (rₖ + μ) / 2) * a2 - (rₖ ^ 2 / 2) * a3 +
      (1 / 2) * (b1 - b2 - b3) - rₖ * c1 + rPrev * c2 + rPrev * c3 := by
  field_simp [hrₖ]; ring

/-- **Ergodic $O(1/K)$ convergence rate for Balanced ALM (Eq. (1), Section 4.1)**:
for convex $f$ ($\mu = 0$), constant $r > 0$, $\delta' > 0$, $\delta = \delta'/r$, and
$\theta^k = 1$, the ergodic average $\hat{x}^K = (K+1)^{-1} \sum_{k=0}^K x^{k+1}$,
$\hat{\lambda}^K = (K+1)^{-1} \sum_{k=0}^K \lambda^k$ satisfies
$$f(\hat{x}^K) + \langle \lambda, A \hat{x}^K - b \rangle - f(x) - \langle \hat{\lambda}^K,
A x - b \rangle \le \frac{1}{K+1}\left(\frac{r}{2}\left(\|x^0 - x\|^2 + \|x^{-1} - x^0\|^2\right)
+ \frac{1}{2r}\|\lambda^{-1} - \lambda\|_H^2 + \langle \lambda^{-1} - \lambda, A(x^0 - x^{-1})
\rangle\right).$$ -/
theorem balm_ergodic_rate {fReal : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : VariationalAnalysis.IsStronglyConvexWith 0 (fun z ↦ ((fReal z : ℝ) : EReal)))
    {r δ' : ℝ} (hr : 0 < r) (hδ' : 0 < δ')
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : ℤ → EuclideanSpace ℝ (Fin n)) (lam : ℤ → EuclideanSpace ℝ (Fin m))
    (hseq : IsAa1Sequence (fun z ↦ ((fReal z : ℝ) : EReal)) A b (fun _ ↦ r) δ' (fun _ ↦ 1) x lam)
    (K : ℕ) (xTarget : EuclideanSpace ℝ (Fin n)) (lamTarget : EuclideanSpace ℝ (Fin m)) :
    fReal (((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1), x ((k : ℤ) + 1)) +
        ⟪lamTarget,
          A.toEuclideanLin (((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1), x ((k : ℤ) + 1)) - b⟫_ℝ -
        fReal xTarget -
        ⟪((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1), lam (k : ℤ),
          A.toEuclideanLin xTarget - b⟫_ℝ ≤
      ((K : ℝ) + 1)⁻¹ *
        ((r / 2) * (‖x 0 - xTarget‖ ^ 2 + ‖x (-1) - x 0‖ ^ 2) +
          (1 / (2 * r)) * Matrix.weightedNorm (balmPrecond A 1 δ') (lam (-1) - lamTarget) ^ 2 +
          ⟪lam (-1) - lamTarget, A.toEuclideanLin (x 0 - x (-1))⟫_ℝ) := by
  set H := balmPrecond A 1 δ'
  have hstep_k : ∀ k : ℕ,
      fReal (x ((k : ℤ) + 1)) + ⟪lamTarget, A.toEuclideanLin (x ((k : ℤ) + 1)) - b⟫_ℝ -
          fReal xTarget - ⟪lam (k : ℤ), A.toEuclideanLin xTarget - b⟫_ℝ ≤
        (r / 2) * (‖x (k : ℤ) - xTarget‖ ^ 2 - ‖x ((k : ℤ) + 1) - xTarget‖ ^ 2 +
            ‖x ((k : ℤ) - 1) - x (k : ℤ)‖ ^ 2 - ‖x (k : ℤ) - x ((k : ℤ) + 1)‖ ^ 2) +
          (1 / (2 * r)) *
            (Matrix.weightedNorm H (lam ((k : ℤ) - 1) - lamTarget) ^ 2 -
              Matrix.weightedNorm H (lam (k : ℤ) - lamTarget) ^ 2) +
          (⟪lam ((k : ℤ) - 1) - lamTarget, A.toEuclideanLin (x (k : ℤ) - x ((k : ℤ) - 1))⟫_ℝ -
            ⟪lam (k : ℤ) - lamTarget, A.toEuclideanLin (x ((k : ℤ) + 1) - x (k : ℤ))⟫_ℝ) :=
    fun k ↦ by
      have h1 := aa1_one_step_bound hconv hr hδ' A b (x ((k : ℤ) - 1)) (x (k : ℤ))
        (x ((k : ℤ) + 1)) xTarget (lam ((k : ℤ) - 1)) (lam (k : ℤ)) lamTarget
        (hseq.2 k).1 (aa1_seq_lamPrev hseq k)
      rw [aa1_cross_id A _ _ _ _ (lam ((k : ℤ) - 1)), one_mul, one_mul, add_zero] at h1
      have hyoung := inner_le_half_weightedNorm_div A hδ' hr
        (lam ((k : ℤ) - 1) - lam (k : ℤ)) (x ((k : ℤ) - 1) - x (k : ℤ))
      linarith only [h1, hyoung]
  have hsum1 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (K + 1)) ↦ hstep_k k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
  have ht2 := telescoping_int_pair
    (fun z ↦ ‖x z - xTarget‖ ^ 2) (fun z ↦ ‖x z - x (z + 1)‖ ^ 2) K
  have ht4 := telescoping_int_shift
    (fun z ↦ ⟪lam z - lamTarget, A.toEuclideanLin (x (z + 1) - x z)⟫_ℝ) K
  simp only [sub_add_cancel, neg_add_cancel] at ht2 ht4
  rw [ht2, telescoping_int_shift (fun z ↦ Matrix.weightedNorm H (lam z - lamTarget) ^ 2) K,
    ht4] at hsum1
  have hyoung_end := inner_le_half_weightedNorm_div A hδ' hr
    (-(lam (K : ℤ) - lamTarget)) (x ((K : ℤ) + 1) - x (K : ℤ))
  rw [inner_neg_left, Matrix.weightedNorm_neg,
    norm_sub_rev (x ((K : ℤ) + 1)) (x (K : ℤ))] at hyoung_end
  have hnonneg_xK1 : 0 ≤ (r / 2) * ‖x ((K : ℤ) + 1) - xTarget‖ ^ 2 := by positivity
  exact ergodic_unweighted_tail hconv A b K (fun k ↦ x ((k : ℤ) + 1)) (fun k ↦ lam (k : ℤ))
    xTarget lamTarget (by linarith only [hsum1, hyoung_end, hnonneg_xK1])

/-- Specialization of `balm_ergodic_rate` directly to the Balanced ALM iteration `balmIter`
started from $(x^0, \lambda^0)$ with $x^{-1} = x^0$ and
$\lambda^{-1} = \lambda^0 - r H^{-1}(A x^0 - b)$. -/
theorem balmIter_ergodic_rate {fReal : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsClosedProperConvex (fun z ↦ ((fReal z : ℝ) : EReal)))
    (hconv : VariationalAnalysis.IsStronglyConvexWith 0 (fun z ↦ ((fReal z : ℝ) : EReal)))
    {r δ' : ℝ} (hr : 0 < r) (hδ' : 0 < δ')
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (xTarget : EuclideanSpace ℝ (Fin n)) (lamTarget : EuclideanSpace ℝ (Fin m)) :
    fReal (((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1),
          (balmIter (fun z ↦ ((fReal z : ℝ) : EReal)) A b r (δ' / r) x₀ lam₀ (k + 1)).1) +
        ⟪lamTarget,
          A.toEuclideanLin (((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1),
            (balmIter (fun z ↦ ((fReal z : ℝ) : EReal)) A b r (δ' / r) x₀ lam₀ (k + 1)).1) -
            b⟫_ℝ -
        fReal xTarget -
        ⟪((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1),
            (balmIter (fun z ↦ ((fReal z : ℝ) : EReal)) A b r (δ' / r) x₀ lam₀ k).2,
          A.toEuclideanLin xTarget - b⟫_ℝ ≤
      ((K : ℝ) + 1)⁻¹ *
        ((r / 2) * ‖x₀ - xTarget‖ ^ 2 +
          (1 / (2 * r)) * Matrix.weightedNorm (balmPrecond A 1 δ')
            ((lam₀ - r • (balmPrecondInv A 1 δ').toEuclideanLin (A.toEuclideanLin x₀ - b)) -
              lamTarget) ^ 2) := by
  set f : EuclideanSpace ℝ (Fin n) → EReal := fun z ↦ ((fReal z : ℝ) : EReal)
  set lamNeg1 := lam₀ - r • (balmPrecondInv A 1 δ').toEuclideanLin (A.toEuclideanLin x₀ - b)
  let x : ℤ → EuclideanSpace ℝ (Fin n)
    | Int.ofNat k => (balmIter f A b r (δ' / r) x₀ lam₀ k).1
    | Int.negSucc 0 => x₀ | Int.negSucc (_ + 1) => 0
  let lam : ℤ → EuclideanSpace ℝ (Fin m)
    | Int.ofNat k => (balmIter f A b r (δ' / r) x₀ lam₀ k).2
    | Int.negSucc 0 => lamNeg1 | Int.negSucc (_ + 1) => 0
  have hx0_eq : x 0 = x₀ := by dsimp only [x]; rw [balmIter_zero]
  have hlam0_eq : lam 0 = lam₀ := by dsimp only [lam]; rw [balmIter_zero]
  have hseq : IsAa1Sequence f A b (fun _ ↦ r) δ' (fun _ ↦ 1) x lam := by
    rw [isAa1Sequence_def]; refine ⟨?_, fun k ↦ ?_⟩
    · rw [hx0_eq, hlam0_eq, show x (-1) = x₀ from rfl, show lam (-1) = lamNeg1 from rfl,
        aa1ExtrapX_self, balmPrecond_inv_r_toEuclideanLin,
        show lam₀ - lamNeg1 =
          r • (balmPrecondInv A 1 δ').toEuclideanLin (A.toEuclideanLin x₀ - b) by
          dsimp only [lamNeg1]; module,
        map_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      exact (balmPrecond_toEuclideanLin_eq_iff A zero_le_one hδ' _ _).mpr rfl
    · have hk_step := (balmStep_eq_iff hf A b hr (div_pos hδ' hr) _ _ _ _).mp
        (balmIter_succ f A b r (δ' / r) x₀ lam₀ k)
      rw [isBalmStep_def] at hk_step
      rw [isAa1Step_def, aa1ExtrapX_one]; exact ⟨hk_step.1, sub_eq_zero.mp hk_step.2⟩
  have hrate := balm_ergodic_rate hconv hr hδ' A b x lam hseq K xTarget lamTarget
  rwa [hx0_eq, show x (-1) = x₀ from rfl, sub_self, norm_zero,
    zero_pow two_ne_zero, add_zero, map_zero, inner_zero_right, add_zero] at hrate

/-- **Weighted ergodic $O(1/K^2)$ convergence rate for Accelerated Balanced ALM (Theorem 8)**:
for $\mu$-strongly convex $f$ ($\mu > 0$), $\theta^k = r^k / r^{k+1}$ ($k \ge -1$),
$r^k > 0$, and $(r^k + \mu) r^k \ge (r^{k+1})^2$ ($k \ge 0$), the weighted ergodic average
$\hat{x}^K = (\sum_{k=0}^K r^k)^{-1} \sum_{k=0}^K r^k x^{k+1}$,
$\hat{\lambda}^K = (\sum_{k=0}^K r^k)^{-1} \sum_{k=0}^K r^k \lambda^k$ satisfies
$$\left(\sum_{k=0}^K r^k\right)\left(f(\hat{x}^K) + \langle \lambda, A \hat{x}^K - b \rangle -
f(x) - \langle \hat{\lambda}^K, A x - b \rangle\right) \le
\frac{(r^0)^2}{2}\|x^0 - x\|^2 + \frac{(r^{-1})^2}{2}\|x^{-1} - x^0\|^2 +
\frac{1}{2}\|\lambda^{-1} - \lambda\|_H^2 + r^{-1}\langle \lambda^{-1} - \lambda,
A(x^0 - x^{-1})\rangle.$$ -/
theorem aa1_weighted_ergodic_rate {fReal : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ δ' : ℝ} {r θ : ℤ → ℝ}
    (hsc : VariationalAnalysis.IsStronglyConvexWith μ (fun z ↦ ((fReal z : ℝ) : EReal)))
    (hμ : 0 < μ) (hδ' : 0 < δ')
    (hrPos : ∀ k : ℕ, 0 < r (k : ℤ))
    (hrStep : ∀ k : ℕ, (r (k : ℤ) + μ) * r (k : ℤ) ≥ r ((k : ℤ) + 1) ^ 2)
    (hθ : ∀ k : ℤ, -1 ≤ k → θ k = r k / r (k + 1))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : ℤ → EuclideanSpace ℝ (Fin n)) (lam : ℤ → EuclideanSpace ℝ (Fin m))
    (hseq : IsAa1Sequence (fun z ↦ ((fReal z : ℝ) : EReal)) A b r δ' θ x lam)
    (K : ℕ) (xTarget : EuclideanSpace ℝ (Fin n)) (lamTarget : EuclideanSpace ℝ (Fin m)) :
    (∑ k ∈ Finset.range (K + 1), r (k : ℤ)) *
        (fReal ((∑ k ∈ Finset.range (K + 1), r (k : ℤ))⁻¹ •
            ∑ k ∈ Finset.range (K + 1), r (k : ℤ) • x ((k : ℤ) + 1)) +
          ⟪lamTarget,
            A.toEuclideanLin ((∑ k ∈ Finset.range (K + 1), r (k : ℤ))⁻¹ •
              ∑ k ∈ Finset.range (K + 1), r (k : ℤ) • x ((k : ℤ) + 1)) - b⟫_ℝ -
          fReal xTarget -
          ⟪(∑ k ∈ Finset.range (K + 1), r (k : ℤ))⁻¹ •
              ∑ k ∈ Finset.range (K + 1), r (k : ℤ) • lam (k : ℤ),
            A.toEuclideanLin xTarget - b⟫_ℝ) ≤
      (r 0 ^ 2 / 2) * ‖x 0 - xTarget‖ ^ 2 +
        (r (-1) ^ 2 / 2) * ‖x (-1) - x 0‖ ^ 2 +
        (1 / 2) * Matrix.weightedNorm (balmPrecond A 1 δ') (lam (-1) - lamTarget) ^ 2 +
        r (-1) * ⟪lam (-1) - lamTarget, A.toEuclideanLin (x 0 - x (-1))⟫_ℝ := by
  set H := balmPrecond A 1 δ'; set W := ∑ k ∈ Finset.range (K + 1), r (k : ℤ)
  have hW_pos : 0 < W :=
    Finset.sum_pos (fun k _ ↦ hrPos k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
  have hstep_k : ∀ k : ℕ,
      r (k : ℤ) * (fReal (x ((k : ℤ) + 1)) + ⟪lamTarget, A.toEuclideanLin (x ((k : ℤ) + 1)) - b⟫_ℝ -
          fReal xTarget - ⟪lam (k : ℤ), A.toEuclideanLin xTarget - b⟫_ℝ) ≤
        ((r (k : ℤ) ^ 2 / 2) * ‖x (k : ℤ) - xTarget‖ ^ 2 -
            (r ((k : ℤ) + 1) ^ 2 / 2) * ‖x ((k : ℤ) + 1) - xTarget‖ ^ 2) +
          (1 / 2) * (Matrix.weightedNorm H (lam ((k : ℤ) - 1) - lamTarget) ^ 2 -
            Matrix.weightedNorm H (lam (k : ℤ) - lamTarget) ^ 2) +
          ((r ((k : ℤ) - 1) ^ 2 / 2) * ‖x ((k : ℤ) - 1) - x (k : ℤ)‖ ^ 2 -
            (r (k : ℤ) ^ 2 / 2) * ‖x (k : ℤ) - x ((k : ℤ) + 1)‖ ^ 2) +
          (r ((k : ℤ) - 1) *
              ⟪lam ((k : ℤ) - 1) - lamTarget, A.toEuclideanLin (x (k : ℤ) - x ((k : ℤ) - 1))⟫_ℝ -
            r (k : ℤ) *
              ⟪lam (k : ℤ) - lamTarget, A.toEuclideanLin (x ((k : ℤ) + 1) - x (k : ℤ))⟫_ℝ) :=
    fun k ↦ by
      have hrk : 0 < r (k : ℤ) := hrPos k
      have hθkm1 : θ ((k : ℤ) - 1) = r ((k : ℤ) - 1) / r (k : ℤ) := by
        simpa only [sub_add_cancel] using hθ ((k : ℤ) - 1) (by omega)
      have h1 := aa1_one_step_bound hsc hrk hδ' A b (x ((k : ℤ) - 1)) (x (k : ℤ))
        (x ((k : ℤ) + 1)) xTarget (lam ((k : ℤ) - 1)) (lam (k : ℤ)) lamTarget
        (hseq.2 k).1 (aa1_seq_lamPrev hseq k)
      rw [aa1_cross_id A _ _ _ _ (lam ((k : ℤ) - 1)), hθkm1] at h1
      have hmul := (mul_le_mul_of_nonneg_left h1 hrk.le).trans_eq (aa1_scale_rhs hrk.ne')
      have hyoung : r ((k : ℤ) - 1) * ⟪lam ((k : ℤ) - 1) - lam (k : ℤ),
          A.toEuclideanLin (x ((k : ℤ) - 1) - x (k : ℤ))⟫_ℝ ≤
          (1 / 2 : ℝ) * Matrix.weightedNorm H (lam ((k : ℤ) - 1) - lam (k : ℤ)) ^ 2 +
            (r ((k : ℤ) - 1) ^ 2 / 2) * ‖x ((k : ℤ) - 1) - x (k : ℤ)‖ ^ 2 :=
        mul_inner_toEuclideanLin_le_half_weightedNorm_sq A hδ' (r ((k : ℤ) - 1)) _ _
      have hquad : (r ((k : ℤ) + 1) ^ 2 / 2) * ‖x ((k : ℤ) + 1) - xTarget‖ ^ 2 ≤
          (r (k : ℤ) * (r (k : ℤ) + μ) / 2) * ‖x ((k : ℤ) + 1) - xTarget‖ ^ 2 := by
        have hstep := hrStep k; nlinarith [sq_nonneg (‖x ((k : ℤ) + 1) - xTarget‖)]
      linarith only [hmul, hyoung, hquad]
  have hsum1 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (K + 1)) ↦ hstep_k k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
  have ht3 := telescoping_int_shift (fun z ↦ (r z ^ 2 / 2) * ‖x z - x (z + 1)‖ ^ 2) K
  have ht4 := telescoping_int_shift
    (fun z ↦ r z * ⟪lam z - lamTarget, A.toEuclideanLin (x (z + 1) - x z)⟫_ℝ) K
  simp only [sub_add_cancel, neg_add_cancel] at ht3 ht4
  rw [telescoping_int_succ (fun z ↦ (r z ^ 2 / 2) * ‖x z - xTarget‖ ^ 2) K,
    telescoping_int_shift (fun z ↦ Matrix.weightedNorm H (lam z - lamTarget) ^ 2) K,
    ht3, ht4] at hsum1
  have hyoung_end := mul_inner_toEuclideanLin_le_half_weightedNorm_sq A hδ'
    (-r (K : ℤ)) (lam (K : ℤ) - lamTarget) (x ((K : ℤ) + 1) - x (K : ℤ))
  rw [norm_sub_rev (x ((K : ℤ) + 1)) (x (K : ℤ))] at hyoung_end
  have hnonneg_xK1 : 0 ≤ (r ((K : ℤ) + 1) ^ 2 / 2) * ‖x ((K : ℤ) + 1) - xTarget‖ ^ 2 := by
    positivity
  have havg := weighted_lagrangian_gap_le_sum hsc hμ.le A b (K + 1) (fun k ↦ r (k : ℤ))
    (fun k ↦ x ((k : ℤ) + 1)) (fun k ↦ lam (k : ℤ))
    (fun k _ ↦ (hrPos k).le) hW_pos xTarget lamTarget
  exact havg.trans (by linarith only [hsum1, hyoung_end, hnonneg_xK1])

/-- **Explicit $O(1/K^2)$ rate specialization of Accelerated Balanced ALM (Theorem 8)**:
under the step-size schedule $r^k = \mu(k+1)/3$ ($k \in \mathbb{Z}$, so $r^{-1} = 0$,
$\theta^{-1} = 0$, $(r^k + \mu)r^k \ge (r^{k+1})^2$, and
$\sum_{k=0}^K r^k = \mu(K+1)(K+2)/6 \ge (\mu/6)(K+1)^2$)
and $\theta^k = r^k / r^{k+1}$, the ergodic primal-dual gap decays at rate $C / (K + 1)^2$. -/
theorem aa1_quadratic_rate_schedule {fReal : EuclideanSpace ℝ (Fin n) → ℝ} {μ δ' : ℝ}
    (hsc : VariationalAnalysis.IsStronglyConvexWith μ (fun z ↦ ((fReal z : ℝ) : EReal)))
    (hμ : 0 < μ) (hδ' : 0 < δ') (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : ℤ → EuclideanSpace ℝ (Fin n)) (lam : ℤ → EuclideanSpace ℝ (Fin m))
    (hseq : IsAa1Sequence (fun z ↦ ((fReal z : ℝ) : EReal)) A b
      (fun k ↦ μ * ((k : ℝ) + 1) / 3) δ'
      (fun k ↦ (μ * ((k : ℝ) + 1) / 3) / (μ * (((k + 1 : ℤ) : ℝ) + 1) / 3)) x lam)
    (K : ℕ) (xTarget : EuclideanSpace ℝ (Fin n)) (lamTarget : EuclideanSpace ℝ (Fin m)) :
    fReal ((∑ k ∈ Finset.range (K + 1), (μ * (((k : ℤ) : ℝ) + 1) / 3))⁻¹ •
          ∑ k ∈ Finset.range (K + 1), (μ * (((k : ℤ) : ℝ) + 1) / 3) • x ((k : ℤ) + 1)) +
        ⟪lamTarget,
          A.toEuclideanLin
            ((∑ k ∈ Finset.range (K + 1), (μ * (((k : ℤ) : ℝ) + 1) / 3))⁻¹ •
              ∑ k ∈ Finset.range (K + 1),
                (μ * (((k : ℤ) : ℝ) + 1) / 3) • x ((k : ℤ) + 1)) - b⟫_ℝ -
        fReal xTarget -
        ⟪(∑ k ∈ Finset.range (K + 1), (μ * (((k : ℤ) : ℝ) + 1) / 3))⁻¹ •
            ∑ k ∈ Finset.range (K + 1), (μ * (((k : ℤ) : ℝ) + 1) / 3) • lam (k : ℤ),
          A.toEuclideanLin xTarget - b⟫_ℝ ≤
      ((6 / μ) * max
        (((μ * (((0 : ℤ) : ℝ) + 1) / 3) ^ 2 / 2) * ‖x 0 - xTarget‖ ^ 2 +
          ((μ * (((-1 : ℤ) : ℝ) + 1) / 3) ^ 2 / 2) * ‖x (-1) - x 0‖ ^ 2 +
          (1 / 2) * Matrix.weightedNorm (balmPrecond A 1 δ') (lam (-1) - lamTarget) ^ 2 +
          (μ * (((-1 : ℤ) : ℝ) + 1) / 3) *
            ⟪lam (-1) - lamTarget, A.toEuclideanLin (x 0 - x (-1))⟫_ℝ)
        0) / ((K : ℝ) + 1) ^ 2 := by
  set r : ℤ → ℝ := fun k ↦ μ * ((k : ℝ) + 1) / 3
  exact quadratic_rate_of_weighted_bound hμ K
    (by simpa only [r, Int.cast_natCast] using quadratic_schedule_lb hμ (c := 1) le_rfl K)
    (aa1_weighted_ergodic_rate hsc hμ hδ'
      (fun k ↦ by dsimp only [r]; push_cast; positivity)
      (fun k ↦ quadratic_schedule_step_ineq (c := 1) le_rfl k) (fun _ _ ↦ rfl)
      A b x lam hseq K xTarget lamTarget)

/-- **Piecewise $r^{-1} = \mu/3$, $r^k = \mu(k+1)/3$ ($k \ge 0$) $O(1/K^2)$ rate specialization
of Accelerated Balanced ALM (Theorem 8)**: supplementary variant of
`aa1_quadratic_rate_schedule` with positive initial step parameter $r^{-1} = \mu/3$. -/
theorem aa1_quadratic_rate_schedule_shift1 {fReal : EuclideanSpace ℝ (Fin n) → ℝ} {μ δ' : ℝ}
    (hsc : VariationalAnalysis.IsStronglyConvexWith μ (fun z ↦ ((fReal z : ℝ) : EReal)))
    (hμ : 0 < μ) (hδ' : 0 < δ') (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : ℤ → EuclideanSpace ℝ (Fin n)) (lam : ℤ → EuclideanSpace ℝ (Fin m))
    (hseq :
      IsAa1Sequence (fun z ↦ ((fReal z : ℝ) : EReal)) A b
        (fun k ↦ if k < 0 then μ / 3 else μ * ((k : ℝ) + 1) / 3) δ'
        (fun k ↦ (if k < 0 then μ / 3 else μ * ((k : ℝ) + 1) / 3) /
          (if k + 1 < 0 then μ / 3 else μ * (((k + 1 : ℤ) : ℝ) + 1) / 3)) x lam)
    (K : ℕ) (xTarget : EuclideanSpace ℝ (Fin n)) (lamTarget : EuclideanSpace ℝ (Fin m)) :
    fReal ((∑ k ∈ Finset.range (K + 1),
            if (k : ℤ) < 0 then μ / 3 else μ * (((k : ℤ) : ℝ) + 1) / 3)⁻¹ •
          ∑ k ∈ Finset.range (K + 1),
            (if (k : ℤ) < 0 then μ / 3 else μ * (((k : ℤ) : ℝ) + 1) / 3) • x ((k : ℤ) + 1)) +
        ⟪lamTarget,
          A.toEuclideanLin
            ((∑ k ∈ Finset.range (K + 1),
                if (k : ℤ) < 0 then μ / 3 else μ * (((k : ℤ) : ℝ) + 1) / 3)⁻¹ •
              ∑ k ∈ Finset.range (K + 1),
                (if (k : ℤ) < 0 then μ / 3 else μ * (((k : ℤ) : ℝ) + 1) / 3) •
                  x ((k : ℤ) + 1)) - b⟫_ℝ -
        fReal xTarget -
        ⟪(∑ k ∈ Finset.range (K + 1),
              if (k : ℤ) < 0 then μ / 3 else μ * (((k : ℤ) : ℝ) + 1) / 3)⁻¹ •
            ∑ k ∈ Finset.range (K + 1),
              (if (k : ℤ) < 0 then μ / 3 else μ * (((k : ℤ) : ℝ) + 1) / 3) • lam (k : ℤ),
          A.toEuclideanLin xTarget - b⟫_ℝ ≤
      ((6 / μ) * max
        (((if (0 : ℤ) < 0 then μ / 3 else μ * (((0 : ℤ) : ℝ) + 1) / 3) ^ 2 / 2) *
            ‖x 0 - xTarget‖ ^ 2 +
          ((if (-1 : ℤ) < 0 then μ / 3 else μ * (((-1 : ℤ) : ℝ) + 1) / 3) ^ 2 / 2) *
            ‖x (-1) - x 0‖ ^ 2 +
          (1 / 2) * Matrix.weightedNorm (balmPrecond A 1 δ') (lam (-1) - lamTarget) ^ 2 +
          (if (-1 : ℤ) < 0 then μ / 3 else μ * (((-1 : ℤ) : ℝ) + 1) / 3) *
            ⟪lam (-1) - lamTarget, A.toEuclideanLin (x 0 - x (-1))⟫_ℝ)
        0) / ((K : ℝ) + 1) ^ 2 := by
  set r : ℤ → ℝ := fun k ↦ if k < 0 then μ / 3 else μ * ((k : ℝ) + 1) / 3
  have hrNat : ∀ k : ℕ, r (k : ℤ) = μ * ((k : ℝ) + 1) / 3 := fun k ↦ by
    dsimp only [r]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (Int.natCast_nonneg k) (not_le.mpr h)]; push_cast; ring
  have hrStep : ∀ k : ℕ, (r (k : ℤ) + μ) * r (k : ℤ) ≥ r ((k : ℤ) + 1) ^ 2 := fun k ↦ by
    have hk1 : r ((k : ℤ) + 1) = μ * (((k + 1 : ℕ) : ℝ) + 1) / 3 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hrNat (k + 1)
    rw [hrNat k, hk1]; exact quadratic_schedule_step_ineq (c := 1) le_rfl k
  have hW_lb : (μ / 6) * ((K : ℝ) + 1) ^ 2 ≤ ∑ k ∈ Finset.range (K + 1), r (k : ℤ) := by
    have hW_eq : ∑ k ∈ Finset.range (K + 1), r (k : ℤ) =
        ∑ k ∈ Finset.range (K + 1), (μ * ((k : ℝ) + 1) / 3) :=
      Finset.sum_congr rfl fun k _ ↦ hrNat k
    rw [hW_eq]; exact quadratic_schedule_lb hμ le_rfl K
  exact quadratic_rate_of_weighted_bound hμ K hW_lb
    (aa1_weighted_ergodic_rate hsc hμ hδ'
      (fun k ↦ by rw [hrNat k]; positivity) hrStep (fun _ _ ↦ rfl)
      A b x lam hseq K xTarget lamTarget)

/-- Single step $(u^k, \bar{x}^k, \lambda^k) \mapsto (u^{k+1}, \bar{x}^{k+1}, \lambda^{k+1})$ of the
accelerated proximal ADMM (Remark 1) for the compact dual problem Eq. (66):
1. $u^{k+1} = \arg\min_u \{ f^*(u) + \langle \bar{x}^k, u \rangle +
   \frac{1}{2 r^k}\|u + A^\top \lambda^k\|^2 \}$,
2. $\bar{x}^{k+1} = \bar{x}^k + \frac{1}{r^k}(u^{k+1} + A^\top \lambda^k)$,
3. $\lambda^{k+1} = \arg\min_\lambda \{ \langle b, \lambda \rangle +
   \langle A \bar{x}^{k+1}, \lambda \rangle + \frac{1}{2 r^{k+1}}\|u^{k+1} + A^\top \lambda\|^2 +
   \frac{\delta^k}{2}\|\lambda - \lambda^k\|^2 \}$. -/
def IsAccelDualProxAdmm1Step (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (rₖ rNext δₖ : ℝ)
    (uNext xBarₖ xBarNext : EuclideanSpace ℝ (Fin n)) (lamₖ lamNext : EuclideanSpace ℝ (Fin m)) :
    Prop :=
  let fConj := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f
  IsMinOn (fun u ↦ fConj u + ((⟪xBarₖ, u⟫_ℝ +
      (rₖ⁻¹ / 2) * ‖u + Aᵀ.toEuclideanLin lamₖ‖ ^ 2 : ℝ) : EReal)) Set.univ uNext ∧
    xBarNext = xBarₖ + rₖ⁻¹ • (uNext + Aᵀ.toEuclideanLin lamₖ) ∧
    IsMinOn (fun lam ↦ ((⟪b, lam⟫_ℝ + ⟪A.toEuclideanLin xBarNext, lam⟫_ℝ +
      (rNext⁻¹ / 2) * ‖uNext + Aᵀ.toEuclideanLin lam‖ ^ 2 +
      (δₖ / 2) * ‖lam - lamₖ‖ ^ 2 : ℝ) : EReal)) Set.univ lamNext

/-- Definitional unfolding of `IsAccelDualProxAdmm1Step`. -/
theorem isAccelDualProxAdmm1Step_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (rₖ rNext δₖ : ℝ)
    (uNext xBarₖ xBarNext : EuclideanSpace ℝ (Fin n)) (lamₖ lamNext : EuclideanSpace ℝ (Fin m)) :
    IsAccelDualProxAdmm1Step f A b rₖ rNext δₖ uNext xBarₖ xBarNext lamₖ lamNext =
      (let fConj := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f
      IsMinOn (fun u ↦ fConj u + ((⟪xBarₖ, u⟫_ℝ +
          (rₖ⁻¹ / 2) * ‖u + Aᵀ.toEuclideanLin lamₖ‖ ^ 2 : ℝ) : EReal)) Set.univ uNext ∧
        xBarNext = xBarₖ + rₖ⁻¹ • (uNext + Aᵀ.toEuclideanLin lamₖ) ∧
        IsMinOn (fun lam ↦ ((⟪b, lam⟫_ℝ + ⟪A.toEuclideanLin xBarNext, lam⟫_ℝ +
          (rNext⁻¹ / 2) * ‖uNext + Aᵀ.toEuclideanLin lam‖ ^ 2 +
          (δₖ / 2) * ‖lam - lamₖ‖ ^ 2 : ℝ) : EReal)) Set.univ lamNext) := by
  rfl

/-- **Equivalence between Algorithm 7 and Accelerated Proximal ADMM (Remark 1)**:
for closed proper convex $f$, $r^k > 0$, $r^{k+1} > 0$, $\delta^k > 0$, and
$\theta^k = r^k / r^{k+1}$, under the change of variables
$u^{k+1} = -A^\top \lambda^k - r^k(x^{k+1} - x^k)$, $\bar{x}^k = -x^k$, and
$\bar{x}^{k+1} = -x^{k+1}$, a step of Algorithm 7 holds if and only if the
corresponding step of the accelerated proximal ADMM for Eq. (66) holds. -/
theorem aa1_equiv_accelDualProxAdmm {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {rₖ rNext δₖ : ℝ} (hrₖ : 0 < rₖ) (hrNext : 0 < rNext) (hδₖ : 0 < δₖ)
    (xₖ xNext : EuclideanSpace ℝ (Fin n)) (lamₖ lamNext : EuclideanSpace ℝ (Fin m)) :
    IsAa1Step f A b rₖ rNext δₖ (rₖ / rNext) xₖ xNext lamₖ lamNext ↔
      IsAccelDualProxAdmm1Step f A b rₖ rNext δₖ
        (-Aᵀ.toEuclideanLin lamₖ - rₖ • (xNext - xₖ)) (-xₖ) (-xNext) lamₖ lamNext := by
  set uNext := -Aᵀ.toEuclideanLin lamₖ - rₖ • (xNext - xₖ); set xBarₖ := -xₖ; set xBarNext := -xNext
  have hxBar_eq : xBarNext = xBarₖ + rₖ⁻¹ • (uNext + Aᵀ.toEuclideanLin lamₖ) := by
    rw [show uNext + Aᵀ.toEuclideanLin lamₖ = -(rₖ • (xNext - xₖ)) by dsimp only [uNext]; module,
      smul_neg, smul_smul, inv_mul_cancel₀ hrₖ.ne', one_smul]; dsimp only [xBarNext, xBarₖ]; module
  have hu_min_iff := isMinOn_dualUObj_iff_mem_subdiff hf A hrₖ uNext xBarₖ xNext lamₖ (by
    dsimp only [uNext, xBarₖ]; rw [smul_neg, smul_sub]; module)
  dsimp only at hu_min_iff
  rw [isAa1Step_def, isAccelDualProxAdmm1Step_def,
    isMinOn_dualLamObj_iff A b (inv_pos.mpr hrNext) hδₖ uNext xBarNext lamₖ lamNext,
    show b + A.toEuclideanLin xBarNext +
        rNext⁻¹ • A.toEuclideanLin (uNext + Aᵀ.toEuclideanLin lamNext) + δₖ • (lamNext - lamₖ) =
      (balmPrecond A rNext⁻¹ δₖ).toEuclideanLin (lamNext - lamₖ) -
        (A.toEuclideanLin (aa1ExtrapX (rₖ / rNext) xₖ xNext) - b) by
      rw [show uNext + Aᵀ.toEuclideanLin lamNext =
          Aᵀ.toEuclideanLin (lamNext - lamₖ) - rₖ • (xNext - xₖ) by
        dsimp only [uNext]; rw [map_sub]; module]
      dsimp only [xBarNext]
      rw [map_neg, aa1ExtrapX_def, map_add, map_smul, balmPrecond_toEuclideanLin_apply,
        map_sub, map_smul, smul_sub, smul_smul, div_eq_inv_mul]; module,
    show -(rₖ • (xNext - xₖ) + Aᵀ.toEuclideanLin lamₖ) = uNext by dsimp only [uNext]; module,
    ← hu_min_iff, sub_eq_zero]
  exact ⟨fun ⟨hu, hlam⟩ ↦ ⟨hu, hxBar_eq, hlam⟩, fun ⟨hu, _, hlam⟩ ↦ ⟨hu, hlam⟩⟩

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` jointly inhabiting all hypotheses of
`aa1_weighted_ergodic_rate`, `aa1_quadratic_rate_schedule`, and `aa1_equiv_accelDualProxAdmm` under
the literal $r^k = \mu(k+1)/3$ schedule ($\mu = 1, \delta' = 1, A = I_2, b \ne 0, x^0 \ne 0$). -/
theorem exists_nontrivial_aa1_schedule_fin2 :
    ∃ (fReal : EuclideanSpace ℝ (Fin 2) → ℝ) (μ δ' : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (r θ : ℤ → ℝ)
      (x : ℤ → EuclideanSpace ℝ (Fin 2)) (lam : ℤ → EuclideanSpace ℝ (Fin 2)),
      VariationalAnalysis.IsStronglyConvexWith μ (fun z ↦ ((fReal z : ℝ) : EReal)) ∧
        IsClosedProperConvex (fun z ↦ ((fReal z : ℝ) : EReal)) ∧
        0 < μ ∧ 0 < δ' ∧
        (∀ k : ℕ, 0 < r (k : ℤ)) ∧
        (∀ k : ℕ, (r (k : ℤ) + μ) * r (k : ℤ) ≥ r ((k : ℤ) + 1) ^ 2) ∧
        (∀ k : ℤ, -1 ≤ k → θ k = r k / r (k + 1)) ∧
        (∀ k : ℤ, r k = μ * ((k : ℝ) + 1) / 3) ∧
        IsAa1Sequence (fun z ↦ ((fReal z : ℝ) : EReal)) A b r δ' θ x lam ∧
        IsAccelDualProxAdmm1Step (fun z ↦ ((fReal z : ℝ) : EReal)) A b (r 0) (r 1)
          (δ' / r 1) (-Aᵀ.toEuclideanLin (lam 0) - r 0 • (x 1 - x 0)) (-x 0) (-x 1)
          (lam 0) (lam 1) ∧
        x 0 ≠ 0 ∧ b ≠ 0 := by
  let fReal : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let f : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ ((fReal z : ℝ) : EReal)
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let r : ℤ → ℝ := fun k ↦ 1 * ((k : ℝ) + 1) / 3
  let θ : ℤ → ℝ := fun k ↦ r k / r (k + 1)
  have hsc : VariationalAnalysis.IsStronglyConvexWith 1 f :=
    VariationalAnalysis.isStronglyConvexWith_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 2)) 1
  have hf : IsClosedProperConvex f :=
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, hsc.convex_epigraph zero_le_one,
      Continuous.lowerSemicontinuous
        (EReal.continuous_coe_iff.mpr (continuous_const.mul (continuous_norm.pow 2)))⟩
  have hrPos : ∀ k : ℕ, 0 < r (k : ℤ) := fun k ↦ by dsimp only [r]; push_cast; positivity
  have hrStep : ∀ k : ℕ, (r (k : ℤ) + 1) * r (k : ℤ) ≥ r ((k : ℤ) + 1) ^ 2 :=
    fun k ↦ quadratic_schedule_step_ineq (c := 1) le_rfl k
  let x := aa1IterX f A b r 1 θ 0 b 0
  let lam := aa1IterLam f A b r 1 θ 0 b 0
  have hseq : IsAa1Sequence f A b r 1 θ x lam := isAa1Sequence_aa1Iter hf A b hrPos one_pos θ 0 b 0
  have hadmm : IsAccelDualProxAdmm1Step f A b (r 0) (r 1) (1 / r 1)
      (-Aᵀ.toEuclideanLin (lam 0) - r 0 • (x 1 - x 0)) (-x 0) (-x 1) (lam 0) (lam 1) :=
    (aa1_equiv_accelDualProxAdmm hf A b (hrPos 0) (hrPos 1) (div_pos one_pos (hrPos 1))
      (x 0) (x 1) (lam 0) (lam 1)).mp (by simpa [θ] using hseq.2 0)
  have hb_ne : b ≠ 0 := by
    intro hb0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hb0
    simp [b] at h0
  exact ⟨fReal, 1, 1, A, b, r, θ, x, lam, hsc, hf, one_pos, one_pos, hrPos, hrStep,
    fun _ _ ↦ rfl, fun _ ↦ rfl, hseq, hadmm, hb_ne, hb_ne⟩

end AcceleratedBalm

end Papers.arxiv_2203_16271

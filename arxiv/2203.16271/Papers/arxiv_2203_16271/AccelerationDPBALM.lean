module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, and Tao Zhang,
   "Alternating direction method of multipliers for convex programming: a lift-and-permute scheme",
   arXiv:2203.16271, https://arxiv.org/abs/2203.16271. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16271.Core

import PaperLib.Optimization.VariationalAnalysis.ProximalStepSize
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Accelerated Dual-Primal Balanced ALM (`arXiv:2203.16271`, Section 4.2)

Formalization of Section 4.2 of Shiru Li, Yong Xia, and Tao Zhang, *Alternating direction method
of multipliers for convex programming: a lift-and-permute scheme* (`arXiv:2203.16271v1`), under
standard Lean axioms:

- **Accelerated Dual-Primal Balanced ALM (`\label{Aa:2}`)**:
  - Extrapolated dual update `aa2ExtrapLam`, subproblem update `aa2StepX`, step relation
    `IsAa2Step`, trajectory predicate `IsAa2Sequence`, and explicit sequence generator `aa2Iter`.
  - Sharp one-step variational inequality `aa2_one_step_bound` (`\label{al2}`, `\eqref{acc2}` with
    repaired cross term $+\langle \lambda^{k+1} - \widetilde{\lambda}^k, A(x^{k+1} - x)\rangle$).
  - Sharp ergodic $O(1/K)$ rate `dpBalm_ergodic_rate` for Dual-Primal BALM `\eqref{311}` and
    sharp weighted ergodic $O(1/K^2)$ rate `aa2_weighted_ergodic_rate` /
    `aa2_quadratic_rate_schedule` (`\label{thma2}`) with repaired boundary cross term.
  - Equivalence `apadmm_equiv_gdbalm1` between proximal ADMM `\eqref{APADMM}` for `\eqref{dual22}`
    and `\eqref{GDBALM1}` (`IsAa2Step` with extrapolation ratio $r^k / r^{k-1}$).

## Formalization notes

In Section 4.2 of `arXiv:2203.16271v1`, `\label{al2}` (`\eqref{acc2}`) prints the cross term
$+(\widetilde{\lambda}^k - \lambda^{k+1})^\top A(x^{k+1} - x)$ instead of
$+(\lambda^{k+1} - \widetilde{\lambda}^k)^\top A(x^{k+1} - x)$, flipping the sign of the boundary
cross term in the Section 4.2 $O(1/K)$ theorem and `\label{thma2}`. This module proves the sharp
repaired inequalities (see `Papers/arxiv-2203.16271/Errata.lean` for counterexamples to the
printed sign-flipped bounds), and `aa2_quadratic_rate_schedule` uses the shifted schedule
$r^k = \mu(k+2)/3$ ($k \in \mathbb{Z}$) so that $r^{-1} = \mu/3 > 0$.
-/

@[expose] public section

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

private lemma telescoping_int_shift (g : ℤ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (g ((k : ℤ) - 1) - g (k : ℤ)) = g (-1) - g (K : ℤ) := by
  simpa only [Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
    Finset.sum_range_sub' (fun k : ℕ ↦ g ((k : ℤ) - 1)) (K + 1)

private lemma telescoping_int_succ (g : ℤ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (g (k : ℤ) - g ((k : ℤ) + 1)) = g 0 - g ((K : ℤ) + 1) := by
  have h := Finset.sum_range_sub' (fun k : ℕ ↦ g (k : ℤ)) (K + 1)
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at h; exact h

private lemma telescoping_int_pair (a b : ℤ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1),
      (a (k : ℤ) - a ((k : ℤ) + 1) + b ((k : ℤ) - 1) - b (k : ℤ)) =
    (a 0 - a ((K : ℤ) + 1)) + (b (-1) - b (K : ℤ)) := by
  have ht := telescoping_int_shift b K
  rw [← telescoping_int_succ a K, ← ht, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma telescoping_nat_pair (a b : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (a (k + 1) - a (k + 2) + b k - b (k + 1)) =
      (a 1 - a (K + 2)) + (b 0 - b (K + 1)) := by
  rw [← Finset.sum_range_sub' (fun k ↦ a (k + 1)) (K + 1),
    ← Finset.sum_range_sub' b (K + 1), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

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
  dsimp only
  set H := balmPrecond A 1 δ'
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
          inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]]
    ring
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
  dsimp only
  set W := ∑ k ∈ Finset.range N, w k
  set xHat := W⁻¹ • ∑ k ∈ Finset.range N, w k • xSeq k
  set lamHat := W⁻¹ • ∑ k ∈ Finset.range N, w k • lamSeq k
  have hconv : ConvexOn ℝ Set.univ fReal :=
    (VariationalAnalysis.isStronglyConvexWith_coe_iff.mp (hsc.mono hμ)).convexOn
      (fun _ ↦ by positivity)
  have hjensen : fReal xHat ≤ W⁻¹ * ∑ k ∈ Finset.range N, w k * fReal (xSeq k) := by
    have h := hconv.map_sum_le (t := Finset.range N) (w := fun k ↦ W⁻¹ * w k) (p := xSeq)
      (fun k hk ↦ mul_nonneg (inv_nonneg.mpr hW_pos.le) (hw_nonneg k hk))
      (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hW_pos.ne')
      (fun _ _ ↦ Set.mem_univ _)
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
    dsimp only [xHat]
    rw [map_smul, map_sum, inner_sub_right, inner_smul_right, inner_sum]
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
        (⟪g, lamNext⟫_ℝ + (1 / 2 : ℝ) * ⟪lamNext - lam₀, M.toEuclideanLin (lamNext - lam₀)⟫_ℝ) =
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
      have hlam_split : lam = lamCurr + (lam - lamCurr) := by abel
      rw [show uNext + Aᵀ.toEuclideanLin lam =
          (uNext + Aᵀ.toEuclideanLin lamCurr) + Aᵀ.toEuclideanLin (lam - lamCurr) by
        rw [map_sub]; abel, norm_add_sq_real, inner_balmPrecond_toEuclideanLin]
      have hinner_g_sub : ⟪g, lam - lamCurr⟫_ℝ =
          ⟪b, lam - lamCurr⟫_ℝ + ⟪A.toEuclideanLin xBar, lam - lamCurr⟫_ℝ +
            ρ * ⟪uNext + Aᵀ.toEuclideanLin lamCurr, Aᵀ.toEuclideanLin (lam - lamCurr)⟫_ℝ := by
        dsimp only [g]; rw [inner_add_left, inner_add_left, real_inner_smul_left,
          Matrix.inner_toEuclideanLin_eq_inner_transpose, Matrix.transpose_transpose]
      rw [hlam_split, add_sub_cancel_left, inner_add_right, inner_add_right, inner_add_right,
        hinner_g_sub]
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
  rw [hmin_shift, isMinOn_quad_iff_grad_eq_zero hM g lamCurr lamNext]
  rw [show g + M.toEuclideanLin (lamNext - lamCurr) =
      b + A.toEuclideanLin xBar + ρ • A.toEuclideanLin (uNext + Aᵀ.toEuclideanLin lamNext) +
        δₖ • (lamNext - lamCurr) by
    rw [show uNext + Aᵀ.toEuclideanLin lamNext =
        (uNext + Aᵀ.toEuclideanLin lamCurr) + Aᵀ.toEuclideanLin (lamNext - lamCurr) by
      rw [map_sub]; abel, map_add, smul_add]
    dsimp only [g, M]; rw [balmPrecond_toEuclideanLin_apply]; abel]

private lemma sum_range_nat_add_two (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ((k : ℝ) + 2) = (((K : ℝ) + 1) * ((K : ℝ) + 4)) / 2 := by
  induction K with
  | zero => simp; norm_num
  | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma quadratic_schedule_add_two_lb {μ : ℝ} (hμ : 0 < μ) (K : ℕ) :
    (μ / 6) * ((K : ℝ) + 1) ^ 2 ≤ ∑ k ∈ Finset.range (K + 1), (μ * ((k : ℝ) + 2) / 3) := by
  have hW_eq : ∑ k ∈ Finset.range (K + 1), (μ * ((k : ℝ) + 2) / 3) =
      (μ / 3) * ∑ k ∈ Finset.range (K + 1), ((k : ℝ) + 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hW_eq, sum_range_nat_add_two K]
  have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K; nlinarith

private lemma quadratic_schedule_step_ineq {μ c : ℝ} (hc : 1 ≤ c) (k : ℕ) :
    (μ * ((k : ℝ) + c) / 3 + μ) * (μ * ((k : ℝ) + c) / 3) ≥
      (μ * (((k : ℤ) + 1 : ℤ) + c) / 3) ^ 2 := by
  push_cast
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hμsq : 0 ≤ μ ^ 2 := sq_nonneg μ
  have hid : (μ * ((k : ℝ) + c) / 3 + μ) * (μ * ((k : ℝ) + c) / 3) -
      (μ * ((k : ℝ) + 1 + c) / 3) ^ 2 = (μ ^ 2 / 9) * ((k : ℝ) + c - 1) := by ring
  nlinarith

private lemma strongConvex_step_quad {rₖ rNext μ dSq : ℝ} (hd : 0 ≤ dSq)
    (hstep : (rₖ + μ) * rₖ ≥ rNext ^ 2) :
    (rNext ^ 2 / 2) * dSq ≤ (rₖ * (rₖ + μ) / 2) * dSq := by
  nlinarith

end PrivateHelpers

/-! ### Section 4.2: Accelerated Dual-Primal Balanced ALM (`\label{Aa:2}`) -/

section AcceleratedDpBalm

variable {n m : ℕ}

/-- Dual extrapolation $\widetilde{\lambda}^k = \lambda^k + \theta^{k-1}(\lambda^k - \lambda^{k-1})$
in Algorithm `\ref{Aa:2}`. -/
def aa2ExtrapLam (θPrev : ℝ) (lamPrev lamCurr : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  lamCurr + θPrev • (lamCurr - lamPrev)

/-- Definitional unfolding of `aa2ExtrapLam`. -/
theorem aa2ExtrapLam_def (θPrev : ℝ) (lamPrev lamCurr : EuclideanSpace ℝ (Fin m)) :
    aa2ExtrapLam θPrev lamPrev lamCurr = lamCurr + θPrev • (lamCurr - lamPrev) := rfl

@[simp, grind =]
theorem aa2ExtrapLam_self (θPrev : ℝ) (lam : EuclideanSpace ℝ (Fin m)) :
    aa2ExtrapLam θPrev lam lam = lam := by
  rw [aa2ExtrapLam_def, sub_self, smul_zero, add_zero]

@[simp, grind =]
theorem aa2ExtrapLam_one (lamPrev lamCurr : EuclideanSpace ℝ (Fin m)) :
    aa2ExtrapLam 1 lamPrev lamCurr = (2 : ℝ) • lamCurr - lamPrev := by
  rw [aa2ExtrapLam_def, one_smul]; module

/-- Primal proximal update
$x^{k+1} = \mathrm{prox}_{(1/r^k) f}(x^k - \frac{1}{r^k} A^\top \widetilde{\lambda}^k)$
of Algorithm `\ref{Aa:2}`. -/
def aa2StepX (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (rₖ θPrev : ℝ) (xₖ : EuclideanSpace ℝ (Fin n)) (lamPrev lamCurr : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  VariationalAnalysis.proximalOp f (Real.toNNReal rₖ⁻¹)
    (xₖ - rₖ⁻¹ • Aᵀ.toEuclideanLin (aa2ExtrapLam θPrev lamPrev lamCurr))

/-- Definitional unfolding of `aa2StepX`. -/
theorem aa2StepX_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (rₖ θPrev : ℝ) (xₖ : EuclideanSpace ℝ (Fin n)) (lamPrev lamCurr : EuclideanSpace ℝ (Fin m)) :
    aa2StepX f A rₖ θPrev xₖ lamPrev lamCurr =
      VariationalAnalysis.proximalOp f (Real.toNNReal rₖ⁻¹)
        (xₖ - rₖ⁻¹ • Aᵀ.toEuclideanLin (aa2ExtrapLam θPrev lamPrev lamCurr)) := rfl

/-- First-order optimality and linear-system relation characterizing a single step
$(x^k, \lambda^{k-1}, \lambda^k) \mapsto (x^{k+1}, \lambda^{k+1})$ of Algorithm `\ref{Aa:2}`. -/
def IsAa2Step (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rₖ δₖ θPrev : ℝ) (xₖ xNext : EuclideanSpace ℝ (Fin n))
    (lamPrev lamCurr lamNext : EuclideanSpace ℝ (Fin m)) : Prop :=
  -(rₖ • (xNext - xₖ) + Aᵀ.toEuclideanLin (aa2ExtrapLam θPrev lamPrev lamCurr)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext ∧
    (balmPrecond A rₖ⁻¹ δₖ).toEuclideanLin (lamNext - lamCurr) = A.toEuclideanLin xNext - b

/-- Definitional unfolding of `IsAa2Step`. -/
theorem isAa2Step_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rₖ δₖ θPrev : ℝ) (xₖ xNext : EuclideanSpace ℝ (Fin n))
    (lamPrev lamCurr lamNext : EuclideanSpace ℝ (Fin m)) :
    IsAa2Step f A b rₖ δₖ θPrev xₖ xNext lamPrev lamCurr lamNext =
      (-(rₖ • (xNext - xₖ) + Aᵀ.toEuclideanLin (aa2ExtrapLam θPrev lamPrev lamCurr)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext ∧
        (balmPrecond A rₖ⁻¹ δₖ).toEuclideanLin (lamNext - lamCurr) =
          A.toEuclideanLin xNext - b) := rfl

/-- Equivalence between explicit `(aa2StepX, dpBalmStepLam)` updates and `IsAa2Step` for closed
proper convex `f` with `0 < rₖ` and `0 < δₖ`. -/
theorem aa2Step_eq_iff {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {rₖ δₖ : ℝ} (hrₖ : 0 < rₖ) (hδₖ : 0 < δₖ) (θPrev : ℝ)
    (xₖ xNext : EuclideanSpace ℝ (Fin n)) (lamPrev lamCurr lamNext : EuclideanSpace ℝ (Fin m)) :
    (xNext, lamNext) =
        (aa2StepX f A rₖ θPrev xₖ lamPrev lamCurr, dpBalmStepLam A b rₖ δₖ xNext lamCurr) ↔
      IsAa2Step f A b rₖ δₖ θPrev xₖ xNext lamPrev lamCurr lamNext := by
  have hrₖ_inv : 0 < rₖ⁻¹ := inv_pos.mpr hrₖ
  have hτ : (0 : ℝ≥0) < Real.toNNReal rₖ⁻¹ := by simpa [Real.toNNReal_pos] using hrₖ_inv
  have hτ_coe : ((Real.toNNReal rₖ⁻¹ : ℝ≥0) : ℝ) = rₖ⁻¹ := Real.coe_toNNReal rₖ⁻¹ hrₖ_inv.le
  rw [Prod.mk.injEq, aa2StepX_def, dpBalmStepLam_def, isAa2Step_def]
  have hlin : rₖ • ((xₖ - rₖ⁻¹ • Aᵀ.toEuclideanLin (aa2ExtrapLam θPrev lamPrev lamCurr)) - xNext) =
      -(rₖ • (xNext - xₖ) + Aᵀ.toEuclideanLin (aa2ExtrapLam θPrev lamPrev lamCurr)) := by
    rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hrₖ.ne', one_smul]; module
  have hx_iff :
      xNext = VariationalAnalysis.proximalOp f (Real.toNNReal rₖ⁻¹)
        (xₖ - rₖ⁻¹ • Aᵀ.toEuclideanLin (aa2ExtrapLam θPrev lamPrev lamCurr)) ↔
      -(rₖ • (xNext - xₖ) + Aᵀ.toEuclideanLin (aa2ExtrapLam θPrev lamPrev lamCurr)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext := by
    rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hf.1 hf.2.1 hf.2.2 hτ,
      hτ_coe, inv_inv, hlin]
  refine ⟨fun ⟨hx, hlam⟩ ↦ ⟨hx_iff.mp hx, ?_⟩, fun ⟨hx_sub, hlam⟩ ↦ ⟨hx_iff.mpr hx_sub, ?_⟩⟩
  · have hdiff : lamNext - lamCurr = (balmPrecondInv A rₖ⁻¹ δₖ).toEuclideanLin
        (A.toEuclideanLin xNext - b) := by rw [hlam]; module
    exact (balmPrecond_toEuclideanLin_eq_iff A hrₖ_inv.le hδₖ _ _).mpr hdiff
  · have hdiff := (balmPrecond_toEuclideanLin_eq_iff A hrₖ_inv.le hδₖ (lamNext - lamCurr)
      (A.toEuclideanLin xNext - b)).mp hlam
    rw [← hdiff]; module

/-- Trajectory predicate for a $\mathbb{Z}$-indexed sequence `{(x^k, \lambda^k)}_{k \ge -1}`
generated by Algorithm `\ref{Aa:2}` with $\delta^k = \delta' / r^k$: satisfies `IsAa2Step` for
every $k \ge 0$. -/
def IsAa2Sequence (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (x : ℤ → EuclideanSpace ℝ (Fin n)) (lam : ℤ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ k : ℕ, IsAa2Step f A b (r (k : ℤ)) (δ' / r (k : ℤ)) (θ ((k : ℤ) - 1))
    (x (k : ℤ)) (x ((k : ℤ) + 1)) (lam ((k : ℤ) - 1)) (lam (k : ℤ)) (lam ((k : ℤ) + 1))

/-- Definitional unfolding of `IsAa2Sequence`. -/
theorem isAa2Sequence_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (x : ℤ → EuclideanSpace ℝ (Fin n)) (lam : ℤ → EuclideanSpace ℝ (Fin m)) :
    IsAa2Sequence f A b r δ' θ x lam =
      ∀ k : ℕ, IsAa2Step f A b (r (k : ℤ)) (δ' / r (k : ℤ)) (θ ((k : ℤ) - 1))
        (x (k : ℤ)) (x ((k : ℤ) + 1)) (lam ((k : ℤ) - 1)) (lam (k : ℤ)) (lam ((k : ℤ) + 1)) := rfl

/-- Explicit recursive sequence $\{(x^k, \lambda^{k-1}, \lambda^k)\}_{k \ge 0}$ generated by
Algorithm `\ref{Aa:2}` from initial $(x^0, \lambda^{-1}, \lambda^0)$. -/
def aa2Iter (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 lam₀ : EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)
  | 0 => (x₀, lamNeg1, lam₀)
  | k + 1 =>
    let prev := aa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ k
    let rₖ := r (k : ℤ)
    let xNext := aa2StepX f A rₖ (θ ((k : ℤ) - 1)) prev.1 prev.2.1 prev.2.2
    (xNext, prev.2.2, dpBalmStepLam A b rₖ (δ' / rₖ) xNext prev.2.2)

@[simp, grind =]
theorem aa2Iter_zero (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 lam₀ : EuclideanSpace ℝ (Fin m)) :
    aa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ 0 = (x₀, lamNeg1, lam₀) := rfl

@[simp, grind =]
theorem aa2Iter_succ (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 lam₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    aa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ (k + 1) =
      let prev := aa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ k
      let rₖ := r (k : ℤ)
      let xNext := aa2StepX f A rₖ (θ ((k : ℤ) - 1)) prev.1 prev.2.1 prev.2.2
      (xNext, prev.2.2, dpBalmStepLam A b rₖ (δ' / rₖ) xNext prev.2.2) := rfl

/-- Under constant $r^k = r$, $\delta' = \delta r$, and $\theta^k = 1$, `aa2Iter` reduces
identically to Dual-Primal Balanced ALM `dpBalmIter`. -/
theorem aa2Iter_const_eq_dpBalmIter (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {r δ : ℝ} (hr : r ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 lam₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    aa2Iter f A b (fun _ ↦ r) (δ * r) (fun _ ↦ 1) x₀ lamNeg1 lam₀ k =
      dpBalmIter f A b r δ x₀ lamNeg1 lam₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [aa2Iter_succ, dpBalmIter_succ, ih, dpBalmStep_def]; dsimp only
    rw [mul_div_cancel_right₀ δ hr, aa2StepX_def, dpBalmStepX_def, aa2ExtrapLam_one]

/-- **Sharp one-step variational inequality for Accelerated Dual-Primal BALM (`\label{al2}`)**:
for $\mu$-strongly convex $f$, $r^k > 0$, $\delta' > 0$, $\delta^k = \delta' / r^k$,
$H = A A^\top + \delta' I_m$, and any $x \in \mathbb{R}^n$, $\lambda \in \mathbb{R}^m$,
$$f(x^{k+1}) + \langle \lambda, A x^{k+1} - b \rangle - f(x) - \langle \lambda^{k+1}, A x - b
\rangle \le \frac{r^k}{2}\|x^k - x\|^2 - \frac{r^k + \mu}{2}\|x^{k+1} - x\|^2 -
\frac{r^k}{2}\|x^k - x^{k+1}\|^2 +
\frac{1}{2r^k}\left(\|\lambda^k - \lambda\|_H^2 - \|\lambda^{k+1} - \lambda\|_H^2 -
\|\lambda^k - \lambda^{k+1}\|_H^2\right) +
\langle \lambda^{k+1} - \widetilde{\lambda}^k, A(x^{k+1} - x)\rangle.$$ -/
theorem aa2_one_step_bound {fReal : EuclideanSpace ℝ (Fin n) → ℝ} {μ rₖ δ' θPrev : ℝ}
    (hsc : VariationalAnalysis.IsStronglyConvexWith μ (fun z ↦ ((fReal z : ℝ) : EReal)))
    (hrₖ : 0 < rₖ) (hδ' : 0 < δ') (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xₖ xNext x : EuclideanSpace ℝ (Fin n))
    (lamPrev lamCurr lamNext lam : EuclideanSpace ℝ (Fin m))
    (hstep : IsAa2Step (fun z ↦ ((fReal z : ℝ) : EReal)) A b rₖ (δ' / rₖ) θPrev
      xₖ xNext lamPrev lamCurr lamNext) :
    let H := balmPrecond A 1 δ'
    let lamTildeₖ := aa2ExtrapLam θPrev lamPrev lamCurr
    fReal xNext + ⟪lam, A.toEuclideanLin xNext - b⟫_ℝ - fReal x -
        ⟪lamNext, A.toEuclideanLin x - b⟫_ℝ ≤
      (rₖ / 2) * ‖xₖ - x‖ ^ 2 - ((rₖ + μ) / 2) * ‖xNext - x‖ ^ 2 -
        (rₖ / 2) * ‖xₖ - xNext‖ ^ 2 +
        (1 / (2 * rₖ)) *
          (Matrix.weightedNorm H (lamCurr - lam) ^ 2 - Matrix.weightedNorm H (lamNext - lam) ^ 2 -
            Matrix.weightedNorm H (lamCurr - lamNext) ^ 2) +
        ⟪lamNext - lamTildeₖ, A.toEuclideanLin (xNext - x)⟫_ℝ := by
  have hcore := primal_dual_one_step_core hsc hrₖ hδ' A b xₖ xNext x
    (aa2ExtrapLam θPrev lamPrev lamCurr) xNext lamCurr lamNext lam hstep.1 hstep.2
  dsimp only at hcore ⊢; rw [sub_self, map_zero, inner_zero_right, add_zero] at hcore; exact hcore

private lemma aa2_cross_id (A : Matrix (Fin m) (Fin n) ℝ) (θPrev : ℝ)
    (xₖ xNext xTarget : EuclideanSpace ℝ (Fin n))
    (lamPrev lamCurr lamNext : EuclideanSpace ℝ (Fin m)) :
    ⟪lamNext - aa2ExtrapLam θPrev lamPrev lamCurr, A.toEuclideanLin (xNext - xTarget)⟫_ℝ =
      ⟪lamNext - lamCurr, A.toEuclideanLin (xNext - xTarget)⟫_ℝ -
        θPrev * ⟪lamCurr - lamPrev, A.toEuclideanLin (xₖ - xTarget)⟫_ℝ +
        θPrev * ⟪lamPrev - lamCurr, A.toEuclideanLin (xNext - xₖ)⟫_ℝ := by
  rw [aa2ExtrapLam_def,
    show xNext - xₖ = (xNext - xTarget) - (xₖ - xTarget) by abel,
    show lamNext - (lamCurr + θPrev • (lamCurr - lamPrev)) =
      (lamNext - lamCurr) + θPrev • (lamPrev - lamCurr) by module,
    inner_add_left, inner_smul_left, RCLike.conj_to_real,
    show lamCurr - lamPrev = -(lamPrev - lamCurr) by abel, inner_neg_left]
  simp only [map_sub, inner_sub_right]; ring

private lemma aa2_scale_rhs {rₖ rPrev μ a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ} (hrₖ : rₖ ≠ 0) :
    rₖ * ((rₖ / 2) * a1 - ((rₖ + μ) / 2) * a2 - (rₖ / 2) * a3 +
      (1 / (2 * rₖ)) * (b1 - b2 - b3) + (c1 - (rPrev / rₖ) * c2 + (rPrev / rₖ) * c3)) =
    (rₖ ^ 2 / 2) * a1 - (rₖ * (rₖ + μ) / 2) * a2 - (rₖ ^ 2 / 2) * a3 +
      (1 / 2) * (b1 - b2 - b3) + rₖ * c1 - rPrev * c2 + rPrev * c3 := by
  field_simp [hrₖ]; ring

/-- **Sharp ergodic $O(1/K)$ convergence rate for Dual-Primal Balanced ALM (`\eqref{311}`,
Section 4.2)**: for closed proper convex $f$, $r > 0$, $\delta' > 0$, and $\delta = \delta'/r$,
the ergodic average $\hat{x}^K = (K+1)^{-1}\sum_{k=0}^K x^{k+1}$,
$\hat{\lambda}^K = (K+1)^{-1}\sum_{k=0}^K \lambda^{k+1}$ satisfies
$$f(\hat{x}^K) + \langle \lambda, A \hat{x}^K - b \rangle - f(x) - \langle \hat{\lambda}^K,
A x - b \rangle \le \frac{1}{K+1}\left(\frac{r}{2}\|x^0 - x\|^2 +
\frac{1}{2r}\left(\|\lambda^0 - \lambda\|_H^2 + \|\lambda^{-1} - \lambda^0\|_H^2\right) +
\langle \lambda^{-1} - \lambda^0, A(x^0 - x)\rangle\right).$$ -/
theorem dpBalm_ergodic_rate {fReal : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsClosedProperConvex (fun z ↦ ((fReal z : ℝ) : EReal)))
    (hconv : VariationalAnalysis.IsStronglyConvexWith 0 (fun z ↦ ((fReal z : ℝ) : EReal)))
    {r δ' : ℝ} (hr : 0 < r) (hδ' : 0 < δ')
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 lam₀ : EuclideanSpace ℝ (Fin m))
    (K : ℕ) (xTarget : EuclideanSpace ℝ (Fin n)) (lamTarget : EuclideanSpace ℝ (Fin m)) :
    let f : EuclideanSpace ℝ (Fin n) → EReal := fun z ↦ ((fReal z : ℝ) : EReal)
    let H := balmPrecond A 1 δ'
    let xHat := ((K : ℝ) + 1)⁻¹ •
      ∑ k ∈ Finset.range (K + 1), (dpBalmIter f A b r (δ' / r) x₀ lamNeg1 lam₀ (k + 1)).1
    let lamHat := ((K : ℝ) + 1)⁻¹ •
      ∑ k ∈ Finset.range (K + 1), (dpBalmIter f A b r (δ' / r) x₀ lamNeg1 lam₀ (k + 1)).2.2
    fReal xHat + ⟪lamTarget, A.toEuclideanLin xHat - b⟫_ℝ - fReal xTarget -
        ⟪lamHat, A.toEuclideanLin xTarget - b⟫_ℝ ≤
      ((K : ℝ) + 1)⁻¹ *
        ((r / 2) * ‖x₀ - xTarget‖ ^ 2 +
          (1 / (2 * r)) *
            (Matrix.weightedNorm H (lam₀ - lamTarget) ^ 2 +
              Matrix.weightedNorm H (lamNeg1 - lam₀) ^ 2) +
          ⟪lamNeg1 - lam₀, A.toEuclideanLin (x₀ - xTarget)⟫_ℝ) := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin n) → EReal := fun z ↦ ((fReal z : ℝ) : EReal)
  set H := balmPrecond A 1 δ'
  set xSeq := fun k : ℕ ↦ (dpBalmIter f A b r (δ' / r) x₀ lamNeg1 lam₀ k).1
  let lamSeq : ℕ → EuclideanSpace ℝ (Fin m)
    | 0 => lamNeg1
    | k + 1 => (dpBalmIter f A b r (δ' / r) x₀ lamNeg1 lam₀ k).2.2
  have hlag_shift : ∀ k : ℕ,
      (dpBalmIter f A b r (δ' / r) x₀ lamNeg1 lam₀ (k + 1)).2.1 = lamSeq (k + 1) := fun k ↦ by
    rw [dpBalmIter_succ, dpBalmStep_def]
  have hstep_dp : ∀ k : ℕ, IsAa2Step f A b r (δ' / r) 1 (xSeq k) (xSeq (k + 1))
      (lamSeq k) (lamSeq (k + 1)) (lamSeq (k + 2)) := fun k ↦ by
    have hsucc := dpBalmIter_succ f A b r (δ' / r) x₀ lamNeg1 lam₀ k
    have hprev_lag : (dpBalmIter f A b r (δ' / r) x₀ lamNeg1 lam₀ k).2.1 = lamSeq k := by
      cases k with | zero => rfl | succ k => exact hlag_shift k
    have h_eq : (xSeq (k + 1), lamSeq (k + 2)) =
        (dpBalmStepX f A r (xSeq k) (lamSeq k) (lamSeq (k + 1)),
          dpBalmStepLam A b r (δ' / r) (xSeq (k + 1)) (lamSeq (k + 1))) := by
      dsimp only [xSeq, lamSeq]; rw [hsucc, dpBalmStep_def, hprev_lag]
    have hdp := (dpBalmStep_eq_iff hf A b hr (div_pos hδ' hr) _ _ _ _ _).mp h_eq
    rw [isAa2Step_def, aa2ExtrapLam_one]; exact hdp
  have hstep_k : ∀ k : ℕ,
      fReal (xSeq (k + 1)) + ⟪lamTarget, A.toEuclideanLin (xSeq (k + 1)) - b⟫_ℝ -
          fReal xTarget - ⟪lamSeq (k + 2), A.toEuclideanLin xTarget - b⟫_ℝ ≤
        (r / 2) * (‖xSeq k - xTarget‖ ^ 2 - ‖xSeq (k + 1) - xTarget‖ ^ 2) +
          (1 / (2 * r)) *
            ((Matrix.weightedNorm H (lamSeq (k + 1) - lamTarget) ^ 2 -
                Matrix.weightedNorm H (lamSeq (k + 2) - lamTarget) ^ 2) +
              (Matrix.weightedNorm H (lamSeq k - lamSeq (k + 1)) ^ 2 -
                Matrix.weightedNorm H (lamSeq (k + 1) - lamSeq (k + 2)) ^ 2)) +
          (⟪lamSeq (k + 2) - lamSeq (k + 1), A.toEuclideanLin (xSeq (k + 1) - xTarget)⟫_ℝ -
            ⟪lamSeq (k + 1) - lamSeq k, A.toEuclideanLin (xSeq k - xTarget)⟫_ℝ) :=
    fun k ↦ by
      have h1 := aa2_one_step_bound hconv hr hδ' A b (xSeq k) (xSeq (k + 1)) xTarget
        (lamSeq k) (lamSeq (k + 1)) (lamSeq (k + 2)) lamTarget (hstep_dp k)
      dsimp only at h1
      rw [aa2_cross_id A _ (xSeq k) _ _ (lamSeq k), one_mul, one_mul, add_zero] at h1
      have hyoung := inner_le_half_weightedNorm_div A hδ' hr
        (lamSeq k - lamSeq (k + 1)) (xSeq (k + 1) - xSeq k)
      rw [norm_sub_rev (xSeq (k + 1)) (xSeq k)] at hyoung
      linarith only [h1, hyoung]
  have hsum1 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (K + 1)) ↦ hstep_k k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
  have ht1 := Finset.sum_range_sub' (fun k ↦ ‖xSeq k - xTarget‖ ^ 2) (K + 1)
  have ht2 := Finset.sum_range_sub'
    (fun k ↦ Matrix.weightedNorm H (lamSeq (k + 1) - lamTarget) ^ 2) (K + 1)
  have ht3 := Finset.sum_range_sub'
    (fun k ↦ Matrix.weightedNorm H (lamSeq k - lamSeq (k + 1)) ^ 2) (K + 1)
  have ht4 := Finset.sum_range_sub
    (fun k ↦ ⟪lamSeq (k + 1) - lamSeq k, A.toEuclideanLin (xSeq k - xTarget)⟫_ℝ) (K + 1)
  rw [ht1, ht2, ht3, ht4, show xSeq 0 = x₀ from rfl, show lamSeq 0 = lamNeg1 from rfl,
    show lamSeq 1 = lam₀ from rfl] at hsum1
  have hneg_end : ⟪lamSeq (K + 2) - lamSeq (K + 1), A.toEuclideanLin (xSeq (K + 1) - xTarget)⟫_ℝ =
      -⟪lamSeq (K + 1) - lamSeq (K + 2), A.toEuclideanLin (xSeq (K + 1) - xTarget)⟫_ℝ := by
    rw [show lamSeq (K + 2) - lamSeq (K + 1) = -(lamSeq (K + 1) - lamSeq (K + 2)) by abel,
      inner_neg_left]
  have hyoung_end :
      -⟪lamSeq (K + 1) - lamSeq (K + 2), A.toEuclideanLin (xSeq (K + 1) - xTarget)⟫_ℝ ≤
        (1 / (2 * r)) * H.weightedNorm (lamSeq (K + 1) - lamSeq (K + 2)) ^ 2 +
          (r / 2) * ‖xSeq (K + 1) - xTarget‖ ^ 2 := by
    have h := inner_le_half_weightedNorm_div A hδ' hr
      (lamSeq (K + 2) - lamSeq (K + 1)) (xSeq (K + 1) - xTarget)
    rwa [hneg_end,
      show lamSeq (K + 2) - lamSeq (K + 1) = -(lamSeq (K + 1) - lamSeq (K + 2)) by abel,
      Matrix.weightedNorm_neg] at h
  have hneg_init : -⟪lam₀ - lamNeg1, A.toEuclideanLin (x₀ - xTarget)⟫_ℝ =
      ⟪lamNeg1 - lam₀, A.toEuclideanLin (x₀ - xTarget)⟫_ℝ := by
    rw [show lam₀ - lamNeg1 = -(lamNeg1 - lam₀) by abel, inner_neg_left, neg_neg]
  have hnonneg_lam : 0 ≤ (1 / (2 * r)) *
      H.weightedNorm (lamSeq (K + 2) - lamTarget) ^ 2 := by positivity
  rw [show K + 1 + 1 = K + 2 from rfl] at hsum1
  conv_rhs at hsum1 => simp only [mul_sub, mul_add]
  have hsum_le := hsum1.trans (show _ ≤
      (r / 2) * ‖x₀ - xTarget‖ ^ 2 +
        (1 / (2 * r)) *
          (H.weightedNorm (lam₀ - lamTarget) ^ 2 + H.weightedNorm (lamNeg1 - lam₀) ^ 2) +
        ⟪lamNeg1 - lam₀, A.toEuclideanLin (x₀ - xTarget)⟫_ℝ by
    rw [hneg_end, sub_eq_add_neg _ (⟪lam₀ - lamNeg1, A.toEuclideanLin (x₀ - xTarget)⟫_ℝ), hneg_init]
    conv_rhs => simp only [mul_add]
    have hrearr :
        (r / 2) * ‖x₀ - xTarget‖ ^ 2 - (r / 2) * ‖xSeq (K + 1) - xTarget‖ ^ 2 +
            ((1 / (2 * r)) * H.weightedNorm (lam₀ - lamTarget) ^ 2 -
                (1 / (2 * r)) * H.weightedNorm (lamSeq (K + 2) - lamTarget) ^ 2 +
              ((1 / (2 * r)) * H.weightedNorm (lamNeg1 - lam₀) ^ 2 -
                (1 / (2 * r)) * H.weightedNorm (lamSeq (K + 1) - lamSeq (K + 2)) ^ 2)) +
          (-⟪lamSeq (K + 1) - lamSeq (K + 2), A.toEuclideanLin (xSeq (K + 1) - xTarget)⟫_ℝ +
            ⟪lamNeg1 - lam₀, A.toEuclideanLin (x₀ - xTarget)⟫_ℝ) =
          (r / 2) * ‖x₀ - xTarget‖ ^ 2 +
            ((1 / (2 * r)) * H.weightedNorm (lam₀ - lamTarget) ^ 2 +
              (1 / (2 * r)) * H.weightedNorm (lamNeg1 - lam₀) ^ 2) +
            ⟪lamNeg1 - lam₀, A.toEuclideanLin (x₀ - xTarget)⟫_ℝ -
          ((1 / (2 * r)) * H.weightedNorm (lamSeq (K + 2) - lamTarget) ^ 2 +
            ((1 / (2 * r)) * H.weightedNorm (lamSeq (K + 1) - lamSeq (K + 2)) ^ 2 +
              (r / 2) * ‖xSeq (K + 1) - xTarget‖ ^ 2 +
              ⟪lamSeq (K + 1) - lamSeq (K + 2), A.toEuclideanLin (xSeq (K + 1) - xTarget)⟫_ℝ)) := by
      ring
    rw [hrearr]
    exact sub_le_self _ (by linarith only [hyoung_end, hnonneg_lam]))
  exact ergodic_unweighted_tail hconv A b K (fun k ↦ xSeq (k + 1)) (fun k ↦ lamSeq (k + 2))
    xTarget lamTarget hsum_le

/-- **Sharp weighted ergodic $O(1/K^2)$ convergence rate for Accelerated Dual-Primal BALM
(`\label{thma2}`)**: for $\mu$-strongly convex $f$ ($\mu > 0$), $\theta^k = r^k / r^{k+1}$
($k \ge -1$), $r^{-1} > 0$, $0 < r^k \le r^{k+1}$, and $(r^k + \mu) r^k \ge (r^{k+1})^2$
($k \ge 0$), the weighted ergodic average
$\hat{x}^K = (\sum_{k=0}^K r^k)^{-1}\sum_{k=0}^K r^k x^{k+1}$,
$\hat{\lambda}^K = (\sum_{k=0}^K r^k)^{-1}\sum_{k=0}^K r^k \lambda^{k+1}$ satisfies
$$\left(\sum_{k=0}^K r^k\right)\left(f(\hat{x}^K) + \langle \lambda, A \hat{x}^K - b \rangle -
f(x) - \langle \hat{\lambda}^K, A x - b \rangle\right) \le
\frac{(r^0)^2}{2}\|x^0 - x\|^2 + \frac{1}{2}\|\lambda^0 - \lambda\|_H^2 +
\frac{1}{2}\|\lambda^{-1} - \lambda^0\|_H^2 + r^{-1}\langle \lambda^{-1} - \lambda^0,
A(x^0 - x)\rangle.$$ -/
theorem aa2_weighted_ergodic_rate {fReal : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ δ' : ℝ} {r θ : ℤ → ℝ}
    (hsc : VariationalAnalysis.IsStronglyConvexWith μ (fun z ↦ ((fReal z : ℝ) : EReal)))
    (hμ : 0 < μ) (hδ' : 0 < δ')
    (hrNeg1 : 0 < r (-1)) (hrPos : ∀ k : ℕ, 0 < r (k : ℤ))
    (hrMono : ∀ k : ℤ, -1 ≤ k → r k ≤ r (k + 1))
    (hrStep : ∀ k : ℕ, (r (k : ℤ) + μ) * r (k : ℤ) ≥ r ((k : ℤ) + 1) ^ 2)
    (hθ : ∀ k : ℤ, -1 ≤ k → θ k = r k / r (k + 1))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : ℤ → EuclideanSpace ℝ (Fin n)) (lam : ℤ → EuclideanSpace ℝ (Fin m))
    (hseq : IsAa2Sequence (fun z ↦ ((fReal z : ℝ) : EReal)) A b r δ' θ x lam)
    (K : ℕ) (xTarget : EuclideanSpace ℝ (Fin n)) (lamTarget : EuclideanSpace ℝ (Fin m)) :
    let H := balmPrecond A 1 δ'
    let W := ∑ k ∈ Finset.range (K + 1), r (k : ℤ)
    let xHat := W⁻¹ • ∑ k ∈ Finset.range (K + 1), r (k : ℤ) • x ((k : ℤ) + 1)
    let lamHat := W⁻¹ • ∑ k ∈ Finset.range (K + 1), r (k : ℤ) • lam ((k : ℤ) + 1)
    W * (fReal xHat + ⟪lamTarget, A.toEuclideanLin xHat - b⟫_ℝ - fReal xTarget -
        ⟪lamHat, A.toEuclideanLin xTarget - b⟫_ℝ) ≤
      (r 0 ^ 2 / 2) * ‖x 0 - xTarget‖ ^ 2 +
        (1 / 2) * Matrix.weightedNorm H (lam 0 - lamTarget) ^ 2 +
        (1 / 2) * Matrix.weightedNorm H (lam (-1) - lam 0) ^ 2 +
        r (-1) * ⟪lam (-1) - lam 0, A.toEuclideanLin (x 0 - xTarget)⟫_ℝ := by
  dsimp only; set H := balmPrecond A 1 δ'; set W := ∑ k ∈ Finset.range (K + 1), r (k : ℤ)
  have hW_pos : 0 < W :=
    Finset.sum_pos (fun k _ ↦ hrPos k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
  have hstep_k : ∀ k : ℕ,
      r (k : ℤ) * (fReal (x ((k : ℤ) + 1)) + ⟪lamTarget, A.toEuclideanLin (x ((k : ℤ) + 1)) - b⟫_ℝ -
          fReal xTarget - ⟪lam ((k : ℤ) + 1), A.toEuclideanLin xTarget - b⟫_ℝ) ≤
        ((r (k : ℤ) ^ 2 / 2) * ‖x (k : ℤ) - xTarget‖ ^ 2 -
            (r ((k : ℤ) + 1) ^ 2 / 2) * ‖x ((k : ℤ) + 1) - xTarget‖ ^ 2) +
          (1 / 2) *
            ((Matrix.weightedNorm H (lam (k : ℤ) - lamTarget) ^ 2 -
                Matrix.weightedNorm H (lam ((k : ℤ) + 1) - lamTarget) ^ 2) +
              (Matrix.weightedNorm H (lam ((k : ℤ) - 1) - lam (k : ℤ)) ^ 2 -
                Matrix.weightedNorm H (lam (k : ℤ) - lam ((k : ℤ) + 1)) ^ 2)) +
          (r (k : ℤ) *
              ⟪lam ((k : ℤ) + 1) - lam (k : ℤ), A.toEuclideanLin (x ((k : ℤ) + 1) - xTarget)⟫_ℝ -
            r ((k : ℤ) - 1) *
              ⟪lam (k : ℤ) - lam ((k : ℤ) - 1), A.toEuclideanLin (x (k : ℤ) - xTarget)⟫_ℝ) :=
    fun k ↦ by
      have hrk : 0 < r (k : ℤ) := hrPos k
      have hθkm1 : θ ((k : ℤ) - 1) = r ((k : ℤ) - 1) / r (k : ℤ) := by
        simpa only [sub_add_cancel] using hθ ((k : ℤ) - 1) (by omega)
      have h1 := aa2_one_step_bound hsc hrk hδ' A b (x (k : ℤ)) (x ((k : ℤ) + 1)) xTarget
        (lam ((k : ℤ) - 1)) (lam (k : ℤ)) (lam ((k : ℤ) + 1)) lamTarget (hseq k)
      dsimp only at h1; rw [aa2_cross_id A _ (x (k : ℤ)) _ _ (lam ((k : ℤ) - 1)), hθkm1] at h1
      have hmul := (mul_le_mul_of_nonneg_left h1 hrk.le).trans_eq (aa2_scale_rhs hrk.ne')
      have hyoung : r ((k : ℤ) - 1) * ⟪lam ((k : ℤ) - 1) - lam (k : ℤ),
          A.toEuclideanLin (x ((k : ℤ) + 1) - x (k : ℤ))⟫_ℝ ≤
          (1 / 2 : ℝ) * Matrix.weightedNorm H (lam ((k : ℤ) - 1) - lam (k : ℤ)) ^ 2 +
            (r ((k : ℤ) - 1) ^ 2 / 2) * ‖x (k : ℤ) - x ((k : ℤ) + 1)‖ ^ 2 := by
        rw [norm_sub_rev (x (k : ℤ)) (x ((k : ℤ) + 1))]
        exact mul_inner_toEuclideanLin_le_half_weightedNorm_sq A hδ' (r ((k : ℤ) - 1)) _ _
      have hquad := strongConvex_step_quad (sq_nonneg (‖x ((k : ℤ) + 1) - xTarget‖)) (hrStep k)
      have hrkm1_sq : (r ((k : ℤ) - 1) ^ 2 / 2) * ‖x (k : ℤ) - x ((k : ℤ) + 1)‖ ^ 2 ≤
          (r (k : ℤ) ^ 2 / 2) * ‖x (k : ℤ) - x ((k : ℤ) + 1)‖ ^ 2 := by
        have hrkm1_le : r ((k : ℤ) - 1) ≤ r (k : ℤ) := by
          simpa only [sub_add_cancel] using hrMono ((k : ℤ) - 1) (by omega)
        have hrkm1_nn : 0 ≤ r ((k : ℤ) - 1) := by
          cases k with | zero => exact hrNeg1.le | succ k =>
            simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using (hrPos k).le
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by nlinarith) zero_le_two) (sq_nonneg _)
      dsimp only [H] at hyoung; linarith only [hmul, hyoung, hquad, hrkm1_sq]
  have hsum1 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (K + 1)) ↦ hstep_k k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
  have ht3 := telescoping_int_shift
    (fun z ↦ Matrix.weightedNorm H (lam z - lam (z + 1)) ^ 2) K
  have ht4 := Finset.sum_range_sub
    (fun k : ℕ ↦ r ((k : ℤ) - 1) *
      ⟪lam (k : ℤ) - lam ((k : ℤ) - 1), A.toEuclideanLin (x (k : ℤ) - xTarget)⟫_ℝ) (K + 1)
  simp only [Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right, sub_add_cancel, neg_add_cancel] at ht3 ht4
  rw [telescoping_int_succ (fun z ↦ (r z ^ 2 / 2) * ‖x z - xTarget‖ ^ 2) K,
    telescoping_int_succ (fun z ↦ Matrix.weightedNorm H (lam z - lamTarget) ^ 2) K,
    ht3, ht4,
    show lam ((K : ℤ) + 1) - lam (K : ℤ) = -(lam (K : ℤ) - lam ((K : ℤ) + 1)) by abel,
    inner_neg_left, mul_neg] at hsum1
  have hyoung_end :
      -(r (K : ℤ) * ⟪lam (K : ℤ) - lam ((K : ℤ) + 1),
          A.toEuclideanLin (x ((K : ℤ) + 1) - xTarget)⟫_ℝ) ≤
        (1 / 2 : ℝ) * Matrix.weightedNorm H (lam (K : ℤ) - lam ((K : ℤ) + 1)) ^ 2 +
          (r (K : ℤ) ^ 2 / 2) * ‖x ((K : ℤ) + 1) - xTarget‖ ^ 2 := by
    have h := mul_inner_toEuclideanLin_le_half_weightedNorm_sq A hδ'
      (r (K : ℤ)) (lam ((K : ℤ) + 1) - lam (K : ℤ)) (x ((K : ℤ) + 1) - xTarget)
    rwa [show lam ((K : ℤ) + 1) - lam (K : ℤ) = -(lam (K : ℤ) - lam ((K : ℤ) + 1)) by abel,
      Matrix.weightedNorm_neg, inner_neg_left, mul_neg] at h
  have hrK_sq : (r (K : ℤ) ^ 2 / 2) * ‖x ((K : ℤ) + 1) - xTarget‖ ^ 2 ≤
      (r ((K : ℤ) + 1) ^ 2 / 2) * ‖x ((K : ℤ) + 1) - xTarget‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (hrPos K).le (hrMono (K : ℤ) (by omega)) 2) zero_le_two) (sq_nonneg _)
  have hneg_init : -(r (-1) * ⟪lam 0 - lam (-1), A.toEuclideanLin (x 0 - xTarget)⟫_ℝ) =
      r (-1) * ⟪lam (-1) - lam 0, A.toEuclideanLin (x 0 - xTarget)⟫_ℝ := by
    rw [show lam 0 - lam (-1) = -(lam (-1) - lam 0) by abel, inner_neg_left, mul_neg, neg_neg]
  have hnonneg_lam : 0 ≤ (1 / 2 : ℝ) *
      Matrix.weightedNorm H (lam ((K : ℤ) + 1) - lamTarget) ^ 2 := by positivity
  have havg := weighted_lagrangian_gap_le_sum hsc hμ.le A b (K + 1) (fun k ↦ r (k : ℤ))
    (fun k ↦ x ((k : ℤ) + 1)) (fun k ↦ lam ((k : ℤ) + 1))
    (fun k _ ↦ (hrPos k).le) hW_pos xTarget lamTarget
  conv_rhs at hsum1 =>
    simp only [mul_sub, mul_add]
    rw [sub_eq_add_neg _ (r (-1) * ⟪lam 0 - lam (-1), A.toEuclideanLin (x 0 - xTarget)⟫_ℝ),
      hneg_init]
  have htail :
      (r 0 ^ 2 / 2) * ‖x 0 - xTarget‖ ^ 2 -
          (r ((K : ℤ) + 1) ^ 2 / 2) * ‖x ((K : ℤ) + 1) - xTarget‖ ^ 2 +
          ((1 / 2 : ℝ) * H.weightedNorm (lam 0 - lamTarget) ^ 2 -
              (1 / 2 : ℝ) * H.weightedNorm (lam ((K : ℤ) + 1) - lamTarget) ^ 2 +
            ((1 / 2 : ℝ) * H.weightedNorm (lam (-1) - lam 0) ^ 2 -
              (1 / 2 : ℝ) * H.weightedNorm (lam (K : ℤ) - lam ((K : ℤ) + 1)) ^ 2)) +
        (-(r (K : ℤ) * ⟪lam (K : ℤ) - lam ((K : ℤ) + 1),
            A.toEuclideanLin (x ((K : ℤ) + 1) - xTarget)⟫_ℝ) +
          r (-1) * ⟪lam (-1) - lam 0, A.toEuclideanLin (x 0 - xTarget)⟫_ℝ) ≤
      (r 0 ^ 2 / 2) * ‖x 0 - xTarget‖ ^ 2 + (1 / 2 : ℝ) * H.weightedNorm (lam 0 - lamTarget) ^ 2 +
        (1 / 2 : ℝ) * H.weightedNorm (lam (-1) - lam 0) ^ 2 +
        r (-1) * ⟪lam (-1) - lam 0, A.toEuclideanLin (x 0 - xTarget)⟫_ℝ := by
    have hrearr :
        (r 0 ^ 2 / 2) * ‖x 0 - xTarget‖ ^ 2 -
            (r ((K : ℤ) + 1) ^ 2 / 2) * ‖x ((K : ℤ) + 1) - xTarget‖ ^ 2 +
            ((1 / 2 : ℝ) * H.weightedNorm (lam 0 - lamTarget) ^ 2 -
                (1 / 2 : ℝ) * H.weightedNorm (lam ((K : ℤ) + 1) - lamTarget) ^ 2 +
              ((1 / 2 : ℝ) * H.weightedNorm (lam (-1) - lam 0) ^ 2 -
                (1 / 2 : ℝ) * H.weightedNorm (lam (K : ℤ) - lam ((K : ℤ) + 1)) ^ 2)) +
          (-(r (K : ℤ) * ⟪lam (K : ℤ) - lam ((K : ℤ) + 1),
              A.toEuclideanLin (x ((K : ℤ) + 1) - xTarget)⟫_ℝ) +
            r (-1) * ⟪lam (-1) - lam 0, A.toEuclideanLin (x 0 - xTarget)⟫_ℝ) =
          (r 0 ^ 2 / 2) * ‖x 0 - xTarget‖ ^ 2 +
            (1 / 2 : ℝ) * H.weightedNorm (lam 0 - lamTarget) ^ 2 +
            (1 / 2 : ℝ) * H.weightedNorm (lam (-1) - lam 0) ^ 2 +
            r (-1) * ⟪lam (-1) - lam 0, A.toEuclideanLin (x 0 - xTarget)⟫_ℝ -
          ((1 / 2 : ℝ) * H.weightedNorm (lam ((K : ℤ) + 1) - lamTarget) ^ 2 +
            ((1 / 2 : ℝ) * H.weightedNorm (lam (K : ℤ) - lam ((K : ℤ) + 1)) ^ 2 +
              (r ((K : ℤ) + 1) ^ 2 / 2) * ‖x ((K : ℤ) + 1) - xTarget‖ ^ 2 +
              r (K : ℤ) * ⟪lam (K : ℤ) - lam ((K : ℤ) + 1),
                A.toEuclideanLin (x ((K : ℤ) + 1) - xTarget)⟫_ℝ)) := by
      ring
    rw [hrearr]
    exact sub_le_self _ (by linarith only [hyoung_end, hrK_sq, hnonneg_lam])
  exact havg.trans (hsum1.trans htail)

/-- **Explicit $O(1/K^2)$ rate specialization of Accelerated Dual-Primal BALM (`\label{thma2}`)**:
under $r^k = \mu(k+2)/3$ ($k \in \mathbb{Z}$) and $\theta^k = r^k / r^{k+1}$, the weighted ergodic
primal-dual gap decays at rate $C / (K + 1)^2$. -/
theorem aa2_quadratic_rate_schedule {fReal : EuclideanSpace ℝ (Fin n) → ℝ} {μ δ' : ℝ}
    (hsc : VariationalAnalysis.IsStronglyConvexWith μ (fun z ↦ ((fReal z : ℝ) : EReal)))
    (hμ : 0 < μ) (hδ' : 0 < δ') (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : ℤ → EuclideanSpace ℝ (Fin n)) (lam : ℤ → EuclideanSpace ℝ (Fin m))
    (hseq : IsAa2Sequence (fun z ↦ ((fReal z : ℝ) : EReal)) A b
      (fun k ↦ μ * ((k : ℝ) + 2) / 3) δ'
      (fun k ↦ (μ * ((k : ℝ) + 2) / 3) / (μ * (((k + 1 : ℤ) : ℝ) + 2) / 3)) x lam)
    (K : ℕ) (xTarget : EuclideanSpace ℝ (Fin n)) (lamTarget : EuclideanSpace ℝ (Fin m)) :
    let r : ℤ → ℝ := fun k ↦ μ * ((k : ℝ) + 2) / 3
    let H := balmPrecond A 1 δ'; let W := ∑ k ∈ Finset.range (K + 1), r (k : ℤ)
    let xHat := W⁻¹ • ∑ k ∈ Finset.range (K + 1), r (k : ℤ) • x ((k : ℤ) + 1)
    let lamHat := W⁻¹ • ∑ k ∈ Finset.range (K + 1), r (k : ℤ) • lam ((k : ℤ) + 1)
    let B := (r 0 ^ 2 / 2) * ‖x 0 - xTarget‖ ^ 2 +
      (1 / 2) * Matrix.weightedNorm H (lam 0 - lamTarget) ^ 2 +
      (1 / 2) * Matrix.weightedNorm H (lam (-1) - lam 0) ^ 2 +
      r (-1) * ⟪lam (-1) - lam 0, A.toEuclideanLin (x 0 - xTarget)⟫_ℝ
    fReal xHat + ⟪lamTarget, A.toEuclideanLin xHat - b⟫_ℝ - fReal xTarget -
        ⟪lamHat, A.toEuclideanLin xTarget - b⟫_ℝ ≤ ((6 / μ) * max B 0) / ((K : ℝ) + 1) ^ 2 := by
  dsimp only; set r : ℤ → ℝ := fun k ↦ μ * ((k : ℝ) + 2) / 3
  exact quadratic_rate_of_weighted_bound hμ K
    (by simpa only [r, Int.cast_natCast] using quadratic_schedule_add_two_lb hμ K)
    (aa2_weighted_ergodic_rate hsc hμ hδ' (by dsimp only [r]; push_cast; linarith)
      (fun k ↦ by dsimp only [r]; push_cast; positivity)
      (fun k _ ↦ by dsimp only [r]; push_cast; linarith)
      (fun k ↦ quadratic_schedule_step_ineq (c := 2) (by norm_num) k) (fun _ _ ↦ rfl)
      A b x lam hseq K xTarget lamTarget)

/-- Single step $(u^k, \bar{x}^k, \lambda^k) \mapsto (u^{k+1}, \bar{x}^{k+1}, \lambda^{k+1})$ of the
proximal ADMM `\eqref{APADMM}` for the compact dual problem `\eqref{dual22}`:
1. $u^{k+1} = \arg\min_u \{ f^*(u) + \langle \bar{x}^k, u \rangle +
   \frac{1}{2 r^k}\|u + A^\top \lambda^k\|^2 \}$,
2. $\lambda^{k+1} = \arg\min_\lambda \{ \langle b, \lambda \rangle +
   \langle A \bar{x}^k, \lambda \rangle + \frac{1}{2 r^k}\|u^{k+1} + A^\top \lambda\|^2 +
   \frac{\delta^k}{2}\|\lambda - \lambda^k\|^2 \}$,
3. $\bar{x}^{k+1} = \bar{x}^k + \frac{1}{r^k}(u^{k+1} + A^\top \lambda^{k+1})$. -/
def IsProxAdmmDual22Step (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (rₖ δₖ : ℝ)
    (uNext xBarₖ xBarNext : EuclideanSpace ℝ (Fin n)) (lamₖ lamNext : EuclideanSpace ℝ (Fin m)) :
    Prop :=
  let fConj := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f
  IsMinOn (fun u ↦ fConj u + ((⟪xBarₖ, u⟫_ℝ +
      (rₖ⁻¹ / 2) * ‖u + Aᵀ.toEuclideanLin lamₖ‖ ^ 2 : ℝ) : EReal)) Set.univ uNext ∧
    IsMinOn (fun lam ↦ ((⟪b, lam⟫_ℝ + ⟪A.toEuclideanLin xBarₖ, lam⟫_ℝ +
      (rₖ⁻¹ / 2) * ‖uNext + Aᵀ.toEuclideanLin lam‖ ^ 2 +
      (δₖ / 2) * ‖lam - lamₖ‖ ^ 2 : ℝ) : EReal)) Set.univ lamNext ∧
    xBarNext = xBarₖ + rₖ⁻¹ • (uNext + Aᵀ.toEuclideanLin lamNext)

/-- Definitional unfolding of `IsProxAdmmDual22Step`. -/
theorem isProxAdmmDual22Step_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (rₖ δₖ : ℝ)
    (uNext xBarₖ xBarNext : EuclideanSpace ℝ (Fin n)) (lamₖ lamNext : EuclideanSpace ℝ (Fin m)) :
    IsProxAdmmDual22Step f A b rₖ δₖ uNext xBarₖ xBarNext lamₖ lamNext =
      (let fConj := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f
      IsMinOn (fun u ↦ fConj u + ((⟪xBarₖ, u⟫_ℝ +
          (rₖ⁻¹ / 2) * ‖u + Aᵀ.toEuclideanLin lamₖ‖ ^ 2 : ℝ) : EReal)) Set.univ uNext ∧
        IsMinOn (fun lam ↦ ((⟪b, lam⟫_ℝ + ⟪A.toEuclideanLin xBarₖ, lam⟫_ℝ +
          (rₖ⁻¹ / 2) * ‖uNext + Aᵀ.toEuclideanLin lam‖ ^ 2 +
          (δₖ / 2) * ‖lam - lamₖ‖ ^ 2 : ℝ) : EReal)) Set.univ lamNext ∧
        xBarNext = xBarₖ + rₖ⁻¹ • (uNext + Aᵀ.toEuclideanLin lamNext)) := rfl

/-- **Equivalence between Proximal ADMM `\eqref{APADMM}` and `\eqref{GDBALM1}` (Section 4.2)**:
for closed proper convex $f$, $r^{k-1} > 0$, $r^k > 0$, and $\delta^k > 0$, under the change of
variables $\bar{x}^k = -x^k - \frac{1}{r^{k-1}} A^\top(\lambda^{k-1} - \lambda^k)$,
$\bar{x}^{k+1} = -x^{k+1} - \frac{1}{r^k} A^\top(\lambda^k - \lambda^{k+1})$, and
$u^{k+1} = -(r^k(x^{k+1} - x^k) + A^\top(\lambda^k + \frac{r^k}{r^{k-1}}(\lambda^k -
\lambda^{k-1})))$, a step of `\eqref{APADMM}` holds if and only if a step of `\eqref{GDBALM1}`
(`IsAa2Step` with extrapolation ratio $r^k / r^{k-1}$) holds. -/
theorem apadmm_equiv_gdbalm1 {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {rPrev rₖ δₖ : ℝ} (hrPrev : 0 < rPrev) (hrₖ : 0 < rₖ) (hδₖ : 0 < δₖ)
    (xₖ xNext : EuclideanSpace ℝ (Fin n)) (lamPrev lamₖ lamNext : EuclideanSpace ℝ (Fin m)) :
    let xBarₖ := -xₖ - rPrev⁻¹ • Aᵀ.toEuclideanLin (lamPrev - lamₖ)
    let xBarNext := -xNext - rₖ⁻¹ • Aᵀ.toEuclideanLin (lamₖ - lamNext)
    let uNext := -(rₖ • (xNext - xₖ) + Aᵀ.toEuclideanLin (aa2ExtrapLam (rₖ / rPrev) lamPrev lamₖ))
    IsProxAdmmDual22Step f A b rₖ δₖ uNext xBarₖ xBarNext lamₖ lamNext ↔
      IsAa2Step f A b rₖ δₖ (rₖ / rPrev) xₖ xNext lamPrev lamₖ lamNext := by
  dsimp only
  set xBarₖ := -xₖ - rPrev⁻¹ • Aᵀ.toEuclideanLin (lamPrev - lamₖ)
  set xBarNext := -xNext - rₖ⁻¹ • Aᵀ.toEuclideanLin (lamₖ - lamNext)
  set uNext := -(rₖ • (xNext - xₖ) + Aᵀ.toEuclideanLin (aa2ExtrapLam (rₖ / rPrev) lamPrev lamₖ))
  have hscale : rₖ⁻¹ • ((rₖ / rPrev) •
      (Aᵀ.toEuclideanLin lamₖ - Aᵀ.toEuclideanLin lamPrev)) =
      -(rPrev⁻¹ • (Aᵀ.toEuclideanLin lamPrev - Aᵀ.toEuclideanLin lamₖ)) := by
    rw [smul_smul, show rₖ⁻¹ * (rₖ / rPrev) = rPrev⁻¹ by field_simp [hrₖ.ne', hrPrev.ne'],
      ← smul_neg, neg_sub]
  have hxBar_eq : xBarNext = xBarₖ + rₖ⁻¹ • (uNext + Aᵀ.toEuclideanLin lamNext) := by
    have h1 : rₖ⁻¹ • (uNext + Aᵀ.toEuclideanLin lamNext) =
        -(xNext - xₖ) - rₖ⁻¹ • Aᵀ.toEuclideanLin (lamₖ - lamNext) +
          rPrev⁻¹ • Aᵀ.toEuclideanLin (lamPrev - lamₖ) := by
      dsimp only [uNext]; rw [aa2ExtrapLam_def]
      simp only [map_add, map_smul, map_sub, smul_add, smul_neg]
      rw [hscale, smul_smul, inv_mul_cancel₀ hrₖ.ne', one_smul]; module
    dsimp only [xBarNext, xBarₖ]; rw [h1]; module
  have hu_min_iff := isMinOn_dualUObj_iff_mem_subdiff hf A hrₖ uNext xBarₖ xNext lamₖ (by
    have hxBar_id : xBarₖ + rₖ⁻¹ • (uNext + Aᵀ.toEuclideanLin lamₖ) = -xNext := by
      dsimp only [xBarₖ, uNext]; rw [aa2ExtrapLam_def]
      simp only [map_add, map_smul, map_sub, smul_add, smul_neg]
      rw [smul_smul, inv_mul_cancel₀ hrₖ.ne', one_smul, hscale]; module
    have hmul_x : rₖ • (xBarₖ + rₖ⁻¹ • (uNext + Aᵀ.toEuclideanLin lamₖ)) = -(rₖ • xNext) := by
      rw [hxBar_id, smul_neg]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hrₖ.ne', one_smul] at hmul_x
    rw [show -(Aᵀ.toEuclideanLin lamₖ + rₖ • xBarₖ) - uNext =
      -(rₖ • xBarₖ + (uNext + Aᵀ.toEuclideanLin lamₖ)) by module, hmul_x, neg_neg])
  dsimp only at hu_min_iff
  rw [isProxAdmmDual22Step_def, isAa2Step_def,
    isMinOn_dualLamObj_iff A b (inv_pos.mpr hrₖ) hδₖ uNext xBarₖ lamₖ lamNext]
  have hgrad : b + A.toEuclideanLin xBarₖ +
      rₖ⁻¹ • A.toEuclideanLin (uNext + Aᵀ.toEuclideanLin lamNext) + δₖ • (lamNext - lamₖ) =
      (balmPrecond A rₖ⁻¹ δₖ).toEuclideanLin (lamNext - lamₖ) -
        (A.toEuclideanLin xNext - b) := by
    rw [← map_smul, add_assoc b, ← map_add, ← hxBar_eq]; dsimp only [xBarNext]
    rw [map_sub, map_neg, map_smul, show lamₖ - lamNext = -(lamNext - lamₖ) by abel,
      map_neg, map_neg, smul_neg, balmPrecond_toEuclideanLin_apply]; module
  rw [← hu_min_iff, hgrad, sub_eq_zero]
  exact ⟨fun ⟨hu, hlam, _⟩ ↦ ⟨hu, hlam⟩, fun ⟨hu, hlam⟩ ↦ ⟨hu, hlam, hxBar_eq⟩⟩

end AcceleratedDpBalm

end Papers.arxiv_2203_16271

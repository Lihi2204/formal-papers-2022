module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "Consistent
   approximations in composite optimization", arXiv:2201.05250,
   https://arxiv.org/abs/2201.05250, DOI: https://doi.org/10.1007/s10107-022-01909-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05250.ProximalAlgorithm

import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential
import PaperLib.Optimization.VariationalStability.InteriorConvergence
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Enhanced Proximal Composite Algorithm: Finite Inner-Loop Termination and Non-Vacuity

This module completes Section 4 of Johannes O. Royset, *Consistent approximations in composite
optimization* (`arXiv:2201.05250`, lines 684–757):

1. **Initial sublevel set and compactness**: `epcaSublevelSet`, equivalence with `compositeObj`
   sublevel sets, Step 1 projection membership, and compactness under boundedness.
2. **Step 2–3 backtracking termination**: uniform proximal threshold
   `exists_epca_step3_sufficient_decrease_thresh` and finite geometric backtracking
   `exists_epca_backtracking_step` preserving a positive step-size floor.
3. **Finite inner-loop termination and outer iterate existence**:
   `exists_finite_epca_inner_termination` and `exists_epcaOuterOutput_of_isBounded_sublevel`.
4. **Non-degenerate instantiation**: `exists_nontrivial_epca_cluster_point` in dimensions
   `n ≥ 1`, `m ≥ 1` on genuinely nonlinear `C²` quadratic approximations.

## Source correspondence

Read against `Royset_consistency_approx_rev.tex`:

- Section 4 (`\eqref{eqn:levelassumption}`, Step 1–5 inner termination, lines 694–724, 743–756):
  `epcaSublevelSet`, `epcaSublevelSet_eq_compositeObj_sublevel`,
  `nearestPointProj_mem_epcaSublevelSet`, `isCompact_epcaSublevelSet`,
  `exists_epca_step3_sufficient_decrease_thresh`, `exists_epca_backtracking_step`,
  `exists_finite_epca_inner_termination`, `exists_epcaOuterOutput_of_isBounded_sublevel`.
- Section 4 ( & `\eqref{eqn:levelassumption}`, lines 732–756):
  `exists_nontrivial_epca_cluster_point`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2201_05250

open Filter Set Topology VariationalAnalysis
open scoped NNReal Pointwise InnerProductSpace

/-! ### Initial Sublevel Set, Backtracking Threshold, and Finite Inner-Loop Termination -/

section InnerTermination

variable {n m : ℕ}

private lemma inGamma0_coe_of_convexOn' {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) : InGamma0 (fun z ↦ (g z : EReal)) := by
  simpa using inGamma0_coe_add_charIndicator hg.locallyLipschitz.continuous hg
    (mem_univ (0 : EuclideanSpace ℝ (Fin d))) isClosed_univ convex_univ

private lemma nonempty_innerLimitingSubdiff_of_convexOn {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (x : EuclideanSpace ℝ (Fin d)) :
    (innerLimitingSubdiff (fun y ↦ (g y : EReal)) x).Nonempty := by
  have hlip := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hg.locallyLipschitz x
  have hne := hlip.nonempty_clarkeGradSubdiff
  rwa [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hlip, convexHull_nonempty_iff] at hne

private lemma exists_lipschitz_and_subdiff_bound_of_convexOn {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ConvexOn ℝ Set.univ g) {R : ℝ} (hR : 0 ≤ R) :
    ∃ Lh : ℝ, 0 ≤ Lh ∧
      (∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          |g z₁ - g z₂| ≤ Lh * ‖z₁ - z₂‖) ∧
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ∀ ξ ∈ innerLimitingSubdiff (fun w ↦ (g w : EReal)) z, ‖ξ‖ ≤ Lh := by
  obtain ⟨zMax, _, hzMax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    (R + 3)).exists_isMaxOn ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    (continuous_abs.comp hg.locallyLipschitz.continuous).continuousOn
  let M : ℝ := max |g zMax| 0
  have hLip : LipschitzOnWith (2 * M / 1).toNNReal g (Metric.ball 0 (R + 3 - 1)) :=
    (hg.subset (subset_univ _) (convex_ball 0 (R + 3))).lipschitzOnWith_of_abs_le zero_lt_one
      fun a ha ↦ (hzMax (Metric.ball_subset_closedBall (Metric.mem_ball.2 ha))).trans
        (le_max_left _ 0)
  let Lh : ℝ := ((2 * M / 1).toNNReal : ℝ)
  have hsub_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) ⊆
      Metric.ball 0 (R + 3 - 1) := fun w hw ↦ by
    rw [Metric.mem_ball]; linarith [Metric.mem_closedBall.1 hw]
  have hlip_R1 : ∀ w₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      ∀ w₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
        |g w₁ - g w₂| ≤ Lh * ‖w₁ - w₂‖ := fun w₁ hw₁ w₂ hw₂ ↦ by
    simpa [Real.dist_eq, dist_eq_norm, Lh] using
      hLip.dist_le_mul w₁ (hsub_ball hw₁) w₂ (hsub_ball hw₂)
  have hR_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆
      Metric.closedBall 0 (R + 1) := Metric.closedBall_subset_closedBall (by linarith)
  refine ⟨Lh, NNReal.coe_nonneg _, fun z₁ hz₁ z₂ hz₂ ↦ hlip_R1 z₁ (hR_sub hz₁) z₂ (hR_sub hz₂),
    fun z hz ξ hξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ_ne
  · rw [norm_zero]; exact NNReal.coe_nonneg _
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ_ne
    let u : EuclideanSpace ℝ (Fin d) := ‖ξ‖⁻¹ • ξ
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hξ_pos.le), inv_mul_cancel₀ hξ_pos.ne']
    have hzu_mem : z + u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [norm_add_le z u, show ‖z‖ ≤ R by simpa [Metric.mem_closedBall] using hz]
    have hsub_in := ((mem_innerLimitingSubdiff_iff_of_inGamma0 (inGamma0_coe_of_convexOn' hg)).1
      hξ).2 (z + u)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, add_sub_cancel_left] at hsub_in
    have hin : ⟪ξ, u⟫_ℝ = ‖ξ‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
        mul_div_cancel_left₀ _ hξ_pos.ne']
    have hlip_zu := hlip_R1 (z + u) hzu_mem z (hR_sub hz)
    rw [add_sub_cancel_left, hu_norm, mul_one] at hlip_zu
    linarith [le_abs_self (g (z + u) - g z)]

private lemma exists_quadratic_linearization_bound_of_contDiff_two
    {Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 2 Fν) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖Fν y - epcaLinearizedMap Fν x y‖ ≤ (M₂ / 2) * ‖y - x‖ ^ 2 := by
  have hDF : ContDiff ℝ 1 (fderiv ℝ Fν) := hF.fderiv_right (by decide)
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
  obtain ⟨xMax, _, hxMax⟩ := (isCompact_closedBall 0 R).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR⟩
    (continuous_norm.comp (hDF.continuous_fderiv one_ne_zero)).continuousOn
  let M' : ℝ := ‖fderiv ℝ (fderiv ℝ Fν) xMax‖
  refine ⟨2 * M', by positivity, fun x hx y hy ↦ ?_⟩
  have hDF_lip : ∀ z ∈ B, ‖fderiv ℝ Fν z - fderiv ℝ Fν x‖ ≤ M' * ‖z - x‖ := fun z hz ↦
    (convex_closedBall 0 R).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hDF.differentiable one_ne_zero w) (fun _ hw ↦ hxMax hw) hx hz
  have hseg_bd : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ Fν z - fderiv ℝ Fν x‖ ≤ M' * ‖y - x‖ := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hzB : a • x + b • y ∈ B := (convex_closedBall 0 R) hx hy ha hb hab
    have hzx : a • x + b • y - x = b • (y - x) := by
      calc a • x + b • y - x = a • x + b • y - (a + b) • x := by rw [hab, one_smul]
        _ = b • (y - x) := by rw [add_smul, smul_sub]; abel
    have hnorm_le : ‖a • x + b • y - x‖ ≤ ‖y - x‖ := by
      rw [hzx, norm_smul, Real.norm_of_nonneg hb]; nlinarith [norm_nonneg (y - x)]
    exact (hDF_lip _ hzB).trans (mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _))
  have hrem := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun w _ ↦ (hF.of_le (by decide)).differentiable one_ne_zero w) hseg_bd
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [show Fν y - epcaLinearizedMap Fν x y = Fν y - Fν x - fderiv ℝ Fν x (y - x) by
    rw [epcaLinearizedMap_def]; abel]
  exact hrem.trans_eq (by ring)

/-- Initial EPCA sublevel set `{x ∈ Xν | hν (Fν x) ≤ hν (Fν xBar₀)}` on constraint set `Xν`. -/
def epcaSublevelSet (Xν : Set (EuclideanSpace ℝ (Fin n))) (hν : EuclideanSpace ℝ (Fin m) → ℝ)
    (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xBar₀ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Xν | hν (Fν x) ≤ hν (Fν xBar₀)}

/-- Definitional unfolding of `epcaSublevelSet`. -/
theorem epcaSublevelSet_def (Xν : Set (EuclideanSpace ℝ (Fin n)))
    (hν : EuclideanSpace ℝ (Fin m) → ℝ)
    (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xBar₀ : EuclideanSpace ℝ (Fin n)) :
    epcaSublevelSet Xν hν Fν xBar₀ = {x ∈ Xν | hν (Fν x) ≤ hν (Fν xBar₀)} := rfl

@[simp, grind =] theorem mem_epcaSublevelSet_iff {Xν : Set (EuclideanSpace ℝ (Fin n))}
    {hν : EuclideanSpace ℝ (Fin m) → ℝ}
    {Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xBar₀ x : EuclideanSpace ℝ (Fin n)} :
    x ∈ epcaSublevelSet Xν hν Fν xBar₀ ↔ x ∈ Xν ∧ hν (Fν x) ≤ hν (Fν xBar₀) := Iff.rfl

/-- Equivalence of `epcaSublevelSet` with the `EReal` sublevel set of `compositeObj`. -/
theorem epcaSublevelSet_eq_compositeObj_sublevel (Xν : Set (EuclideanSpace ℝ (Fin n)))
    (hν : EuclideanSpace ℝ (Fin m) → ℝ)
    (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xBar₀ : EuclideanSpace ℝ (Fin n)) :
    epcaSublevelSet Xν hν Fν xBar₀ =
      {x | compositeObj Xν (fun z ↦ (hν z : EReal)) Fν x ≤ (hν (Fν xBar₀) : EReal)} := by
  ext x; by_cases hx : x ∈ Xν <;> simp [hx]

/-- Step 1 projection feasibility: for nonempty closed convex `Xν`,
`Metric.nearestPointProj Xν xPrev` belongs to `Xν` and to its own `epcaSublevelSet`. -/
theorem nearestPointProj_mem_epcaSublevelSet {Xν : Set (EuclideanSpace ℝ (Fin n))}
    (hXν_ne : Xν.Nonempty) (hXν_cl : IsClosed Xν) (hXν_conv : Convex ℝ Xν)
    (hν : EuclideanSpace ℝ (Fin m) → ℝ)
    (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xPrev : EuclideanSpace ℝ (Fin n)) :
    Metric.nearestPointProj Xν xPrev ∈
      epcaSublevelSet Xν hν Fν (Metric.nearestPointProj Xν xPrev) := by
  refine ⟨Metric.nearestPointProj_mem_of_mem_unpSet ?_, le_rfl⟩
  rw [Metric.unpSet_eq_univ_of_isClosed_convex hXν_ne hXν_cl hXν_conv]; exact mem_univ xPrev

/-- Under closedness of `Xν`, convexity of `hν`, continuity of `Fν`, and boundedness of
`epcaSublevelSet Xν hν Fν xBar₀`, the sublevel set is compact. -/
theorem isCompact_epcaSublevelSet {Xν : Set (EuclideanSpace ℝ (Fin n))}
    {hν : EuclideanSpace ℝ (Fin m) → ℝ} {Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xBar₀ : EuclideanSpace ℝ (Fin n)} (hXν_cl : IsClosed Xν)
    (hhν_conv : ConvexOn ℝ Set.univ hν) (hFν_cont : Continuous Fν)
    (hbdd : Bornology.IsBounded (epcaSublevelSet Xν hν Fν xBar₀)) :
    IsCompact (epcaSublevelSet Xν hν Fν xBar₀) :=
  Metric.isCompact_of_isClosed_isBounded
    (hXν_cl.inter (isClosed_le (hhν_conv.locallyLipschitz.continuous.comp hFν_cont)
      continuous_const)) hbdd

/-- Uniform Step 3 sufficient-decrease threshold on a bounded sublevel set: there exists
`lamThresh ∈ Set.Ioc 0 lamBar` such that for every `xBar ∈ epcaSublevelSet Xν hν Fν xBar₀`, every
`lam ∈ Set.Ioc 0 lamThresh`, and any Step 2 minimizer `xStar ∈ Xν`, the Step 3 sufficient-decrease
inequality holds and `xStar` remains in `epcaSublevelSet Xν hν Fν xBar₀`. -/
theorem exists_epca_step3_sufficient_decrease_thresh
    {Xν : Set (EuclideanSpace ℝ (Fin n))} {hν : EuclideanSpace ℝ (Fin m) → ℝ}
    {Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xBar₀ : EuclideanSpace ℝ (Fin n)} {σ lamBar : ℝ}
    (hhν_conv : ConvexOn ℝ Set.univ hν) (hFν_c2 : ContDiff ℝ 2 Fν)
    (hσ : σ ∈ Set.Ioo 0 1) (hlamBar : 0 < lamBar)
    (hL₀_bdd : Bornology.IsBounded (epcaSublevelSet Xν hν Fν xBar₀)) :
    ∃ lamThresh ∈ Set.Ioc 0 lamBar,
      ∀ xBar ∈ epcaSublevelSet Xν hν Fν xBar₀, ∀ lam ∈ Set.Ioc 0 lamThresh,
        ∀ xStar ∈ Xν, IsMinOn (epcaSubproblemObj hν Fν xBar lam) Xν xStar →
          σ * (hν (Fν xBar) - hν (epcaLinearizedMap Fν xBar xStar)) ≤
            hν (Fν xBar) - hν (Fν xStar) ∧
          xStar ∈ epcaSublevelSet Xν hν Fν xBar₀ := by
  obtain ⟨R₀_raw, hR₀_sub⟩ := hL₀_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R₀ : ℝ := max R₀_raw 0
  let B₀ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R₀
  have hL₀_B₀ : epcaSublevelSet Xν hν Fν xBar₀ ⊆ B₀ :=
    hR₀_sub.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hB₀_ne : B₀.Nonempty := ⟨0, Metric.mem_closedBall_self (le_max_right _ _)⟩
  obtain ⟨uF₀, _, huF₀⟩ := (isCompact_closedBall 0 R₀).exists_isMaxOn hB₀_ne
    (continuous_norm.comp hFν_c2.continuous).continuousOn
  obtain ⟨uDF₀, _, huDF₀⟩ := (isCompact_closedBall 0 R₀).exists_isMaxOn hB₀_ne
    (continuous_norm.comp (hFν_c2.continuous_fderiv (by decide))).continuousOn
  let RF₀ : ℝ := ‖Fν uF₀‖
  let M₁ : ℝ := ‖fderiv ℝ Fν uDF₀‖
  obtain ⟨Lh₀, hLh₀_nn, _, hsub_bd₀⟩ :=
    exists_lipschitz_and_subdiff_bound_of_convexOn hhν_conv (norm_nonneg (Fν uF₀))
  let C₁ : ℝ := 2 * Lh₀ * M₁ + 1
  have hC₁_pos : 0 < C₁ := by dsimp [C₁, M₁]; positivity
  let R₁ : ℝ := R₀ + C₁ * lamBar
  have hR₁_nn : 0 ≤ R₁ := by positivity
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R₁
  obtain ⟨M₂, hM₂_nn, hquad⟩ := exists_quadratic_linearization_bound_of_contDiff_two hFν_c2 hR₁_nn
  obtain ⟨uF₁, _, huF₁⟩ := (isCompact_closedBall 0 R₁).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR₁_nn⟩ (continuous_norm.comp hFν_c2.continuous).continuousOn
  let Rz : ℝ := max ‖Fν uF₁‖ (RF₀ + M₁ * (C₁ * lamBar))
  obtain ⟨Lh, hLh_nn, hlip_Rz, _⟩ :=
    exists_lipschitz_and_subdiff_bound_of_convexOn hhν_conv
      ((norm_nonneg _).trans (le_max_left _ _) : 0 ≤ Rz)
  let lamThresh : ℝ := min lamBar ((1 - σ) / (Lh * M₂ + 1))
  have h1σ : 0 < 1 - σ := sub_pos.2 hσ.2
  refine ⟨lamThresh, ⟨lt_min hlamBar (div_pos h1σ (by positivity)), min_le_left _ _⟩,
    fun xBar hxBar lam ⟨hlam_pos, hlam_le⟩ xStar hxStar hmin ↦ ?_⟩
  have hxBar_B₀ : xBar ∈ B₀ := hL₀_B₀ hxBar
  have hlam_bar : lam ≤ lamBar := hlam_le.trans (min_le_left _ _)
  have hlin_lb : (1 / (2 * lam)) * ‖xStar - xBar‖ ^ 2 ≤
      hν (Fν xBar) - hν (epcaLinearizedMap Fν xBar xStar) := by
    linarith [epcaSubproblemObj_le_of_isMinOn hxBar.1 hmin]
  have hstep_bd : ‖xStar - xBar‖ ≤ C₁ * lam := by
    obtain ⟨g, hg⟩ := nonempty_innerLimitingSubdiff_of_convexOn hhν_conv (Fν xBar)
    have hFx_mem : Fν xBar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) RF₀ := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact huF₀ hxBar_B₀
    have hg_in := ((mem_innerLimitingSubdiff_iff_of_inGamma0 (inGamma0_coe_of_convexOn'
      hhν_conv)).1 hg).2 (epcaLinearizedMap Fν xBar xStar)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff,
      show epcaLinearizedMap Fν xBar xStar - Fν xBar = fderiv ℝ Fν xBar (xStar - xBar) by
        simp [epcaLinearizedMap_def]] at hg_in
    have hcs : -⟪g, fderiv ℝ Fν xBar (xStar - xBar)⟫_ℝ ≤ (Lh₀ * M₁) * ‖xStar - xBar‖ := by
      have h1 := abs_real_inner_le_norm g (fderiv ℝ Fν xBar (xStar - xBar))
      have h2 : ‖fderiv ℝ Fν xBar (xStar - xBar)‖ ≤ M₁ * ‖xStar - xBar‖ :=
        ((fderiv ℝ Fν xBar).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (huDF₀ hxBar_B₀) (norm_nonneg _))
      linarith [(abs_le.1 h1).1,
        mul_le_mul (hsub_bd₀ (Fν xBar) hFx_mem g hg) h2 (norm_nonneg _) hLh₀_nn]
    have hsq_le : (1 / (2 * lam)) * ‖xStar - xBar‖ ^ 2 ≤ (Lh₀ * M₁) * ‖xStar - xBar‖ := by linarith
    rcases eq_or_lt_of_le (norm_nonneg (xStar - xBar)) with h0 | hpos
    · rw [← h0]; positivity
    · have hdiv1 : (1 / (2 * lam)) * ‖xStar - xBar‖ ≤ Lh₀ * M₁ :=
        le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hsq_le) hpos
      have h2l : 0 < 2 * lam := by positivity
      have h' := mul_le_mul_of_nonneg_left hdiv1 h2l.le
      field_simp [h2l.ne'] at h'
      dsimp [C₁]; linarith
  have hxBar_B₁ : xBar ∈ B₁ :=
    Metric.closedBall_subset_closedBall (by dsimp [R₁]; linarith [mul_nonneg hC₁_pos.le hlamBar.le])
      hxBar_B₀
  have hxStar_B₁ : xStar ∈ B₁ := by
    rw [Metric.mem_closedBall, dist_zero_right, show xStar = xBar + (xStar - xBar) by abel]
    linarith [norm_add_le xBar (xStar - xBar),
      show ‖xBar‖ ≤ R₀ by simpa [B₀, Metric.mem_closedBall] using hxBar_B₀,
      hstep_bd.trans (mul_le_mul_of_nonneg_left hlam_bar hC₁_pos.le)]
  have hFxStar_Rz : Fν xStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) Rz := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (huF₁ hxStar_B₁).trans (le_max_left _ _)
  have hlin_Rz : epcaLinearizedMap Fν xBar xStar ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) Rz := by
    rw [Metric.mem_closedBall, dist_zero_right, epcaLinearizedMap_def]
    have h2 : ‖fderiv ℝ Fν xBar (xStar - xBar)‖ ≤ M₁ * (C₁ * lamBar) :=
      ((fderiv ℝ Fν xBar).le_opNorm _).trans (mul_le_mul (huDF₀ hxBar_B₀)
        (hstep_bd.trans (mul_le_mul_of_nonneg_left hlam_bar hC₁_pos.le))
        (norm_nonneg _) (norm_nonneg _))
    exact (norm_add_le _ _).trans ((add_le_add (huF₀ hxBar_B₀) h2).trans (le_max_right _ _))
  have hcoef : Lh * M₂ / 2 ≤ (1 - σ) / (2 * lam) := by
    have hl2 : lam * (Lh * M₂ + 1) ≤ 1 - σ :=
      (le_div_iff₀ (by positivity)).1 (hlam_le.trans (min_le_right _ _))
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have herr_le_gap : hν (Fν xStar) - hν (epcaLinearizedMap Fν xBar xStar) ≤
      (1 - σ) * (hν (Fν xBar) - hν (epcaLinearizedMap Fν xBar xStar)) :=
    calc hν (Fν xStar) - hν (epcaLinearizedMap Fν xBar xStar)
        ≤ |hν (Fν xStar) - hν (epcaLinearizedMap Fν xBar xStar)| := le_abs_self _
      _ ≤ Lh * ‖Fν xStar - epcaLinearizedMap Fν xBar xStar‖ :=
          hlip_Rz (Fν xStar) hFxStar_Rz _ hlin_Rz
      _ ≤ Lh * ((M₂ / 2) * ‖xStar - xBar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hquad xBar hxBar_B₁ xStar hxStar_B₁) hLh_nn
      _ = (Lh * M₂ / 2) * ‖xStar - xBar‖ ^ 2 := by ring
      _ ≤ ((1 - σ) / (2 * lam)) * ‖xStar - xBar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ = (1 - σ) * ((1 / (2 * lam)) * ‖xStar - xBar‖ ^ 2) := by ring
      _ ≤ (1 - σ) * (hν (Fν xBar) - hν (epcaLinearizedMap Fν xBar xStar)) :=
          mul_le_mul_of_nonneg_left hlin_lb h1σ.le
  have hlin_nn : 0 ≤ hν (Fν xBar) - hν (epcaLinearizedMap Fν xBar xStar) :=
    (by positivity : 0 ≤ (1 / (2 * lam)) * ‖xStar - xBar‖ ^ 2).trans hlin_lb
  exact ⟨by linarith, hxStar, by linarith [hxBar.2, mul_nonneg hσ.1.le hlin_nn]⟩

/-- Finite Step 2–3 geometric backtracking termination: for `1 < τ` and `lam₀ ∈ Set.Ioc 0 lamBar`,
there exists a uniform step-size floor `lamMin > 0` such that from any `xBar` in the bounded
sublevel set and any `lam ∈ Set.Icc lamMin lamBar`, dividing `lam` finitely many times by `τ`
produces `lamAcc = lam / τ ^ j ∈ Set.Icc lamMin lamBar` whose updated step size
`min (τ * lamAcc) lamBar` stays in `Set.Icc lamMin lamBar` and whose Step 2 minimizer satisfies the
Step 3 sufficient-decrease condition inside `epcaSublevelSet`. -/
theorem exists_epca_backtracking_step
    {Xν : Set (EuclideanSpace ℝ (Fin n))} {hν : EuclideanSpace ℝ (Fin m) → ℝ}
    {Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xBar₀ : EuclideanSpace ℝ (Fin n)} {τ σ lamBar lam₀ : ℝ}
    (hXν_ne : Xν.Nonempty) (hXν_cl : IsClosed Xν) (hXν_conv : Convex ℝ Xν)
    (hhν_conv : ConvexOn ℝ Set.univ hν) (hFν_c2 : ContDiff ℝ 2 Fν)
    (hτ : 1 < τ) (hσ : σ ∈ Set.Ioo 0 1) (hlamBar : 0 < lamBar)
    (hlam₀ : lam₀ ∈ Set.Ioc 0 lamBar)
    (hL₀_bdd : Bornology.IsBounded (epcaSublevelSet Xν hν Fν xBar₀)) :
    ∃ lamMin ∈ Set.Ioc 0 lam₀,
      ∀ xBar ∈ epcaSublevelSet Xν hν Fν xBar₀, ∀ lam ∈ Set.Icc lamMin lamBar,
        ∃ (j : ℕ) (xStar : EuclideanSpace ℝ (Fin n)),
          lam / τ ^ j ∈ Set.Icc lamMin lamBar ∧
          min (τ * (lam / τ ^ j)) lamBar ∈ Set.Icc lamMin lamBar ∧
          xStar ∈ epcaSublevelSet Xν hν Fν xBar₀ ∧
          IsMinOn (epcaSubproblemObj hν Fν xBar (lam / τ ^ j)) Xν xStar ∧
          σ * (hν (Fν xBar) - hν (epcaLinearizedMap Fν xBar xStar)) ≤
            hν (Fν xBar) - hν (Fν xStar) := by
  classical
  obtain ⟨lamThresh, ⟨hlt_pos, hlt_le⟩, hthresh⟩ :=
    exists_epca_step3_sufficient_decrease_thresh hhν_conv hFν_c2 hσ hlamBar hL₀_bdd
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  let lamMin : ℝ := min lam₀ (lamThresh / τ)
  have hmin_pos : 0 < lamMin := lt_min hlam₀.1 (div_pos hlt_pos hτ_pos)
  refine ⟨lamMin, ⟨hmin_pos, min_le_left _ _⟩, fun xBar hxBar lam ⟨hlam_ge, hlam_le⟩ ↦ ?_⟩
  have hlam_pos : 0 < lam := hmin_pos.trans_le hlam_ge
  have hex_j : ∃ J : ℕ, lam / τ ^ J ≤ lamThresh := by
    have hpow0 : Tendsto (fun J : ℕ ↦ lam * (1 / τ) ^ J) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (div_lt_one hτ_pos |>.2 hτ)).const_mul lam
    obtain ⟨J, hJ⟩ := (hpow0.eventually (Iio_mem_nhds hlt_pos)).exists
    refine ⟨J, (le_of_eq ?_).trans hJ.le⟩
    rw [one_div, inv_pow, div_eq_mul_inv]
  let j : ℕ := Nat.find hex_j
  have hj_le : lam / τ ^ j ≤ lamThresh := Nat.find_spec hex_j
  let lamAcc : ℝ := lam / τ ^ j
  have hacc_pos : 0 < lamAcc := div_pos hlam_pos (pow_pos hτ_pos j)
  have hacc_ge : lamMin ≤ lamAcc := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
    · simpa [lamAcc, hj0] using hlam_ge
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
      have hgt : lamThresh < lam / τ ^ k :=
        not_le.1 (Nat.find_min hex_j (by omega : k < j))
      have hdiv_gt : lamThresh / τ < lamAcc := by
        dsimp [lamAcc]; rw [hk, pow_succ, ← div_div]; exact div_lt_div_of_pos_right hgt hτ_pos
      exact (min_le_right _ _).trans hdiv_gt.le
  have hacc_bar : lamAcc ≤ lamBar := hj_le.trans hlt_le
  have hnext_ge : lamMin ≤ min (τ * lamAcc) lamBar :=
    le_min (hacc_ge.trans (by nlinarith)) ((min_le_left _ _).trans hlam₀.2)
  obtain ⟨xStar, ⟨hxStar_X, hmin_star⟩, _⟩ :=
    existsUnique_epcaSubproblemObj_isMinOn hXν_ne hXν_cl hXν_conv hhν_conv Fν xBar hacc_pos
  obtain ⟨hsuff, hxStar_L₀⟩ :=
    hthresh xBar hxBar lamAcc ⟨hacc_pos, hj_le⟩ xStar hxStar_X hmin_star
  exact ⟨j, xStar, ⟨hacc_ge, hacc_bar⟩, ⟨hnext_ge, min_le_right _ _⟩, hxStar_L₀, hmin_star, hsuff⟩

/-- Finite inner-loop termination of EPCA in Step 4 or Step 5 under bounded initial sublevel set:
for any sequence `(xBar k, lam k, yBar k)` starting at `xBar 0 = Metric.nearestPointProj Xν xPrev`
with `lam k ∈ Set.Icc lamMin lamBar` (`0 < lamMin`), Step 2 minimizers `xBar (k + 1) ∈ Xν`,
accepted Step 3 sufficient decrease, and subgradients `yBar k ∈ ∂hν(z̄^{k+1})`, there exists a
finite inner index `kStar : ℕ` at which `max ‖ū^{kStar+1}‖ ‖w̄^{kStar+1}‖ ≤ δν` (and hence either
Step 4 or Step 5 termination triggers). -/
theorem exists_finite_epca_inner_termination
    {Xν : Set (EuclideanSpace ℝ (Fin n))} {hν : EuclideanSpace ℝ (Fin m) → ℝ}
    {Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xPrev : EuclideanSpace ℝ (Fin n)} {σ lamMin lamBar δν : ℝ}
    (hXν_ne : Xν.Nonempty) (hXν_cl : IsClosed Xν) (hXν_conv : Convex ℝ Xν)
    (hhν_conv : ConvexOn ℝ Set.univ hν) (hFν_c2 : ContDiff ℝ 2 Fν)
    (hσ : σ ∈ Set.Ioo 0 1) (hlamMin : 0 < lamMin) (hδν : 0 < δν)
    (hL₀_bdd : Bornology.IsBounded
      (epcaSublevelSet Xν hν Fν (Metric.nearestPointProj Xν xPrev)))
    {xBar : ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → ℝ}
    {yBar : ℕ → EuclideanSpace ℝ (Fin m)}
    (hx0 : xBar 0 = Metric.nearestPointProj Xν xPrev)
    (hlam : ∀ k, lam k ∈ Set.Icc lamMin lamBar)
    (hx_mem : ∀ k, xBar (k + 1) ∈ Xν)
    (hx_min : ∀ k, IsMinOn (epcaSubproblemObj hν Fν (xBar k) (lam k)) Xν (xBar (k + 1)))
    (hstep3 : ∀ k, σ * (hν (Fν (xBar k)) - hν (epcaLinearizedMap Fν (xBar k) (xBar (k + 1)))) ≤
      hν (Fν (xBar k)) - hν (Fν (xBar (k + 1))))
    (hy_sub : ∀ k, yBar k ∈ innerLimitingSubdiff (fun z ↦ (hν z : EReal))
      (epcaLinearizedMap Fν (xBar k) (xBar (k + 1)))) :
    ∃ kStar : ℕ,
      max ‖epcaStep5PrimalRes Fν (xBar kStar) (xBar (kStar + 1))‖
        ‖epcaStep5DualRes Fν (xBar kStar) (xBar (kStar + 1)) (yBar kStar) (lam kStar)‖ ≤ δν ∧
      (xBar (kStar + 1) = xBar kStar ∨
        max ‖epcaStep5PrimalRes Fν (xBar kStar) (xBar (kStar + 1))‖
          ‖epcaStep5DualRes Fν (xBar kStar) (xBar (kStar + 1)) (yBar kStar) (lam kStar)‖ ≤ δν) := by
  let xBar₀ := Metric.nearestPointProj Xν xPrev
  let L₀ := epcaSublevelSet Xν hν Fν xBar₀
  have hσ_pos : 0 < σ := hσ.1
  have hlamBar_pos : 0 < lamBar := hlamMin.trans_le ((hlam 0).1.trans (hlam 0).2)
  have hx0_L₀ : xBar 0 ∈ L₀ := hx0 ▸
    nearestPointProj_mem_epcaSublevelSet hXν_ne hXν_cl hXν_conv hν Fν xPrev
  have hx_X : ∀ k, xBar k ∈ Xν := fun k ↦ Nat.casesOn k hx0_L₀.1 hx_mem
  have hstep_decr : ∀ k, (σ / (2 * lamBar)) * ‖xBar (k + 1) - xBar k‖ ^ 2 ≤
      hν (Fν (xBar k)) - hν (Fν (xBar (k + 1))) := fun k ↦ by
    have hlin : (1 / (2 * lam k)) * ‖xBar (k + 1) - xBar k‖ ^ 2 ≤
        hν (Fν (xBar k)) - hν (epcaLinearizedMap Fν (xBar k) (xBar (k + 1))) := by
      linarith [epcaSubproblemObj_le_of_isMinOn (hx_X k) (hx_min k)]
    have hlk_pos : 0 < lam k := hlamMin.trans_le (hlam k).1
    have h1 : 1 / (2 * lamBar) ≤ 1 / (2 * lam k) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [(hlam k).2])
    calc (σ / (2 * lamBar)) * ‖xBar (k + 1) - xBar k‖ ^ 2
        = σ * ((1 / (2 * lamBar)) * ‖xBar (k + 1) - xBar k‖ ^ 2) := by ring
      _ ≤ σ * ((1 / (2 * lam k)) * ‖xBar (k + 1) - xBar k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) hσ_pos.le
      _ ≤ σ * (hν (Fν (xBar k)) - hν (epcaLinearizedMap Fν (xBar k) (xBar (k + 1)))) :=
          mul_le_mul_of_nonneg_left hlin hσ_pos.le
      _ ≤ hν (Fν (xBar k)) - hν (Fν (xBar (k + 1))) := hstep3 k
  have hx_L₀ : ∀ k, xBar k ∈ L₀ := fun k ↦ by
    induction k with
    | zero => exact hx0_L₀
    | succ j ih =>
      exact ⟨hx_mem j, by linarith [ih.2, hstep_decr j,
        show 0 ≤ (σ / (2 * lamBar)) * ‖xBar (j + 1) - xBar j‖ ^ 2 by positivity]⟩
  have hL₀_cpt : IsCompact L₀ :=
    isCompact_epcaSublevelSet hXν_cl hhν_conv hFν_c2.continuous hL₀_bdd
  obtain ⟨xMin, _, hxMin⟩ := hL₀_cpt.exists_isMinOn ⟨xBar 0, hx0_L₀⟩
    (hhν_conv.locallyLipschitz.continuous.comp hFν_c2.continuous).continuousOn
  let valSeq : ℕ → ℝ := fun k ↦ hν (Fν (xBar k))
  have hanti : Antitone valSeq := antitone_nat_of_succ_le fun k ↦ by
    dsimp [valSeq]; linarith [hstep_decr k,
      show 0 ≤ (σ / (2 * lamBar)) * ‖xBar (k + 1) - xBar k‖ ^ 2 by positivity]
  have hval_lim : Tendsto valSeq atTop (𝓝 (⨅ k, valSeq k)) :=
    tendsto_atTop_ciInf hanti ⟨hν (Fν xMin), by rintro _ ⟨k, rfl⟩; exact hxMin (hx_L₀ k)⟩
  have hdiff_val0 : Tendsto (fun k ↦ valSeq k - valSeq (k + 1)) atTop (𝓝 0) := by
    simpa [sub_self] using hval_lim.sub (hval_lim.comp (tendsto_add_atTop_nat 1))
  have hsq_lim : Tendsto (fun k ↦ ‖xBar (k + 1) - xBar k‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa [mul_zero] using hdiff_val0.const_mul ((2 * lamBar) / σ))
    have hmul := mul_le_mul_of_nonneg_left (hstep_decr k) (by positivity : 0 ≤ (2 * lamBar) / σ)
    have hcancel : ((2 * lamBar) / σ) * (σ / (2 * lamBar)) = 1 := by
      field_simp [hσ_pos.ne', hlamBar_pos.ne']
    dsimp [valSeq]; nlinarith
  have hnorm_diff0 : Tendsto (fun k ↦ ‖xBar (k + 1) - xBar k‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hstep_vec0 : Tendsto (fun k ↦ xBar (k + 1) - xBar k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hnorm_diff0
  have hscaled_step0 : Tendsto (fun k ↦ (1 / lam k) • (xBar (k + 1) - xBar k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by rw [← mul_zero (1 / lamMin)]; exact hnorm_diff0.const_mul (1 / lamMin)))
    have hlk_pos : 0 < lam k := hlamMin.trans_le (hlam k).1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hlamMin (hlam k).1) (norm_nonneg _)
  obtain ⟨xLim, _, φ, hφ, hx_sub_lim⟩ := hL₀_cpt.tendsto_subseq hx_L₀
  have hx_next_lim : Tendsto (fun j ↦ xBar (φ j + 1)) atTop (𝓝 xLim) := by
    simpa [add_zero] using
      (hx_sub_lim.add (hstep_vec0.comp hφ.tendsto_atTop)).congr fun j ↦ by simp
  let zBar : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ epcaLinearizedMap Fν (xBar k) (xBar (k + 1))
  have hDF_cont : Continuous (fderiv ℝ Fν) := hFν_c2.continuous_fderiv (by decide)
  have hz_lim : Tendsto (fun j ↦ zBar (φ j)) atTop (𝓝 (Fν xLim)) := by
    have h1 : Tendsto (fun j ↦ Fν (xBar (φ j))) atTop (𝓝 (Fν xLim)) :=
      (hFν_c2.continuous.tendsto xLim).comp hx_sub_lim
    have h2 : Tendsto (fun j ↦ (fderiv ℝ Fν (xBar (φ j))) (xBar (φ j + 1) - xBar (φ j)))
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun _ ↦ ContinuousLinearMap.le_opNorm _ _) <| by
          simpa [mul_zero] using ((continuous_norm.tendsto _).comp
            ((hDF_cont.tendsto xLim).comp hx_sub_lim)).mul (hnorm_diff0.comp hφ.tendsto_atTop)
    simpa [zBar, epcaLinearizedMap_def, add_zero] using h1.add h2
  have hu_lim : Tendsto (fun j ↦ epcaStep5PrimalRes Fν (xBar (φ j)) (xBar (φ j + 1)))
      atTop (𝓝 0) := by
    simpa [epcaStep5PrimalRes_def, zBar, sub_self] using
      ((hFν_c2.continuous.tendsto xLim).comp hx_next_lim).sub hz_lim
  have hh_g0 : InGamma0 (fun z ↦ (hν z : EReal)) := inGamma0_coe_of_convexOn' hhν_conv
  have hy_bdd : Bornology.IsBounded (Set.range fun j ↦ yBar (φ j)) :=
    hh_g0.lowerSemicontinuous.tendstoGamma_const
      |>.isBounded_range_innerLimitingSubdiff_of_mem_interior
        (fun _ _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _)
        (fun _ ↦ hh_g0.convex_epigraph) (by simp [EReal.coe_lt_top]) hz_lim
        (Eventually.of_forall fun j ↦ hy_sub (φ j))
  obtain ⟨By, hBy⟩ := hy_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  let By' : ℝ := max By 0
  have hDF_diff0 : Tendsto (fun j ↦ ‖fderiv ℝ Fν (xBar (φ j + 1)) - fderiv ℝ Fν (xBar (φ j))‖)
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.1 <| by
    simpa [sub_self] using
      ((hDF_cont.tendsto xLim).comp hx_next_lim).sub ((hDF_cont.tendsto xLim).comp hx_sub_lim)
  have hadj_diff0 : Tendsto (fun j ↦ ContinuousLinearMap.adjoint
      (fderiv ℝ Fν (xBar (φ j + 1)) - fderiv ℝ Fν (xBar (φ j))) (yBar (φ j))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (by simpa [zero_mul] using hDF_diff0.mul_const By'))
    have hy_norm : ‖yBar (φ j)‖ ≤ By' :=
      (dist_zero_right (yBar (φ j)) ▸ Metric.mem_closedBall.1 (hBy ⟨j, rfl⟩)).trans
        (le_max_left _ 0)
    calc ‖ContinuousLinearMap.adjoint
            (fderiv ℝ Fν (xBar (φ j + 1)) - fderiv ℝ Fν (xBar (φ j))) (yBar (φ j))‖
        ≤ ‖ContinuousLinearMap.adjoint
            (fderiv ℝ Fν (xBar (φ j + 1)) - fderiv ℝ Fν (xBar (φ j)))‖ * ‖yBar (φ j)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ Fν (xBar (φ j + 1)) - fderiv ℝ Fν (xBar (φ j))‖ * ‖yBar (φ j)‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖fderiv ℝ Fν (xBar (φ j + 1)) - fderiv ℝ Fν (xBar (φ j))‖ * By' :=
          mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)
  have hw_lim : Tendsto (fun j ↦ epcaStep5DualRes Fν (xBar (φ j)) (xBar (φ j + 1))
      (yBar (φ j)) (lam (φ j))) atTop (𝓝 0) := by
    simpa [epcaStep5DualRes_def, sub_zero] using
      hadj_diff0.sub (hscaled_step0.comp hφ.tendsto_atTop)
  have hmax_lim : Tendsto (fun j ↦ max
      ‖epcaStep5PrimalRes Fν (xBar (φ j)) (xBar (φ j + 1))‖
      ‖epcaStep5DualRes Fν (xBar (φ j)) (xBar (φ j + 1)) (yBar (φ j)) (lam (φ j))‖)
      atTop (𝓝 0) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hu_lim).max
      (tendsto_zero_iff_norm_tendsto_zero.1 hw_lim)
  obtain ⟨j₀, hj₀⟩ := (hmax_lim.eventually (Iio_mem_nhds hδν)).exists
  exact ⟨φ j₀, hj₀.le, Or.inr hj₀.le⟩

/-- Unconditional outer-iterate existence under bounded initial sublevel set: starting from Step 1
projection `Metric.nearestPointProj Xν xPrev` and `lam₀ ∈ Set.Ioc 0 lamBar` with `1 < τ`,
`σ ∈ Set.Ioo 0 1`, and `0 < δν`, finitely many adaptive inner EPCA steps produce a triple
`(xν, yν, zν)` satisfying `IsEpcaOuterOutput Xν hν Fν δν (xν, yν, zν)`. -/
theorem exists_epcaOuterOutput_of_isBounded_sublevel
    {Xν : Set (EuclideanSpace ℝ (Fin n))} {hν : EuclideanSpace ℝ (Fin m) → ℝ}
    {Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xPrev : EuclideanSpace ℝ (Fin n)} {τ σ lamBar lam₀ δν : ℝ}
    (hXν_ne : Xν.Nonempty) (hXν_cl : IsClosed Xν) (hXν_conv : Convex ℝ Xν)
    (hhν_conv : ConvexOn ℝ Set.univ hν) (hFν_c2 : ContDiff ℝ 2 Fν)
    (hτ : 1 < τ) (hσ : σ ∈ Set.Ioo 0 1) (hlamBar : 0 < lamBar)
    (hlam₀ : lam₀ ∈ Set.Ioc 0 lamBar) (hδν : 0 < δν)
    (hL₀_bdd : Bornology.IsBounded
      (epcaSublevelSet Xν hν Fν (Metric.nearestPointProj Xν xPrev))) :
    ∃ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
      IsEpcaOuterOutput Xν hν Fν δν p := by
  let xBar₀ := Metric.nearestPointProj Xν xPrev
  let L₀ := epcaSublevelSet Xν hν Fν xBar₀
  obtain ⟨lamMin, ⟨hmin_pos, hmin_le₀⟩, hbt⟩ :=
    exists_epca_backtracking_step hXν_ne hXν_cl hXν_conv hhν_conv hFν_c2 hτ hσ hlamBar hlam₀ hL₀_bdd
  let State := {p : EuclideanSpace ℝ (Fin n) × ℝ // p.1 ∈ L₀ ∧ p.2 ∈ Set.Icc lamMin lamBar}
  have hs₀ : xBar₀ ∈ L₀ ∧ lam₀ ∈ Set.Icc lamMin lamBar :=
    ⟨nearestPointProj_mem_epcaSublevelSet hXν_ne hXν_cl hXν_conv hν Fν xPrev, hmin_le₀, hlam₀.2⟩
  let stepFn : State → State := fun s ↦
    let hex := hbt s.1.1 s.2.1 s.1.2 s.2.2
    let hspec := Classical.choose_spec (Classical.choose_spec hex)
    ⟨(Classical.choose (Classical.choose_spec hex),
      min (τ * (s.1.2 / τ ^ Classical.choose hex)) lamBar), hspec.2.2.1, hspec.2.1⟩
  let stateSeq : ℕ → State := fun k ↦ Nat.rec ⟨(xBar₀, lam₀), hs₀⟩ (fun _ s ↦ stepFn s) k
  let xBar : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (stateSeq k).1.1
  let lamAcc : ℕ → ℝ := fun k ↦
    (stateSeq k).1.2 / τ ^ Classical.choose (hbt (stateSeq k).1.1 (stateSeq k).2.1
      (stateSeq k).1.2 (stateSeq k).2.2)
  have hstep_props : ∀ k, lamAcc k ∈ Set.Icc lamMin lamBar ∧ xBar (k + 1) ∈ L₀ ∧
      IsMinOn (epcaSubproblemObj hν Fν (xBar k) (lamAcc k)) Xν (xBar (k + 1)) ∧
      σ * (hν (Fν (xBar k)) - hν (epcaLinearizedMap Fν (xBar k) (xBar (k + 1)))) ≤
        hν (Fν (xBar k)) - hν (Fν (xBar (k + 1))) := fun k ↦ by
    let hspec := Classical.choose_spec (Classical.choose_spec
      (hbt (stateSeq k).1.1 (stateSeq k).2.1 (stateSeq k).1.2 (stateSeq k).2.2))
    exact ⟨hspec.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩
  choose yBar hy_sub hy_cone using fun k ↦
    exists_subdiff_and_normalCone_of_isMinOn_epcaSubproblemObj hXν_ne hXν_cl hXν_conv hhν_conv
      Fν (xBar k) (lamAcc k) (hstep_props k).2.1.1 (hstep_props k).2.2.1
  obtain ⟨kStar, hres, _⟩ := exists_finite_epca_inner_termination hXν_ne hXν_cl hXν_conv hhν_conv
    hFν_c2 hσ hmin_pos hδν hL₀_bdd (xBar := xBar) (lam := lamAcc) (yBar := yBar) rfl
    (fun k ↦ (hstep_props k).1) (fun k ↦ (hstep_props k).2.1.1) (fun k ↦ (hstep_props k).2.2.1)
    (fun k ↦ (hstep_props k).2.2.2) hy_sub
  refine ⟨(xBar (kStar + 1), yBar kStar, epcaLinearizedMap Fν (xBar kStar) (xBar (kStar + 1))),
    Or.inr ⟨xBar kStar, lamAcc kStar, (stateSeq kStar).2.1.1,
      hmin_pos.trans_le (hstep_props kStar).1.1, (hstep_props kStar).2.1.1, rfl, hy_sub kStar,
      (hy_cone kStar).1,
      by simpa [epcaStep5PrimalRes_def, epcaStep5DualRes_def] using hres⟩⟩

/-! ### Non-Degenerate Intended-Domain Instantiation -/

/-- Concrete non-degenerate intended-domain instantiation (`n ≥ 1`, `m ≥ 1`) for outer EPCA
convergence and bounded-sublevel termination: varying closed Euclidean balls `XSeq ν ≠ X`, varying
convex quadratic outer functions `hSeqReal ν`, genuinely nonlinear `C²` quadratic inner mappings
`FSeq ν ≠ F`, bounded sublevel sets, and nonconstant iterates `xSeq ν ≠ 0` satisfy all hypotheses
and conclusions of `epca_cluster_point_compositeOptMap_and_le_liminf`. -/
theorem exists_nontrivial_epca_cluster_point (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ (XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))) (X : Set (EuclideanSpace ℝ (Fin n)))
      (hSeqReal : ℕ → EuclideanSpace ℝ (Fin m) → ℝ) (h : EuclideanSpace ℝ (Fin m) → EReal)
      (FSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (δSeq : ℕ → ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
      (ySeq zSeq : ℕ → EuclideanSpace ℝ (Fin m))
      (x₀ x₁ : EuclideanSpace ℝ (Fin n)),
      F x₀ ≠ F x₁ ∧ (∀ ν, XSeq ν ≠ X) ∧ (∀ ν, FSeq ν ≠ F) ∧ (∀ ν, xSeq ν ≠ 0) ∧
      (∀ ν xPrev, Bornology.IsBounded
        (epcaSublevelSet (XSeq ν) (hSeqReal ν) (FSeq ν)
          (Metric.nearestPointProj (XSeq ν) xPrev))) ∧
      TopologicalSpace.TendstoPK XSeq X ∧
      (∀ ν, (XSeq ν).Nonempty ∧ IsClosed (XSeq ν) ∧ Convex ℝ (XSeq ν)) ∧
      IsCompositeProblem X h F ∧ Convex ℝ X ∧
      (∀ ν, ConvexOn ℝ Set.univ (hSeqReal ν)) ∧
      TauCeti.TendstoGamma (fun ν z ↦ (hSeqReal ν z : EReal)) h ∧
      (∀ ν (i : Fin m), ContDiff ℝ 2 (fun x ↦ (FSeq ν x).ofLp i)) ∧
      (∀ i : Fin m, IsCoordSubdiffStable XSeq X
        (fun ν x ↦ (FSeq ν x).ofLp i) (fun x ↦ (F x).ofLp i)) ∧
      (∀ ν, 0 < δSeq ν) ∧ Tendsto δSeq atTop (𝓝 0) ∧
      (∀ ν, IsEpcaOuterOutput (XSeq ν) (hSeqReal ν) (FSeq ν) (δSeq ν)
        (xSeq ν, ySeq ν, zSeq ν)) ∧
      Tendsto (fun ν ↦ (xSeq ν, ySeq ν, zSeq ν)) atTop (𝓝 (0, 0, 0)) ∧
      0 ∈ compositeOptMap X h F (0, 0, 0) := by
  let i₀ : Fin n := ⟨0, hn⟩; let j₀ : Fin m := ⟨0, hm⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let u₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j₀ 1
  let rSeq : ℕ → ℝ := fun ν ↦ 1 + 1 / ((ν : ℝ) + 1)
  let XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun ν ↦ Metric.closedBall 0 (rSeq ν)
  let X : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
  let hSeqReal : ℕ → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun ν z ↦ rSeq ν * ((1 / 2 : ℝ) * ‖z‖ ^ 2)
  let aSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun ν ↦ (1 / ((ν : ℝ) + 2)) • e₀
  let FSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun ν x ↦ ((1 / 2 : ℝ) * ‖x - aSeq ν‖ ^ 2) • u₀
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun x ↦ ((1 / 2 : ℝ) * ‖x‖ ^ 2) • u₀
  let δSeq : ℕ → ℝ := fun ν ↦ 1 / ((ν : ℝ) + 1)
  let hReal : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hr_gt1 : ∀ ν, 1 < rSeq ν := fun ν ↦ lt_add_of_pos_right 1 (by positivity)
  have hr_ge0 : ∀ ν, 0 ≤ rSeq ν := fun ν ↦ zero_le_one.trans (hr_gt1 ν).le
  have hinv1 : Tendsto δSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hr_lim : Tendsto rSeq atTop (𝓝 1) := by
    rw [← add_zero (1 : ℝ)]; exact hinv1.const_add 1
  have ha_lim : Tendsto aSeq atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_) hinv1)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hX : TopologicalSpace.TendstoPK XSeq X := by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨ψ, w, hψ, hw_lim, hw_mem⟩ :=
        TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.1 hx
      rw [Metric.mem_closedBall, dist_zero_right]
      refine le_of_tendsto_of_tendsto ((continuous_norm.tendsto x).comp hw_lim)
        (hr_lim.comp hψ.tendsto_atTop) (Eventually.of_forall fun k ↦ ?_)
      simpa [XSeq, Metric.mem_closedBall, dist_zero_right] using hw_mem k
    · refine TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.2
        ⟨fun _ ↦ x, tendsto_const_nhds, Eventually.of_forall fun ν ↦ ?_⟩
      have hx1 : ‖x‖ ≤ 1 := by simpa [X, Metric.mem_closedBall, dist_zero_right] using hx
      simpa [XSeq, Metric.mem_closedBall, dist_zero_right] using hx1.trans (hr_gt1 ν).le
  have hhalf_conv : ConvexOn ℝ Set.univ hReal := by
    have heq : hReal = halfInfDistSq ({0} : Set (EuclideanSpace ℝ (Fin m))) := by
      ext z; simp [hReal, halfInfDistSq_def, dist_zero_right]
    rw [heq]
    exact convexOn_halfInfDistSq_of_isClosed_convex (singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0)
  have hhSeq_conv : ∀ ν, ConvexOn ℝ Set.univ (hSeqReal ν) := fun ν ↦ hhalf_conv.smul (hr_ge0 ν)
  have hh_gamma : TauCeti.TendstoGamma (fun ν z ↦ (hSeqReal ν z : EReal))
      (fun z ↦ (hReal z : EReal)) :=
    tendstoGamma_coe_of_convexOn_of_dense hhSeq_conv hhalf_conv dense_univ fun z _ ↦ by
      simpa [hSeqReal, hReal, one_mul] using hr_lim.mul_const (hReal z)
  have hfSeq_c2 : ∀ ν (i : Fin m), ContDiff ℝ 2 (fun x ↦ (FSeq ν x).ofLp i) := fun ν i ↦
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).mul contDiff_const
  have hf_c2 : ∀ i : Fin m, ContDiff ℝ 2 (fun x ↦ (F x).ofLp i) := fun _ ↦
    (contDiff_const.mul (contDiff_id.norm_sq ℝ)).mul contDiff_const
  have hF_lip : LocallyLipschitz F := by
    have hsum : F = fun x ↦ ∑ i : Fin m, (F x).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext x j; simp [Finset.sum_apply, Pi.single_apply]
    exact (hsum ▸ ContDiff.sum fun i _ ↦
      ((hf_c2 i).of_le (by decide)).smul contDiff_const : ContDiff ℝ 1 F).locallyLipschitz
  have hp : IsCompositeProblem X (fun z ↦ (hReal z : EReal)) F :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Metric.isClosed_closedBall,
      inGamma0_coe_of_convexOn' hhalf_conv, hF_lip⟩
  have hgrad_quad : ∀ (a x : EuclideanSpace ℝ (Fin n)) (i : Fin m),
      gradient (fun y ↦ ((1 / 2 : ℝ) * ‖y - a‖ ^ 2) * u₀.ofLp i) x =
        (u₀.ofLp i) • (x - a) := fun a x i ↦ by
    have hfn : (fun y ↦ ((1 / 2 : ℝ) * ‖y - a‖ ^ 2) * u₀.ofLp i) =
        fun y ↦ (u₀.ofLp i / 2) * ‖y - a‖ ^ 2 := by ext y; ring
    rw [hfn]
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsq := ((hasStrictFDerivAt_norm_sq (x - a)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const a)).const_mul (u₀.ofLp i / 2)
    refine hsq.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_id, smul_apply, coe_innerSL_apply, nsmul_eq_mul,
      Nat.cast_ofNat, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    ring
  have hF_st : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν x ↦ (FSeq ν x).ofLp i) (fun x ↦ (F x).ofLp i) := fun i ↦ by
    rw [isCoordSubdiffStable_iff_tendsto_and_tendsto_gradient_of_contDiff
      (fun ν ↦ (hfSeq_c2 ν i).of_le (by decide)) ((hf_c2 i).of_le (by decide))]
    intro x _ w _ hw_lim
    have hsub := hw_lim.sub ha_lim; rw [sub_zero] at hsub
    refine ⟨(tendsto_const_nhds.mul (((continuous_norm.tendsto x).comp hsub).pow 2)).mul
      tendsto_const_nhds, ?_⟩
    have h1 : (fun ν ↦ gradient (fun y ↦ (FSeq ν y).ofLp i) (w ν)) =
        fun ν ↦ (u₀.ofLp i) • (w ν - aSeq ν) := funext fun ν ↦ hgrad_quad (aSeq ν) (w ν) i
    have h2 : gradient (fun y ↦ (F y).ofLp i) x = (u₀.ofLp i) • x := by
      have h0 := hgrad_quad 0 x i; simp only [sub_zero] at h0; exact h0
    rw [h1, h2]; exact hsub.const_smul (u₀.ofLp i)
  have hXSeq_props : ∀ ν, (XSeq ν).Nonempty ∧ IsClosed (XSeq ν) ∧ Convex ℝ (XSeq ν) := fun ν ↦
    ⟨⟨0, Metric.mem_closedBall_self (hr_ge0 ν)⟩, Metric.isClosed_closedBall,
      convex_closedBall 0 (rSeq ν)⟩
  have hepca : ∀ ν, IsEpcaOuterOutput (XSeq ν) (hSeqReal ν) (FSeq ν) (δSeq ν)
      (aSeq ν, 0, 0) := fun ν ↦ Or.inl <| by
    have ha_mem : aSeq ν ∈ XSeq ν := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
      exact (div_le_one_of_le₀ (by linarith) (by positivity)).trans (hr_gt1 ν).le
    refine ⟨ha_mem, by simp [FSeq], ?_, ?_⟩
    · rw [mem_innerLimitingSubdiff_iff_of_inGamma0 (inGamma0_coe_of_convexOn' (hhSeq_conv ν))]
      refine ⟨EReal.coe_ne_top _, fun z' ↦ ?_⟩
      simp only [hSeqReal, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, EReal.coe_zero, inner_zero_left, zero_add, EReal.coe_nonneg]
      have hr := hr_ge0 ν; positivity
    · rw [map_zero, neg_zero, innerLimitingNormalCone_eq_convexNormalCone
        Metric.isClosed_closedBall (convex_closedBall 0 (rSeq ν))]
      exact zero_mem_convexNormalCone ha_mem
  have hlim_p : Tendsto (fun ν ↦ (aSeq ν, (0 : EuclideanSpace ℝ (Fin m)),
      (0 : EuclideanSpace ℝ (Fin m)))) atTop (𝓝 (0, 0, 0)) :=
    ha_lim.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)
  have hδ_pos : ∀ ν, 0 < δSeq ν := fun ν ↦ by dsimp [δSeq]; positivity
  have hthm := epca_cluster_point_compositeOptMap_and_le_liminf hX hXSeq_props hp
    (convex_closedBall 0 1) hhSeq_conv hh_gamma hfSeq_c2 hF_st hδ_pos hinv1 hepca
    strictMono_id hlim_p
  refine ⟨XSeq, X, hSeqReal, fun z ↦ (hReal z : EReal), FSeq, F, δSeq, aSeq,
    fun _ ↦ 0, fun _ ↦ 0, 0, e₀, ?_, ?_, ?_, ?_,
    fun ν _ ↦ (Metric.isBounded_closedBall (x := 0) (r := rSeq ν)).subset (fun _ hx ↦ hx.1),
    hX, hXSeq_props, hp, convex_closedBall 0 1, hhSeq_conv, hh_gamma, hfSeq_c2, hF_st,
    hδ_pos, hinv1, hepca, hlim_p, hthm.2.2⟩
  · intro heq
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp j₀) heq
    simp [F, u₀, he₀_norm] at h1
  · intro ν heq
    have hv : rSeq ν • e₀ ∈ XSeq ν := by
      simp [XSeq, norm_smul, Real.norm_of_nonneg (hr_ge0 ν), he₀_norm]
    rw [heq, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (hr_ge0 ν), he₀_norm, mul_one] at hv
    linarith [hr_gt1 ν]
  · intro ν heq
    have h1 := congrArg (fun G : _ → EuclideanSpace ℝ (Fin m) ↦ (G 0).ofLp j₀) heq
    have hn_pos : 0 < ‖aSeq ν‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]; positivity
    simp only [FSeq, zero_sub, norm_neg, PiLp.smul_apply, smul_eq_mul, F, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h1
    rw [show u₀.ofLp j₀ = 1 by simp [u₀], mul_one] at h1
    nlinarith [sq_pos_of_pos hn_pos]
  · intro ν heq
    have h1 := congrArg (‖·‖) heq
    rw [norm_zero, norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one] at h1
    linarith [show (0 : ℝ) < 1 / ((ν : ℝ) + 2) by positivity]

end InnerTermination

end Papers.arxiv_2201_05250

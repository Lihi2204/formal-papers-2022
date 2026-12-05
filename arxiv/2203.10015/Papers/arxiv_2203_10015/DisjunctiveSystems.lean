/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matúš Benko, Helmut Gfrerer, Jane J. Ye,
   Jin Zhang, Jinchuan Zhou, "Second-Order Optimality Conditions for General Nonconvex
   Optimization Problems and Variational Analysis of Disjunctive Systems", arXiv:2203.10015,
   https://arxiv.org/abs/2203.10015, DOI: https://doi.org/10.1137/22m1484742. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.DirectionalSecondOrder
public import PaperLib.Optimization.VariationalAnalysis.SecondSubderivative

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# First- and Second-Order Variational Analysis of Disjunctive Systems

Formalizes Section 4 and Section 5 (definitions, Eq. (39), and Theorem 5.1) of
`main.tex` (`arXiv:2203.10015`) for disjunctive systems
`G ⁻¹' D` with smooth `G` and polyhedral `D` (continued in
`Papers.arxiv_2203_10015.DisjunctiveNondegeneracy`):

1. **Section 4 — Directional nondegeneracy normal formula**: exact equality of
   `dirLimitingNormalCone (G ⁻¹' D) xBar u`,
   `DG.adjoint '' dirLimitingNormalCone D (G xBar) (DG u)`,
   `DG.adjoint '' innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u)`, and
   `innerLimitingNormalCone (posTangentConeAt (G ⁻¹' D) xBar) u` under directional nondegeneracy.
2. **Section 5 — Multipliers, second-order tangent set, and Theorem 5.1**: S-multipliers
   `disjSMultipliers`, M-multipliers `disjMMultipliers`, linearization cone `disjLinCone`, Eq. (39)
   (`secondOrderTangentSet_disjunctive_eq`), and Theorem 5.1 proved both for any `HasDirMSCQWith`
   constant `κ` and for the exact `dirSubregModulus G D xBar u`.

## Main declarations

All declarations below are in `namespace Papers.arxiv_2203_10015`:

- `dirLimitingNormalCone_disjunctive_eq_of_directionalNondegeneracy`,
  `dirLimitingNormalCone_disjunctive_zero_eq_innerLimitingNormalCone`,
  `adjoint_mem_innerFrechetNormalCone_preimage`.
- `disjSMultipliers`, `disjSMultipliers_def`, `mem_disjSMultipliers_iff`, `disjMMultipliers`,
  `disjMMultipliers_def`, `mem_disjMMultipliers_iff`, `disjLinCone`, `disjLinCone_def`,
  `mem_disjLinCone_iff`, `disjSMultipliers_subset_disjMMultipliers`, `isClosed_disjMMultipliers`,
  `HasDirMSCQ.mem_posTangentConeAt_of_mem_disjLinCone`, `secondOrderTangentSet_disjunctive_eq`,
  `nonempty_secondOrderTangentSet_disjunctive`, `inner_eq_zero_of_mem_disjMMultipliers`.
- `secondSubderiv_charIndicator_disjunctive_eq_neg_supportFun`,
  `setOf_supportFun_secondOrderTangentSet_disjunctive_ne_bot_ne_top`,
  `secondSubderiv_charIndicator_disjunctive_bounds_of_hasDirMSCQWith`,
  `secondSubderiv_charIndicator_disjunctive_bounds_dirSubregModulus`,
  `setOf_lowerGenSupportFun_secondOrderTangentSet_disjunctive_subset`,
  `neg_lowerGenSupportFun_disjunctive_bounds_of_hasDirMSCQWith`,
  `neg_lowerGenSupportFun_disjunctive_le_iSup_of_hasDirMSCQWith`,
  `neg_lowerGenSupportFun_disjunctive_bounds_dirSubregModulus`,
  `neg_lowerGenSupportFun_disjunctive_le_iSup_dirSubregModulus`.

## Source correspondence

Anchored to `main.tex` (Section 4 and Section 5 through
Theorem 5.1): , , and .

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2203_10015
open VariationalAnalysis

/-! ### Private and Shared Local Variational Helpers -/

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma frechetNormalCone_congr_nhds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ U : Set E} {z : E} (hU : U ∈ 𝓝 z) (hEq : S₁ ∩ U = S₂ ∩ U) :
    frechetNormalCone S₁ z = frechetNormalCone S₂ z := by
  have hzU : z ∈ U := mem_of_mem_nhds hU
  have hz_mem : z ∈ S₁ ↔ z ∈ S₂ := by simpa [hzU] using Set.ext_iff.mp hEq z
  have hnhds : 𝓝[S₁] z = 𝓝[S₂] z := by
    rw [nhdsWithin_restrict' S₁ hU, hEq, ← nhdsWithin_restrict' S₂ hU]
  ext ξ; simp only [mem_frechetNormalCone_iff, hz_mem, hnhds]

private lemma dirLimitingNormalCone_congr_nhds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S₁ S₂ U : Set H} {z w : H} (hU : U ∈ 𝓝 z)
    (hEq : S₁ ∩ U = S₂ ∩ U) :
    dirLimitingNormalCone S₁ z w = dirLimitingNormalCone S₂ z w := by
  have hzU : z ∈ U := mem_of_mem_nhds hU
  have aux : ∀ {A B : Set H}, A ∩ U = B ∩ U →
      dirLimitingNormalCone A z w ⊆ dirLimitingNormalCone B z w := by
    rintro A B hAB zStar ⟨hzA, t, wSeq, zStarSeq, ht_pos, ht0, hw_tend, hz_tend, hmem⟩
    have hcurve : Tendsto (fun k ↦ z + t k • wSeq k) atTop (𝓝 z) := by
      simpa using tendsto_const_nhds.add (ht0.smul hw_tend)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hcurve.eventually (interior_mem_nhds.mpr hU))
    have hzB : z ∈ B := by have h1 : z ∈ A ∩ U := ⟨hzA, hzU⟩; rw [hAB] at h1; exact h1.1
    refine ⟨hzB, fun k ↦ t (k + N), fun k ↦ wSeq (k + N), fun k ↦ zStarSeq (k + N),
      fun k ↦ ht_pos (k + N), ht0.comp (tendsto_add_atTop_nat N),
      hw_tend.comp (tendsto_add_atTop_nat N), hz_tend.comp (tendsto_add_atTop_nat N), fun k ↦ ?_⟩
    have hUx : U ∈ 𝓝 (z + t (k + N) • wSeq (k + N)) :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds (hN _ (Nat.le_add_left N k)))
        interior_subset
    have hk := hmem (k + N); rw [mem_innerFrechetNormalCone_iff] at hk ⊢
    rwa [← frechetNormalCone_congr_nhds hUx hAB]
  exact Subset.antisymm (aux hEq) (aux hEq.symm)

private lemma innerLimitingNormalCone_congr_nhds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S₁ S₂ U : Set H} {z : H} (hU : U ∈ 𝓝 z) (hEq : S₁ ∩ U = S₂ ∩ U) :
    innerLimitingNormalCone S₁ z = innerLimitingNormalCone S₂ z := by
  have aux : ∀ {A B : Set H}, A ∩ U = B ∩ U →
      innerLimitingNormalCone A z ⊆ innerLimitingNormalCone B z := by
    rintro A B hAB zStar ⟨uSeq, η, hmem, hu, hη⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (interior_mem_nhds.mpr hU))
    refine ⟨fun k ↦ uSeq (k + N), fun k ↦ η (k + N), fun k ↦ ?_,
      hu.comp (tendsto_add_atTop_nat N), hη.comp (tendsto_add_atTop_nat N)⟩
    have hUx : U ∈ 𝓝 (uSeq (k + N)) :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds (hN _ (Nat.le_add_left N k)))
        interior_subset
    have hk := hmem (k + N); rwa [frechetNormalCone_congr_nhds hUx hAB] at hk
  exact Subset.antisymm (aux hEq) (aux hEq.symm)

private lemma exists_closed_local_preimage {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsClosed D) {xBar : H₁} (hg : ContDiffAt ℝ 1 G xBar) :
    ∃ r > (0 : ℝ), IsClosed ((G ⁻¹' D) ∩ Metric.closedBall xBar r) ∧
      ((G ⁻¹' D) ∩ Metric.closedBall xBar r) ∩ Metric.ball xBar r =
        (G ⁻¹' D) ∩ Metric.ball xBar r := by
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (hg.eventually (by decide) :
    ∀ᶠ y in 𝓝 xBar, ContDiffAt ℝ 1 G y)
  let r : ℝ := r₀ / 2; have hr : 0 < r := half_pos hr₀
  have hcont : ContinuousOn G (Metric.closedBall xBar r) := fun y hy ↦ by
    have hc : ContDiffAt ℝ 1 G y := hr₀_sub (Metric.closedBall_subset_ball (half_lt_self hr₀) hy)
    exact hc.continuousAt.continuousWithinAt
  refine ⟨r, hr, by simpa [Set.inter_comm] using
    hcont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hD, ?_⟩
  ext x; simp only [Set.mem_inter_iff]
  exact ⟨fun ⟨hxD, hxb⟩ ↦ ⟨hxD.1, hxb⟩,
    fun ⟨hxD, hxb⟩ ↦ ⟨⟨hxD, Metric.ball_subset_closedBall hxb⟩, hxb⟩⟩

private lemma innerLimiting_posTangentConeAt_subset_dirLimiting_of_contDiffAt
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsClosed D) {xBar : H₁}
    (hg : ContDiffAt ℝ 1 G xBar) (u : H₁) :
    innerLimitingNormalCone (posTangentConeAt (G ⁻¹' D) xBar) u ⊆
      dirLimitingNormalCone (G ⁻¹' D) xBar u := by
  obtain ⟨r, hr, hS_cl, hS_eq⟩ := exists_closed_local_preimage hD hg
  have hU : Metric.ball xBar r ∈ 𝓝 xBar := Metric.ball_mem_nhds xBar hr
  rw [← posTangentConeAt_congr_nhds hU hS_eq, ← dirLimitingNormalCone_congr_nhds hU hS_eq]
  exact innerLimitingNormalCone_posTangentConeAt_subset_dirLimitingNormalCone hS_cl xBar u

/-- Local equality between `dirLimitingNormalCone (G ⁻¹' D) xBar 0` and
`innerLimitingNormalCone (G ⁻¹' D) xBar` for closed `D` and `G` of class `C¹` at `xBar`. -/
theorem dirLimitingNormalCone_disjunctive_zero_eq_innerLimitingNormalCone
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsClosed D) {xBar : H₁} (hg : ContDiffAt ℝ 1 G xBar) :
    dirLimitingNormalCone (G ⁻¹' D) xBar 0 = innerLimitingNormalCone (G ⁻¹' D) xBar := by
  obtain ⟨r, hr, hS_cl, hS_eq⟩ := exists_closed_local_preimage hD hg
  have hU : Metric.ball xBar r ∈ 𝓝 xBar := Metric.ball_mem_nhds xBar hr
  rw [← dirLimitingNormalCone_congr_nhds hU hS_eq, ← innerLimitingNormalCone_congr_nhds hU hS_eq]
  exact dirLimitingNormalCone_zero_eq_innerLimitingNormalCone hS_cl xBar

private lemma inner_eq_zero_of_mem_innerLimitingNormalCone_cone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : Set H}
    (hcone : ∀ c : ℝ, 0 < c → ∀ x ∈ K, c • x ∈ K) {q yStar : H}
    (hyStar : yStar ∈ innerLimitingNormalCone K q) : ⟪yStar, q⟫_ℝ = 0 := by
  obtain ⟨uSeq, ηSeq, hmem, hu, hη⟩ := hyStar
  have hzero : ∀ k, ηSeq k (uSeq k) = 0 := fun k ↦
    apply_eq_zero_of_mem_frechetNormalCone_cone hcone (hmem k).1 (hmem k)
  exact tendsto_nhds_unique
    ((isBoundedBilinearMap_apply.continuous.tendsto (innerSL ℝ yStar, q)).comp
      (hη.prodMk_nhds hu))
    (tendsto_const_nhds.congr fun k ↦ (hzero k).symm)

private lemma mem_of_nonempty_innerLimitingNormalCone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} (hS : IsClosed S) {w : H}
    (hne : (innerLimitingNormalCone S w).Nonempty) : w ∈ S := by
  obtain ⟨v, hv⟩ := hne; exact mem_of_isClosed_of_nonempty_limitingNormalCone hS ⟨innerSL ℝ v, hv⟩

private lemma second_order_taylor_remainder_secant {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {G : H₁ → H₂} {DG : H₁ →L[ℝ] H₂} {D2G : H₁ →L[ℝ] (H₁ →L[ℝ] H₂)} {xBar u : H₁}
    (hg1 : ContDiffAt ℝ 1 G xBar) (hg_fd : HasFDerivAt G DG xBar)
    (hg2 : HasFDerivAt (fderiv ℝ G) D2G xBar) {t : ℕ → ℝ} {uSeq : ℕ → H₁}
    (ht_pos : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0)) (hu : Tendsto uSeq atTop (𝓝 u)) :
    Tendsto (fun k ↦ ((1 / 2 : ℝ) * t k ^ 2)⁻¹ • (G (xBar + t k • uSeq k) -
        (G xBar + t k • DG (uSeq k) + ((1 / 2 : ℝ) * t k ^ 2) • D2G u u))) atTop (𝓝 0) := by
  let v : ℕ → H₁ := fun k ↦ t k • uSeq k
  have hv_lim : Tendsto v atTop (𝓝 0) := by simpa [v] using ht0.smul hu
  obtain ⟨r, hr, hr_c1⟩ := Metric.mem_nhds_iff.mp (hg1.eventually (by decide) :
    ∀ᶠ y in 𝓝 xBar, ContDiffAt ℝ 1 G y)
  let M : ℝ := ‖u‖ + 1; have hM_pos : 0 < M := by positivity
  have hM_ev : ∀ᶠ k in atTop, ‖v k‖ ≤ M * t k := by
    filter_upwards [hu.eventually (Metric.ball_mem_nhds u zero_lt_one)] with k hk
    have htri := norm_add_le (uSeq k - u) u; rw [sub_add_cancel] at htri
    rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le]
    nlinarith [ht_pos k, show ‖uSeq k - u‖ < 1 by simpa [Metric.mem_ball, dist_eq_norm] using hk]
  have hrem_quad : Tendsto (fun k ↦ ((1 / 2 : ℝ) * t k ^ 2)⁻¹ •
      (G (xBar + v k) - G xBar - DG (v k) - (1 / 2 : ℝ) • D2G (v k) (v k))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
    let η : ℝ := ε / (4 * M ^ 2); have hη_pos : 0 < η := div_pos hε (by positivity)
    have hfd_fderiv := hg2.isLittleO.bound hη_pos; rw [hg_fd.fderiv] at hfd_fderiv
    obtain ⟨δ', hδ'_pos, hδ'_ball⟩ := Metric.mem_nhds_iff.mp hfd_fderiv
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hv_lim.eventually (Metric.ball_mem_nhds 0
      (lt_min hr hδ'_pos)))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp hM_ev
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have hv_lt : ‖v k‖ < min r δ' := by
      simpa [Metric.mem_ball, dist_zero_right] using hK₁ k ((le_max_left _ _).trans hk)
    have hv_bd := hK₂ k ((le_max_right _ _).trans hk)
    let φ : ℝ → H₂ := fun s ↦
      G (xBar + s • v k) - G xBar - s • DG (v k) - ((1 / 2 : ℝ) * s ^ 2) • D2G (v k) (v k)
    let φ' : ℝ → H₂ := fun s ↦ (fderiv ℝ G (xBar + s • v k) - DG - D2G (s • v k)) (v k)
    have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' s) (Icc (0 : ℝ) 1) s := fun s hs ↦ by
      have hx_ball : xBar + s • v k ∈ Metric.ball xBar r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt
          (hv_lt.trans_le (min_le_left _ _))
      have hc1 : ContDiffAt ℝ 1 G (xBar + s • v k) := hr_c1 hx_ball
      have hline : HasDerivAt (fun s : ℝ ↦ xBar + s • v k) (v k) s := by
        simpa using ((hasDerivAt_id s).smul_const (v k)).const_add xBar
      have h1 := (hc1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s hline
      have h3 : HasDerivAt (fun s : ℝ ↦ s • DG (v k)) (DG (v k)) s := by
        simpa using (hasDerivAt_id s).smul_const (DG (v k))
      have h4 : HasDerivAt (fun s : ℝ ↦ ((1 / 2 : ℝ) * s ^ 2) • D2G (v k) (v k))
          (s • D2G (v k) (v k)) s :=
        (by convert (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ) using 1; ring :
          HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) s s).smul_const (D2G (v k) (v k))
      exact ((((h1.sub (hasDerivAt_const s (G xBar))).sub h3).sub h4).congr_deriv
        (by simp [φ'])).hasDerivWithinAt
    have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖φ' s‖ ≤ η * ‖v k‖ ^ 2 := fun s hs ↦ by
      have hs_ball : xBar + s • v k ∈ Metric.ball xBar δ' := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans_lt
          (hv_lt.trans_le (min_le_right _ _))
      have h_op : ‖fderiv ℝ G (xBar + s • v k) - DG - D2G (s • v k)‖ ≤ η * ‖s • v k‖ := by
        simpa [add_sub_cancel_left] using hδ'_ball hs_ball
      calc ‖φ' s‖ ≤ ‖fderiv ℝ G (xBar + s • v k) - DG - D2G (s • v k)‖ * ‖v k‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (η * ‖s • v k‖) * ‖v k‖ := mul_le_mul_of_nonneg_right h_op (norm_nonneg _)
        _ = η * (s * ‖v k‖) * ‖v k‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
        _ ≤ η * (1 * ‖v k‖) * ‖v k‖ := by gcongr; exact hs.2.le
        _ = η * ‖v k‖ ^ 2 := by ring
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
    simp only [φ, zero_smul, add_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, one_smul, one_pow, mul_one] at hmvt
    rw [sub_zero] at hmvt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    calc ((1 / 2 : ℝ) * t k ^ 2)⁻¹ *
          ‖G (xBar + v k) - G xBar - DG (v k) - (1 / 2 : ℝ) • D2G (v k) (v k)‖
        ≤ ((1 / 2 : ℝ) * t k ^ 2)⁻¹ * (η * ‖v k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (by positivity))
      _ ≤ ((1 / 2 : ℝ) * t k ^ 2)⁻¹ * (η * (M * t k) ^ 2) := by gcongr
      _ = ε / 2 := by dsimp [η]; field_simp [(ht_pos k).ne', hM_pos.ne']; ring
      _ < ε := half_lt_self hε
  have hbilin : Tendsto (fun k ↦ ((1 / 2 : ℝ) * t k ^ 2)⁻¹ •
      ((1 / 2 : ℝ) • D2G (v k) (v k) - ((1 / 2 : ℝ) * t k ^ 2) • D2G u u)) atTop (𝓝 0) := by
    have hc : Tendsto (fun k ↦ D2G (uSeq k) (uSeq k) - D2G u u) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ D2G (uSeq k) (uSeq k)) atTop (𝓝 (D2G u u)) :=
        (isBoundedBilinearMap_apply.continuous.tendsto _).comp
          (((D2G.continuous.tendsto u).comp hu).prodMk_nhds hu)
      simpa using h1.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ D2G u u) atTop (𝓝 (D2G u u)))
    refine hc.congr fun k ↦ ?_
    have h_exp : (1 / 2 : ℝ) • D2G (v k) (v k) =
        ((1 / 2 : ℝ) * t k ^ 2) • D2G (uSeq k) (uSeq k) := by
      dsimp [v]; simp only [map_smul, smul_apply, smul_smul]; ring_nf
    have hhalf_ne : (1 / 2 : ℝ) * t k ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (ht_pos k).ne')
    rw [h_exp, ← smul_sub, smul_smul, inv_mul_cancel₀ hhalf_ne, one_smul]
  have htot : Tendsto (fun k ↦ ((1 / 2 : ℝ) * t k ^ 2)⁻¹ •
      (G (xBar + v k) - G xBar - DG (v k) - (1 / 2 : ℝ) • D2G (v k) (v k)) +
      ((1 / 2 : ℝ) * t k ^ 2)⁻¹ •
        ((1 / 2 : ℝ) • D2G (v k) (v k) - ((1 / 2 : ℝ) * t k ^ 2) • D2G u u)) atTop (𝓝 0) := by
    simpa using hrem_quad.add hbilin
  refine htot.congr fun k ↦ ?_
  rw [← smul_add]; congr 1; rw [show DG (v k) = t k • DG (uSeq k) by dsimp [v]; rw [map_smul]]; abel

/-- Unconditional Fréchet normal chain rule for preimages under a differentiable map. -/
theorem adjoint_mem_innerFrechetNormalCone_preimage {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {G : H₁ → H₂} {DG : H₁ →L[ℝ] H₂} {D : Set H₂} {xBar : H₁} {yStar : H₂}
    (hg : HasFDerivAt G DG xBar) (hy : yStar ∈ innerFrechetNormalCone D (G xBar)) :
    DG.adjoint yStar ∈ innerFrechetNormalCone (G ⁻¹' D) xBar := by
  rw [mem_innerFrechetNormalCone_iff_exists_pos] at hy ⊢
  refine ⟨hy.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hball₁⟩ := hy.2 (ε / (2 * (‖DG‖ + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp
    (hg.continuousAt.tendsto (Metric.ball_mem_nhds (G xBar) hδ₁))
  let η : ℝ := min (ε / (2 * (‖yStar‖ + 1))) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.mem_nhds_iff.mp (hg.isLittleO.bound hη)
  refine ⟨min δ₂ δ₃, lt_min hδ₂ hδ₃, fun x hxD hx_norm ↦ ?_⟩
  have hGx_dist : ‖G x - G xBar‖ < δ₁ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hball₂ (by
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hx_norm (min_le_left _ _))
  have hrem : ‖G x - G xBar - DG (x - xBar)‖ ≤ η * ‖x - xBar‖ := by
    simpa using hball₃ (by
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hx_norm (min_le_right _ _))
  have h1 : ⟪yStar, G x - G xBar⟫_ℝ ≤ (ε / (2 * (‖DG‖ + 1))) * ‖G x - G xBar‖ :=
    hball₁ (G x) hxD hGx_dist
  have hGx_le : ‖G x - G xBar‖ ≤ (‖DG‖ + 1) * ‖x - xBar‖ := by
    have htri := norm_add_le (DG (x - xBar)) (G x - G xBar - DG (x - xBar))
    rw [add_sub_cancel] at htri
    calc ‖G x - G xBar‖ ≤ ‖DG‖ * ‖x - xBar‖ + η * ‖x - xBar‖ :=
          htri.trans (add_le_add (DG.le_opNorm _) hrem)
      _ ≤ ‖DG‖ * ‖x - xBar‖ + 1 * ‖x - xBar‖ := by gcongr; exact min_le_right _ _
      _ = (‖DG‖ + 1) * ‖x - xBar‖ := by ring
  have h2 : ⟪yStar, DG (x - xBar) - (G x - G xBar)⟫_ℝ ≤
      ‖yStar‖ * ((ε / (2 * (‖yStar‖ + 1))) * ‖x - xBar‖) := by
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← norm_neg, neg_sub]
    exact hrem.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have hcs_adj : ⟪DG.adjoint yStar, x - xBar⟫_ℝ =
      ⟪yStar, G x - G xBar⟫_ℝ + ⟪yStar, DG (x - xBar) - (G x - G xBar)⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, ← inner_add_right]; congr 1; abel
  have h3 : ‖yStar‖ * (ε / (2 * (‖yStar‖ + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg yStar]
  have h4 : (ε / (2 * (‖DG‖ + 1))) * ‖G x - G xBar‖ ≤ (ε / 2) * ‖x - xBar‖ := by
    calc (ε / (2 * (‖DG‖ + 1))) * ‖G x - G xBar‖
        ≤ (ε / (2 * (‖DG‖ + 1))) * ((‖DG‖ + 1) * ‖x - xBar‖) :=
          mul_le_mul_of_nonneg_left hGx_le (by positivity)
      _ = (ε / 2) * ‖x - xBar‖ := by field_simp [(by positivity : ‖DG‖ + 1 ≠ 0)]
  rw [hcs_adj]
  calc ⟪yStar, G x - G xBar⟫_ℝ + ⟪yStar, DG (x - xBar) - (G x - G xBar)⟫_ℝ
      ≤ (ε / 2) * ‖x - xBar‖ + (ε / 2) * ‖x - xBar‖ :=
        add_le_add (h1.trans h4) (h2.trans (by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right h3 (norm_nonneg (x - xBar))))
    _ = ε * ‖x - xBar‖ := by ring

private lemma exists_continuous_rightInverse_of_surjective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →L[ℝ] F) (hT : Function.Surjective T) :
    ∃ R : F →L[ℝ] E, ∀ y : F, T (R y) = y := by
  classical
  let b := Module.finBasis ℝ F
  choose pre hpre using fun i ↦ hT (b i)
  let R₀ : F →ₗ[ℝ] E := b.constr ℝ pre
  refine ⟨R₀.toContinuousLinearMap, fun y ↦ DFunLike.congr_fun
    (b.ext fun i ↦ by simp [R₀, hpre i] : T.toLinearMap.comp R₀ = LinearMap.id) y⟩

private lemma closed_polyhedral_cone_preimage_global_subreg {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (A : H₁ →L[ℝ] H₂) {K : Set H₂} (hK : IsPolyhedralSet K) (h0 : (0 : H₂) ∈ K)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ y ∈ K, c • y ∈ K) :
    ∃ κ' > (0 : ℝ), ∀ p : H₁, Metric.infDist p {q | A q ∈ K} ≤ κ' * Metric.infDist (A p) K := by
  obtain ⟨δ, hδ, κ', hκ', hball⟩ :=
    exists_pos_infDist_preimage_le_of_isPolyhedralSet hK A 0 (by rw [map_zero, add_zero]; exact h0)
  have hclosed_gph : IsClosed {(p, y) : H₁ × H₂ | A p - y ∈ K} :=
    hK.isClosed.preimage ((A.continuous.comp continuous_fst).sub continuous_snd)
  have hcone_gph : ∀ c : ℝ, 0 < c → ∀ z ∈ {(p, y) : H₁ × H₂ | A p - y ∈ K},
      c • z ∈ {(p, y) : H₁ × H₂ | A p - y ∈ K} := fun c hc ⟨p, y⟩ hmem ↦ by
    change A (c • p) - c • y ∈ K; rw [A.map_smul, ← smul_sub]; exact hcone c hc.le _ hmem
  have hset : {q : H₁ | A q ∈ K} = A ⁻¹' K := rfl
  have hglob := global_infDist_le_of_hasMSCQ_of_isClosed_cone_constraint ⟨0, h0⟩ hclosed_gph
    hcone_gph hκ' ⟨δ, hδ, fun p hp ↦ by
      rw [← hset]; have hb' := hball p hp; simp only [add_zero] at hb'; exact hb'⟩
  exact ⟨κ', hκ', fun p ↦ by simpa [hset] using hglob.2 p⟩

/-! ### Section 4: Directional Nondegeneracy Normal Cone Formula (Theorem 4.1) -/

section Section4

/-- Disjunctive directional limiting normal cone formula under directional nondegeneracy: for a
polyhedral set `D`, `xBar ∈ G ⁻¹' D`, `ContDiffAt ℝ 1 G xBar`, and any direction `u : H₁` (valid
both when `fderiv ℝ G xBar u ∈ posTangentConeAt D (G xBar)` and when `fderiv ℝ G xBar u ∉
posTangentConeAt D (G xBar)`), under directional nondegeneracy `∀ yStar ∈ Submodule.span ℝ
(dirLimitingNormalCone D (G xBar) (fderiv ℝ G xBar u)),` `(fderiv ℝ G xBar).adjoint yStar = 0 →
yStar = 0`, all four directional normal sets coincide. -/
theorem dirLimitingNormalCone_disjunctive_eq_of_directionalNondegeneracy
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar : H₁}
    (hx : xBar ∈ G ⁻¹' D) (hg : ContDiffAt ℝ 1 G xBar) (u : H₁)
    (hnd : ∀ yStar ∈ Submodule.span ℝ (dirLimitingNormalCone D (G xBar) (fderiv ℝ G xBar u)),
      (fderiv ℝ G xBar).adjoint yStar = 0 → yStar = 0) :
    dirLimitingNormalCone (G ⁻¹' D) xBar u =
        (fderiv ℝ G xBar).adjoint '' dirLimitingNormalCone D (G xBar) (fderiv ℝ G xBar u) ∧
      (fderiv ℝ G xBar).adjoint '' dirLimitingNormalCone D (G xBar) (fderiv ℝ G xBar u) =
        (fderiv ℝ G xBar).adjoint ''
          innerLimitingNormalCone (posTangentConeAt D (G xBar)) (fderiv ℝ G xBar u) ∧
      (fderiv ℝ G xBar).adjoint ''
          innerLimitingNormalCone (posTangentConeAt D (G xBar)) (fderiv ℝ G xBar u) =
        innerLimitingNormalCone (posTangentConeAt (G ⁻¹' D) xBar) u := by
  let DG := fderiv ℝ G xBar
  have hg_fd : HasFDerivAt G DG xBar := (hg.differentiableAt one_ne_zero).hasFDerivAt
  have hmscq : HasDirMSCQ G D xBar u :=
    hasDirMSCQ_of_directionalNondegeneracy hD.isClosed hx hg hg_fd hnd
  have heq23 : DG.adjoint '' dirLimitingNormalCone D (G xBar) (DG u) =
      DG.adjoint '' innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u) := by
    rw [dirLimitingNormalCone_eq_innerLimiting_posTangentConeAt_of_isPolyhedralSet hD hx (DG u)]
  by_cases hDu : DG u ∈ posTangentConeAt D (G xBar)
  · have h41 : innerLimitingNormalCone (posTangentConeAt (G ⁻¹' D) xBar) u ⊆
        dirLimitingNormalCone (G ⁻¹' D) xBar u :=
      innerLimiting_posTangentConeAt_subset_dirLimiting_of_contDiffAt hD.isClosed hg u
    obtain ⟨κ, hsub⟩ := hmscq
    have h12 : dirLimitingNormalCone (G ⁻¹' D) xBar u ⊆
        DG.adjoint '' dirLimitingNormalCone D (G xBar) (DG u) :=
      hsub.dirLimitingNormalCone_preimage_subset hD.isClosed hg
    have h34 : DG.adjoint '' innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u) ⊆
        innerLimitingNormalCone (posTangentConeAt (G ⁻¹' D) xBar) u := by
      rintro _ ⟨yStar, hyStar, rfl⟩
      obtain ⟨vSeq, yStarSeq, hv_mem, hv_tend, hy_tend, hy_fr⟩ :=
        mem_innerLimitingNormalCone_iff_exists_seq.mp hyStar
      have hsubmod := exists_submodule_of_directionalNondegeneracy hD.isClosed hx u hnd
      let L := Convex.linealitySpace (dirClarkeTangentCone D (G xBar) (DG u))
      let Φ : H₁ × L →L[ℝ] H₂ :=
        (DG.comp (ContinuousLinearMap.fst ℝ H₁ L)) +
          (L.subtypeL.comp (ContinuousLinearMap.snd ℝ H₁ L))
      obtain ⟨R, hR⟩ := exists_continuous_rightInverse_of_surjective Φ fun y ↦ by
        obtain ⟨x, l, heq, hl⟩ := hsubmod.2 y; exact ⟨(x, ⟨l, hl⟩), by simpa [Φ] using heq⟩
      let dSeq : ℕ → H₁ := fun k ↦ (R (vSeq k - DG u)).1
      let rSeq : ℕ → H₂ := fun k ↦ ((R (vSeq k - DG u)).2 : H₂)
      have hdr_eq : ∀ k, DG (dSeq k) + rSeq k = vSeq k - DG u := fun k ↦ by
        simpa [Φ, dSeq, rSeq] using hR (vSeq k - DG u)
      have hv_sub_tend : Tendsto (fun k ↦ vSeq k - DG u) atTop (𝓝 0) := by
        simpa using hv_tend.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ DG u) atTop (𝓝 (DG u)))
      have hR_tend : Tendsto (fun k ↦ R (vSeq k - DG u)) atTop (𝓝 0) := by
        have h1 := (R.continuous.tendsto 0).comp hv_sub_tend
        rwa [map_zero] at h1
      have hd_tend : Tendsto dSeq atTop (𝓝 0) :=
        (continuous_fst.tendsto (0 : H₁ × L)).comp hR_tend
      have hr_tend : Tendsto rSeq atTop (𝓝 0) :=
        ((L.subtypeL.continuous.comp continuous_snd).tendsto (0 : H₁ × L)).comp hR_tend
      let uSeq : ℕ → H₁ := fun k ↦ u + dSeq k
      have hu_tend : Tendsto uSeq atTop (𝓝 u) := by
        simpa [uSeq] using tendsto_const_nhds.add hd_tend
      have hDu_seq : ∀ k, DG (uSeq k) = vSeq k - rSeq k := fun k ↦ by
        dsimp [uSeq]; rw [map_add, eq_sub_of_add_eq (hdr_eq k)]; abel
      have hDGu_tend : Tendsto (fun k ↦ DG (uSeq k)) atTop (𝓝 (DG u)) :=
        (by simpa using hv_tend.sub hr_tend : Tendsto (fun k ↦ vSeq k - rSeq k) atTop
          (𝓝 (DG u))).congr fun k ↦ (hDu_seq k).symm
      let T : Set H₂ := posTangentConeAt D (G xBar)
      have hT_poly : IsPolyhedralSet T := isPolyhedralSet_posTangentConeAt hD (G xBar)
      let K_D : Set H₂ := posTangentConeAt T (DG u)
      have hL_le : L ≤ Convex.linealitySpace K_D :=
        linealitySpace_dirClarkeTangentCone_le_posTangentConeAt hD.isClosed hx (DG u)
      have hev_fr1 : ∀ᶠ k in atTop, yStarSeq k ∈ innerFrechetNormalCone K_D (vSeq k - DG u) := by
        have hv_within : Tendsto vSeq atTop (𝓝[T] (DG u)) :=
          tendsto_nhdsWithin_iff.mpr ⟨hv_tend, Eventually.of_forall hv_mem⟩
        filter_upwards [hv_within.eventually
          (eventually_innerFrechetNormalCone_eq_of_isPolyhedralSet hT_poly hDu)] with k hk
        rw [← hk, mem_innerFrechetNormalCone_iff]; exact hy_fr k
      have hev_lin : ∀ᶠ k in atTop,
          yStarSeq k ∈ innerFrechetNormalCone K_D (DG (uSeq k) - DG u) := by
        filter_upwards [hev_fr1] with k hk
        have hshift := innerFrechetNormalCone_add_mem_linealitySpace (S := K_D)
          (z := vSeq k - DG u) ((Convex.linealitySpace K_D).neg_mem (hL_le (R (vSeq k - DG u)).2.2))
        change innerFrechetNormalCone K_D (vSeq k - DG u + -(rSeq k)) = _ at hshift
        rw [← show (vSeq k - DG u) + -(rSeq k) = DG (uSeq k) - DG u by rw [hDu_seq k]; abel,
          hshift]
        exact hk
      obtain ⟨W, hW0, _, hW_eq, _⟩ :=
        exists_nhds_zero_inter_posTangentConeAt_eq_of_isPolyhedralSet hT_poly hDu
      have hev_T : ∀ᶠ k in atTop, DG (uSeq k) ∈ T := by
        have hdiff_tend : Tendsto (fun k ↦ DG (uSeq k) - DG u) atTop (𝓝 0) := by
          simpa using hDGu_tend.sub (tendsto_const_nhds (x := DG u))
        filter_upwards [hev_lin, hdiff_tend.eventually hW0] with k hk hW
        have hk_K : DG (uSeq k) - DG u ∈ K_D ∩ W := ⟨hk.1, hW⟩
        rw [← hW_eq] at hk_K
        obtain ⟨y, hyT, hy_eq⟩ := hk_K.1
        exact (sub_left_inj.mp hy_eq.symm) ▸ hyT
      have hev_fr2 : ∀ᶠ k in atTop, yStarSeq k ∈ innerFrechetNormalCone T (DG (uSeq k)) := by
        have hwithin : Tendsto (fun k ↦ DG (uSeq k)) atTop (𝓝[T] (DG u)) :=
          tendsto_nhdsWithin_iff.mpr ⟨hDGu_tend, hev_T⟩
        filter_upwards [hev_lin,
          hwithin.eventually (eventually_innerFrechetNormalCone_eq_of_isPolyhedralSet hT_poly hDu)]
          with k hk hfe
        rwa [← hfe] at hk
      obtain ⟨U, hU_open, huU, _, _, _, _, hU⟩ := hsub.exists_isOpen_nhds
      have h_inter := posTangentConeAt_preimage_inter_eq_of_hasDirMSCQ hg_fd
        fun u' hu' ↦ ⟨κ, (hU u' hu').2⟩
      have hev_pre : ∀ᶠ k in atTop,
          DG.adjoint (yStarSeq k) ∈ innerFrechetNormalCone (posTangentConeAt (G ⁻¹' D) xBar)
            (uSeq k) := by
        filter_upwards [hev_fr2, hev_T, hu_tend.eventually (hU_open.mem_nhds huU)]
          with k hk_fr hk_T hk_U
        have hu_k_tan : uSeq k ∈ posTangentConeAt (G ⁻¹' D) xBar := by
          have h1 : uSeq k ∈ DG ⁻¹' T ∩ U := ⟨hk_T, hk_U⟩
          rw [← h_inter] at h1; exact h1.1
        rw [innerFrechetNormalCone_eq_polarCone_posTangentConeAt hu_k_tan,
          posTangentConeAt_posTangentConeAt_preimage_eq_of_isOpen hU_open
            (fun u' hu' ↦ (hU u' hu').2) hg_fd hk_U, Metric.mem_polarCone_iff]
        intro v hv; rw [ContinuousLinearMap.adjoint_inner_left]
        have hk_pol : yStarSeq k ∈ Metric.polarCone (posTangentConeAt T (DG (uSeq k))) := by
          rwa [← innerFrechetNormalCone_eq_polarCone_posTangentConeAt hk_T]
        exact Metric.mem_polarCone_iff.mp hk_pol (DG v) hv
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev_pre
      refine mem_innerLimitingNormalCone_iff_exists_seq.mpr
        ⟨fun k ↦ uSeq (k + N), fun k ↦ DG.adjoint (yStarSeq (k + N)),
          fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1, hu_tend.comp (tendsto_add_atTop_nat N),
          (DG.adjoint.continuous.tendsto yStar).comp (hy_tend.comp (tendsto_add_atTop_nat N)),
          fun k ↦ hN (k + N) (Nat.le_add_left N k)⟩
    exact ⟨Subset.antisymm h12 (heq23.subset.trans (h34.trans h41)), heq23,
      h34.antisymm (h41.trans (h12.trans heq23.subset))⟩
  · have hu_not : u ∉ posTangentConeAt (G ⁻¹' D) xBar := fun h ↦
      hDu ((hmscq.mem_posTangentConeAt_preimage_iff hg_fd).mp h)
    have h3 : innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u) = ∅ :=
      Set.eq_empty_of_forall_notMem fun v hv ↦ hDu
        (mem_of_nonempty_innerLimitingNormalCone (isClosed_posTangentConeAt _ _) ⟨v, hv⟩)
    have h4 : innerLimitingNormalCone (posTangentConeAt (G ⁻¹' D) xBar) u = ∅ :=
      Set.eq_empty_of_forall_notMem fun v hv ↦ hu_not
        (mem_of_nonempty_innerLimitingNormalCone (isClosed_posTangentConeAt _ _) ⟨v, hv⟩)
    change dirLimitingNormalCone (G ⁻¹' D) xBar u =
        DG.adjoint '' dirLimitingNormalCone D (G xBar) (DG u) ∧
      DG.adjoint '' dirLimitingNormalCone D (G xBar) (DG u) =
        DG.adjoint '' innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u) ∧
      DG.adjoint '' innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u) =
        innerLimitingNormalCone (posTangentConeAt (G ⁻¹' D) xBar) u
    rw [dirLimitingNormalCone_of_notMem_posTangentConeAt hu_not,
      dirLimitingNormalCone_of_notMem_posTangentConeAt hDu, h3, h4, Set.image_empty]
    exact ⟨rfl, rfl, rfl⟩
end Section4

/-! ### Section 5: Disjunctive Multipliers, Eq. (39), and Theorem 5.1 -/

section DisjunctiveDefs

/-- The set of directional S-multipliers `\Lambda^s_{x^*}(\bar{x}; u)` for `G ⁻¹' D`. -/
def disjSMultipliers {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (G : H₁ → H₂) (D : Set H₂) (xBar u xStar : H₁) : Set H₂ :=
  {yStar ∈ innerFrechetNormalCone (posTangentConeAt D (G xBar)) (fderiv ℝ G xBar u) |
    xStar = (fderiv ℝ G xBar).adjoint yStar}
theorem disjSMultipliers_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (G : H₁ → H₂) (D : Set H₂) (xBar u xStar : H₁) : disjSMultipliers G D xBar u xStar =
      {yStar ∈ innerFrechetNormalCone (posTangentConeAt D (G xBar)) (fderiv ℝ G xBar u) |
        xStar = (fderiv ℝ G xBar).adjoint yStar} := rfl
@[simp, grind =] theorem mem_disjSMultipliers_iff {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {G : H₁ → H₂} {D : Set H₂} {xBar u xStar : H₁} {y : H₂} :
    y ∈ disjSMultipliers G D xBar u xStar ↔
      y ∈ innerFrechetNormalCone (posTangentConeAt D (G xBar)) (fderiv ℝ G xBar u) ∧
        xStar = (fderiv ℝ G xBar).adjoint y := Iff.rfl

/-- The set of directional M-multipliers `\Lambda_{x^*}(\bar{x}; u)` for `G ⁻¹' D`. -/
def disjMMultipliers {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (G : H₁ → H₂) (D : Set H₂) (xBar u xStar : H₁) : Set H₂ :=
  {yStar ∈ innerLimitingNormalCone (posTangentConeAt D (G xBar)) (fderiv ℝ G xBar u) |
    xStar = (fderiv ℝ G xBar).adjoint yStar}
theorem disjMMultipliers_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (G : H₁ → H₂) (D : Set H₂) (xBar u xStar : H₁) : disjMMultipliers G D xBar u xStar =
      {yStar ∈ innerLimitingNormalCone (posTangentConeAt D (G xBar)) (fderiv ℝ G xBar u) |
        xStar = (fderiv ℝ G xBar).adjoint yStar} := rfl
@[simp, grind =] theorem mem_disjMMultipliers_iff {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {G : H₁ → H₂} {D : Set H₂} {xBar u xStar : H₁} {y : H₂} :
    y ∈ disjMMultipliers G D xBar u xStar ↔
      y ∈ innerLimitingNormalCone (posTangentConeAt D (G xBar)) (fderiv ℝ G xBar u) ∧
        xStar = (fderiv ℝ G xBar).adjoint y := Iff.rfl

/-- The linearization cone
`L_\Gamma(\bar{x}) := {u | fderiv ℝ G xBar u ∈ posTangentConeAt D (G xBar)}`. -/
def disjLinCone {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] (G : H₁ → H₂) (D : Set H₂) (xBar : H₁) : Set H₁ :=
  {u | fderiv ℝ G xBar u ∈ posTangentConeAt D (G xBar)}
theorem disjLinCone_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] (G : H₁ → H₂) (D : Set H₂) (xBar : H₁) :
    disjLinCone G D xBar = {u | fderiv ℝ G xBar u ∈ posTangentConeAt D (G xBar)} := rfl
@[simp, grind =] theorem mem_disjLinCone_iff {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} {xBar u : H₁} :
    u ∈ disjLinCone G D xBar ↔ fderiv ℝ G xBar u ∈ posTangentConeAt D (G xBar) := Iff.rfl

/-- Every directional S-multiplier is a directional M-multiplier. -/
theorem disjSMultipliers_subset_disjMMultipliers {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (G : H₁ → H₂) (D : Set H₂) (xBar u xStar : H₁) :
    disjSMultipliers G D xBar u xStar ⊆ disjMMultipliers G D xBar u xStar :=
  fun _ ⟨hy, hadj⟩ ↦ ⟨innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ hy, hadj⟩

/-- In finite dimension, `disjMMultipliers G D xBar u xStar` is closed. -/
theorem isClosed_disjMMultipliers {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    (G : H₁ → H₂) (D : Set H₂) (xBar u xStar : H₁) :
    IsClosed (disjMMultipliers G D xBar u xStar) :=
  (isClosed_innerLimitingNormalCone _ _).inter
    (isClosed_eq continuous_const (fderiv ℝ G xBar).adjoint.continuous)

/-- Under `HasDirMSCQ G D xBar u` and `ContDiffAt ℝ 1 G xBar`, every direction in
`disjLinCone G D xBar` belongs to `posTangentConeAt (G ⁻¹' D) xBar`. -/
theorem HasDirMSCQ.mem_posTangentConeAt_of_mem_disjLinCone {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} {xBar u : H₁} (hsub : HasDirMSCQ G D xBar u)
    (hg : ContDiffAt ℝ 1 G xBar) (hu : u ∈ disjLinCone G D xBar) :
    u ∈ posTangentConeAt (G ⁻¹' D) xBar :=
  (hsub.mem_posTangentConeAt_preimage_iff (hg.differentiableAt one_ne_zero).hasFDerivAt).mpr
    ((mem_disjLinCone_iff).mp hu)

/-- Disjunctive second-order tangent set preimage formula: for polyhedral `D`, under `HasDirMSCQ
G D xBar u` and `ContDiffAt ℝ 2 G xBar`, `secondOrderTangentSet (G ⁻¹' D) xBar u` equals the
affine preimage of `posTangentConeAt (posTangentConeAt D (G xBar)) (fderiv ℝ G xBar u)`. -/
theorem secondOrderTangentSet_disjunctive_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u : H₁}
    (hsub : HasDirMSCQ G D xBar u) (hg : ContDiffAt ℝ 2 G xBar) :
    secondOrderTangentSet (G ⁻¹' D) xBar u =
      {p | fderiv ℝ G xBar p + fderiv ℝ (fderiv ℝ G) xBar u u ∈
        posTangentConeAt (posTangentConeAt D (G xBar)) (fderiv ℝ G xBar u)} := by
  rw [secondOrderTangentSet_preimage_eq_of_contDiffAt_two hsub hg,
    secondOrderTangentSet_of_isPolyhedralSet hD hsub.mem_preimage]

/-- Nonemptiness of `secondOrderTangentSet (G ⁻¹' D) xBar u` for `u ∈ disjLinCone G D xBar`
under `HasDirMSCQ G D xBar u` and `ContDiffAt ℝ 2 G xBar`. -/
theorem nonempty_secondOrderTangentSet_disjunctive {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u : H₁}
    (hu : u ∈ disjLinCone G D xBar) (hsub : HasDirMSCQ G D xBar u) (hg : ContDiffAt ℝ 2 G xBar) :
    (secondOrderTangentSet (G ⁻¹' D) xBar u).Nonempty := by
  have h0_T2 : (0 : H₂) ∈ secondOrderTangentSet D (G xBar) (fderiv ℝ G xBar u) := by
    rw [secondOrderTangentSet_of_isPolyhedralSet hD hsub.mem_preimage]
    exact zero_mem_posTangentConeAt_of_mem (mem_disjLinCone_iff.mp hu)
  exact nonempty_secondOrderTangentSet_preimage_of_hasDirMSCQ hsub (hg.of_le one_le_two)
    (hg.differentiableAt (by norm_num)).hasFDerivAt
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    ⟨0, h0_T2⟩

/-- Every directional M-multiplier `yStar ∈ disjMMultipliers G D xBar u xStar` yields
`⟪xStar, u⟫_ℝ = 0`. -/
theorem inner_eq_zero_of_mem_disjMMultipliers {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u xStar : H₁}
    (hx : xBar ∈ G ⁻¹' D) {yStar : H₂} (hyStar : yStar ∈ disjMMultipliers G D xBar u xStar) :
    ⟪xStar, u⟫_ℝ = 0 := by
  obtain ⟨hy_in, rfl⟩ := mem_disjMMultipliers_iff.mp hyStar
  rw [← dirLimitingNormalCone_eq_innerLimiting_posTangentConeAt_of_isPolyhedralSet hD hx] at hy_in
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (dirLimitingNormalCone_subset_innerLimitingNormalCone_inter_orthogonal_of_isPolyhedralSet
    hD hx hy_in).2

end DisjunctiveDefs

section Theorem51

/-- Disjunctive indicator second subderivative as negative support function: for a polyhedral set
`D`, `u ∈ disjLinCone G D xBar`, `HasDirMSCQ G D xBar u`, `ContDiffAt ℝ 2 G xBar`, and `⟪xStar,
u⟫_ℝ = 0`, `secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u` equals `-supportFun (innerₗ
H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar`. -/
theorem secondSubderiv_charIndicator_disjunctive_eq_neg_supportFun {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u xStar : H₁}
    (hu : u ∈ disjLinCone G D xBar) (hsub : HasDirMSCQ G D xBar u) (hg : ContDiffAt ℝ 2 G xBar)
    (hxStar : ⟪xStar, u⟫_ℝ = 0) :
    secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
      -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar := by
  have hx : xBar ∈ G ⁻¹' D := hsub.mem_preimage
  have hu_tan : u ∈ posTangentConeAt (G ⁻¹' D) xBar :=
    HasDirMSCQ.mem_posTangentConeAt_of_mem_disjLinCone hsub (hg.of_le one_le_two) hu
  refine le_antisymm
    ((secondSubderiv_charIndicator_le_neg_supportFun_iff hx).mpr (Or.inl ⟨hu_tan, hxStar.ge⟩)) ?_
  rcases eq_or_ne (secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u) ⊤ with htop | hne_top
  · rw [htop]; exact le_top
  let DG := fderiv ℝ G xBar; let D2G := fderiv ℝ (fderiv ℝ G) xBar
  have hg1 : ContDiffAt ℝ 1 G xBar := hg.of_le one_le_two
  have hg_fd : HasFDerivAt G DG xBar := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hg2 : HasFDerivAt (fderiv ℝ G) D2G xBar :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hbound_b : ∀ b : ℝ, secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u < (b : EReal) →
      -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≤ (b : EReal) := by
    intro b hb
    rw [secondSubderiv_charIndicator_eq_liminf hx] at hb
    have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hb
    have hex : ∀ k : ℕ, ∃ (t : ℝ) (u' : H₁), 0 < t ∧ t < (1 : ℝ) / ((k : ℝ) + 1) ∧
        ‖u' - u‖ < (1 : ℝ) / ((k : ℝ) + 1) ∧ xBar + t • u' ∈ G ⁻¹' D ∧
        -2 * ⟪xStar, u'⟫_ℝ / t < b := fun k ↦ by
      have hk_pos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := inv_nat_pos k
      obtain ⟨⟨t, u'⟩, hlt, ⟨ht_pos, ht_lt⟩, hu'_ball⟩ := (hfreq.and_eventually
        (Filter.prod_mem_prod (Ioo_mem_nhdsGT hk_pos) (Metric.ball_mem_nhds u hk_pos))).exists
      classical by_cases hmem : xBar + t • u' ∈ G ⁻¹' D
      · simp only [hmem, ↓reduceIte, EReal.coe_lt_coe_iff] at hlt
        exact ⟨t, u', ht_pos, ht_lt,
          by simpa [Metric.mem_ball, dist_eq_norm] using hu'_ball, hmem, hlt⟩
      · simp only [hmem, ↓reduceIte, not_top_lt] at hlt
    choose t uSeq ht_pos ht_lt hu_lt hxmem hlt_b using hex
    have ht0 : Tendsto t atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ (ht_lt k).le) tendsto_inv_nat
    have hu_tend : Tendsto uSeq atTop (𝓝 u) := tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hu_lt k).le) tendsto_inv_nat)
    let rSeq : ℕ → H₂ := fun k ↦ ((1 / 2 : ℝ) * t k ^ 2)⁻¹ •
      (G (xBar + t k • uSeq k) - (G xBar + t k • DG (uSeq k) + ((1 / 2 : ℝ) * t k ^ 2) • D2G u u))
    have hr_tend : Tendsto rSeq atTop (𝓝 0) :=
      second_order_taylor_remainder_secant hg1 hg_fd hg2 ht_pos ht0 hu_tend
    obtain ⟨W, hW0, _, hW_eq, _⟩ :=
      exists_nhds_zero_inter_posTangentConeAt_eq_of_isPolyhedralSet hD hx
    let T : Set H₂ := posTangentConeAt D (G xBar)
    have hT_poly : IsPolyhedralSet T := isPolyhedralSet_posTangentConeAt hD (G xBar)
    obtain ⟨W', hW'0, _, hW'_eq, _⟩ := exists_nhds_zero_inter_posTangentConeAt_eq_of_isPolyhedralSet
      hT_poly (mem_disjLinCone_iff.mp hu)
    have hG_diff_tend : Tendsto (fun k ↦ G (xBar + t k • uSeq k) - G xBar) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ xBar + t k • uSeq k) atTop (𝓝 xBar) := by
        simpa using tendsto_const_nhds.add (ht0.smul hu_tend)
      simpa using (hg.continuousAt.tendsto.comp h1).sub (tendsto_const_nhds (x := G xBar))
    have hq_tend : Tendsto (fun k ↦ DG (uSeq k) + ((1 / 2 : ℝ) * t k) • (D2G u u + rSeq k) - DG u)
        atTop (𝓝 0) := by
      simpa using (((DG.continuous.tendsto u).comp hu_tend).add
        ((tendsto_const_nhds.mul ht0).smul (tendsto_const_nhds.add hr_tend))).sub
          (tendsto_const_nhds (x := DG u))
    have hev_rk : ∀ᶠ k in atTop,
        DG ((2 / t k) • (uSeq k - u)) + D2G u u + rSeq k ∈ posTangentConeAt T (DG u) := by
      filter_upwards [hG_diff_tend.eventually hW0, hq_tend.eventually hW'0] with k hWk hW'k
      have hGk_T : G (xBar + t k • uSeq k) - G xBar ∈ T := by
        have h1 : G (xBar + t k • uSeq k) - G xBar ∈ ((fun y ↦ y - G xBar) '' D) ∩ W :=
          ⟨⟨G (xBar + t k • uSeq k), hxmem k, rfl⟩, hWk⟩
        rw [hW_eq] at h1; exact h1.1
      have hscaled_T : DG (uSeq k) + ((1 / 2 : ℝ) * t k) • (D2G u u + rSeq k) ∈ T := by
        have h1 := smul_mem_posTangentConeAt hGk_T (inv_pos.mpr (ht_pos k)).le
        have hhalf_ne : (1 / 2 : ℝ) * t k ^ 2 ≠ 0 :=
          mul_ne_zero (by norm_num) (pow_ne_zero 2 (ht_pos k).ne')
        have hsum : G (xBar + t k • uSeq k) - G xBar =
            t k • DG (uSeq k) + ((1 / 2 : ℝ) * t k ^ 2) • (D2G u u + rSeq k) := by
          dsimp [rSeq]; rw [smul_add, smul_smul, mul_inv_cancel₀ hhalf_ne, one_smul]; abel
        have heq : (t k)⁻¹ • (G (xBar + t k • uSeq k) - G xBar) =
            DG (uSeq k) + ((1 / 2 : ℝ) * t k) • (D2G u u + rSeq k) := by
          rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul, smul_smul]
          congr 2; field_simp [(ht_pos k).ne']
        rwa [heq] at h1
      have hsub_K : DG (uSeq k) + ((1 / 2 : ℝ) * t k) • (D2G u u + rSeq k) - DG u ∈
          posTangentConeAt T (DG u) := by
        have h1 : DG (uSeq k) + ((1 / 2 : ℝ) * t k) • (D2G u u + rSeq k) - DG u ∈
            ((fun y ↦ y - DG u) '' T) ∩ W' := ⟨⟨_, hscaled_T, rfl⟩, hW'k⟩
        rw [hW'_eq] at h1; exact h1.1
      have hhalf_t_ne : (1 / 2 : ℝ) * t k ≠ 0 := mul_ne_zero (by norm_num) (ht_pos k).ne'
      have h2 := smul_mem_posTangentConeAt hsub_K
        (inv_pos.mpr (mul_pos (by positivity : (0 : ℝ) < 1 / 2) (ht_pos k))).le
      have heq2 : ((1 / 2 : ℝ) * t k)⁻¹ •
            (DG (uSeq k) + ((1 / 2 : ℝ) * t k) • (D2G u u + rSeq k) - DG u) =
          DG ((2 / t k) • (uSeq k - u)) + D2G u u + rSeq k := by
        have hc : ((1 / 2 : ℝ) * t k)⁻¹ = 2 / t k := by field_simp [(ht_pos k).ne']
        rw [show DG (uSeq k) + ((1 / 2 : ℝ) * t k) • (D2G u u + rSeq k) - DG u =
          (DG (uSeq k) - DG u) + ((1 / 2 : ℝ) * t k) • (D2G u u + rSeq k) by abel,
          smul_add, smul_smul, inv_mul_cancel₀ hhalf_t_ne, one_smul, hc, map_smul, map_sub]; abel
      rwa [heq2] at h2
    obtain ⟨κ, hsub_with⟩ := hsub
    have hT2_ne := nonempty_secondOrderTangentSet_disjunctive hD hu ⟨κ, hsub_with⟩ hg
    let wSeq : ℕ → H₁ := fun k ↦ (2 / t k) • (uSeq k - u)
    choose pSeq hpSeq_mem hpSeq_dist using fun k : ℕ ↦
      (isClosed_secondOrderTangentSet _ _ _).exists_infDist_eq_dist hT2_ne (wSeq k)
    have hp_err : ∀ᶠ k in atTop, ‖wSeq k - pSeq k‖ ≤ κ * ‖rSeq k‖ := by
      filter_upwards [hev_rk] with k hk
      have hinf := infDist_secondOrderTangentSet_preimage_le_of_hasDirMSCQWith hsub_with
        hg1 hg_fd hg2 (p := wSeq k)
      have hrhs : Metric.infDist (DG (wSeq k) + D2G u u) (secondOrderTangentSet D (G xBar) (DG u)) ≤
          ‖rSeq k‖ := by
        rw [secondOrderTangentSet_of_isPolyhedralSet hD hx (DG u)]
        have hdist : dist (DG (wSeq k) + D2G u u) (DG (wSeq k) + D2G u u + rSeq k) = ‖rSeq k‖ := by
          rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
        exact hdist ▸ Metric.infDist_le_dist_of_mem (x := DG (wSeq k) + D2G u u) hk
      rw [hpSeq_dist k, dist_eq_norm] at hinf
      exact hinf.trans (mul_le_mul_of_nonneg_left hrhs hsub_with.pos.le)
    have hle_ev : ∀ᶠ k in atTop,
        -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≤
          ((b + ‖xStar‖ * (κ * ‖rSeq k‖) : ℝ) : EReal) := by
      filter_upwards [hp_err] with k hk_err
      have hneg_sup : -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≤
          ((-⟪xStar, pSeq k⟫_ℝ : ℝ) : EReal) := by
        rw [EReal.neg_le, EReal.coe_neg, neg_neg, real_inner_comm]
        exact le_supportFun (innerₗ H₁) (hpSeq_mem k) xStar
      have h1 : -⟪xStar, wSeq k⟫_ℝ < b := by
        have heq : -⟪xStar, wSeq k⟫_ℝ = -2 * ⟪xStar, uSeq k⟫_ℝ / t k := by
          dsimp [wSeq]; rw [real_inner_smul_right, inner_sub_right, hxStar, sub_zero]; ring
        rw [heq]; exact hlt_b k
      have h2 : -⟪xStar, pSeq k⟫_ℝ ≤ -⟪xStar, wSeq k⟫_ℝ + ‖xStar‖ * (κ * ‖rSeq k‖) := by
        have hcs := abs_real_inner_le_norm xStar (wSeq k - pSeq k); rw [inner_sub_right] at hcs
        linarith [(abs_le.mp hcs).2, mul_le_mul_of_nonneg_left hk_err (norm_nonneg xStar)]
      exact hneg_sup.trans (EReal.coe_le_coe_iff.mpr (by linarith))
    have hlim_r : Tendsto (fun k ↦ b + ‖xStar‖ * (κ * ‖rSeq k‖)) atTop (𝓝 b) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ b) atTop (𝓝 b)).add
        ((hr_tend.norm.const_mul κ).const_mul ‖xStar‖)
    exact ge_of_tendsto (EReal.tendsto_coe.mpr hlim_r) hle_ev
  cases hval : secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u with
  | top => exact absurd hval hne_top
  | bot =>
    have hbot : -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar = ⊥ :=
      (EReal.eq_bot_iff_forall_lt _).mpr fun r ↦
        (hbound_b (r - 1) (hval ▸ EReal.bot_lt_coe _)).trans_lt
          (EReal.coe_lt_coe_iff.mpr (sub_one_lt r))
    exact hbot.le
  | coe r =>
    exact EReal.le_of_forall_lt_iff_le.mp fun s hs ↦ hbound_b s (hval ▸ hs)

private lemma exists_disjMMultiplier_of_supportFun_finite {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u xStar : H₁} {κ : ℝ}
    (hu : u ∈ disjLinCone G D xBar) (hsub : HasDirMSCQWith G D xBar u κ)
    (hg : ContDiffAt ℝ 2 G xBar)
    (hxStar : supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
      supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤) :
    ∃ yStar ∈ disjMMultipliers G D xBar u xStar, ‖yStar‖ ≤ κ * ‖xStar‖ ∧
      secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
        (⟪yStar, fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ : EReal) ∧
      xStar ∈ dirProximalNormalCone (G ⁻¹' D) xBar u := by
  have hx : xBar ∈ G ⁻¹' D := hsub.mem_preimage
  have hT2_ne := nonempty_secondOrderTangentSet_disjunctive hD hu ⟨κ, hsub⟩ hg
  let DG := fderiv ℝ G xBar; let D2G := fderiv ℝ (fderiv ℝ G) xBar
  let K_D : Set H₂ := posTangentConeAt (posTangentConeAt D (G xBar)) (DG u)
  let A : H₁ →ᴬ[ℝ] H₂ := DG.toContinuousAffineMap + ContinuousAffineMap.const ℝ H₁ (D2G u u)
  have hA_pre : A ⁻¹' K_D = secondOrderTangentSet (G ⁻¹' D) xBar u := by
    rw [secondOrderTangentSet_disjunctive_eq hD ⟨κ, hsub⟩ hg]
    ext p; simp [A, K_D, DG, D2G]
  have hKD_poly : IsPolyhedralSet K_D :=
    isPolyhedralSet_posTangentConeAt (isPolyhedralSet_posTangentConeAt hD (G xBar)) (DG u)
  have hbdd : BddAbove ((fun p ↦ ⟪xStar, p⟫_ℝ) '' (A ⁻¹' K_D)) := by
    refine ⟨(supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar).toReal, ?_⟩
    rintro _ ⟨p, hp, rfl⟩; rw [hA_pre] at hp
    have hle := le_supportFun (innerₗ H₁) hp xStar
    rwa [← EReal.coe_toReal hxStar.2 hxStar.1, innerₗ_apply_apply, real_inner_comm,
      EReal.coe_le_coe_iff] at hle
  obtain ⟨pBar, hpBar_mem, hpBar_max⟩ :=
    exists_isMaxOn_inner_of_isPolyhedralSet_preimage_of_bddAbove hKD_poly A xStar
      (hA_pre ▸ hT2_ne) hbdd
  have hfr_pBar : xStar ∈ innerFrechetNormalCone (A ⁻¹' K_D) pBar := by
    rw [mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨hpBar_mem, fun ε hε ↦ ⟨1, zero_lt_one, fun p hp _ ↦ ?_⟩⟩
    rw [inner_sub_right]
    exact (sub_nonpos.mpr (hpBar_max hp)).trans (mul_nonneg hε.le (norm_nonneg _))
  have hg1 : ContDiffAt ℝ 1 G xBar := hg.of_le one_le_two
  have hg_fd : HasFDerivAt G DG xBar := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hg2 : HasFDerivAt (fderiv ℝ G) D2G xBar :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hsub_aff : ∀ q : H₁,
      Metric.infDist q {q' | DG q' + D2G u u ∈ K_D} ≤ κ * Metric.infDist (DG q + D2G u u) K_D := by
    intro q
    have h1 := infDist_secondOrderTangentSet_preimage_le_of_hasDirMSCQWith hsub
      hg1 hg_fd hg2 (p := q)
    rwa [secondOrderTangentSet_disjunctive_eq hD ⟨κ, hsub⟩ hg,
      secondOrderTangentSet_of_isPolyhedralSet hD hx] at h1
  obtain ⟨yStar, hyStar_KD, hyStar_adj, hyStar_norm⟩ :=
    exists_mem_limitingNormalCone_of_infDist_affine_preimage_le DG (D2G u u)
      (isClosed_posTangentConeAt _ _) hpBar_mem hsub.pos zero_lt_one (fun q _ ↦ hsub_aff q)
      hfr_pBar
  have hyStar_T : yStar ∈ innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u) := by
    rw [innerLimitingNormalCone_posTangentConeAt_eq_secondOrder_of_isPolyhedralSet hD hx (DG u),
      secondOrderTangentSet_of_isPolyhedralSet hD hx (DG u)]
    exact innerLimitingNormalCone_cone_subset_zero
      (fun _ hc _ hy ↦ smul_mem_posTangentConeAt hy hc.le) (DG pBar + D2G u u) hyStar_KD
  have hyStar_M : yStar ∈ disjMMultipliers G D xBar u xStar :=
    mem_disjMMultipliers_iff.mpr ⟨hyStar_T, hyStar_adj.symm⟩
  have h_orth : ⟪xStar, u⟫_ℝ = 0 := inner_eq_zero_of_mem_disjMMultipliers hD hx hyStar_M
  have hyStar_cone0 : ⟪yStar, DG pBar + D2G u u⟫_ℝ = 0 :=
    inner_eq_zero_of_mem_innerLimitingNormalCone_cone
      (fun _ hc _ hy ↦ smul_mem_posTangentConeAt hy hc.le) hyStar_KD
  have hval_eq : -⟪xStar, pBar⟫_ℝ = ⟪yStar, D2G u u⟫_ℝ := by
    have h1 : ⟪xStar, pBar⟫_ℝ = ⟪yStar, DG pBar⟫_ℝ := by
      rw [← hyStar_adj, ContinuousLinearMap.adjoint_inner_left]
    rw [inner_add_right] at hyStar_cone0; linarith
  have hsup_eq : supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar =
      (⟪xStar, pBar⟫_ℝ : EReal) := by
    refine le_antisymm ((supportFun_le_iff _).mpr fun p hp ↦ ?_) ?_
    · rw [innerₗ_apply_apply, real_inner_comm, EReal.coe_le_coe_iff]
      exact hpBar_max (hA_pre ▸ hp)
    · simpa [innerₗ_apply_apply, real_inner_comm] using
        le_supportFun (innerₗ H₁) (hA_pre ▸ hpBar_mem) xStar
  have hsub_eq : secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
      (⟪yStar, D2G u u⟫_ℝ : EReal) := by
    rw [secondSubderiv_charIndicator_disjunctive_eq_neg_supportFun hD hu ⟨κ, hsub⟩ hg h_orth,
      hsup_eq, ← EReal.coe_neg, hval_eq]
  exact ⟨yStar, hyStar_M, hyStar_norm, hsub_eq,
    mem_dirProximalNormalCone_of_secondSubderiv_charIndicator_ne_top
      (hsub_eq ▸ EReal.coe_ne_bot _) (hsub_eq ▸ EReal.coe_ne_top _)⟩

/-- Effective domain of the disjunctive second-order tangent support function:
`dom σ_{T²_Γ(xBar; u)} = dirProximalNormalCone (G ⁻¹' D) xBar u` and it equals
`innerFrechetNormalCone (posTangentConeAt (G ⁻¹' D) xBar) u`. -/
theorem setOf_supportFun_secondOrderTangentSet_disjunctive_ne_bot_ne_top {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u : H₁}
    (hu : u ∈ disjLinCone G D xBar) (hsub : HasDirMSCQ G D xBar u) (hg : ContDiffAt ℝ 2 G xBar) :
    {xStar | supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
        supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤} =
        dirProximalNormalCone (G ⁻¹' D) xBar u ∧
      dirProximalNormalCone (G ⁻¹' D) xBar u =
        innerFrechetNormalCone (posTangentConeAt (G ⁻¹' D) xBar) u := by
  have hx : xBar ∈ G ⁻¹' D := hsub.mem_preimage
  have hu_tan : u ∈ posTangentConeAt (G ⁻¹' D) xBar :=
    HasDirMSCQ.mem_posTangentConeAt_of_mem_disjLinCone hsub (hg.of_le one_le_two) hu
  have hT2_ne := nonempty_secondOrderTangentSet_disjunctive hD hu hsub hg
  let DG := fderiv ℝ G xBar; let D2G := fderiv ℝ (fderiv ℝ G) xBar
  have hg_fd : HasFDerivAt G DG xBar := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have h1 : dirProximalNormalCone (G ⁻¹' D) xBar u ⊆
      innerFrechetNormalCone (posTangentConeAt (G ⁻¹' D) xBar) u :=
    dirProximalNormalCone_subset_innerFrechetNormalCone_posTangentConeAt _ _ _
  have h2 : innerFrechetNormalCone (posTangentConeAt (G ⁻¹' D) xBar) u ⊆
      {xStar | supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
        supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤} := by
    intro xStar hxStar
    obtain ⟨p₀, hp₀⟩ := hT2_ne
    have hne_bot : supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ :=
      fun hbot ↦ EReal.coe_ne_bot _ (le_bot_iff.mp (hbot ▸ le_supportFun (innerₗ H₁) hp₀ xStar))
    let K_D : Set H₂ := posTangentConeAt (posTangentConeAt D (G xBar)) (DG u)
    have hKD_poly : IsPolyhedralSet K_D :=
      isPolyhedralSet_posTangentConeAt (isPolyhedralSet_posTangentConeAt hD (G xBar)) (DG u)
    have h0_KD : (0 : H₂) ∈ K_D := zero_mem_posTangentConeAt_of_mem (mem_disjLinCone_iff.mp hu)
    obtain ⟨κ', hκ', hglob⟩ := closed_polyhedral_cone_preimage_global_subreg DG hKD_poly h0_KD
      fun c hc _ hy ↦ smul_mem_posTangentConeAt hy hc
    obtain ⟨κ₀, hsub_with⟩ := hsub
    obtain ⟨U, hU_open, huU, _, _, _, _, hU⟩ := hsub_with.exists_isOpen_nhds
    have hxStar_pol : xStar ∈ Metric.polarCone {q | DG q ∈ K_D} := by
      change xStar ∈ Metric.polarCone (DG ⁻¹' posTangentConeAt (posTangentConeAt D (G xBar)) (DG u))
      rwa [← posTangentConeAt_posTangentConeAt_preimage_eq_of_isOpen hU_open
        (fun u' hu' ↦ (hU u' hu').2) hg_fd huU,
        ← innerFrechetNormalCone_eq_polarCone_posTangentConeAt hu_tan]
    have hsup_le : supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≤
        ((‖xStar‖ * (κ' * ‖D2G u u‖ + 1) : ℝ) : EReal) := by
      rw [supportFun_le_iff]; intro p hp
      rw [secondOrderTangentSet_disjunctive_eq hD ⟨κ₀, hsub_with⟩ hg] at hp
      have hinf_p : Metric.infDist p {q | DG q ∈ K_D} ≤ κ' * ‖D2G u u‖ := by
        have h2' : Metric.infDist (DG p) K_D ≤ ‖D2G u u‖ := by
          have hdeq : dist (DG p) (DG p + D2G u u) = ‖D2G u u‖ := by
            rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
          exact hdeq ▸ Metric.infDist_le_dist_of_mem (x := DG p) hp
        exact (hglob p).trans (mul_le_mul_of_nonneg_left h2' hκ'.le)
      have h0_pre : (0 : H₁) ∈ {q | DG q ∈ K_D} := by
        change DG 0 ∈ K_D; rw [map_zero]; exact h0_KD
      obtain ⟨pTilde, hpTilde_mem, hpTilde_dist⟩ :=
        (Metric.infDist_lt_iff ⟨0, h0_pre⟩).mp (lt_add_of_pos_right _ zero_lt_one)
      have hpol_le : ⟪xStar, pTilde⟫_ℝ ≤ 0 :=
        Metric.mem_polarCone_iff.mp hxStar_pol pTilde hpTilde_mem
      have hnorm : ‖p - pTilde‖ ≤ κ' * ‖D2G u u‖ + 1 := by
        rw [← dist_eq_norm]; linarith [hpTilde_dist, hinf_p]
      rw [innerₗ_apply_apply, real_inner_comm]
      have hsplit : ⟪xStar, p⟫_ℝ = ⟪xStar, pTilde⟫_ℝ + ⟪xStar, p - pTilde⟫_ℝ := by
        rw [← inner_add_right, add_sub_cancel]
      have hmul := mul_le_mul_of_nonneg_left hnorm (norm_nonneg xStar)
      have hcs := real_inner_le_norm xStar (p - pTilde)
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    exact ⟨hne_bot, fun htop ↦ EReal.coe_ne_top _ (top_le_iff.mp (htop ▸ hsup_le))⟩
  have h3 : {xStar | supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
      supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤} ⊆
      dirProximalNormalCone (G ⁻¹' D) xBar u := fun xStar hxStar ↦ by
    obtain ⟨κ, hsub_with⟩ := hsub
    exact (exists_disjMMultiplier_of_supportFun_finite hD hu hsub_with hg hxStar).choose_spec.2.2.2
  exact ⟨Subset.antisymm h3 (h1.trans h2), Subset.antisymm h1 (h2.trans h3)⟩

private lemma compact_mult_bounds_of_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} {xBar u xStar : H₁} {κ : ℝ} {v : EReal}
    {yStar : H₂} (hyStar_M : yStar ∈ disjMMultipliers G D xBar u xStar)
    (hyStar_norm : ‖yStar‖ ≤ κ * ‖xStar‖)
    (hv : v = (⟪yStar, fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ : EReal)) :
    let K := disjMMultipliers G D xBar u xStar ∩ Metric.closedBall 0 (κ * ‖xStar‖)
    let D2G := fderiv ℝ (fderiv ℝ G) xBar
    K.Nonempty ∧ IsCompact K ∧
      sInf ((fun y ↦ ⟪y, D2G u u⟫_ℝ) '' K) ≤ v.toReal ∧
      v.toReal ≤ sSup ((fun y ↦ ⟪y, D2G u u⟫_ℝ) '' K) ∧
      (⨅ y ∈ K, (⟪y, D2G u u⟫_ℝ : EReal)) ≤ v ∧
      v ≤ ⨆ y ∈ K, (⟪y, D2G u u⟫_ℝ : EReal) := by
  intro K D2G
  have hyStar_K : yStar ∈ K := ⟨hyStar_M, by simpa [Metric.mem_closedBall, dist_zero_right]⟩
  have hK_cpct : IsCompact K :=
    (isCompact_closedBall 0 (κ * ‖xStar‖)).inter_left (isClosed_disjMMultipliers G D xBar u xStar)
  have him_cpct : IsCompact ((fun y ↦ ⟪y, D2G u u⟫_ℝ) '' K) :=
    hK_cpct.image ((continuous_id (X := H₂)).inner continuous_const)
  have hv_toReal : v.toReal = ⟪yStar, D2G u u⟫_ℝ := by rw [hv, EReal.toReal_coe]
  refine ⟨⟨yStar, hyStar_K⟩, hK_cpct, ?_, ?_, ?_, ?_⟩
  · rw [hv_toReal]; exact csInf_le him_cpct.bddBelow ⟨yStar, hyStar_K, rfl⟩
  · rw [hv_toReal]; exact le_csSup him_cpct.bddAbove ⟨yStar, hyStar_K, rfl⟩
  · rw [hv]; exact biInf_le (fun y ↦ (⟪y, D2G u u⟫_ℝ : EReal)) hyStar_K
  · rw [hv]; exact le_biSup (fun y ↦ (⟪y, D2G u u⟫_ℝ : EReal)) hyStar_K

private lemma eq_22_disjSMultipliers_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u xStar : H₁}
    (hu : u ∈ disjLinCone G D xBar) (hsub : HasDirMSCQ G D xBar u) (hg : ContDiffAt ℝ 2 G xBar) :
    ⨆ yStar ∈ disjSMultipliers G D xBar u xStar,
        (⟪yStar, fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ : EReal) ≤
      secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u := by
  refine iSup₂_le fun yStar hyStar ↦ ?_
  obtain ⟨hy_fr, hadj⟩ := mem_disjSMultipliers_iff.mp hyStar
  have hx : xBar ∈ G ⁻¹' D := hsub.mem_preimage
  have hy_pol : yStar ∈ Metric.polarCone
      (posTangentConeAt (posTangentConeAt D (G xBar)) (fderiv ℝ G xBar u)) := by
    rwa [← innerFrechetNormalCone_eq_polarCone_posTangentConeAt (mem_disjLinCone_iff.mp hu)]
  have h_orth := inner_eq_zero_of_mem_disjMMultipliers hD hx
    (disjSMultipliers_subset_disjMMultipliers G D xBar u xStar hyStar)
  rw [secondSubderiv_charIndicator_disjunctive_eq_neg_supportFun hD hu hsub hg h_orth, EReal.le_neg,
    supportFun_le_iff]
  intro p hp; rw [secondOrderTangentSet_disjunctive_eq hD hsub hg] at hp
  have hle0 := Metric.mem_polarCone_iff.mp hy_pol _ hp
  rw [inner_add_right, ← ContinuousLinearMap.adjoint_inner_left, ← hadj] at hle0
  rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  linarith

private lemma compact_subseq_disjMMultipliers_of_dirSubregModulus {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} {xBar u xStar : H₁} {v : EReal}
    (hex : ∀ n : ℕ, ∃ yStar ∈ disjMMultipliers G D xBar u xStar,
      ‖yStar‖ ≤ (dirSubregModulus G D xBar u + 1 / ((n : ℝ) + 1)) * ‖xStar‖ ∧
      v = (⟪yStar, fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ : EReal)) :
    ∃ yStar ∈ disjMMultipliers G D xBar u xStar,
      ‖yStar‖ ≤ dirSubregModulus G D xBar u * ‖xStar‖ ∧
      v = (⟪yStar, fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ : EReal) := by
  choose ySeq hy_mem hy_norm hv_eq using hex
  let R : ℝ := (dirSubregModulus G D xBar u + 1) * ‖xStar‖
  have hball : ∀ n, ySeq n ∈ Metric.closedBall (0 : H₂) R := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact (hy_norm n).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨yStar, _, φ, hφ_mono, hy_lim⟩ := (isCompact_closedBall (0 : H₂) R).tendsto_subseq hball
  have hy_in : yStar ∈ disjMMultipliers G D xBar u xStar :=
    (isClosed_disjMMultipliers G D xBar u xStar).mem_of_tendsto hy_lim
      (Eventually.of_forall fun k ↦ hy_mem (φ k))
  have hy_bd : ‖yStar‖ ≤ dirSubregModulus G D xBar u * ‖xStar‖ := by
    have hlim_r : Tendsto (fun k ↦ (dirSubregModulus G D xBar u + 1 / ((φ k : ℝ) + 1)) * ‖xStar‖)
        atTop (𝓝 (dirSubregModulus G D xBar u * ‖xStar‖)) := by
      simpa using ((tendsto_const_nhds.add
        (tendsto_inv_nat.comp hφ_mono.tendsto_atTop)).mul_const ‖xStar‖)
    exact le_of_tendsto_of_tendsto hy_lim.norm hlim_r (Eventually.of_forall fun k ↦ hy_norm (φ k))
  have hv_lim : Tendsto (fun k ↦ (⟪ySeq (φ k), fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ : EReal)) atTop
      (𝓝 (⟪yStar, fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ : EReal)) :=
    EReal.tendsto_coe.mpr
      ((((continuous_id (X := H₂)).inner continuous_const).tendsto yStar).comp hy_lim)
  exact ⟨yStar, hy_in, hy_bd, tendsto_nhds_unique tendsto_const_nhds
    (hv_lim.congr fun k ↦ (hv_eq (φ k)).symm)⟩

/-- Disjunctive indicator second-subderivative multiplier bounds (`HasDirMSCQWith` form): under
`HasDirMSCQWith G D xBar u κ`, for every `xStar` in the finiteness domain of `supportFun (innerₗ
H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u)`, the bounded multiplier set `disjMMultipliers G D
xBar u xStar ∩ Metric.closedBall 0 (κ * ‖xStar‖)` is nonempty and compact, two-sided M-multiplier
and S-multiplier bounds hold (in both `ℝ` and `EReal`), and the second subderivative is attained
by some multiplier `yStar ∈ disjMMultipliers G D xBar u xStar` with `‖yStar‖ ≤ κ * ‖xStar‖`. -/
theorem secondSubderiv_charIndicator_disjunctive_bounds_of_hasDirMSCQWith {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u xStar : H₁} {κ : ℝ}
    (hu : u ∈ disjLinCone G D xBar) (hsub : HasDirMSCQWith G D xBar u κ)
    (hg : ContDiffAt ℝ 2 G xBar)
    (hxStar : supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
      supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤) :
    let K := disjMMultipliers G D xBar u xStar ∩ Metric.closedBall 0 (κ * ‖xStar‖)
    let D2G := fderiv ℝ (fderiv ℝ G) xBar
    K.Nonempty ∧ IsCompact K ∧ secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
        -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ∧
      sInf ((fun yStar ↦ ⟪yStar, D2G u u⟫_ℝ) '' K) ≤
        (secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u).toReal ∧
      (secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u).toReal ≤
        sSup ((fun yStar ↦ ⟪yStar, D2G u u⟫_ℝ) '' K) ∧
      (⨅ yStar ∈ K, (⟪yStar, D2G u u⟫_ℝ : EReal)) ≤
        secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u ∧
      secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u ≤
        ⨆ yStar ∈ K, (⟪yStar, D2G u u⟫_ℝ : EReal) ∧
      ⨆ yStar ∈ disjSMultipliers G D xBar u xStar, (⟪yStar, D2G u u⟫_ℝ : EReal) ≤
        secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u ∧
      ∃ yStar ∈ disjMMultipliers G D xBar u xStar, ‖yStar‖ ≤ κ * ‖xStar‖ ∧
        secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u = (⟪yStar, D2G u u⟫_ℝ : EReal) := by
  obtain ⟨yStar, hyStar_M, hyStar_norm, hval, _⟩ :=
    exists_disjMMultiplier_of_supportFun_finite hD hu hsub hg hxStar
  obtain ⟨hne, hcpct, hsInf, hsSup, hiInf, hiSup⟩ :=
    compact_mult_bounds_of_eq hyStar_M hyStar_norm hval
  exact ⟨hne, hcpct, secondSubderiv_charIndicator_disjunctive_eq_neg_supportFun hD hu ⟨κ, hsub⟩ hg
    (inner_eq_zero_of_mem_disjMMultipliers hD hsub.mem_preimage hyStar_M),
    hsInf, hsSup, hiInf, hiSup, eq_22_disjSMultipliers_le hD hu ⟨κ, hsub⟩ hg,
    yStar, hyStar_M, hyStar_norm, hval⟩

/-- Disjunctive indicator second-subderivative multiplier bounds (`dirSubregModulus` form):
same exact bounds and attainment for `κ := dirSubregModulus G D xBar u`, obtained by compact
subsequence limit as `κ_n ↓ dirSubregModulus G D xBar u`. -/
theorem secondSubderiv_charIndicator_disjunctive_bounds_dirSubregModulus {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u xStar : H₁}
    (hu : u ∈ disjLinCone G D xBar) (hsub : HasDirMSCQ G D xBar u) (hg : ContDiffAt ℝ 2 G xBar)
    (hxStar : supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
      supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤) :
    let κ := dirSubregModulus G D xBar u
    let K := disjMMultipliers G D xBar u xStar ∩ Metric.closedBall 0 (κ * ‖xStar‖)
    let D2G := fderiv ℝ (fderiv ℝ G) xBar
    K.Nonempty ∧ IsCompact K ∧ secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u =
        -supportFun (innerₗ H₁) (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ∧
      sInf ((fun yStar ↦ ⟪yStar, D2G u u⟫_ℝ) '' K) ≤
        (secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u).toReal ∧
      (secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u).toReal ≤
        sSup ((fun yStar ↦ ⟪yStar, D2G u u⟫_ℝ) '' K) ∧
      (⨅ yStar ∈ K, (⟪yStar, D2G u u⟫_ℝ : EReal)) ≤
        secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u ∧
      secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u ≤
        ⨆ yStar ∈ K, (⟪yStar, D2G u u⟫_ℝ : EReal) ∧
      ⨆ yStar ∈ disjSMultipliers G D xBar u xStar, (⟪yStar, D2G u u⟫_ℝ : EReal) ≤
        secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u ∧
      ∃ yStar ∈ disjMMultipliers G D xBar u xStar, ‖yStar‖ ≤ κ * ‖xStar‖ ∧
        secondSubderiv (charIndicator (G ⁻¹' D)) xBar xStar u = (⟪yStar, D2G u u⟫_ℝ : EReal) := by
  obtain ⟨yStar, hyStar_M, hyStar_norm, hval⟩ :=
    compact_subseq_disjMMultipliers_of_dirSubregModulus fun n ↦
      let ⟨y, hyM, hyn, hv, _⟩ := exists_disjMMultiplier_of_supportFun_finite hD hu
        (hasDirMSCQWith_of_dirSubregModulus_lt hsub (lt_add_of_pos_right _ (inv_nat_pos n)))
        hg hxStar
      ⟨y, hyM, hyn, hv⟩
  obtain ⟨hne, hcpct, hsInf, hsSup, hiInf, hiSup⟩ :=
    compact_mult_bounds_of_eq hyStar_M hyStar_norm hval
  exact ⟨hne, hcpct, secondSubderiv_charIndicator_disjunctive_eq_neg_supportFun hD hu hsub hg
    (inner_eq_zero_of_mem_disjMMultipliers hD hsub.mem_preimage hyStar_M),
    hsInf, hsSup, hiInf, hiSup, eq_22_disjSMultipliers_le hD hu hsub hg,
    yStar, hyStar_M, hyStar_norm, hval⟩

private lemma theorem51_iii_core_of_hasDirMSCQWith {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u xStar : H₁} {κ : ℝ}
    (hu : u ∈ disjLinCone G D xBar) (hsub : HasDirMSCQWith G D xBar u κ)
    (hg : ContDiffAt ℝ 2 G xBar)
    (hlt : lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar < ⊤) :
    ∃ yStar ∈ disjMMultipliers G D xBar u xStar, ‖yStar‖ ≤ κ * ‖xStar‖ ∧
      -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar =
        (⟪yStar, fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ : EReal) := by
  have hx : xBar ∈ G ⁻¹' D := hsub.mem_preimage
  have hT2_ne := nonempty_secondOrderTangentSet_disjunctive hD hu ⟨κ, hsub⟩ hg
  let DG := fderiv ℝ G xBar; let D2G := fderiv ℝ (fderiv ℝ G) xBar
  let K_D : Set H₂ := posTangentConeAt (posTangentConeAt D (G xBar)) (DG u)
  have hg1 : ContDiffAt ℝ 1 G xBar := hg.of_le one_le_two
  have hg_fd : HasFDerivAt G DG xBar := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hg2 : HasFDerivAt (fderiv ℝ G) D2G xBar :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hT2_eq : {q' | DG q' + D2G u u ∈ K_D} = secondOrderTangentSet (G ⁻¹' D) xBar u := by
    rw [secondOrderTangentSet_disjunctive_eq hD ⟨κ, hsub⟩ hg]
  have hsub_aff : ∀ q : H₁,
      Metric.infDist q {q' | DG q' + D2G u u ∈ K_D} ≤ κ * Metric.infDist (DG q + D2G u u) K_D := by
    intro q
    have h1 := infDist_secondOrderTangentSet_preimage_le_of_hasDirMSCQWith hsub
      hg1 hg_fd hg2 (p := q)
    rwa [secondOrderTangentSet_disjunctive_eq hD ⟨κ, hsub⟩ hg,
      secondOrderTangentSet_of_isPolyhedralSet hD hx] at h1
  have hmult_step : ∀ (wStar p' : H₁),
      wStar ∈ innerFrechetNormalCone (secondOrderTangentSet (G ⁻¹' D) xBar u) p' →
      ∃ yStar ∈ disjMMultipliers G D xBar u wStar, ‖yStar‖ ≤ κ * ‖wStar‖ ∧
        ⟪wStar, p'⟫_ℝ = -⟪yStar, D2G u u⟫_ℝ := by
    intro wStar p' hwStar
    have hp'_mem : DG p' + D2G u u ∈ K_D := by have hp' := hwStar.1; rwa [← hT2_eq] at hp'
    obtain ⟨yStar, hyStar_KD, hyStar_adj, hyStar_norm⟩ :=
      exists_mem_limitingNormalCone_of_infDist_affine_preimage_le DG (D2G u u)
        (isClosed_posTangentConeAt _ _) hp'_mem hsub.pos zero_lt_one (fun q _ ↦ hsub_aff q)
        (hT2_eq ▸ hwStar)
    have hyStar_T : yStar ∈ innerLimitingNormalCone (posTangentConeAt D (G xBar)) (DG u) := by
      rw [innerLimitingNormalCone_posTangentConeAt_eq_secondOrder_of_isPolyhedralSet hD hx (DG u),
        secondOrderTangentSet_of_isPolyhedralSet hD hx (DG u)]
      exact innerLimitingNormalCone_cone_subset_zero
        (fun _ hc _ hy ↦ smul_mem_posTangentConeAt hy hc.le) (DG p' + D2G u u) hyStar_KD
    have hyStar_cone0 := inner_eq_zero_of_mem_innerLimitingNormalCone_cone
      (fun _ hc _ hy ↦ smul_mem_posTangentConeAt hy hc.le) hyStar_KD
    rw [inner_add_right, ← ContinuousLinearMap.adjoint_inner_left, hyStar_adj] at hyStar_cone0
    exact ⟨yStar, mem_disjMMultipliers_iff.mpr ⟨hyStar_T, hyStar_adj.symm⟩, hyStar_norm,
      by linarith⟩
  have hne_bot : lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ := by
    rw [lowerGenSupportFun_of_nonempty hT2_ne]
    have hge : ((-(κ * (‖xStar‖ + 1) * ‖D2G u u‖) : ℝ) : EReal) ≤
        Filter.liminf (fun wStar : H₁ ↦ ⨅ (p' : H₁)
          (_ : wStar ∈ innerFrechetNormalCone (secondOrderTangentSet (G ⁻¹' D) xBar u) p'),
            (⟪wStar, p'⟫_ℝ : EReal)) (𝓝 xStar) := by
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [Metric.ball_mem_nhds xStar zero_lt_one] with wStar hwStar_ball
      refine le_iInf₂ fun p' hp' ↦ EReal.coe_le_coe_iff.mpr ?_
      obtain ⟨yStar, _, hy_norm, hinner⟩ := hmult_step wStar p' hp'
      have hw_norm : ‖wStar‖ ≤ ‖xStar‖ + 1 := by
        have htri := norm_add_le (wStar - xStar) xStar; rw [sub_add_cancel] at htri
        linarith [show ‖wStar - xStar‖ < 1 by
          simpa [Metric.mem_ball, dist_eq_norm] using hwStar_ball]
      have hcs := (abs_real_inner_le_norm yStar (D2G u u)).trans (mul_le_mul_of_nonneg_right
        (hy_norm.trans (mul_le_mul_of_nonneg_left hw_norm hsub.pos.le)) (norm_nonneg _))
      linarith [(abs_le.mp hcs).2]
    intro hbot; rw [hbot] at hge; exact EReal.coe_ne_bot _ (le_bot_iff.mp hge)
  set r : ℝ := (lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar).toReal
  have hr : lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar = (r : EReal) :=
    (EReal.coe_toReal hlt.ne hne_bot).symm
  have hr_lim := hr; rw [lowerGenSupportFun_of_nonempty hT2_ne] at hr_lim
  have hex : ∀ k : ℕ, ∃ (wStar p' : H₁), ‖wStar - xStar‖ < (1 : ℝ) / ((k : ℝ) + 1) ∧
      wStar ∈ innerFrechetNormalCone (secondOrderTangentSet (G ⁻¹' D) xBar u) p' ∧
      r - (1 : ℝ) / ((k : ℝ) + 1) < ⟪wStar, p'⟫_ℝ ∧
      ⟪wStar, p'⟫_ℝ < r + (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
    have hk_pos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := inv_nat_pos k
    have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault)
      (hr_lim ▸ EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r hk_pos))
    have hev := Filter.eventually_lt_of_lt_liminf
      (hr_lim ▸ EReal.coe_lt_coe_iff.mpr (sub_lt_self r hk_pos))
    obtain ⟨wStar, hlt_w, hw_ball, hgt_w⟩ :=
      (hfreq.and_eventually (Filter.Eventually.and (Metric.ball_mem_nhds xStar hk_pos) hev)).exists
    obtain ⟨p', hp'⟩ := iInf_lt_iff.mp hlt_w; obtain ⟨hp'_mem, hp'_lt⟩ := iInf_lt_iff.mp hp'
    exact ⟨wStar, p', by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball, hp'_mem,
      EReal.coe_lt_coe_iff.mp (hgt_w.trans_le (iInf₂_le p' hp'_mem)),
      EReal.coe_lt_coe_iff.mp hp'_lt⟩
  choose wSeq pSeq hw_lt hfr hlo hhi using hex
  have hw_tend : Tendsto wSeq atTop (𝓝 xStar) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hw_lt k).le) tendsto_inv_nat)
  have hinner_tend : Tendsto (fun k ↦ ⟪wSeq k, pSeq k⟫_ℝ) atTop (𝓝 r) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) tendsto_inv_nat
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hlo k], by linarith [hhi k]⟩
  choose ySeq hy_M hy_norm hy_inner using fun k ↦ hmult_step (wSeq k) (pSeq k) (hfr k)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hw_tend.eventually (Metric.ball_mem_nhds xStar zero_lt_one))
  have hy_ball : ∀ k, ySeq (k + K) ∈ Metric.closedBall (0 : H₂) (κ * (‖xStar‖ + 1)) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hw_bd : ‖wSeq (k + K)‖ ≤ ‖xStar‖ + 1 := by
      have htri := norm_add_le (wSeq (k + K) - xStar) xStar; rw [sub_add_cancel] at htri
      linarith [show ‖wSeq (k + K) - xStar‖ < 1 by
        simpa [Metric.mem_ball, dist_eq_norm] using hK (k + K) (Nat.le_add_left K k)]
    exact (hy_norm (k + K)).trans (mul_le_mul_of_nonneg_left hw_bd hsub.pos.le)
  obtain ⟨yStar, _, φ, hφ_mono, hy_lim⟩ :=
    (isCompact_closedBall (0 : H₂) (κ * (‖xStar‖ + 1))).tendsto_subseq hy_ball
  have hy_in : yStar ∈ disjMMultipliers G D xBar u xStar := by
    have hadj_eq : xStar = DG.adjoint yStar := (tendsto_nhds_unique
      (((DG.adjoint.continuous.tendsto yStar).comp hy_lim).congr fun k ↦
        (mem_disjMMultipliers_iff.mp (hy_M (φ k + K))).2.symm)
      ((hw_tend.comp (tendsto_add_atTop_nat K)).comp hφ_mono.tendsto_atTop)).symm
    exact mem_disjMMultipliers_iff.mpr ⟨(isClosed_innerLimitingNormalCone _ _).mem_of_tendsto
      hy_lim (Eventually.of_forall fun k ↦ (mem_disjMMultipliers_iff.mp (hy_M (φ k + K))).1),
      hadj_eq⟩
  have hy_bd : ‖yStar‖ ≤ κ * ‖xStar‖ := le_of_tendsto_of_tendsto hy_lim.norm
    ((((hw_tend.comp (tendsto_add_atTop_nat K)).comp hφ_mono.tendsto_atTop).norm).const_mul κ)
    (Eventually.of_forall fun k ↦ hy_norm (φ k + K))
  have hr_eq : -r = ⟪yStar, D2G u u⟫_ℝ := tendsto_nhds_unique
    ((((hinner_tend.comp (tendsto_add_atTop_nat K)).comp hφ_mono.tendsto_atTop).neg).congr fun k ↦
      by change -⟪wSeq (φ k + K), pSeq (φ k + K)⟫_ℝ = ⟪ySeq (φ k + K), D2G u u⟫_ℝ
         linarith [hy_inner (φ k + K)])
    (((Continuous.inner (𝕜 := ℝ) continuous_id
      (continuous_const : Continuous fun _ : H₂ ↦ D2G u u)).tendsto yStar).comp hy_lim)
  refine ⟨yStar, hy_in, hy_bd, ?_⟩
  rw [hr, ← EReal.coe_neg, hr_eq]

/-- Effective-domain multiplier inclusion for `lowerGenSupportFun` on `T²_Γ(xBar; u)`:
`dom σ̂_{T²_Γ(xBar; u)} ⊆ {xStar | (disjMMultipliers G D xBar u xStar).Nonempty}`. -/
theorem setOf_lowerGenSupportFun_secondOrderTangentSet_disjunctive_subset {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u : H₁}
    (hu : u ∈ disjLinCone G D xBar) (hsub : HasDirMSCQ G D xBar u) (hg : ContDiffAt ℝ 2 G xBar) :
    {xStar | lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
        lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤} ⊆
      {xStar | (disjMMultipliers G D xBar u xStar).Nonempty} := by
  intro xStar ⟨_, hne_top⟩; obtain ⟨κ, hsub_with⟩ := hsub
  exact (theorem51_iii_core_of_hasDirMSCQWith hD hu hsub_with hg
    (lt_top_iff_ne_top.mpr hne_top)).imp fun _ h ↦ h.1

/-- Disjunctive `lowerGenSupportFun` multiplier bounds (`HasDirMSCQWith` form): for every `xStar`
in the finiteness domain of `lowerGenSupportFun (T²_Γ(xBar; u))`, the bounded multiplier set
`disjMMultipliers G D xBar u xStar ∩ Metric.closedBall 0 (κ * ‖xStar‖)` is nonempty and compact,
two-sided M-multiplier bounds hold (in both `ℝ` and `EReal`), and `-lowerGenSupportFun` is
attained. -/
theorem neg_lowerGenSupportFun_disjunctive_bounds_of_hasDirMSCQWith {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u xStar : H₁} {κ : ℝ}
    (hu : u ∈ disjLinCone G D xBar) (hsub : HasDirMSCQWith G D xBar u κ)
    (hg : ContDiffAt ℝ 2 G xBar)
    (hxStar : lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
      lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤) :
    let K := disjMMultipliers G D xBar u xStar ∩ Metric.closedBall 0 (κ * ‖xStar‖)
    let D2G := fderiv ℝ (fderiv ℝ G) xBar
    K.Nonempty ∧ IsCompact K ∧ sInf ((fun yStar ↦ ⟪yStar, D2G u u⟫_ℝ) '' K) ≤
        (-lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar).toReal ∧
      (-lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar).toReal ≤
        sSup ((fun yStar ↦ ⟪yStar, D2G u u⟫_ℝ) '' K) ∧
      (⨅ yStar ∈ K, (⟪yStar, D2G u u⟫_ℝ : EReal)) ≤
        -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ∧
      -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≤
        ⨆ yStar ∈ K, (⟪yStar, D2G u u⟫_ℝ : EReal) ∧
      ∃ yStar ∈ disjMMultipliers G D xBar u xStar, ‖yStar‖ ≤ κ * ‖xStar‖ ∧
        -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar =
          (⟪yStar, D2G u u⟫_ℝ : EReal) := by
  obtain ⟨yStar, hyStar_M, hyStar_norm, hval⟩ :=
    theorem51_iii_core_of_hasDirMSCQWith hD hu hsub hg (lt_top_iff_ne_top.mpr hxStar.2)
  have hb := compact_mult_bounds_of_eq hyStar_M hyStar_norm hval
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2,
    yStar, hyStar_M, hyStar_norm, hval⟩

/-- Global M-multiplier upper bound for `-lowerGenSupportFun` (`HasDirMSCQWith` form):
for ALL `xStar : H₁`, `-lowerGenSupportFun (T²_Γ(xBar; u)) xStar ≤ ⨆ ...`. -/
theorem neg_lowerGenSupportFun_disjunctive_le_iSup_of_hasDirMSCQWith {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u : H₁} {κ : ℝ}
    (hu : u ∈ disjLinCone G D xBar) (hsub : HasDirMSCQWith G D xBar u κ)
    (hg : ContDiffAt ℝ 2 G xBar) (xStar : H₁) :
    -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≤
      ⨆ yStar ∈ disjMMultipliers G D xBar u xStar ∩ Metric.closedBall 0 (κ * ‖xStar‖),
        (⟪yStar, fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ : EReal) := by
  rcases eq_or_ne (lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar) ⊤ with
    htop | hne_top
  · rw [htop, EReal.neg_top]; exact bot_le
  · obtain ⟨yStar, hyStar_M, hyStar_norm, hval⟩ :=
      theorem51_iii_core_of_hasDirMSCQWith hD hu hsub hg (lt_top_iff_ne_top.mpr hne_top)
    rw [hval]; exact le_biSup (fun y ↦ (⟪y, fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ : EReal))
      ⟨hyStar_M, by simpa [Metric.mem_closedBall, dist_zero_right]⟩

/-- Disjunctive `lowerGenSupportFun` multiplier bounds (`dirSubregModulus` form):
same exact bounds and attainment for `κ := dirSubregModulus G D xBar u`. -/
theorem neg_lowerGenSupportFun_disjunctive_bounds_dirSubregModulus {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u xStar : H₁}
    (hu : u ∈ disjLinCone G D xBar) (hsub : HasDirMSCQ G D xBar u) (hg : ContDiffAt ℝ 2 G xBar)
    (hxStar : lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊥ ∧
      lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≠ ⊤) :
    let κ := dirSubregModulus G D xBar u
    let K := disjMMultipliers G D xBar u xStar ∩ Metric.closedBall 0 (κ * ‖xStar‖)
    let D2G := fderiv ℝ (fderiv ℝ G) xBar
    K.Nonempty ∧ IsCompact K ∧ sInf ((fun yStar ↦ ⟪yStar, D2G u u⟫_ℝ) '' K) ≤
        (-lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar).toReal ∧
      (-lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar).toReal ≤
        sSup ((fun yStar ↦ ⟪yStar, D2G u u⟫_ℝ) '' K) ∧
      (⨅ yStar ∈ K, (⟪yStar, D2G u u⟫_ℝ : EReal)) ≤
        -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ∧
      -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≤
        ⨆ yStar ∈ K, (⟪yStar, D2G u u⟫_ℝ : EReal) ∧
      ∃ yStar ∈ disjMMultipliers G D xBar u xStar, ‖yStar‖ ≤ κ * ‖xStar‖ ∧
        -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar =
          (⟪yStar, D2G u u⟫_ℝ : EReal) := by
  obtain ⟨yStar, hyStar_M, hyStar_norm, hval⟩ := compact_subseq_disjMMultipliers_of_dirSubregModulus
    fun n ↦ theorem51_iii_core_of_hasDirMSCQWith hD hu
      (hasDirMSCQWith_of_dirSubregModulus_lt hsub (lt_add_of_pos_right _ (inv_nat_pos n)))
      hg (lt_top_iff_ne_top.mpr hxStar.2)
  have hb := compact_mult_bounds_of_eq hyStar_M hyStar_norm hval
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2,
    yStar, hyStar_M, hyStar_norm, hval⟩

/-- Global M-multiplier upper bound for `-lowerGenSupportFun` (`dirSubregModulus` form):
for ALL `xStar : H₁`, `-lowerGenSupportFun (T²_Γ(xBar; u)) xStar` is bounded above by the
`EReal` supremum over `disjMMultipliers G D xBar u xStar ∩ Metric.closedBall 0 (κ * ‖xStar‖)`. -/
theorem neg_lowerGenSupportFun_disjunctive_le_iSup_dirSubregModulus {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {G : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u : H₁}
    (hu : u ∈ disjLinCone G D xBar) (hsub : HasDirMSCQ G D xBar u) (hg : ContDiffAt ℝ 2 G xBar)
    (xStar : H₁) :
    -lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar ≤
      ⨆ yStar ∈ disjMMultipliers G D xBar u xStar ∩
          Metric.closedBall 0 (dirSubregModulus G D xBar u * ‖xStar‖),
        (⟪yStar, fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ : EReal) := by
  rcases eq_or_ne (lowerGenSupportFun (secondOrderTangentSet (G ⁻¹' D) xBar u) xStar) ⊤ with
    htop | hne_top
  · rw [htop, EReal.neg_top]; exact bot_le
  · obtain ⟨yStar, hyStar_M, hyStar_norm, hval⟩ :=
      compact_subseq_disjMMultipliers_of_dirSubregModulus fun n ↦
        theorem51_iii_core_of_hasDirMSCQWith hD hu
          (hasDirMSCQWith_of_dirSubregModulus_lt hsub (lt_add_of_pos_right _ (inv_nat_pos n)))
          hg (lt_top_iff_ne_top.mpr hne_top)
    rw [hval]; exact le_biSup (fun y ↦ (⟪y, fderiv ℝ (fderiv ℝ G) xBar u u⟫_ℝ : EReal))
      ⟨hyStar_M, by simpa [Metric.mem_closedBall, dist_zero_right]⟩

end Theorem51

/-! ### `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete 2D `[Nontrivial]` positive and negative witness on `EuclideanSpace ℝ (Fin 2)` for
`coordAxesSet`: for `T x = (2 : ℝ) • x` at `xBar = 0` in direction `e₀`, `e₀ ∈ disjLinCone`,
`e₀ + e₁ ∉ disjLinCone`, directional normal cone equality holds, `e₁ ∈ disjSMultipliers` at
`2 • e₁` with `secondSubderiv = 0` and `-lowerGenSupportFun = 0`, while
`disjMMultipliers ... e₀ = ∅`. -/
theorem disjunctiveSystems_coordAxesSet_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    e₀ ∈ disjLinCone (⇑T) coordAxesSet 0 ∧ e₀ + e₁ ∉ disjLinCone (⇑T) coordAxesSet 0 ∧
      dirLimitingNormalCone ((⇑T) ⁻¹' coordAxesSet) 0 e₀ = (fderiv ℝ (⇑T) 0).adjoint ''
        dirLimitingNormalCone coordAxesSet (T 0) (fderiv ℝ (⇑T) 0 e₀) ∧
      e₁ ∈ disjSMultipliers (⇑T) coordAxesSet 0 e₀ ((2 : ℝ) • e₁) ∧
      disjMMultipliers (⇑T) coordAxesSet 0 e₀ e₀ = ∅ ∧
      secondSubderiv (charIndicator ((⇑T) ⁻¹' coordAxesSet)) 0 ((2 : ℝ) • e₁) e₀ = 0 ∧
      -lowerGenSupportFun (secondOrderTangentSet ((⇑T) ⁻¹' coordAxesSet) 0 e₀)
        ((2 : ℝ) • e₁) = 0 := by
  intro e₀ e₁ T
  have hT_apply : ∀ x, T x = (2 : ℝ) • x := fun _ ↦ rfl
  have hT_pre : (⇑T) ⁻¹' coordAxesSet = coordAxesSet := by
    ext x; simp [hT_apply, mem_coordAxesSet_iff]
  have hx0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (⇑T) ⁻¹' coordAxesSet := by simp [hT_apply]
  have hpos_ax : posTangentConeAt coordAxesSet 0 = coordAxesSet := by
    simpa using posTangentConeAt_cone_eq isClosed_coordAxesSet (fun c _ x hx ↦
      hx.elim (fun h ↦ Or.inl (by simp [h])) fun h ↦ Or.inr (by simp [h])) 0
  have hT_fd : fderiv ℝ (⇑T) 0 = T := T.hasFDerivAt.fderiv
  have hT_adj : T.adjoint = T := ContinuousLinearMap.ext fun y ↦ ext_inner_right ℝ fun x ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, hT_apply, hT_apply, real_inner_smul_left,
      real_inner_smul_right]
  have hlin : e₀ ∈ disjLinCone (⇑T) coordAxesSet 0 := by
    rw [mem_disjLinCone_iff, hT_fd, map_zero, hpos_ax, mem_coordAxesSet_iff, hT_apply]
    exact Or.inr (by simp [e₀])
  have hnot_lin : e₀ + e₁ ∉ disjLinCone (⇑T) coordAxesSet 0 := by
    rw [mem_disjLinCone_iff, hT_fd, map_zero, hpos_ax, mem_coordAxesSet_iff, hT_apply]
    simp [e₀, e₁]
  have hndT : ∀ y, T.adjoint y = 0 → y = 0 := fun y hy ↦ by
    rw [hT_adj, hT_apply] at hy; exact (smul_eq_zero.mp hy).resolve_left (by norm_num)
  have h41 := dirLimitingNormalCone_disjunctive_eq_of_directionalNondegeneracy
    isPolyhedralSet_coordAxesSet hx0 T.contDiff.contDiffAt e₀
    (fun y _ hy ↦ hndT y (by rwa [hT_fd] at hy))
  have he1_fr : ∀ c : ℝ, 0 < c → e₁ ∈ innerFrechetNormalCone coordAxesSet (c • e₀) := fun c hc ↦ by
    rw [mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨Or.inr (by simp [e₀]), fun ε _ ↦ ⟨c / 2, half_pos hc, fun y hy hy_b ↦ ?_⟩⟩
    have hy0 : y 0 ≠ 0 := fun h ↦ by
      have hc1 : |y 0 - c| ≤ ‖y - c • e₀‖ := by
        simpa [e₀, PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (p := 2) (y - c • e₀) 0
      rw [h, zero_sub, abs_neg, abs_of_pos hc] at hc1; linarith
    have hin : ⟪e₁, y - c • e₀⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_single_left]
      simp [e₀, (mem_coordAxesSet_iff.mp hy).resolve_left hy0]
    rw [hin]; positivity
  have hS_mem : e₁ ∈ disjSMultipliers (⇑T) coordAxesSet 0 e₀ ((2 : ℝ) • e₁) := by
    rw [mem_disjSMultipliers_iff, hT_fd, map_zero, hpos_ax, hT_adj, hT_apply, hT_apply]
    exact ⟨he1_fr 2 zero_lt_two, rfl⟩
  have hM_empty : disjMMultipliers (⇑T) coordAxesSet 0 e₀ e₀ = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy ↦ by
      rw [mem_disjMMultipliers_iff, hT_fd, map_zero, hpos_ax, hT_adj, hT_apply, hT_apply] at hy
      have h0 : (1 : ℝ) = 2 * y 0 := by
        simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hy.2
      have hy_pos : y ∈ innerLimitingNormalCone (posTangentConeAt coordAxesSet 0) (T e₀) := by
        rw [hpos_ax, hT_apply]; exact hy.1
      have hin0 : ⟪y, T e₀⟫_ℝ = 0 :=
        (dirLimitingNormalCone_subset_innerLimitingNormalCone_inter_orthogonal_of_isPolyhedralSet
          isPolyhedralSet_coordAxesSet zero_mem_coordAxesSet
          (innerLimitingNormalCone_posTangentConeAt_subset_dirLimitingNormalCone
            isClosed_coordAxesSet 0 (T e₀) hy_pos)).2
      have hin' : ⟪y, T e₀⟫_ℝ = 2 * y 0 := by
        rw [hT_apply, real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
      linarith
  have hmscq : HasDirMSCQ (⇑T) coordAxesSet 0 e₀ :=
    hasDirMSCQ_of_directionalNondegeneracy isClosed_coordAxesSet hx0
      T.contDiff.contDiffAt T.hasFDerivAt (fun y _ hy ↦ hndT y hy)
  have h2e1_fr : (2 : ℝ) • e₁ ∈ innerFrechetNormalCone coordAxesSet e₀ :=
    smul_mem_innerFrechetNormalCone (by norm_num : (0 : ℝ) ≤ 2)
      (by simpa using he1_fr 1 zero_lt_one)
  have h0_tan : (0 : EuclideanSpace ℝ (Fin 2)) ∈ posTangentConeAt coordAxesSet e₀ :=
    zero_mem_posTangentConeAt_of_mem (Or.inr (by simp [e₀]))
  have hsup0 : supportFun (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (posTangentConeAt coordAxesSet e₀) ((2 : ℝ) • e₁) = 0 :=
    le_antisymm ((supportFun_le_iff _).mpr fun v hv ↦ by
      rw [innerₗ_apply_apply, real_inner_comm, EReal.coe_nonpos]
      exact Metric.mem_polarCone_iff.mp
        (innerFrechetNormalCone_subset_polarCone_posTangentConeAt coordAxesSet e₀ h2e1_fr) v hv)
      (by simpa using le_supportFun (innerₗ _) h0_tan ((2 : ℝ) • e₁))
  have heq_sub :
      secondSubderiv (charIndicator ((⇑T) ⁻¹' coordAxesSet)) 0 ((2 : ℝ) • e₁) e₀ = 0 := by
    rw [secondSubderiv_charIndicator_disjunctive_eq_neg_supportFun isPolyhedralSet_coordAxesSet
      hlin hmscq T.contDiff.contDiffAt (by
        rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp [e₀]),
      hT_pre, secondOrderTangentSet_of_isPolyhedralSet isPolyhedralSet_coordAxesSet
        zero_mem_coordAxesSet, hpos_ax, hsup0, neg_zero]
  have hT0 : fderiv ℝ (fderiv ℝ (⇑T)) 0 = 0 := by
    rw [show fderiv ℝ (⇑T) = fun _ ↦ T from funext fun _ ↦ T.hasFDerivAt.fderiv]
    exact fderiv_const_apply T
  have hle0 : -lowerGenSupportFun (secondOrderTangentSet ((⇑T) ⁻¹' coordAxesSet) 0 e₀)
      ((2 : ℝ) • e₁) ≤ 0 :=
    (neg_lowerGenSupportFun_disjunctive_le_iSup_dirSubregModulus isPolyhedralSet_coordAxesSet
      hlin hmscq T.contDiff.contDiffAt ((2 : ℝ) • e₁)).trans (iSup₂_le fun _ _ ↦ by rw [hT0]; simp)
  have hge0 : (0 : EReal) ≤ -lowerGenSupportFun
      (secondOrderTangentSet ((⇑T) ⁻¹' coordAxesSet) 0 e₀) ((2 : ℝ) • e₁) := by
    refine le_trans (le_of_eq ?_) (EReal.neg_le_neg_iff.mpr (lowerGenSupportFun_le_supportFun
      (isClosed_secondOrderTangentSet ((⇑T) ⁻¹' coordAxesSet) 0 e₀) ((2 : ℝ) • e₁)))
    rw [hT_pre, secondOrderTangentSet_of_isPolyhedralSet isPolyhedralSet_coordAxesSet
      zero_mem_coordAxesSet, hpos_ax, hsup0, neg_zero]
  exact ⟨hlin, hnot_lin, h41.1, hS_mem, hM_empty, heq_sub, le_antisymm hle0 hge0⟩
end Witnesses
end Papers.arxiv_2203_10015

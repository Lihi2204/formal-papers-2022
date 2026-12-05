module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Iuorio, Gaspard Jankowiak, Peter
   Szmolyan, Marie-Therese Wolfram, "Canards in a bottleneck", arXiv:2211.16652,
   https://arxiv.org/abs/2211.16652v1, DOI: https://doi.org/10.1016/j.physd.2023.133768. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16652.CanardFluxBounds
public import Papers.arxiv_2211_16652.OuterPersistence

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Papers.arxiv_2211_16652.BoundaryLayerHausdorff
import Papers.arxiv_2211_16652.CornerLayerLowerBound
import Papers.arxiv_2211_16652.RiccatiBlowUp

/-!
# Canard Trajectory Reflection Symmetry and `Case 2` Persistence

Establishes reflection duality for the singular canard orbit `S_c` (`canardOrbit_reflect`),
reflection invariance of the canard parameter regions `\mathcal{G}_3 \cup \mathcal{G}_4 \cup
\mathcal{G}_5 \cup \mathcal{G}_6` (`paramRegion_reflect_canard`), and `O(\varepsilon^{1/2})`
Hausdorff persistence of stationary canard profiles across `\mathcal{G}_3, \mathcal{G}_4,
\mathcal{G}_5, \mathcal{G}_6` (`case2_canard_persistence`) in Annalisa Iuorio, Gaspard Jankowiak,
Peter Szmolyan, and Marie-Therese Wolfram, *Canards in a bottleneck* (`arXiv:2211.16652v1`).

## Main declarations

- `Papers.arxiv_2211_16652.canardOrbit_reflect`
- `Papers.arxiv_2211_16652.paramRegion_reflect_canard`
- `Papers.arxiv_2211_16652.case2_canard_persistence`

## Source correspondence

- `main.tex` (`arXiv:2211.16652v1`), Section 2 (`\label{thm:k}`,
  Case 2).

## Formalization notes

- None.
-/

public section

open Filter Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2211_16652

private lemma exists_mem_dist_le_hausdorffDist_of_isCompact {E : Type*} [PseudoMetricSpace E]
    {s t : Set E} (hs_ne : s.Nonempty) (hs_bdd : Bornology.IsBounded s)
    (ht_comp : IsCompact t) (ht_ne : t.Nonempty) {x : E} (hx : x ∈ s) :
    ∃ y ∈ t, dist x y ≤ Metric.hausdorffDist s t := by
  obtain ⟨y, hy, hmin⟩ :=
    ht_comp.exists_isMinOn ht_ne (continuous_const.dist continuous_id).continuousOn
  refine ⟨y, hy, ?_⟩
  have hle_inf : dist x y ≤ Metric.infDist x t := by
    rw [Metric.infDist_eq_iInf]
    have : Nonempty t := ht_ne.to_subtype
    exact le_ciInf fun z ↦ hmin z.2
  exact hle_inf.trans (Metric.infDist_le_hausdorffDist_of_mem hx
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hs_ne ht_ne hs_bdd ht_comp.isBounded))

private lemma exists_mem_dist_le_hausdorffDist_of_isCompact' {E : Type*} [PseudoMetricSpace E]
    {s t : Set E} (hs_comp : IsCompact s) (hs_ne : s.Nonempty)
    (ht_ne : t.Nonempty) (ht_bdd : Bornology.IsBounded t) {y : E} (hy : y ∈ t) :
    ∃ x ∈ s, dist y x ≤ Metric.hausdorffDist s t := by
  rw [Metric.hausdorffDist_comm]
  exact exists_mem_dist_le_hausdorffDist_of_isCompact ht_ne ht_bdd hs_comp hs_ne hy

/-! ## 1. Reflection Symmetry for the Singular Canard Orbit -/

/-- Reflection duality for the singular canard curve `S_c`:
`\rho_c^{k_{\mathrm{ref}}}(\xi) = 1 - \rho_c^k(1 - \xi)`. -/
theorem canardOrbit_reflect {k : ℝ → ℝ} {xStar ξ : ℝ} (hk : IsBottleneck k xStar) :
    canardOrbit (fun x ↦ k (1 - x)) (1 - xStar) ξ = 1 - canardOrbit k xStar (1 - ξ) := by
  rcases lt_trichotomy ξ (1 - xStar) with hlt | rfl | hgt
  · have hgt' : xStar < 1 - ξ := by linarith
    rw [canardOrbit_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h), canardOrbit_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt')),
      canardUpperBranch_reflect, one_sub_canardLowerBranch]
  · rw [canardOrbit_at_xStar (isBottleneck_reflect hk), sub_sub_cancel,
      canardOrbit_at_xStar hk]
    ring
  · have hlt' : 1 - ξ < xStar := by linarith
    rw [canardOrbit_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)),
      canardOrbit_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt'.le h),
      canardLowerBranch_reflect, one_sub_canardUpperBranch]

/-- Parameter-space reflection `(\alpha, \beta) \mapsto (\beta, \alpha)` preserves the union of
the four canard regions `\mathcal{G}_3 \cup \mathcal{G}_4 \cup \mathcal{G}_5 \cup \mathcal{G}_6`. -/
theorem paramRegion_reflect_canard {k : ℝ → ℝ} {xStar α β : ℝ}
    (hp : (α, β) ∈ regionG3 k xStar ∪ regionG4 k xStar ∪ regionG5 k xStar ∪ regionG6 k xStar) :
    (β, α) ∈ regionG3 (fun x ↦ k (1 - x)) (1 - xStar) ∪
      regionG4 (fun x ↦ k (1 - x)) (1 - xStar) ∪
      regionG5 (fun x ↦ k (1 - x)) (1 - xStar) ∪
      regionG6 (fun x ↦ k (1 - x)) (1 - xStar) := by
  rcases hp with ((h3 | h4) | h5) | h6
  · left; left; left
    rw [mem_regionG3_iff] at h3
    rw [mem_regionG3_iff, canardEntryRho_reflect, canardExitRho_reflect]
    exact ⟨h3.2.2.1, by linarith [h3.2.2.2], by linarith [h3.1], h3.2.1⟩
  · left; right
    rw [mem_regionG4_iff] at h4
    rw [mem_regionG5_iff, canardEntryRho_reflect, canardExitRho_reflect]
    exact ⟨by linarith [h4.2.2.1], h4.2.2.2, by linarith [h4.1], h4.2.1⟩
  · left; left; right
    rw [mem_regionG5_iff] at h5
    rw [mem_regionG4_iff, canardEntryRho_reflect, canardExitRho_reflect]
    exact ⟨h5.2.2.1, by linarith [h5.2.2.2], h5.1, h5.2.1⟩
  · right
    rw [mem_regionG6_iff] at h6
    rw [mem_regionG6_iff, canardEntryRho_reflect, canardExitRho_reflect]
    exact ⟨by linarith [h6.2.2.1], h6.2.2.2, h6.1, h6.2.1⟩

/-! ## 2. Quantitative Estimates on the Singular Canard Curve `S_c` -/

private lemma canardOrbit_left_estimates {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    ∃ δ_k > 0, ∃ c_can > 0, ∃ C_can > 0, ∃ A_max > 0, ∃ D_can ≥ 0,
      Icc (xStar - δ_k) (xStar + δ_k) ⊆ Ioo 0 1 ∧
      (∀ x ∈ Icc 0 xStar, 1 / 2 + c_can * (xStar - x) ≤ canardOrbit k xStar x) ∧
      (∀ x ∈ Icc (xStar - δ_k) xStar, canardOrbit k xStar x ≤ 1 / 2 + C_can * (xStar - x)) ∧
      (∀ x ∈ Icc (xStar - δ_k) (xStar + δ_k),
        1 / 4 - A_max * (xStar - x) ^ 2 ≤ (k xStar / 4) / k x) ∧
      ∀ {r : ℝ}, 0 < r → r < xStar →
        ContDiffOn ℝ 1 (canardOrbit k xStar) (Icc 0 (xStar - r)) ∧
        (∀ x ∈ Icc 0 (xStar - r),
          |derivWithin (canardOrbit k xStar) (Icc 0 (xStar - r)) x| ≤ D_can) := by
  obtain ⟨δ_k, hδk_pos, c_k, hck_pos, C_k, hCk_pos, hsub_Ioo, hquad_loc, hquad_glob⟩ :=
    isBottleneck_quadratic_bounds hk
  have hkx : 0 < k xStar := hk.pos hk.mem_Icc
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hk.contDiffOn.continuousOn
  set k_max : ℝ := max K₀ (k xStar)
  have hkmax_pos : 0 < k_max := hkx.trans_le (le_max_right _ _)
  have hk_le_max : ∀ x ∈ Icc 0 1, k x ≤ k_max := fun x hx ↦
    (le_abs_self (k x)).trans ((hK₀ x hx).trans (le_max_left _ _))
  have hk_d_cd : ContDiffOn ℝ 1 (derivWithin k (Icc 0 1)) (Icc 0 1) :=
    hk.contDiffOn.derivWithin uniqueDiffOn_Icc_zero_one
      (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hk_d2_cont :
      ContinuousOn (derivWithin (derivWithin k (Icc 0 1)) (Icc 0 1)) (Icc 0 1) :=
    (hk_d_cd.derivWithin uniqueDiffOn_Icc_zero_one
      (by decide : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  obtain ⟨Mk₂₀, hMk₂₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hk_d2_cont
  set M_k2 : ℝ := max Mk₂₀ 0
  have hMk2_nn : 0 ≤ M_k2 := le_max_right _ _
  have hdk_xStar : derivWithin k (Icc 0 1) xStar = 0 := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hk.mem_Ioo.1 hk.mem_Ioo.2), hk.deriv_eq_zero]
  have hdk_lip : ∀ x ∈ Icc 0 1, |derivWithin k (Icc 0 1) x| ≤ M_k2 * |x - xStar| :=
    fun x hx ↦ by
      have h := lipschitz_of_derivWithin_Icc hk_d_cd
        (fun z hz ↦ (hMk₂₀ z hz).trans (le_max_left Mk₂₀ 0)) x hx xStar hk.mem_Icc
      simpa only [hdk_xStar, sub_zero] using h
  set c_can : ℝ := Real.sqrt (c_k / k_max) / 2
  set C_can : ℝ := Real.sqrt (C_k / k xStar) / 2
  set A_max : ℝ := C_k / (4 * k xStar)
  set D_can : ℝ := (k xStar / 4) * M_k2 / (2 * c_can * k xStar ^ 2)
  have hcan_lo_all : ∀ x ∈ Icc 0 xStar,
      1 / 2 + c_can * (xStar - x) ≤ canardOrbit k xStar x := fun x hx ↦ by
    have hx01 : x ∈ Icc 0 1 := ⟨hx.1, hx.2.trans hk.mem_Ioo.2.le⟩
    have hkx_pos : 0 < k x := hk.pos hx01
    rw [canardOrbit_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx.2 h), canardUpperBranch_def]
    have hrad : (2 * c_can * (xStar - x)) ^ 2 ≤ 1 - k xStar / k x := by
      have hid : 1 - k xStar / k x = (k x - k xStar) / k x := by field_simp [hkx_pos.ne']
      have hsq : (2 * c_can * (xStar - x)) ^ 2 = c_k * (x - xStar) ^ 2 / k_max := by
        dsimp [c_can]; rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hid, hsq]
      calc c_k * (x - xStar) ^ 2 / k_max
        _ ≤ c_k * (x - xStar) ^ 2 / k x :=
            div_le_div_of_nonneg_left (mul_nonneg hck_pos.le (sq_nonneg _)) hkx_pos
              (hk_le_max x hx01)
        _ ≤ (k x - k xStar) / k x :=
            div_le_div_of_nonneg_right (hquad_glob x hx01) hkx_pos.le
    have hrt : 2 * c_can * (xStar - x) ≤ Real.sqrt (1 - k xStar / k x) := by
      rw [← Real.sqrt_sq (mul_nonneg (by positivity) (sub_nonneg.mpr hx.2))]
      exact Real.sqrt_le_sqrt hrad
    linarith only [hrt]
  refine ⟨δ_k, hδk_pos, c_can, by positivity, C_can, by positivity, A_max, by positivity,
    D_can, div_nonneg (mul_nonneg (by positivity) hMk2_nn) (by positivity), hsub_Ioo,
    hcan_lo_all, fun x hx ↦ ?_, fun x hx ↦ ?_, fun {r} hr_pos hr_lt ↦ ?_⟩
  · have hx_loc : x ∈ Icc (xStar - δ_k) (xStar + δ_k) :=
      ⟨hx.1, hx.2.trans (le_add_of_nonneg_right hδk_pos.le)⟩
    have hx01 : x ∈ Icc 0 1 := Ioo_subset_Icc_self (hsub_Ioo hx_loc)
    have hkx_ge : k xStar ≤ k x := hk.le hx01
    have hkx_pos : 0 < k x := hkx.trans_le hkx_ge
    rw [canardOrbit_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx.2 h), canardUpperBranch_def]
    have hrad : 1 - k xStar / k x ≤ (2 * C_can * (xStar - x)) ^ 2 := by
      have hid : 1 - k xStar / k x = (k x - k xStar) / k x := by field_simp [hkx_pos.ne']
      have hsq : (2 * C_can * (xStar - x)) ^ 2 = C_k * (x - xStar) ^ 2 / k xStar := by
        dsimp [C_can]; rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hid, hsq]
      exact (div_le_div_of_nonneg_right (hquad_loc x hx_loc).2 hkx_pos.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg hCk_pos.le (sq_nonneg _)) hkx hkx_ge)
    have hrt : Real.sqrt (1 - k xStar / k x) ≤ 2 * C_can * (xStar - x) := by
      calc Real.sqrt (1 - k xStar / k x)
        _ ≤ Real.sqrt ((2 * C_can * (xStar - x)) ^ 2) := Real.sqrt_le_sqrt hrad
        _ = 2 * C_can * (xStar - x) :=
            Real.sqrt_sq (mul_nonneg (by positivity) (sub_nonneg.mpr hx.2))
    linarith only [hrt]
  · have hx01 : x ∈ Icc 0 1 := Ioo_subset_Icc_self (hsub_Ioo hx)
    have hkx_ge : k xStar ≤ k x := hk.le hx01
    have hkx_pos : 0 < k x := hkx.trans_le hkx_ge
    have hid : 1 / 4 - (k xStar / 4) / k x = (k x - k xStar) / (4 * k x) := by
      field_simp [hkx_pos.ne']
    have hdiv : (k x - k xStar) / (4 * k x) ≤ A_max * (xStar - x) ^ 2 := by
      have h1 := (hquad_loc x hx).2
      have hsq : (x - xStar) ^ 2 = (xStar - x) ^ 2 := by ring
      rw [hsq] at h1
      calc (k x - k xStar) / (4 * k x)
        _ ≤ (C_k * (xStar - x) ^ 2) / (4 * k x) := div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ (C_k * (xStar - x) ^ 2) / (4 * k xStar) :=
            div_le_div_of_nonneg_left (mul_nonneg hCk_pos.le (sq_nonneg _))
              (by positivity) (by linarith only [hkx_ge])
        _ = A_max * (xStar - x) ^ 2 := by dsimp [A_max]; ring
    linarith only [hid, hdiv]
  · have hsub_r : Icc 0 (xStar - r) ⊆ Icc 0 1 :=
      Icc_subset_Icc_right ((sub_le_self xStar hr_pos.le).trans hk.mem_Ioo.2.le)
    have hcan_ge_on : ∀ ξ ∈ Icc 0 (xStar - r),
        1 / 2 + c_can * (xStar - ξ) ≤ canardOrbit k xStar ξ := fun ξ hξ ↦
      hcan_lo_all ξ ⟨hξ.1, hξ.2.trans (sub_le_self xStar hr_pos.le)⟩
    have hq_pos_on : ∀ ξ ∈ Icc 0 (xStar - r), 0 < 1 - k xStar / k ξ := fun ξ hξ ↦ by
      have h1 := hcan_ge_on ξ hξ
      have hr_le : r ≤ xStar - ξ := by linarith only [hξ.2]
      rw [canardOrbit_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd (hξ.2.trans (sub_le_self xStar hr_pos.le)) h),
        canardUpperBranch_def] at h1
      have hrt_pos : 0 < Real.sqrt (1 - k xStar / k ξ) := by
        nlinarith only [h1, hr_pos, hr_le, show (0 : ℝ) < c_can by positivity]
      exact Real.sqrt_pos.mp hrt_pos
    have hcd_r : ContDiffOn ℝ 1 (canardOrbit k xStar) (Icc 0 (xStar - r)) := by
      have heq : EqOn (canardOrbit k xStar)
          (fun ξ ↦ 1 / 2 + Real.sqrt (1 - k xStar / k ξ) / 2) (Icc 0 (xStar - r)) :=
        fun ξ hξ ↦ by
          rw [canardOrbit_def,
            ite_eq_left_iff.mpr (fun h ↦ absurd (hξ.2.trans (sub_le_self xStar hr_pos.le)) h),
            canardUpperBranch_def]
          dsimp; ring
      refine (contDiffOn_const.add ((ContDiffOn.sqrt ?_ (fun ξ hξ ↦ (hq_pos_on ξ hξ).ne')).div_const
        2)).congr heq
      exact contDiffOn_const.sub (contDiffOn_const.div
        ((hk.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mono hsub_r)
        (fun ξ hξ ↦ (hk.pos (hsub_r hξ)).ne'))
    refine ⟨hcd_r, fun x hx ↦ ?_⟩
    have hx01 : x ∈ Icc 0 1 := hsub_r hx
    have hkx_x : 0 < k x := hk.pos hx01
    have hx_lt : x < xStar := lt_of_le_of_lt hx.2 (sub_lt_self xStar hr_pos)
    have hprod_eq : ∀ ξ ∈ Icc 0 (xStar - r),
        canardOrbit k xStar ξ * (1 - canardOrbit k xStar ξ) = (k xStar / 4) / k ξ := fun ξ hξ ↦ by
      have h1 := canardOrbit_hamiltonian hk (hsub_r hξ)
      rw [reducedHamiltonian_apply] at h1
      field_simp [(hk.pos (hsub_r hξ)).ne'] at h1 ⊢; linarith only [h1]
    have hu_d : HasDerivWithinAt (canardOrbit k xStar)
        (derivWithin (canardOrbit k xStar) (Icc 0 (xStar - r)) x) (Icc 0 (xStar - r)) x :=
      (hcd_r.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hk_d : HasDerivWithinAt k (derivWithin k (Icc 0 1) x) (Icc 0 (xStar - r)) x :=
      (((hk.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn
        one_ne_zero x hx01).hasDerivWithinAt).mono hsub_r
    let f : ℝ → ℝ := fun ξ ↦ (k xStar / 4) / k ξ
    have hf_cd : ContDiffOn ℝ 1 f (Icc 0 (xStar - r)) :=
      contDiffOn_const.div ((hk.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mono hsub_r)
        (fun ξ hξ ↦ (hk.pos (hsub_r hξ)).ne')
    have hf_d : HasDerivWithinAt f (derivWithin f (Icc 0 (xStar - r)) x) (Icc 0 (xStar - r)) x :=
      (hf_cd.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hfk_congr := (hf_d.mul hk_d).congr
      (fun ξ hξ ↦ (div_mul_cancel₀ (k xStar / 4) (hk.pos (hsub_r hξ)).ne').symm)
      (div_mul_cancel₀ (k xStar / 4) hkx_x.ne').symm
    have h0_eq : derivWithin f (Icc 0 (xStar - r)) x * k x +
        f x * derivWithin k (Icc 0 1) x = 0 := by
      have hud := (uniqueDiffOn_Icc (sub_pos.mpr hr_lt)).uniqueDiffWithinAt hx
      rw [← hfk_congr.derivWithin hud,
        (hasDerivWithinAt_const x (Icc 0 (xStar - r)) (k xStar / 4)).derivWithin hud]
    have hf_val : derivWithin f (Icc 0 (xStar - r)) x =
        -(k xStar / 4) * derivWithin k (Icc 0 1) x / k x ^ 2 := by
      have hfx : f x = (k xStar / 4) / k x := rfl
      rw [hfx] at h0_eq
      field_simp [hkx_x.ne'] at h0_eq ⊢; linarith only [h0_eq]
    have hlhs_d : HasDerivWithinAt (fun ξ ↦ canardOrbit k xStar ξ * (1 - canardOrbit k xStar ξ))
        ((1 - 2 * canardOrbit k xStar x) * derivWithin (canardOrbit k xStar) (Icc 0 (xStar - r)) x)
        (Icc 0 (xStar - r)) x :=
      (hu_d.mul ((hasDerivWithinAt_const x (Icc 0 (xStar - r)) (1 : ℝ)).sub hu_d)).congr_deriv
        (by dsimp; ring)
    have hcongr := hlhs_d.congr (fun ξ hξ ↦ (hprod_eq ξ hξ).symm) (hprod_eq x hx).symm
    have hud := (uniqueDiffOn_Icc (sub_pos.mpr hr_lt)).uniqueDiffWithinAt hx
    have hd_eq : (1 - 2 * canardOrbit k xStar x) *
        derivWithin (canardOrbit k xStar) (Icc 0 (xStar - r)) x =
        -(k xStar / 4) * derivWithin k (Icc 0 1) x / k x ^ 2 := by
      rw [← hcongr.derivWithin hud]; exact hf_val
    have hcan_ge := hcan_ge_on x hx
    have hfac_ge : 2 * c_can * (xStar - x) ≤ |1 - 2 * canardOrbit k xStar x| := by
      rw [abs_of_nonpos (by nlinarith only [hcan_ge, hx_lt, show (0 : ℝ) < c_can by positivity])]
      linarith only [hcan_ge]
    have hden_pos : 0 < 2 * c_can * (xStar - x) := by
      have : 0 < xStar - x := sub_pos.mpr hx_lt
      positivity
    have hmul_le : |derivWithin (canardOrbit k xStar) (Icc 0 (xStar - r)) x| *
        (2 * c_can * (xStar - x)) ≤ D_can * (2 * c_can * (xStar - x)) := by
      calc |derivWithin (canardOrbit k xStar) (Icc 0 (xStar - r)) x| * (2 * c_can * (xStar - x))
        _ = (2 * c_can * (xStar - x)) *
              |derivWithin (canardOrbit k xStar) (Icc 0 (xStar - r)) x| := mul_comm _ _
        _ ≤ |1 - 2 * canardOrbit k xStar x| *
              |derivWithin (canardOrbit k xStar) (Icc 0 (xStar - r)) x| :=
            mul_le_mul_of_nonneg_right hfac_ge (abs_nonneg _)
        _ = |(1 - 2 * canardOrbit k xStar x) *
              derivWithin (canardOrbit k xStar) (Icc 0 (xStar - r)) x| := (abs_mul _ _).symm
        _ = |-(k xStar / 4) * derivWithin k (Icc 0 1) x / k x ^ 2| := by rw [hd_eq]
        _ = (k xStar / 4) * |derivWithin k (Icc 0 1) x| / k x ^ 2 := by
            rw [abs_div, abs_mul, abs_neg, abs_of_pos (by positivity),
              abs_of_pos (sq_pos_of_pos hkx_x)]
        _ ≤ (k xStar / 4) * (M_k2 * (xStar - x)) / k x ^ 2 := by
            gcongr
            have h1 := hdk_lip x hx01
            rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hx_lt)] at h1
        _ ≤ (k xStar / 4) * (M_k2 * (xStar - x)) / k xStar ^ 2 := by
            gcongr; exact hk.le hx01
        _ = D_can * (2 * c_can * (xStar - x)) := by
            dsimp [D_can]; field_simp [hkx.ne', (show (0 : ℝ) < c_can by positivity).ne']
    exact le_of_mul_le_mul_right hmul_le hden_pos

/-! ## 3. Interior Canard Window Estimates (`[b, x^\ast]`) -/

private lemma canard_interior_window_bound {k : ℝ → ℝ} {xStar C_J B_b : ℝ}
    (hk : IsBottleneck k xStar) (hCJ : 0 ≤ C_J) (hBb : 0 ≤ B_b) :
    let b : ℝ := xStar / 2
    ∃ B_mid > 0, ∃ ε_mid ∈ Ioo 0 1, ∀ {ε J : ℝ} {ρ : ℝ → ℝ},
      ε ∈ Ioo 0 ε_mid →
      ContDiffOn ℝ 1 ρ (Icc 0 1) →
      (∀ x ∈ Icc 0 1, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x) →
      |J - k xStar / 4| ≤ C_J * ε →
      |ρ b - canardOrbit k xStar b| ≤ B_b * ε →
      ∀ x ∈ Icc b xStar, |ρ x - canardOrbit k xStar x| ≤ B_mid * Real.sqrt ε := by
  obtain ⟨δ_k, hδk_pos, c_can, hccan_pos, C_can, hCcan_pos, A_max, hAmax_pos, D_can, hDcan_nn,
    hsub_Ioo, hcan_lo, hcan_hi, hJ₀_quad, hcan_r⟩ := canardOrbit_left_estimates hk
  have hkx : 0 < k xStar := hk.pos hk.mem_Icc
  let b : ℝ := xStar / 2
  have hb_pos : 0 < b := half_pos hk.mem_Ioo.1
  have hb_lt : b < xStar := half_lt_self hk.mem_Ioo.1
  let B_J : ℝ := C_J / k xStar
  let M_c : ℝ := (D_can + B_J + 1) / c_can
  have hMc_pos : 0 < M_c := by positivity
  let R_1 : ℝ := 2 * M_c / c_can + 1
  have hR1_gt1 : 1 < R_1 := by dsimp [R_1]; linarith [show 0 < 2 * M_c / c_can by positivity]
  let M_0 : ℝ := Real.sqrt (A_max * R_1 ^ 2 + B_J + 1)
  have hM0_pos : 0 < M_0 := Real.sqrt_pos.mpr (by positivity)
  have hM0_sq : M_0 ^ 2 = A_max * R_1 ^ 2 + B_J + 1 := Real.sq_sqrt (by positivity)
  let K_lo : ℝ := max (2 * M_0) (2 / R_1)
  have hKlo_pos : 0 < K_lo := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let B_hi : ℝ := M_0 + C_can * R_1 + M_c
  have hBhi_pos : 0 < B_hi := by positivity
  let B_mid : ℝ := max (B_hi + K_lo + C_can * R_1) 1
  have hBmid_pos : 0 < B_mid := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r_max : ℝ := min (min (xStar / (4 * R_1)) (δ_k / (2 * R_1))) (M_c / (B_b + 1))
  have hrmax_pos : 0 < r_max :=
    lt_min (lt_min (div_pos hk.mem_Ioo.1 (by positivity)) (div_pos hδk_pos (by positivity)))
      (div_pos hMc_pos (by positivity))
  let ε_mid : ℝ := min (1 / 2) (r_max ^ 2)
  have hεmid_pos : 0 < ε_mid := lt_min (by norm_num) (sq_pos_of_pos hrmax_pos)
  have hεmid_lt1 : ε_mid < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨B_mid, hBmid_pos, ε_mid, ⟨hεmid_pos, hεmid_lt1⟩,
    fun {ε J ρ} hε hρ_cd hρ_ode hJ_close hb_close x hx ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  let r : ℝ := Real.sqrt ε
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hε_pos
  have hr_sq : r ^ 2 = ε := Real.sq_sqrt hε_pos.le
  have hr_lt_max : r < r_max := by
    have h1 : Real.sqrt ε < Real.sqrt (r_max ^ 2) :=
      Real.sqrt_lt_sqrt hε_pos.le (hε.2.trans_le (min_le_right _ _))
    rwa [Real.sqrt_sq hrmax_pos.le] at h1
  have hR1r_lt_x4 : R_1 * r < xStar / 4 := by
    have h1 := mul_lt_mul_of_pos_left
      (hr_lt_max.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (by positivity : 0 < R_1)
    have h2 : R_1 * (xStar / (4 * R_1)) = xStar / 4 := by
      field_simp [(by positivity : 0 < R_1).ne']
    linarith only [h1, h2]
  have hR1r_lt_δ2 : R_1 * r < δ_k / 2 := by
    have h1 := mul_lt_mul_of_pos_left
      (hr_lt_max.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (by positivity : 0 < R_1)
    have h2 : R_1 * (δ_k / (2 * R_1)) = δ_k / 2 := by
      field_simp [(by positivity : 0 < R_1).ne']
    linarith only [h1, h2]
  have hBb_r_le : B_b * r ≤ M_c := by
    have h1 := mul_le_mul_of_nonneg_left
      (hr_lt_max.le.trans (min_le_right _ _)) (by positivity : 0 ≤ B_b + 1)
    have h2 : (B_b + 1) * (M_c / (B_b + 1)) = M_c := by
      field_simp [(by positivity : 0 < B_b + 1).ne']
    nlinarith only [h1, h2, hr_pos]
  let x_1 : ℝ := xStar - R_1 * r
  have hx₁_gt_b : b < x_1 := by dsimp [b, x_1]; linarith only [hR1r_lt_x4, hk.mem_Ioo.1]
  have hx₁_lt_xStar : x_1 < xStar := by dsimp [x_1]; nlinarith only [hR1_gt1, hr_pos]
  have hJ_err_k : ∀ t ∈ Icc 0 1, |J / k t - (k xStar / 4) / k t| ≤ B_J * r ^ 2 := fun t ht ↦ by
    have hkt_ge : k xStar ≤ k t := hk.le ht
    have hkt_pos : 0 < k t := hkx.trans_le hkt_ge
    have hsub_eq : J / k t - (k xStar / 4) / k t = (J - k xStar / 4) / k t := by ring
    rw [hsub_eq, abs_div, abs_of_pos hkt_pos, hr_sq]
    calc |J - k xStar / 4| / k t
      _ ≤ (C_J * ε) / k t := div_le_div_of_nonneg_right hJ_close hkt_pos.le
      _ ≤ (C_J * ε) / k xStar := div_le_div_of_nonneg_left (by positivity) hkx hkt_ge
      _ = B_J * ε := by dsimp [B_J]; ring
  obtain ⟨hcan_cd1, hcan_d1⟩ := hcan_r (r := R_1 * r) (by positivity)
    (by dsimp [x_1] at hx₁_gt_b; linarith only [hx₁_gt_b, hb_pos])
  have hsub_bx₁ : Icc b x_1 ⊆ Icc 0 1 :=
    Icc_subset_Icc hb_pos.le (hx₁_lt_xStar.le.trans hk.mem_Ioo.2.le)
  have hsub_0x₁ : Icc b x_1 ⊆ Icc 0 x_1 := Icc_subset_Icc_left hb_pos.le
  have hb_init_le : |ρ b - canardOrbit k xStar b| ≤ M_c * r := by
    calc |ρ b - canardOrbit k xStar b|
      _ ≤ B_b * ε := hb_close
      _ = (B_b * r) * r := by rw [← hr_sq]; ring
      _ ≤ M_c * r := mul_le_mul_of_nonneg_right hBb_r_le hr_pos.le
  have hcan_d_bx₁ : ∀ t ∈ Icc b x_1,
      |derivWithin (canardOrbit k xStar) (Icc b x_1) t| ≤ D_can := fun t ht ↦ by
    have hd0 := (hcan_cd1.differentiableOn one_ne_zero t (hsub_0x₁ ht)).hasDerivWithinAt
    have hd1 := hd0.mono hsub_0x₁
    rw [hd1.derivWithin ((uniqueDiffOn_Icc hx₁_gt_b).uniqueDiffWithinAt ht)]
    exact hcan_d1 t (hsub_0x₁ ht)
  have hmid_bx₁ : ∀ t ∈ Icc b x_1, |ρ t - canardOrbit k xStar t| ≤ M_c * r := by
    intro t ht
    have hup_t : ρ t - (canardOrbit k xStar t + M_c * r) ≤ 0 := by
      refine nonpos_of_right_crossing
        (d := fun s ↦ ρ s - (canardOrbit k xStar s + M_c * r))
        (d' := fun s ↦ derivWithin ρ (Icc 0 1) s -
          derivWithin (canardOrbit k xStar) (Icc b x_1) s)
        ((hρ_cd.continuousOn.mono hsub_bx₁).sub
          ((hcan_cd1.continuousOn.mono hsub_0x₁).add continuousOn_const))
        (by linarith only [(abs_le.mp hb_init_le).2]) (fun s hs hs0 ↦ ?_) t ht
      have hs_ab : s ∈ Icc b x_1 := ⟨hs.1, hs.2.le⟩
      have hρs : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) s) (Icc b x_1) s :=
        ((hρ_cd.differentiableOn one_ne_zero s (hsub_bx₁ hs_ab)).hasDerivWithinAt).mono hsub_bx₁
      have hcs : HasDerivWithinAt (fun ξ ↦ canardOrbit k xStar ξ + M_c * r)
          (derivWithin (canardOrbit k xStar) (Icc b x_1) s) (Icc b x_1) s := by
        have hcs_base : HasDerivWithinAt (canardOrbit k xStar)
            (derivWithin (canardOrbit k xStar) (Icc b x_1) s) (Icc b x_1) s :=
          ((hcan_cd1.mono hsub_0x₁).differentiableOn one_ne_zero s hs_ab).hasDerivWithinAt
        exact (hcs_base.add (hasDerivWithinAt_const s (Icc b x_1) (M_c * r))).congr_deriv
          (add_zero _)
      have heq : ρ s = canardOrbit k xStar s + M_c * r := by linarith only [hs0]
      have hcan_ham : canardOrbit k xStar s * (1 - canardOrbit k xStar s) =
          (k xStar / 4) / k s := by
        have h1 := canardOrbit_hamiltonian hk (hsub_bx₁ hs_ab)
        rw [reducedHamiltonian_apply] at h1
        field_simp [(hk.pos (hsub_bx₁ hs_ab)).ne'] at h1 ⊢; linarith only [h1]
      have hgap_s : r ≤ xStar - s := by
        have : xStar - x_1 = R_1 * r := by dsimp [x_1]; ring
        nlinarith only [hs_ab.2, this, hR1_gt1, hr_pos]
      have hcan_ge_s : 1 / 2 + c_can * (xStar - s) ≤ canardOrbit k xStar s :=
        hcan_lo s ⟨hb_pos.le.trans hs_ab.1, hs_ab.2.trans hx₁_lt_xStar.le⟩
      have hquad_id : ρ s * (1 - ρ s) - canardOrbit k xStar s * (1 - canardOrbit k xStar s) =
          -(2 * canardOrbit k xStar s - 1 + M_c * r) * (M_c * r) := by rw [heq]; ring
      have hquad_le : ρ s * (1 - ρ s) - canardOrbit k xStar s * (1 - canardOrbit k xStar s) ≤
          -(c_can * M_c) * r ^ 2 := by
        have h1 : c_can * r ≤ 2 * canardOrbit k xStar s - 1 + M_c * r := by
          nlinarith only [hcan_ge_s, hgap_s, hccan_pos, hMc_pos, hr_pos]
        rw [hquad_id]
        have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hMc_pos.le hr_pos.le)
        linarith only [h2, show (c_can * r) * (M_c * r) = (c_can * M_c) * r ^ 2 by ring]
      have hJ_s := (abs_le.mp (hJ_err_k s (hsub_bx₁ hs_ab))).1
      have hd_s := (abs_le.mp (hcan_d_bx₁ s hs_ab)).1
      have hMc_id : c_can * M_c = D_can + B_J + 1 := by
        dsimp [M_c]; field_simp [hccan_pos.ne']
      have hneg_mul : ε * (derivWithin ρ (Icc 0 1) s -
          derivWithin (canardOrbit k xStar) (Icc b x_1) s) < 0 := by
        rw [mul_sub, hρ_ode s (hsub_bx₁ hs_ab), ← hr_sq]
        have hderiv_mul : -(D_can * r ^ 2) ≤
            r ^ 2 * derivWithin (canardOrbit k xStar) (Icc b x_1) s := by
          linarith only [mul_le_mul_of_nonneg_left hd_s (sq_nonneg r)]
        rw [hMc_id] at hquad_le
        linarith only [hcan_ham, hquad_le, hJ_s, hderiv_mul, sq_pos_of_pos hr_pos,
          show -(D_can + B_J + 1) * r ^ 2 = -(D_can * r ^ 2) - B_J * r ^ 2 - r ^ 2 by ring]
      exact ⟨hρs.sub hcs,
        lt_of_mul_lt_mul_left (by simpa only [mul_zero] using hneg_mul) hε_pos.le⟩
    have hlo_t : (canardOrbit k xStar t - M_c * r) - ρ t ≤ 0 := by
      refine nonpos_of_right_crossing
        (d := fun s ↦ (canardOrbit k xStar s - M_c * r) - ρ s)
        (d' := fun s ↦ derivWithin (canardOrbit k xStar) (Icc b x_1) s -
          derivWithin ρ (Icc 0 1) s)
        (((hcan_cd1.continuousOn.mono hsub_0x₁).sub continuousOn_const).sub
          (hρ_cd.continuousOn.mono hsub_bx₁))
        (by linarith only [(abs_le.mp hb_init_le).1]) (fun s hs hs0 ↦ ?_) t ht
      have hs_ab : s ∈ Icc b x_1 := ⟨hs.1, hs.2.le⟩
      have hρs : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) s) (Icc b x_1) s :=
        ((hρ_cd.differentiableOn one_ne_zero s (hsub_bx₁ hs_ab)).hasDerivWithinAt).mono hsub_bx₁
      have hcs : HasDerivWithinAt (fun ξ ↦ canardOrbit k xStar ξ - M_c * r)
          (derivWithin (canardOrbit k xStar) (Icc b x_1) s) (Icc b x_1) s := by
        have hcs_base : HasDerivWithinAt (canardOrbit k xStar)
            (derivWithin (canardOrbit k xStar) (Icc b x_1) s) (Icc b x_1) s :=
          ((hcan_cd1.mono hsub_0x₁).differentiableOn one_ne_zero s hs_ab).hasDerivWithinAt
        exact (hcs_base.sub (hasDerivWithinAt_const s (Icc b x_1) (M_c * r))).congr_deriv
          (sub_zero _)
      have heq : ρ s = canardOrbit k xStar s - M_c * r := by linarith only [hs0]
      have hcan_ham : canardOrbit k xStar s * (1 - canardOrbit k xStar s) =
          (k xStar / 4) / k s := by
        have h1 := canardOrbit_hamiltonian hk (hsub_bx₁ hs_ab)
        rw [reducedHamiltonian_apply] at h1
        field_simp [(hk.pos (hsub_bx₁ hs_ab)).ne'] at h1 ⊢; linarith only [h1]
      have hgap_s : R_1 * r ≤ xStar - s := by dsimp [x_1] at hs_ab; linarith only [hs_ab.2]
      have hcan_ge_s : 1 / 2 + c_can * (xStar - s) ≤ canardOrbit k xStar s :=
        hcan_lo s ⟨hb_pos.le.trans hs_ab.1, hs_ab.2.trans hx₁_lt_xStar.le⟩
      have hquad_id : canardOrbit k xStar s * (1 - canardOrbit k xStar s) - ρ s * (1 - ρ s) =
          -(2 * canardOrbit k xStar s - 1 - M_c * r) * (M_c * r) := by rw [heq]; ring
      have hquad_le : canardOrbit k xStar s * (1 - canardOrbit k xStar s) - ρ s * (1 - ρ s) ≤
          -(c_can * M_c) * r ^ 2 := by
        have h1 : c_can * r ≤ 2 * canardOrbit k xStar s - 1 - M_c * r := by
          have hcr : c_can * (R_1 * r) ≤ c_can * (xStar - s) :=
            mul_le_mul_of_nonneg_left hgap_s hccan_pos.le
          have hR1_id : (c_can * R_1) * r = (2 * M_c + c_can) * r := by
            dsimp [R_1]; field_simp [hccan_pos.ne']
          linarith only [hcan_ge_s, hcr, hR1_id, mul_pos hMc_pos hr_pos,
            mul_pos hccan_pos hr_pos, show c_can * (R_1 * r) = (c_can * R_1) * r by ring]
        rw [hquad_id]
        have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hMc_pos.le hr_pos.le)
        linarith only [h2, show (c_can * r) * (M_c * r) = (c_can * M_c) * r ^ 2 by ring]
      have hJ_s := (abs_le.mp (hJ_err_k s (hsub_bx₁ hs_ab))).2
      have hd_s := (abs_le.mp (hcan_d_bx₁ s hs_ab)).2
      have hMc_id : c_can * M_c = D_can + B_J + 1 := by
        dsimp [M_c]; field_simp [hccan_pos.ne']
      have hneg_mul : ε * (derivWithin (canardOrbit k xStar) (Icc b x_1) s -
          derivWithin ρ (Icc 0 1) s) < 0 := by
        rw [mul_sub, hρ_ode s (hsub_bx₁ hs_ab), ← hr_sq]
        have hderiv_mul : r ^ 2 * derivWithin (canardOrbit k xStar) (Icc b x_1) s ≤
            D_can * r ^ 2 := by
          linarith only [mul_le_mul_of_nonneg_left hd_s (sq_nonneg r)]
        rw [hMc_id] at hquad_le
        linarith only [hcan_ham, hquad_le, hJ_s, hderiv_mul, sq_pos_of_pos hr_pos,
          show -(D_can + B_J + 1) * r ^ 2 = -(D_can * r ^ 2) - B_J * r ^ 2 - r ^ 2 by ring]
      exact ⟨hcs.sub hρs,
        lt_of_mul_lt_mul_left (by simpa only [mul_zero] using hneg_mul) hε_pos.le⟩
    exact abs_le.mpr ⟨by linarith only [hlo_t], by linarith only [hup_t]⟩
  rcases le_total x x_1 with hx_le | hx_ge
  · have h1 := hmid_bx₁ x ⟨hx.1, hx_le⟩
    have h2 : M_c ≤ B_mid := by
      have hle_mid : B_hi + K_lo + C_can * R_1 ≤ B_mid := le_max_left _ _
      have hCR1_pos : 0 < C_can * R_1 := mul_pos hCcan_pos (zero_lt_one.trans hR1_gt1)
      have hMc_le : M_c ≤ B_hi := by dsimp [B_hi]; linarith only [hM0_pos, hCR1_pos]
      linarith only [hle_mid, hMc_le, hKlo_pos, hCR1_pos]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hr_pos.le)
  · have hx₁_mem_bx₁ : x_1 ∈ Icc b x_1 := ⟨hx₁_gt_b.le, le_rfl⟩
    have hx₁_δ : x_1 ∈ Icc (xStar - δ_k) xStar :=
      ⟨by dsimp [x_1]; linarith only [hR1r_lt_δ2, hδk_pos], hx₁_lt_xStar.le⟩
    have hx₁_close := hmid_bx₁ x_1 hx₁_mem_bx₁
    have hcan_x₁_le : canardOrbit k xStar x_1 ≤ 1 / 2 + C_can * (R_1 * r) := by
      have h1 := hcan_hi x_1 hx₁_δ
      have h2 : xStar - x_1 = R_1 * r := by dsimp [x_1]; ring
      linarith only [h1, h2]
    have hcan_x₁_ge : 1 / 2 ≤ canardOrbit k xStar x_1 := by
      have h1 := hcan_lo x_1 ⟨hb_pos.le.trans hx₁_gt_b.le, hx₁_lt_xStar.le⟩
      nlinarith only [h1, hccan_pos, hx₁_lt_xStar]
    have hsub_x₁x : Icc x_1 xStar ⊆ Icc 0 1 :=
      Icc_subset_Icc (hb_pos.le.trans hx₁_gt_b.le) hk.mem_Ioo.2.le
    have hup_x : ρ x ≤ 1 / 2 + B_hi * r := by
      have hdiff : ρ x - (1 / 2 + B_hi * r) ≤ 0 := by
        refine nonpos_of_right_crossing
          (d := fun s ↦ ρ s - (1 / 2 + B_hi * r))
          (d' := fun s ↦ derivWithin ρ (Icc 0 1) s - 0)
          ((hρ_cd.continuousOn.mono hsub_x₁x).sub continuousOn_const)
          (by
            have hBhi_ge : C_can * R_1 + M_c ≤ B_hi := by
              dsimp [B_hi]; linarith [Real.sqrt_nonneg (A_max * R_1 ^ 2 + B_J + 1)]
            nlinarith only [(abs_le.mp hx₁_close).2, hcan_x₁_le, hBhi_ge, hr_pos])
          (fun s hs hs0 ↦ ?_) x ⟨hx_ge, hx.2⟩
        have hs_ab : s ∈ Icc x_1 xStar := ⟨hs.1, hs.2.le⟩
        have hs_δ : s ∈ Icc (xStar - δ_k) xStar :=
          ⟨hx₁_δ.1.trans hs_ab.1, hs_ab.2⟩
        have hs_01 : s ∈ Icc 0 1 := hsub_x₁x hs_ab
        have hρs : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) s) (Icc x_1 xStar) s :=
          ((hρ_cd.differentiableOn one_ne_zero s hs_01).hasDerivWithinAt).mono hsub_x₁x
        have heq : ρ s = 1 / 2 + B_hi * r := by linarith only [hs0]
        have hJ₀_s := hJ₀_quad s ⟨hs_δ.1, hs_δ.2.trans (le_add_of_nonneg_right hδk_pos.le)⟩
        have hJ_s := (abs_le.mp (hJ_err_k s hs_01)).1
        have hgap_sq : (xStar - s) ^ 2 ≤ (R_1 * r) ^ 2 := by
          have h1 : 0 ≤ xStar - s := sub_nonneg.mpr hs_ab.2
          have h2 : xStar - s ≤ R_1 * r := by dsimp [x_1] at hs_ab; linarith only [hs_ab.1]
          nlinarith only [h1, h2]
        have hBhi_sq : A_max * R_1 ^ 2 + B_J + 1 ≤ B_hi ^ 2 := by
          have hCR1_pos : 0 < C_can * R_1 := mul_pos hCcan_pos (zero_lt_one.trans hR1_gt1)
          have hrt_le : Real.sqrt (A_max * R_1 ^ 2 + B_J + 1) ≤ B_hi := by
            dsimp [B_hi]; linarith only [hCR1_pos, hMc_pos]
          have hsq := Real.sq_sqrt (by positivity : 0 ≤ A_max * R_1 ^ 2 + B_J + 1)
          nlinarith only [hrt_le, hsq, Real.sqrt_nonneg (A_max * R_1 ^ 2 + B_J + 1)]
        have hneg_mul : ε * (derivWithin ρ (Icc 0 1) s - 0) < 0 := by
          rw [sub_zero, hρ_ode s hs_01, heq]
          have hquad : (1 / 2 + B_hi * r) * (1 - (1 / 2 + B_hi * r)) =
              1 / 4 - B_hi ^ 2 * r ^ 2 := by ring
          rw [hquad]
          have h1 : A_max * (xStar - s) ^ 2 ≤ A_max * R_1 ^ 2 * r ^ 2 := by
            calc A_max * (xStar - s) ^ 2
              _ ≤ A_max * (R_1 * r) ^ 2 := mul_le_mul_of_nonneg_left hgap_sq hAmax_pos.le
              _ = A_max * R_1 ^ 2 * r ^ 2 := by ring
          have h2 : (A_max * R_1 ^ 2 + B_J + 1) * r ^ 2 ≤ B_hi ^ 2 * r ^ 2 :=
            mul_le_mul_of_nonneg_right hBhi_sq (sq_nonneg r)
          linarith only [hJ₀_s, hJ_s, h1, h2, sq_pos_of_pos hr_pos,
            show (A_max * R_1 ^ 2 + B_J + 1) * r ^ 2 =
              A_max * R_1 ^ 2 * r ^ 2 + B_J * r ^ 2 + r ^ 2 by ring]
        exact ⟨hρs.sub (hasDerivWithinAt_const s (Icc x_1 xStar) (1 / 2 + B_hi * r)),
          lt_of_mul_lt_mul_left (by simpa only [mul_zero] using hneg_mul) hε_pos.le⟩
      linarith only [hdiff]
    have hlo_x : 1 / 2 - K_lo * r ≤ ρ x := by
      by_contra hlt
      push Not at hlt
      let x_hi : ℝ := x + R_1 * r
      have hx_lt_hi : x < x_hi := by dsimp [x_hi]; nlinarith only [hR1_gt1, hr_pos]
      have hsub_xhi_δ : Icc x x_hi ⊆ Icc (xStar - δ_k) (xStar + δ_k) := fun s hs ↦ by
        have hs1 : xStar - δ_k ≤ s := by
          have : xStar - δ_k < x_1 := by dsimp [x_1]; linarith only [hR1r_lt_δ2, hδk_pos]
          linarith only [this, hx_ge, hs.1]
        have hs2 : s ≤ xStar + δ_k := by
          have : x_hi ≤ xStar + R_1 * r := by dsimp [x_hi]; linarith only [hx.2]
          linarith only [hs.2, this, hR1r_lt_δ2, hδk_pos]
        exact ⟨hs1, hs2⟩
      have hsub_xhi_Ioo : Icc x x_hi ⊆ Ioo 0 1 := hsub_xhi_δ.trans hsub_Ioo
      have hsub_xhi_01 : Icc x x_hi ⊆ Icc 0 1 := hsub_xhi_Ioo.trans Ioo_subset_Icc_self
      have hρ_stay_below : ∀ s ∈ Icc x x_hi, K_lo * r ≤ 1 / 2 - ρ s := by
        intro s hs
        have hdiff : ρ s - (1 / 2 - K_lo * r) ≤ 0 := by
          refine nonpos_of_right_crossing
            (d := fun t ↦ ρ t - (1 / 2 - K_lo * r))
            (d' := fun t ↦ derivWithin ρ (Icc 0 1) t)
            ((hρ_cd.continuousOn.mono hsub_xhi_01).sub continuousOn_const)
            (by linarith only [hlt])
            (fun t ht ht0 ↦ ?_) s hs
          have ht_cc : t ∈ Icc x x_hi := ⟨ht.1, ht.2.le⟩
          have ht_δ : t ∈ Icc (xStar - δ_k) (xStar + δ_k) := hsub_xhi_δ ht_cc
          have ht_01 : t ∈ Icc 0 1 := hsub_xhi_01 ht_cc
          have hρt : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) t) (Icc x x_hi) t :=
            ((hρ_cd.differentiableOn one_ne_zero t ht_01).hasDerivWithinAt).mono hsub_xhi_01
          have heq : ρ t = 1 / 2 - K_lo * r := by linarith only [ht0]
          have hJ₀_t := hJ₀_quad t ht_δ
          have hJ_t := (abs_le.mp (hJ_err_k t ht_01)).1
          have hgap_sq : (xStar - t) ^ 2 ≤ (R_1 * r) ^ 2 := by
            have h1 : -(R_1 * r) ≤ xStar - t := by
              dsimp [x_hi] at ht_cc; linarith only [ht_cc.2, hx.2]
            have h2 : xStar - t ≤ R_1 * r := by
              dsimp [x_1] at hx_ge; linarith only [ht_cc.1, hx_ge]
            nlinarith only [h1, h2]
          have hKlo_sq : 4 * M_0 ^ 2 ≤ K_lo ^ 2 := by
            have h1 : 2 * M_0 ≤ K_lo := le_max_left _ _
            nlinarith only [h1, hM0_pos]
          have hneg_mul : ε * derivWithin ρ (Icc 0 1) t < 0 := by
            rw [hρ_ode t ht_01, heq]
            have hquad : (1 / 2 - K_lo * r) * (1 - (1 / 2 - K_lo * r)) =
                1 / 4 - K_lo ^ 2 * r ^ 2 := by ring
            rw [hquad]
            have h1 : A_max * (xStar - t) ^ 2 ≤ A_max * R_1 ^ 2 * r ^ 2 := by
              calc A_max * (xStar - t) ^ 2
                _ ≤ A_max * (R_1 * r) ^ 2 := mul_le_mul_of_nonneg_left hgap_sq hAmax_pos.le
                _ = A_max * R_1 ^ 2 * r ^ 2 := by ring
            have hM0_le_Klo : A_max * R_1 ^ 2 + B_J + 1 ≤ K_lo ^ 2 := by
              linarith only [hM0_sq, hKlo_sq, sq_nonneg M_0]
            have h2 : (A_max * R_1 ^ 2 + B_J + 1) * r ^ 2 ≤ K_lo ^ 2 * r ^ 2 :=
              mul_le_mul_of_nonneg_right hM0_le_Klo (sq_nonneg r)
            linarith only [hJ₀_t, hJ_t, h1, h2, sq_pos_of_pos hr_pos,
              show (A_max * R_1 ^ 2 + B_J + 1) * r ^ 2 =
                A_max * R_1 ^ 2 * r ^ 2 + B_J * r ^ 2 + r ^ 2 by ring]
          exact ⟨(hρt.sub
            (hasDerivWithinAt_const t (Icc x x_hi) (1 / 2 - K_lo * r))).congr_deriv (sub_zero _),
            lt_of_mul_lt_mul_left (by simpa only [mul_zero] using hneg_mul) hε_pos.le⟩
        linarith only [hdiff]
      have hgap_pos : ∀ s ∈ Icc x x_hi, 0 < 1 / 2 - ρ s := fun s hs ↦
        lt_of_lt_of_le (mul_pos hKlo_pos hr_pos) (hρ_stay_below s hs)
      let z : ℝ → ℝ := fun s ↦ (1 / 2 - ρ s)⁻¹
      have hz_cont : ContinuousOn z (Icc x x_hi) :=
        (continuousOn_const.sub (hρ_cd.continuousOn.mono hsub_xhi_01)).inv₀
          fun s hs ↦ (hgap_pos s hs).ne'
      have hz_deriv : ∀ s ∈ Ioo x x_hi,
          HasDerivAt z (derivWithin ρ (Icc 0 1) s / (1 / 2 - ρ s) ^ 2) s := fun s hs ↦ by
        have hs_cc : s ∈ Icc x x_hi := Ioo_subset_Icc_self hs
        have hs_Ioo01 : s ∈ Ioo 0 1 := hsub_xhi_Ioo hs_cc
        have hρ_within : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) s) (Icc 0 1) s :=
          (hρ_cd.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs_Ioo01)).hasDerivWithinAt
        have hρ_at : HasDerivAt ρ (derivWithin ρ (Icc 0 1) s) s :=
          hρ_within.hasDerivAt (Icc_mem_nhds hs_Ioo01.1 hs_Ioo01.2)
        have hsub : HasDerivAt (fun t ↦ 1 / 2 - ρ t) (-derivWithin ρ (Icc 0 1) s) s :=
          ((hasDerivAt_const s (1 / 2 : ℝ)).sub hρ_at).congr_deriv (zero_sub _)
        refine (hsub.inv (hgap_pos s hs_cc).ne').congr_deriv ?_
        ring
      obtain ⟨c, hc_mem, hc_slope⟩ :=
        exists_hasDerivAt_eq_slope z (fun s ↦ derivWithin ρ (Icc 0 1) s / (1 / 2 - ρ s) ^ 2)
          hx_lt_hi hz_cont hz_deriv
      have hc_cc : c ∈ Icc x x_hi := Ioo_subset_Icc_self hc_mem
      have hc_δ : c ∈ Icc (xStar - δ_k) (xStar + δ_k) := hsub_xhi_δ hc_cc
      have hc_01 : c ∈ Icc 0 1 := hsub_xhi_01 hc_cc
      have hc_gap : K_lo * r ≤ 1 / 2 - ρ c := hρ_stay_below c hc_cc
      have hc_gap_pos : 0 < 1 / 2 - ρ c := hgap_pos c hc_cc
      have hJ₀_c := hJ₀_quad c hc_δ
      have hJ_c := (abs_le.mp (hJ_err_k c hc_01)).1
      have hgap_sq_c : (xStar - c) ^ 2 ≤ (R_1 * r) ^ 2 := by
        have h1 : -(R_1 * r) ≤ xStar - c := by
          dsimp [x_hi] at hc_cc; linarith only [hc_cc.2, hx.2]
        have h2 : xStar - c ≤ R_1 * r := by
          dsimp [x_1] at hx_ge; linarith only [hc_cc.1, hx_ge]
        nlinarith only [h1, h2]
      have h4M0_le : 4 * M_0 ^ 2 * r ^ 2 ≤ (1 / 2 - ρ c) ^ 2 := by
        have h1 : 2 * M_0 * r ≤ 1 / 2 - ρ c :=
          (mul_le_mul_of_nonneg_right (le_max_left (2 * M_0) (2 / R_1)) hr_pos.le).trans hc_gap
        have hsq := mul_self_le_mul_self (by positivity) h1
        linarith only [hsq,
          show (2 * M_0 * r) * (2 * M_0 * r) = 4 * M_0 ^ 2 * r ^ 2 by ring,
          show (1 / 2 - ρ c) * (1 / 2 - ρ c) = (1 / 2 - ρ c) ^ 2 by ring]
      have hr2_deriv : r ^ 2 * derivWithin ρ (Icc 0 1) c ≤ -(3 / 4) * (1 / 2 - ρ c) ^ 2 := by
        rw [hr_sq, hρ_ode c hc_01]
        have hquad : ρ c * (1 - ρ c) = 1 / 4 - (1 / 2 - ρ c) ^ 2 := by ring
        rw [hquad]
        have h1 : A_max * (xStar - c) ^ 2 ≤ A_max * R_1 ^ 2 * r ^ 2 := by
          calc A_max * (xStar - c) ^ 2
            _ ≤ A_max * (R_1 * r) ^ 2 := mul_le_mul_of_nonneg_left hgap_sq_c hAmax_pos.le
            _ = A_max * R_1 ^ 2 * r ^ 2 := by ring
        have h2 : 4 * M_0 ^ 2 * r ^ 2 = 4 * (A_max * R_1 ^ 2 + B_J + 1) * r ^ 2 := by
          rw [hM0_sq]
        have hM0_le : (A_max * R_1 ^ 2 + B_J + 1) * r ^ 2 ≤ (1 / 4) * (1 / 2 - ρ c) ^ 2 := by
          linarith only [h4M0_le, h2]
        linarith only [hJ₀_c, hJ_c, h1, hM0_le, sq_pos_of_pos hr_pos,
          show (A_max * R_1 ^ 2 + B_J + 1) * r ^ 2 =
            A_max * R_1 ^ 2 * r ^ 2 + B_J * r ^ 2 + r ^ 2 by ring]
      have hslope_le : (z x_hi - z x) / (x_hi - x) ≤ -(3 / 4) / r ^ 2 := by
        rw [← hc_slope]
        have hden_pos : 0 < r ^ 2 * (1 / 2 - ρ c) ^ 2 := by positivity
        have hmul : (derivWithin ρ (Icc 0 1) c / (1 / 2 - ρ c) ^ 2) *
            (r ^ 2 * (1 / 2 - ρ c) ^ 2) ≤ (-(3 / 4) / r ^ 2) * (r ^ 2 * (1 / 2 - ρ c) ^ 2) := by
          have hl : (derivWithin ρ (Icc 0 1) c / (1 / 2 - ρ c) ^ 2) *
              (r ^ 2 * (1 / 2 - ρ c) ^ 2) = r ^ 2 * derivWithin ρ (Icc 0 1) c := by
            calc (derivWithin ρ (Icc 0 1) c / (1 / 2 - ρ c) ^ 2) *
                  (r ^ 2 * (1 / 2 - ρ c) ^ 2)
              _ = (r ^ 2 * derivWithin ρ (Icc 0 1) c) *
                    ((1 / 2 - ρ c) ^ 2 / (1 / 2 - ρ c) ^ 2) := by ring
              _ = r ^ 2 * derivWithin ρ (Icc 0 1) c := by
                  rw [div_self (sq_pos_of_pos hc_gap_pos).ne', mul_one]
          have hr : (-(3 / 4) / r ^ 2) * (r ^ 2 * (1 / 2 - ρ c) ^ 2) =
              -(3 / 4) * (1 / 2 - ρ c) ^ 2 := by
            field_simp [hr_pos.ne']
          linarith only [hr2_deriv, hl, hr]
        exact le_of_mul_le_mul_right hmul hden_pos
      have hz_diff_le : z x_hi - z x ≤ -(3 * R_1) / (4 * r) := by
        have h1 : z x_hi - z x ≤ (-(3 / 4) / r ^ 2) * (x_hi - x) := by
          have := mul_le_mul_of_nonneg_right hslope_le (sub_pos.mpr hx_lt_hi).le
          rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hx_lt_hi.ne')] at this
        have h2 : (-(3 / 4) / r ^ 2) * (x_hi - x) = -(3 * R_1) / (4 * r) := by
          have hx_diff : x_hi - x = R_1 * r := by dsimp [x_hi]; ring
          rw [hx_diff]; field_simp [hr_pos.ne']
        linarith only [h1, h2]
      have hz_hi_pos : 0 < z x_hi := by
        dsimp [z]; exact inv_pos.mpr (hgap_pos x_hi (right_mem_Icc.mpr hx_lt_hi.le))
      have hz_x_le : z x ≤ R_1 / (2 * r) := by
        have hgap_x : 0 < 1 / 2 - ρ x := hgap_pos x (left_mem_Icc.mpr hx_lt_hi.le)
        have h1 : 2 * r / R_1 ≤ 1 / 2 - ρ x := by
          have hklo : 2 / R_1 ≤ K_lo := le_max_right _ _
          have hklo_r : (2 / R_1) * r ≤ K_lo * r := mul_le_mul_of_nonneg_right hklo hr_pos.le
          have hx_gap : K_lo * r ≤ 1 / 2 - ρ x := by linarith only [hlt]
          linarith only [hklo_r, hx_gap, show (2 / R_1) * r = 2 * r / R_1 by ring]
        have hmul : z x * (1 / 2 - ρ x) ≤ (R_1 / (2 * r)) * (1 / 2 - ρ x) := by
          have hl : z x * (1 / 2 - ρ x) = 1 := by
            dsimp [z]; exact inv_mul_cancel₀ hgap_x.ne'
          have h2 : (R_1 / (2 * r)) * (2 * r / R_1) = 1 := by
            field_simp [(by positivity : 0 < R_1).ne', hr_pos.ne']
          have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ R_1 / (2 * r))
          linarith only [hl, h2, h3]
        exact le_of_mul_le_mul_right hmul hgap_x
      have hcontra_mul : -2 * R_1 < -3 * R_1 := by
        have hlt_diff : -(R_1 / (2 * r)) < -(3 * R_1) / (4 * r) := by
          linarith only [hz_hi_pos, hz_x_le, hz_diff_le]
        have h4r := mul_lt_mul_of_pos_right hlt_diff (by positivity : 0 < 4 * r)
        have hl : -(R_1 / (2 * r)) * (4 * r) = -2 * R_1 := by
          field_simp [hr_pos.ne']; ring
        have hr : (-(3 * R_1) / (4 * r)) * (4 * r) = -3 * R_1 := by
          field_simp [hr_pos.ne']
        linarith only [h4r, hl, hr]
      linarith only [hcontra_mul, hR1_gt1]
    have hx_δ : x ∈ Icc (xStar - δ_k) xStar := ⟨hx₁_δ.1.trans hx_ge, hx.2⟩
    have hcan_x_hi : canardOrbit k xStar x ≤ 1 / 2 + C_can * (R_1 * r) := by
      have h1 := hcan_hi x hx_δ
      have h2 : xStar - x ≤ R_1 * r := by dsimp [x_1] at hx_ge; linarith only [hx_ge]
      nlinarith only [h1, h2, hCcan_pos]
    have hcan_x_lo : 1 / 2 ≤ canardOrbit k xStar x := by
      have h1 := hcan_lo x ⟨hb_pos.le.trans hx.1, hx.2⟩
      nlinarith only [h1, hccan_pos, hx.2]
    have hBmid_ge : B_hi + K_lo + C_can * R_1 ≤ B_mid := le_max_left _ _
    have hBmid_r : (B_hi + K_lo + C_can * R_1) * r ≤ B_mid * r :=
      mul_le_mul_of_nonneg_right hBmid_ge hr_pos.le
    have hCR1_pos : 0 < C_can * R_1 := mul_pos hCcan_pos (zero_lt_one.trans hR1_gt1)
    change |ρ x - canardOrbit k xStar x| ≤ B_mid * r
    exact abs_le.mpr
      ⟨by linarith only [hlo_x, hcan_x_hi, hBmid_r, mul_pos hBhi_pos hr_pos,
           show (B_hi + K_lo + C_can * R_1) * r =
             B_hi * r + K_lo * r + C_can * (R_1 * r) by ring],
       by linarith only [hup_x, hcan_x_lo, hBmid_r, mul_pos hKlo_pos hr_pos,
           mul_pos hCR1_pos hr_pos,
           show (B_hi + K_lo + C_can * R_1) * r =
             B_hi * r + K_lo * r + C_can * (R_1 * r) by ring]⟩

/-! ## 4. Half-Interval Hausdorff Estimate on `[0, x^\ast]` and Full `Case 2` Persistence -/

private lemma case2_left_half_hausdorff {k : ℝ → ℝ} {xStar α β C_J : ℝ}
    (hk : IsBottleneck k xStar) (hC_J : 0 < C_J)
    (hα_lo : canardEntryRho k xStar < α) (hβ_pos : 0 < β) :
    ∃ C_half > 0, ∃ ε_half ∈ Ioo 0 1, ∀ {ε : ℝ}, ε ∈ Ioo 0 ε_half →
      |riccatiBVPFlux k α β ε - k xStar / 4| ≤ C_J * ε →
      Metric.hausdorffDist
        { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 xStar,
          p = (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x) }
        ({ p : ℝ × ℝ × ℝ | ∃ s ∈ uIcc (1 - k xStar / (4 * α * k 0)) (canardOrbit k xStar 0),
            p = ((k xStar / 4) / k 0, 0, s) } ∪
          { p : ℝ × ℝ × ℝ | ∃ ξ ∈ Icc 0 xStar,
            p = ((k xStar / 4) / k ξ, ξ, canardOrbit k xStar ξ) }) ≤
        C_half * Real.sqrt ε := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hk_cont : ContinuousOn k (Icc 0 1) := hk.contDiffOn.continuousOn
  have hk0 : 0 < k 0 := hk.pos h0_mem
  have hkx : 0 < k xStar := hk.pos hk.mem_Icc
  have hα_pos : 0 < α := (canardEntryRho_pos hk).trans hα_lo
  let b : ℝ := xStar / 2
  have hb_pos : 0 < b := half_pos hk.mem_Ioo.1
  have hb_lt : b < xStar := half_lt_self hk.mem_Ioo.1
  have hsub_b : Icc 0 b ⊆ Icc 0 1 := Icc_subset_Icc_right (hb_lt.le.trans hk.mem_Ioo.2.le)
  have hsub_xStar : Icc 0 xStar ⊆ Icc 0 1 := Icc_subset_Icc_right hk.mem_Ioo.2.le
  obtain ⟨_, _, c_can, hccan_pos, _, _, _, _, D_can, hDcan_nn, _, hcan_lo, _, _, hcan_r⟩ :=
    canardOrbit_left_estimates hk
  obtain ⟨hcan_cd_b, hcan_d_b⟩ := hcan_r (r := b) hb_pos hb_lt
  have hcan_cd_0b : ContDiffOn ℝ 1 (canardOrbit k xStar) (Icc 0 b) :=
    by convert hcan_cd_b using 2; dsimp [b]; ring
  have hcan_d_0b : ∀ x ∈ Icc 0 b,
      |derivWithin (canardOrbit k xStar) (Icc 0 b) x| ≤ D_can := fun x hx ↦ by
    have hx' : x ∈ Icc 0 (xStar - b) := ⟨hx.1, by dsimp [b] at hx ⊢; linarith only [hx.2]⟩
    have hd_eq : derivWithin (canardOrbit k xStar) (Icc 0 b) x =
        derivWithin (canardOrbit k xStar) (Icc 0 (xStar - b)) x := by
      congr 1; dsimp [b]; ring
    rw [hd_eq]
    exact hcan_d_b x hx'
  let M_sb : ℝ := D_can
  have hMsb_nn : 0 ≤ M_sb := hDcan_nn
  let η_b : ℝ := c_can * b / 2
  have hηb_pos : 0 < η_b := by positivity
  have hcan_ge_2η : ∀ x ∈ Icc 0 b, 1 / 2 + 2 * η_b ≤ canardOrbit k xStar x := fun x hx ↦ by
    have h1 := hcan_lo x ⟨hx.1, hx.2.trans hb_lt.le⟩
    have h2 : b ≤ xStar - x := by dsimp [b] at hx ⊢; linarith only [hx.2]
    have h3 : 2 * η_b ≤ c_can * (xStar - x) := by
      have : 2 * η_b = c_can * b := by dsimp [η_b]; ring
      nlinarith only [h2, this, hccan_pos]
    linarith only [h1, h3]
  have hcan_ge_η : ∀ x ∈ Icc 0 b, 1 / 2 + η_b ≤ canardOrbit k xStar x := fun x hx ↦ by
    linarith only [hcan_ge_2η x hx, hηb_pos]
  have hcan_le1 : ∀ x ∈ Icc 0 b, canardOrbit k xStar x ≤ 1 := fun x hx ↦ by
    have hle : x ≤ xStar := hx.2.trans hb_lt.le
    rw [canardOrbit_def, ite_eq_left_iff.mpr (fun h ↦ absurd hle h), canardUpperBranch_def]
    have hrad : 1 - k xStar / k x ≤ 1 := by
      have : 0 < k xStar / k x := div_pos hkx (hk.pos (hsub_b hx))
      linarith only [this]
    have hrt : Real.sqrt (1 - k xStar / k x) ≤ 1 :=
      (Real.sqrt_le_sqrt hrad).trans_eq Real.sqrt_one
    linarith only [hrt]
  have hcan_eq_quad : ∀ x ∈ Icc 0 b,
      canardOrbit k xStar x * (1 - canardOrbit k xStar x) = (k xStar / 4) / k x := fun x hx ↦ by
    have h1 := canardOrbit_hamiltonian hk (hsub_b hx)
    rw [reducedHamiltonian_apply] at h1
    field_simp [(hk.pos (hsub_b hx)).ne'] at h1 ⊢; linarith only [h1]
  let ρ₀ : ℝ := 1 - k xStar / (4 * α * k 0)
  let C₀ : ℝ := C_J / (α * k 0)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hcan0_eq : canardOrbit k xStar 0 = 1 - canardEntryRho k xStar :=
    (canardOrbit_endpoints hk).1
  have hρ₀_gt : 1 - canardOrbit k xStar 0 < ρ₀ := by
    rw [hcan0_eq, sub_sub_cancel]
    dsimp [ρ₀]
    have hprod0 := canardEntryRho_mul_one_sub hk
    have hkx_eq : k xStar =
        4 * k 0 * (canardEntryRho k xStar * (1 - canardEntryRho k xStar)) := by
      rw [hprod0]; field_simp [hk0.ne']
    have hid : (1 - k xStar / (4 * α * k 0)) - canardEntryRho k xStar =
        (1 - canardEntryRho k xStar) * (α - canardEntryRho k xStar) / α := by
      rw [hkx_eq]; field_simp [hα_pos.ne', hk0.ne']; ring
    have hpos : 0 < (1 - canardEntryRho k xStar) * (α - canardEntryRho k xStar) / α :=
      div_pos (mul_pos (by linarith only [canardEntryRho_lt_half hk]) (sub_pos.mpr hα_lo)) hα_pos
    linarith only [hid, hpos]
  let r₀ : ℝ := canardOrbit k xStar 0
  have hr₀_gt : 1 / 2 < r₀ := by
    dsimp [r₀]; rw [hcan0_eq]; linarith only [canardEntryRho_lt_half hk]
  let η₀ : ℝ := (max (1 / 2 - ρ₀) 0 + (r₀ - 1 / 2)) / 2
  have hη₀_pos : 0 < η₀ := by
    have hnn : 0 ≤ max (1 / 2 - ρ₀) 0 := le_max_right _ _
    dsimp [η₀]; linarith only [hnn, hr₀_gt]
  have hη₀_lt_gap : η₀ < r₀ - 1 / 2 := by
    have hmax : max (1 / 2 - ρ₀) 0 < r₀ - 1 / 2 :=
      max_lt (by dsimp [r₀]; linarith only [hρ₀_gt]) (sub_pos.mpr hr₀_gt)
    dsimp [η₀]; linarith only [hmax]
  let η₀' : ℝ := (η₀ + (r₀ - 1 / 2)) / 2
  have hη₀_lt' : η₀ < η₀' := by dsimp [η₀']; linarith only [hη₀_lt_gap]
  have hη₀'_lt : 1 / 2 + η₀' < r₀ := by dsimp [η₀']; linarith only [hη₀_lt_gap]
  have hη₀'_sq : 0 < η₀' ^ 2 - η₀ ^ 2 := by nlinarith only [hη₀_pos, hη₀_lt']
  have hη₀_gt_ρ : 1 / 2 - η₀ < ρ₀ := by
    have hle : 1 / 2 - ρ₀ ≤ max (1 / 2 - ρ₀) 0 := le_max_left _ _
    have hmax : max (1 / 2 - ρ₀) 0 < r₀ - 1 / 2 :=
      max_lt (by dsimp [r₀]; linarith only [hρ₀_gt]) (sub_pos.mpr hr₀_gt)
    dsimp [η₀]; linarith only [hle, hmax]
  let ρ_min₀ : ℝ := (1 / 2 - η₀ + ρ₀) / 2
  have hρmin₀_gt : 1 / 2 - η₀ < ρ_min₀ := by dsimp [ρ_min₀]; linarith only [hη₀_gt_ρ]
  have hgap_ρmin₀ : 0 < ρ₀ - ρ_min₀ := by dsimp [ρ_min₀]; linarith only [hη₀_gt_ρ]
  obtain ⟨δ₀, hδ₀_pos, hδ₀_cont⟩ := Metric.continuousOn_iff.mp hcan_cd_0b.continuousOn 0
    (left_mem_Icc.mpr hb_pos.le) (r₀ - (1 / 2 + η₀')) (sub_pos.mpr hη₀'_lt)
  let b₀ : ℝ := min b (δ₀ / 2)
  have hb₀_pos : 0 < b₀ := lt_min hb_pos (half_pos hδ₀_pos)
  have hb₀_le : b₀ ≤ b := min_le_left _ _
  have hsub_b₀_b : Icc 0 b₀ ⊆ Icc 0 b := Icc_subset_Icc_right hb₀_le
  have hsub_b₀ : Icc 0 b₀ ⊆ Icc 0 1 := hsub_b₀_b.trans hsub_b
  have hcan_b₀_ge' : ∀ x ∈ Icc 0 b₀, 1 / 2 + η₀' ≤ canardOrbit k xStar x := fun x hx ↦ by
    have hdist : dist x 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact hx.2.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₀_pos))
    have h1 := hδ₀_cont x (hsub_b₀_b hx) hdist
    rw [Real.dist_eq] at h1
    linarith only [(abs_lt.mp h1).1]
  have hcan_b₀_ge : ∀ x ∈ Icc 0 b₀, 1 / 2 + η₀ ≤ canardOrbit k xStar x := fun x hx ↦ by
    linarith only [hcan_b₀_ge' x hx, hη₀_lt']
  have hcan_d_b₀ : ∀ x ∈ Icc 0 b₀,
      |derivWithin (canardOrbit k xStar) (Icc 0 b₀) x| ≤ M_sb := fun x hx ↦ by
    have hd0 := (hcan_cd_0b.differentiableOn one_ne_zero x (hsub_b₀_b hx)).hasDerivWithinAt
    have hd1 := hd0.mono hsub_b₀_b
    rw [hd1.derivWithin ((uniqueDiffOn_Icc hb₀_pos).uniqueDiffWithinAt hx)]
    exact hcan_d_0b x (hsub_b₀_b hx)
  obtain ⟨B₀, hB₀_pos, ε_b₀, hεb₀_pos, hb₀_unif⟩ :=
    riccati_attracting_uniform_bound_Icc hsub_b₀ hb₀_pos le_rfl hη₀_pos hkx hMsb_nn hC_J.le
      hρmin₀_gt (hcan_cd_0b.mono hsub_b₀_b) (fun x hx ↦ hcan_eq_quad x (hsub_b₀_b hx))
      hcan_b₀_ge (fun x hx ↦ hcan_le1 x (hsub_b₀_b hx)) hcan_d_b₀
      (fun _ hx ↦ hk.le (hsub_b₀ hx))
  let B_b : ℝ := B₀ + (M_sb + C_J / k xStar) / η_b
  have hBb_pos : 0 < B_b := lt_of_lt_of_le hB₀_pos (le_add_of_nonneg_right (by positivity))
  obtain ⟨B_mid, hBmid_pos, ε_mid, hεmid_mem, hmid_bd⟩ :=
    canard_interior_window_bound hk hC_J.le hBb_pos.le
  have hk_d_cont : ContinuousOn (derivWithin k (Icc 0 1)) (Icc 0 1) :=
    (hk.contDiffOn.derivWithin uniqueDiffOn_Icc_zero_one
      (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
  obtain ⟨Mk₀, hMk₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hk_d_cont
  set M_k : ℝ := max Mk₀ 0
  have hMk_nn : 0 ≤ M_k := le_max_right _ _
  have hk_lip : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, |k x - k y| ≤ M_k * |x - y| :=
    fun x hx y hy ↦ lipschitz_of_derivWithin_Icc
      (hk.contDiffOn.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))
      (fun z hz ↦ (hMk₀ z hz).trans (le_max_left _ _)) x (hsub_b hx) y (hsub_b hy)
  obtain ⟨C_L, hCL_pos, ε_L, hεL_mem, hlayer_hd⟩ :=
    riccati_leftLayer_hausdorffDist_le_mul_eps_log hsub_b hb_pos hηb_pos hkx hMk_nn hMsb_nn
      hC_J.le hC₀_nn hρ₀_gt hk_lip (fun _ hx ↦ hk.le (hsub_b hx))
      hcan_cd_0b hcan_eq_quad hcan_ge_η hcan_le1 hcan_d_0b
  let ε_thr0 : ℝ := (η₀' ^ 2 - η₀ ^ 2) * k xStar / (C_J + 1)
  let ε_thr_b₀ : ℝ := η_b / (B₀ + 1)
  let ε_thr1 : ℝ := (ρ₀ - ρ_min₀) / (C₀ + 1)
  let ε_thr2 : ℝ := 3 * η_b ^ 2 * k xStar / (C_J + 1)
  let ε_thr : ℝ := min (min ε_thr0 ε_thr_b₀) (min ε_thr1 ε_thr2)
  let ε_half : ℝ := min (min ε_b₀ ε_mid) (min ε_L ε_thr)
  have hεthr_pos : 0 < ε_thr :=
    lt_min (lt_min (div_pos (mul_pos hη₀'_sq hkx) (by positivity))
        (div_pos hηb_pos (by positivity)))
      (lt_min (div_pos hgap_ρmin₀ (by positivity)) (div_pos (by positivity) (by positivity)))
  have hεhalf_pos : 0 < ε_half :=
    lt_min (lt_min hεb₀_pos hεmid_mem.1) (lt_min hεL_mem.1 hεthr_pos)
  have hεhalf_lt1 : ε_half < 1 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt hεmid_mem.2
  let C_half : ℝ := max (2 * C_L) (C_J / k xStar + B_mid)
  refine ⟨C_half, lt_of_lt_of_le (by positivity) (le_max_left _ _), ε_half,
    ⟨hεhalf_pos, hεhalf_lt1⟩, fun {ε} hε hJ_close ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt_b₀ : ε < ε_b₀ := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε_lt_mid : ε < ε_mid := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε_lt_L : ε < ε_L := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le_thr : ε ≤ ε_thr := hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_le_thr0 : ε ≤ ε_thr0 := hε_le_thr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_le_thrb₀ : ε ≤ ε_thr_b₀ := hε_le_thr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_le_thr1 : ε ≤ ε_thr1 := hε_le_thr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le_thr2 : ε ≤ ε_thr2 := hε_le_thr.trans ((min_le_right _ _).trans (min_le_right _ _))
  set J : ℝ := riccatiBVPFlux k α β ε
  set ρ : ℝ → ℝ := riccatiBVPSol k α β ε
  have hbvp := isRiccatiBVPSol_riccatiBVPSol hk_cont (fun _ hx ↦ hk.pos hx) hα_pos hβ_pos hε_pos
  have hmem01 := hbvp.mem_Ioo (fun _ hx ↦ hk.pos hx) hα_pos hβ_pos hε_pos
  have hρ0_close : |ρ 0 - ρ₀| ≤ C₀ * ε := by
    have hbc0 : ρ 0 = 1 - J / (α * k 0) := by
      have h := hbvp.left_bc; field_simp [hα_pos.ne', hk0.ne'] at h ⊢; linarith only [h]
    rw [hbc0]
    have hsub : 1 - J / (α * k 0) - ρ₀ = -(J - k xStar / 4) / (α * k 0) := by
      dsimp [ρ₀]; ring
    rw [hsub, abs_div, abs_neg, abs_of_pos (mul_pos hα_pos hk0)]
    calc |J - k xStar / 4| / (α * k 0)
      _ ≤ (C_J * ε) / (α * k 0) := div_le_div_of_nonneg_right hJ_close (mul_pos hα_pos hk0).le
      _ = C₀ * ε := by dsimp [C₀]; ring
  have hinit_ρmin₀ : ρ_min₀ ≤ ρ 0 := by
    have h1 : C₀ * ε ≤ ρ₀ - ρ_min₀ := by
      have ha : C₀ * ε ≤ (C₀ + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
      have hb' : (C₀ + 1) * ε ≤ (C₀ + 1) * ε_thr1 :=
        mul_le_mul_of_nonneg_left hε_le_thr1 (by positivity)
      have hc : (C₀ + 1) * ε_thr1 = ρ₀ - ρ_min₀ := by
        dsimp [ε_thr1]; field_simp [(by positivity : 0 < C₀ + 1).ne']
      linarith only [ha, hb', hc]
    linarith only [(abs_le.mp hρ0_close).1, h1]
  have hJk_sub₀ : ∀ x ∈ Icc 0 b₀, J / k x ≤ 1 / 4 - η₀ ^ 2 := fun x hx ↦ by
    have hkx_ge : k xStar ≤ k x := hk.le (hsub_b₀ hx)
    have hkx_pos : 0 < k x := hkx.trans_le hkx_ge
    have hquad0 : (k xStar / 4) / k x ≤ 1 / 4 - η₀' ^ 2 := by
      rw [← hcan_eq_quad x (hsub_b₀_b hx)]
      set s := canardOrbit k xStar x
      have hs : 1 / 2 + η₀' ≤ s := hcan_b₀_ge' x hx
      have hid : s * (1 - s) = 1 / 4 - (s - 1 / 2) ^ 2 := by ring
      rw [hid]
      nlinarith only [hs, hη₀_pos, hη₀_lt']
    have hJ_err : J / k x - (k xStar / 4) / k x ≤ η₀' ^ 2 - η₀ ^ 2 := by
      have hsub_eq : J / k x - (k xStar / 4) / k x = (J - k xStar / 4) / k x := by ring
      rw [hsub_eq]
      have h1 : (J - k xStar / 4) / k x ≤ (C_J * ε) / k xStar :=
        (div_le_div_of_nonneg_right ((le_abs_self _).trans hJ_close) hkx_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hkx hkx_ge)
      have h2 : C_J * ε ≤ (η₀' ^ 2 - η₀ ^ 2) * k xStar := by
        have ha : C_J * ε ≤ (C_J + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
        have hb' : (C_J + 1) * ε ≤ (C_J + 1) * ε_thr0 :=
          mul_le_mul_of_nonneg_left hε_le_thr0 (by positivity)
        have hc : (C_J + 1) * ε_thr0 = (η₀' ^ 2 - η₀ ^ 2) * k xStar := by
          dsimp [ε_thr0]; field_simp [(by positivity : 0 < C_J + 1).ne']
        linarith only [ha, hb', hc]
      calc (J - k xStar / 4) / k x
        _ ≤ (C_J * ε) / k xStar := h1
        _ ≤ ((η₀' ^ 2 - η₀ ^ 2) * k xStar) / k xStar := div_le_div_of_nonneg_right h2 hkx.le
        _ = η₀' ^ 2 - η₀ ^ 2 := mul_div_cancel_right₀ _ hkx.ne'
    linarith only [hquad0, hJ_err]
  have hJk_sub : ∀ x ∈ Icc 0 b, J / k x ≤ 1 / 4 - η_b ^ 2 := fun x hx ↦ by
    have hkx_ge : k xStar ≤ k x := hk.le (hsub_b hx)
    have hkx_pos : 0 < k x := hkx.trans_le hkx_ge
    have hquad0 : (k xStar / 4) / k x ≤ 1 / 4 - 4 * η_b ^ 2 := by
      rw [← hcan_eq_quad x hx]
      set s := canardOrbit k xStar x
      have hs : 1 / 2 + 2 * η_b ≤ s := hcan_ge_2η x hx
      have hid : s * (1 - s) = 1 / 4 - (s - 1 / 2) ^ 2 := by ring
      rw [hid]
      nlinarith only [hs, hηb_pos]
    have hJ_err : J / k x - (k xStar / 4) / k x ≤ 3 * η_b ^ 2 := by
      have hsub_eq : J / k x - (k xStar / 4) / k x = (J - k xStar / 4) / k x := by ring
      rw [hsub_eq]
      have h1 : (J - k xStar / 4) / k x ≤ (C_J * ε) / k xStar :=
        (div_le_div_of_nonneg_right ((le_abs_self _).trans hJ_close) hkx_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hkx hkx_ge)
      have h2 : C_J * ε ≤ 3 * η_b ^ 2 * k xStar := by
        have ha : C_J * ε ≤ (C_J + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
        have hb' : (C_J + 1) * ε ≤ (C_J + 1) * ε_thr2 :=
          mul_le_mul_of_nonneg_left hε_le_thr2 (by positivity)
        have hc : (C_J + 1) * ε_thr2 = 3 * η_b ^ 2 * k xStar := by
          dsimp [ε_thr2]; field_simp [(by positivity : 0 < C_J + 1).ne']
        linarith only [ha, hb', hc]
      calc (J - k xStar / 4) / k x
        _ ≤ (C_J * ε) / k xStar := h1
        _ ≤ (3 * η_b ^ 2 * k xStar) / k xStar := div_le_div_of_nonneg_right h2 hkx.le
        _ = 3 * η_b ^ 2 := mul_div_cancel_right₀ _ hkx.ne'
    linarith only [hquad0, hJ_err]
  have hb₀_close : |ρ b₀ - canardOrbit k xStar b₀| ≤ B₀ * ε :=
    hb₀_unif ⟨hε_pos, hε_lt_b₀⟩ hbvp.contDiffOn
      (fun x hx ↦ ⟨(hmem01 x (hsub_b₀ hx)).1.le, (hmem01 x (hsub_b₀ hx)).2.le⟩)
      (fun x hx ↦ hbvp.ode_eq (hsub_b₀ hx)) hJk_sub₀ hinit_ρmin₀ hJ_close b₀ ⟨le_rfl, le_rfl⟩
  have hb_close : |ρ b - canardOrbit k xStar b| ≤ B_b * ε := by
    rcases eq_or_lt_of_le hb₀_le with hb₀_eq | hb₀_lt
    · rw [← hb₀_eq]
      exact hb₀_close.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        hε_pos.le)
    · have hB₀_eps : B₀ * ε ≤ η_b := by
        have ha : B₀ * ε ≤ (B₀ + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
        have hb' : (B₀ + 1) * ε ≤ (B₀ + 1) * ε_thr_b₀ :=
          mul_le_mul_of_nonneg_left hε_le_thrb₀ (by positivity)
        have hc : (B₀ + 1) * ε_thr_b₀ = η_b := by
          dsimp [ε_thr_b₀]; field_simp [(by positivity : 0 < B₀ + 1).ne']
        linarith only [ha, hb', hc]
      have hρb₀_ge : 1 / 2 + η_b ≤ ρ b₀ := by
        have h1 := hcan_ge_2η b₀ ⟨hb₀_pos.le, hb₀_le⟩
        linarith only [h1, (abs_le.mp hb₀_close).1, hB₀_eps]
      have hsub_b₀b : Icc b₀ b ⊆ Icc 0 1 := (Icc_subset_Icc_left hb₀_pos.le).trans hsub_b
      have hb₀b_low : ∀ x ∈ Icc b₀ b, 1 / 2 + η_b / 2 ≤ ρ x := fun x hx ↦ by
        refine le_of_forall_pos_lt_add fun τ hτ ↦ ?_
        set τ' : ℝ := min (τ / 2) (η_b / 4)
        have hτ'_pos : 0 < τ' := lt_min (by positivity) (by positivity)
        have hτ'_lt : τ' < τ := (min_le_left _ _).trans_lt (by linarith)
        have hτ'_le : τ' ≤ η_b / 4 := min_le_right _ _
        have hcomp := riccati_ge_of_strict_subsolution (u := fun _ ↦ 1 / 2 + η_b / 2 - τ')
          hsub_b₀b hε_pos hbvp.contDiffOn
          (fun t ht ↦ hbvp.ode_eq (hsub_b ⟨hb₀_pos.le.trans ht.1, ht.2⟩))
          contDiffOn_const (by linarith only [hρb₀_ge, hηb_pos, hτ'_pos]) (fun t ht ↦ by
            rw [(hasDerivWithinAt_const t (Icc b₀ b) (1 / 2 + η_b / 2 - τ')).derivWithin
              ((uniqueDiffOn_Icc hb₀_lt).uniqueDiffWithinAt ht), mul_zero]
            have hJk := hJk_sub t ⟨hb₀_pos.le.trans ht.1, ht.2⟩
            nlinarith only [hJk, sq_pos_of_pos hηb_pos, hτ'_pos, hτ'_le]) x hx
        linarith only [hcomp, hτ'_lt]
      have hcan_d_b₀b : ∀ x ∈ Icc b₀ b,
          |derivWithin (canardOrbit k xStar) (Icc b₀ b) x| ≤ M_sb := fun x hx ↦ by
        have hx0b : x ∈ Icc 0 b := ⟨hb₀_pos.le.trans hx.1, hx.2⟩
        have hd0 := (hcan_cd_0b.differentiableOn one_ne_zero x hx0b).hasDerivWithinAt
        have hd1 := hd0.mono (Icc_subset_Icc_left hb₀_pos.le)
        rw [hd1.derivWithin ((uniqueDiffOn_Icc hb₀_lt).uniqueDiffWithinAt hx)]
        exact hcan_d_0b x hx0b
      have hdec := riccati_attracting_exp_decay hsub_b₀b hb₀_le hε_pos hηb_pos hkx hMsb_nn
        hC_J.le hbvp.contDiffOn (fun t ht ↦ hbvp.ode_eq (hsub_b ⟨hb₀_pos.le.trans ht.1, ht.2⟩))
        hb₀b_low (hcan_cd_0b.mono (Icc_subset_Icc_left hb₀_pos.le))
        (fun t ht ↦ hcan_eq_quad t ⟨hb₀_pos.le.trans ht.1, ht.2⟩)
        (fun t ht ↦ hcan_ge_η t ⟨hb₀_pos.le.trans ht.1, ht.2⟩)
        hcan_d_b₀b (fun t ht ↦ hk.le (hsub_b ⟨hb₀_pos.le.trans ht.1, ht.2⟩))
        hJ_close b ⟨hb₀_le, le_rfl⟩
      have hexp_le1 : Real.exp (-(η_b * (b - b₀) / ε)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_nonpos]
        exact div_nonneg (mul_nonneg hηb_pos.le (sub_nonneg.mpr hb₀_le)) hε_pos.le
      calc |ρ b - canardOrbit k xStar b|
        _ ≤ |ρ b₀ - canardOrbit k xStar b₀| * Real.exp (-(η_b * (b - b₀) / ε)) +
              (M_sb + C_J / k xStar) / η_b * ε := hdec
        _ ≤ (B₀ * ε) * 1 + (M_sb + C_J / k xStar) / η_b * ε :=
            add_le_add
              (mul_le_mul hb₀_close hexp_le1 (Real.exp_pos _).le (by positivity)) le_rfl
        _ = B_b * ε := by dsimp [B_b]; ring
  have hmid_close : ∀ x ∈ Icc b xStar, |ρ x - canardOrbit k xStar x| ≤ B_mid * Real.sqrt ε :=
    hmid_bd ⟨hε_pos, hε_lt_mid⟩ hbvp.contDiffOn (fun x hx ↦ hbvp.ode_eq hx) hJ_close hb_close
  have hlayer_bound :=
    hlayer_hd ⟨hε_pos, hε_lt_L⟩ hbvp.contDiffOn
      (fun x hx ↦ ⟨(hmem01 x (hsub_b hx)).1.le, (hmem01 x (hsub_b hx)).2.le⟩)
      (fun x hx ↦ hbvp.ode_eq (hsub_b hx)) hJk_sub hρ0_close hJ_close
  have hlayer_sqrt : Metric.hausdorffDist
      { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 b, p = (J / k x, x, ρ x) }
      ({ p : ℝ × ℝ × ℝ | ∃ s ∈ uIcc ρ₀ (canardOrbit k xStar 0),
          p = ((k xStar / 4) / k 0, 0, s) } ∪
        { p : ℝ × ℝ × ℝ | ∃ ξ ∈ Icc 0 b,
          p = ((k xStar / 4) / k ξ, ξ, canardOrbit k xStar ξ) }) ≤
      C_half * Real.sqrt ε := by
    have hsqrt_pos : 0 < Real.sqrt (1 / ε) := Real.sqrt_pos.mpr (one_div_pos.mpr hε_pos)
    have hlog_sqrt : Real.log (Real.sqrt (1 / ε)) ≤ Real.sqrt (1 / ε) :=
      (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
    have h2 : Real.log (1 / ε) = 2 * Real.log (Real.sqrt (1 / ε)) := by
      have hsq : (1 / ε) = (Real.sqrt (1 / ε)) ^ 2 :=
        (Real.sq_sqrt (one_div_pos.mpr hε_pos).le).symm
      conv_lhs => rw [hsq, Real.log_pow]
      norm_num
    have hsqrt_mul : ε * Real.sqrt (1 / ε) = Real.sqrt ε := by
      have hsq : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε_pos.le
      have hinv : Real.sqrt (1 / ε) = (Real.sqrt ε)⁻¹ := by rw [one_div, Real.sqrt_inv]
      calc ε * Real.sqrt (1 / ε)
        _ = (Real.sqrt ε) ^ 2 * (Real.sqrt ε)⁻¹ := by rw [hsq, hinv]
        _ = Real.sqrt ε := by field_simp [(Real.sqrt_pos.mpr hε_pos).ne']
    have heps_log : ε * Real.log (1 / ε) ≤ 2 * Real.sqrt ε := by
      nlinarith only [hlog_sqrt, h2, hsqrt_mul, hε_pos]
    have hCL_le : 2 * C_L ≤ C_half := le_max_left _ _
    calc Metric.hausdorffDist _ _
      _ ≤ C_L * ε * Real.log (1 / ε) := hlayer_bound
      _ = C_L * (ε * Real.log (1 / ε)) := by ring
      _ ≤ C_L * (2 * Real.sqrt ε) := mul_le_mul_of_nonneg_left heps_log hCL_pos.le
      _ = (2 * C_L) * Real.sqrt ε := by ring
      _ ≤ C_half * Real.sqrt ε :=
          mul_le_mul_of_nonneg_right hCL_le (Real.sqrt_nonneg ε)
  set R : ℝ := C_half * Real.sqrt ε
  have hR_nn : 0 ≤ R := mul_nonneg (lt_of_lt_of_le (by positivity) (le_max_left _ _)).le
    (Real.sqrt_nonneg ε)
  set A_b : Set (ℝ × ℝ × ℝ) := { p | ∃ x ∈ Icc 0 b, p = (J / k x, x, ρ x) }
  set B_b_set : Set (ℝ × ℝ × ℝ) :=
    { p | ∃ s ∈ uIcc ρ₀ (canardOrbit k xStar 0), p = ((k xStar / 4) / k 0, 0, s) } ∪
      { p | ∃ ξ ∈ Icc 0 b, p = ((k xStar / 4) / k ξ, ξ, canardOrbit k xStar ξ) }
  have hAb_comp : IsCompact A_b := by
    have heq : A_b = (fun x ↦ (J / k x, x, ρ x)) '' Icc 0 b := by
      ext p; simp [A_b, eq_comm]
    rw [heq]
    refine isCompact_Icc.image_of_continuousOn ?_
    exact ((continuousOn_const.div (hk_cont.mono hsub_b)
      (fun x hx ↦ (hk.pos (hsub_b hx)).ne')).prodMk
        (continuousOn_id.prodMk (hbvp.contDiffOn.continuousOn.mono hsub_b)))
  have hBb_comp : IsCompact B_b_set := by
    have heq : B_b_set =
        ((fun s ↦ ((k xStar / 4) / k 0, 0, s)) '' uIcc ρ₀ (canardOrbit k xStar 0)) ∪
        ((fun ξ ↦ ((k xStar / 4) / k ξ, ξ, canardOrbit k xStar ξ)) '' Icc 0 b) := by
      ext p; simp [B_b_set, eq_comm]
    rw [heq]
    refine (isCompact_uIcc.image
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).union
      (isCompact_Icc.image_of_continuousOn ?_)
    exact ((continuousOn_const.div (hk_cont.mono hsub_b)
      (fun x hx ↦ (hk.pos (hsub_b hx)).ne')).prodMk
        (continuousOn_id.prodMk hcan_cd_0b.continuousOn))
  have hAb_ne : A_b.Nonempty := ⟨(J / k 0, 0, ρ 0), ⟨0, left_mem_Icc.mpr hb_pos.le, rfl⟩⟩
  have hBb_ne : B_b_set.Nonempty :=
    ⟨((k xStar / 4) / k 0, 0, ρ₀), Or.inl ⟨ρ₀, left_mem_uIcc, rfl⟩⟩
  have hpt_close : ∀ x ∈ Icc b xStar,
      dist (J / k x, x, ρ x) ((k xStar / 4) / k x, x, canardOrbit k xStar x) ≤ R := by
    intro x hx
    have hx01 : x ∈ Icc 0 1 := ⟨hb_pos.le.trans hx.1, hx.2.trans hk.mem_Ioo.2.le⟩
    have hkx_ge : k xStar ≤ k x := hk.le hx01
    have hkx_pos : 0 < k x := hkx.trans_le hkx_ge
    have h1 : |J / k x - (k xStar / 4) / k x| ≤ (C_J / k xStar) * Real.sqrt ε := by
      have hsub_eq : J / k x - (k xStar / 4) / k x = (J - k xStar / 4) / k x := by ring
      rw [hsub_eq, abs_div, abs_of_pos hkx_pos]
      have hε_le_sqrt : ε ≤ Real.sqrt ε := by
        have h1 : Real.sqrt ε ≤ 1 :=
          (Real.sqrt_le_sqrt (hε.2.le.trans hεhalf_lt1.le)).trans_eq Real.sqrt_one
        have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
        nlinarith only [h1, hsq, Real.sqrt_nonneg ε]
      calc |J - k xStar / 4| / k x
        _ ≤ (C_J * ε) / k xStar :=
            (div_le_div_of_nonneg_right hJ_close hkx_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity) hkx hkx_ge)
        _ = (C_J / k xStar) * ε := by ring
        _ ≤ (C_J / k xStar) * Real.sqrt ε :=
            mul_le_mul_of_nonneg_left hε_le_sqrt (by positivity)
    have h2 : |ρ x - canardOrbit k xStar x| ≤ B_mid * Real.sqrt ε := hmid_close x hx
    have hdist : dist (J / k x, x, ρ x) ((k xStar / 4) / k x, x, canardOrbit k xStar x) ≤
        (C_J / k xStar + B_mid) * Real.sqrt ε := by
      simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
      have h1' : |J / k x - (k xStar / 4) / k x| ≤ (C_J / k xStar + B_mid) * Real.sqrt ε := by
        have : 0 ≤ B_mid * Real.sqrt ε := mul_nonneg hBmid_pos.le (Real.sqrt_nonneg ε)
        linarith only [h1, this]
      have h2' : |ρ x - canardOrbit k xStar x| ≤ (C_J / k xStar + B_mid) * Real.sqrt ε := by
        have : 0 ≤ (C_J / k xStar) * Real.sqrt ε := by positivity
        linarith only [h2, this]
      exact max_le h1' (max_le (by positivity) h2')
    exact hdist.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg ε))
  refine Metric.hausdorffDist_le_of_mem_dist hR_nn ?_ ?_
  · rintro p ⟨x, hx, rfl⟩
    rcases le_total x b with hxb | hbx
    · have hp_mem : (J / k x, x, ρ x) ∈ A_b := ⟨x, ⟨hx.1, hxb⟩, rfl⟩
      obtain ⟨q, hq_mem, hq_dist⟩ := exists_mem_dist_le_hausdorffDist_of_isCompact
        hAb_ne hAb_comp.isBounded hBb_comp hBb_ne hp_mem
      refine ⟨q, ?_, hq_dist.trans hlayer_sqrt⟩
      rcases hq_mem with ⟨s, hs, rfl⟩ | ⟨ξ, hξ, rfl⟩
      · exact Or.inl ⟨s, hs, rfl⟩
      · exact Or.inr ⟨ξ, ⟨hξ.1, hξ.2.trans hb_lt.le⟩, rfl⟩
    · refine ⟨((k xStar / 4) / k x, x, canardOrbit k xStar x),
        Or.inr ⟨x, hx, rfl⟩, hpt_close x ⟨hbx, hx.2⟩⟩
  · rintro q (⟨s, hs, rfl⟩ | ⟨ξ, hξ, rfl⟩)
    · have hq_mem : ((k xStar / 4) / k 0, 0, s) ∈ B_b_set := Or.inl ⟨s, hs, rfl⟩
      obtain ⟨p, hp_mem, hp_dist⟩ := exists_mem_dist_le_hausdorffDist_of_isCompact'
        hAb_comp hAb_ne hBb_ne hBb_comp.isBounded hq_mem
      rcases hp_mem with ⟨x, hx, rfl⟩
      exact ⟨(J / k x, x, ρ x), ⟨x, ⟨hx.1, hx.2.trans hb_lt.le⟩, rfl⟩,
        hp_dist.trans hlayer_sqrt⟩
    · rcases le_total ξ b with hξb | hbξ
      · have hq_mem : ((k xStar / 4) / k ξ, ξ, canardOrbit k xStar ξ) ∈ B_b_set :=
          Or.inr ⟨ξ, ⟨hξ.1, hξb⟩, rfl⟩
        obtain ⟨p, hp_mem, hp_dist⟩ := exists_mem_dist_le_hausdorffDist_of_isCompact'
          hAb_comp hAb_ne hBb_ne hBb_comp.isBounded hq_mem
        rcases hp_mem with ⟨x, hx, rfl⟩
        exact ⟨(J / k x, x, ρ x), ⟨x, ⟨hx.1, hx.2.trans hb_lt.le⟩, rfl⟩,
          hp_dist.trans hlayer_sqrt⟩
      · refine ⟨(J / k ξ, ξ, ρ ξ), ⟨ξ, hξ, rfl⟩, ?_⟩
        rw [dist_comm]
        exact hpt_close ξ ⟨hbξ, hξ.2⟩

/-- **Case 2 (`\mathcal{G}_3, \mathcal{G}_4, \mathcal{G}_5, \mathcal{G}_6`) `O(\varepsilon^{1/2})`
canard trajectory persistence**: for any `(\alpha, \beta)` in the four canard parameter regions
`\mathcal{G}_3 \cup \mathcal{G}_4 \cup \mathcal{G}_5 \cup \mathcal{G}_6`, there exist `C > 0`
and `\varepsilon_0 \in (0, 1)` such that for every `\varepsilon \in (0, \varepsilon_0)`, the
unique stationary Fokker–Planck BVP solution `(J_\varepsilon, \rho_\varepsilon)` satisfies
`\mathrm{dist}_H(\Gamma_\varepsilon, \Gamma_{\mathrm{sing}}) \le C \varepsilon^{1/2}`. -/
theorem case2_canard_persistence {k : ℝ → ℝ} {xStar α β : ℝ} (hk : IsBottleneck k xStar)
    (hp : (α, β) ∈ regionG3 k xStar ∪ regionG4 k xStar ∪ regionG5 k xStar ∪ regionG6 k xStar) :
    ∃ C > 0, ∃ ε₀ ∈ Ioo 0 1, ∀ {ε : ℝ}, ε ∈ Ioo 0 ε₀ →
      let Γ_ε : Set (ℝ × ℝ × ℝ) :=
        { p | ∃ x ∈ Icc 0 1, p = (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x) }
      let Γ_sing : Set (ℝ × ℝ × ℝ) :=
        singularOrbitTrace k (singularFlux k xStar α β)
          (singularEntryRho k xStar α β) (singularExitRho k xStar α β)
          (singularSlowProfile k xStar α β)
      Metric.hausdorffDist Γ_ε Γ_sing ≤ C * Real.sqrt ε := by
  have hk_cont : ContinuousOn k (Icc 0 1) := hk.contDiffOn.continuousOn
  have hα_lo : canardEntryRho k xStar < α := by
    have hrc0_lt : canardEntryRho k xStar < 1 / 2 := canardEntryRho_lt_half hk
    rcases hp with ((h3 | h4) | h5) | h6
    · exact (mem_regionG3_iff.mp h3).1
    · exact (mem_regionG4_iff.mp h4).1
    · rw [mem_regionG5_iff] at h5; linarith [h5.1, hrc0_lt]
    · rw [mem_regionG6_iff] at h6; linarith [h6.1, hrc0_lt]
  have hβ_lo : 1 - canardExitRho k xStar < β := by
    have hrc1_gt : 1 / 2 < canardExitRho k xStar := half_lt_canardExitRho hk
    rcases hp with ((h3 | h4) | h5) | h6
    · exact (mem_regionG3_iff.mp h3).2.2.1
    · rw [mem_regionG4_iff] at h4; linarith [h4.2.2.1, hrc1_gt]
    · exact (mem_regionG5_iff.mp h5).2.2.1
    · rw [mem_regionG6_iff] at h6; linarith [h6.2.2.1, hrc1_gt]
  have hα_pos : 0 < α := (canardEntryRho_pos hk).trans hα_lo
  have hβ_pos : 0 < β := (sub_pos.mpr (canardExitRho_lt_one hk)).trans hβ_lo
  have hJ₀_eq : singularFlux k xStar α β = k xStar / 4 := by
    rw [singularFlux_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_lt.mpr hα_lo.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd hβ_lo (not_lt.mpr h.le))]
  have hρ₀_eq : singularEntryRho k xStar α β = 1 - k xStar / (4 * α * k 0) := by
    rw [singularEntryRho_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_lt.mpr hα_lo.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd hβ_lo (not_lt.mpr h.le))]
  have hρ₁_eq : singularExitRho k xStar α β = k xStar / (4 * β * k 1) := by
    rw [singularExitRho_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_lt.mpr hα_lo.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd hβ_lo (not_lt.mpr h.le))]
  have hslow_eq : singularSlowProfile k xStar α β = canardOrbit k xStar := by
    ext ξ; rw [singularSlowProfile_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_lt.mpr hα_lo.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd hβ_lo (not_lt.mpr h.le))]
  obtain ⟨C_J, hCJ_pos, ε_J, hεJ_pos, hJ_bound⟩ := case2_flux_bound hk hp
  obtain ⟨C_L, hCL_pos, ε_L, hεL_mem, hleft_hd⟩ :=
    case2_left_half_hausdorff hk hCJ_pos hα_lo hβ_pos
  let kRef : ℝ → ℝ := fun x ↦ k (1 - x)
  let xRef : ℝ := 1 - xStar
  have hkRef : IsBottleneck kRef xRef := isBottleneck_reflect hk
  have hβ_ref_lo : canardEntryRho kRef xRef < β := by
    rw [canardEntryRho_reflect k xStar]; exact hβ_lo
  obtain ⟨C_R, hCR_pos, ε_R, hεR_mem, hright_hd⟩ :=
    case2_left_half_hausdorff hkRef hCJ_pos hβ_ref_lo hα_pos
  let C : ℝ := max C_L C_R
  let ε₀ : ℝ := min ε_J (min ε_L ε_R)
  have hε₀_pos : 0 < ε₀ := lt_min hεJ_pos (lt_min hεL_mem.1 hεR_mem.1)
  have hε₀_lt1 : ε₀ < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt hεL_mem.2
  refine ⟨C, lt_of_lt_of_le hCL_pos (le_max_left _ _), ε₀, ⟨hε₀_pos, hε₀_lt1⟩, fun {ε} hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hJ_close : |riccatiBVPFlux k α β ε - k xStar / 4| ≤ C_J * ε := by
    rw [← hJ₀_eq]; exact hJ_bound ⟨hε_pos, hε.2.trans_le (min_le_left _ _)⟩
  have hL_bd := hleft_hd ⟨hε_pos, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    hJ_close
  obtain ⟨hJ_ref, hρ_ref⟩ :=
    riccatiBVP_reflect_eq hk_cont (fun _ hx ↦ hk.pos hx) hα_pos hβ_pos hε_pos
  have hJ_ref_close : |riccatiBVPFlux kRef β α ε - kRef xRef / 4| ≤ C_J * ε := by
    have hkRef_x : kRef xRef = k xStar := by dsimp [kRef, xRef]; ring_nf
    rw [hJ_ref, hkRef_x]; exact hJ_close
  have hR_ref_bd := hright_hd ⟨hε_pos, hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    hJ_ref_close
  set Γ_L : Set (ℝ × ℝ × ℝ) :=
    { p | ∃ x ∈ Icc 0 xStar, p = (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x) }
  set Γ_R : Set (ℝ × ℝ × ℝ) :=
    { p | ∃ x ∈ Icc xStar 1, p = (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x) }
  set S_L : Set (ℝ × ℝ × ℝ) :=
    { p | ∃ s ∈ uIcc (1 - k xStar / (4 * α * k 0)) (canardOrbit k xStar 0),
        p = ((k xStar / 4) / k 0, 0, s) } ∪
      { p | ∃ ξ ∈ Icc 0 xStar, p = ((k xStar / 4) / k ξ, ξ, canardOrbit k xStar ξ) }
  set S_R : Set (ℝ × ℝ × ℝ) :=
    { p | ∃ ξ ∈ Icc xStar 1, p = ((k xStar / 4) / k ξ, ξ, canardOrbit k xStar ξ) } ∪
      { p | ∃ t ∈ uIcc (canardOrbit k xStar 1) (k xStar / (4 * β * k 1)),
        p = ((k xStar / 4) / k 1, 1, t) }
  set Γ_R_ref : Set (ℝ × ℝ × ℝ) :=
    { p | ∃ y ∈ Icc 0 xRef,
      p = (riccatiBVPFlux kRef β α ε / kRef y, y, riccatiBVPSol kRef β α ε y) }
  set S_R_ref : Set (ℝ × ℝ × ℝ) :=
    { p | ∃ s ∈ uIcc (1 - kRef xRef / (4 * β * kRef 0)) (canardOrbit kRef xRef 0),
        p = ((kRef xRef / 4) / kRef 0, 0, s) } ∪
      { p | ∃ η ∈ Icc 0 xRef, p = ((kRef xRef / 4) / kRef η, η, canardOrbit kRef xRef η) }
  have hΓR_im : phaseReflect '' Γ_R = Γ_R_ref := by
    ext p
    simp only [mem_image, Γ_R, Γ_R_ref, mem_ofPred_eq, phaseReflect_def, xRef, kRef]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx_ref : 1 - x ∈ Icc 0 1 := ⟨by linarith [hx.2], by linarith [hx.1, hk.mem_Ioo.1]⟩
      refine ⟨1 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      rw [hJ_ref, hρ_ref (1 - x) hx_ref, sub_sub_cancel]
    · rintro ⟨y, hy, rfl⟩
      have hy_01 : y ∈ Icc 0 1 := ⟨hy.1, hy.2.trans (by linarith [hk.mem_Ioo.1])⟩
      refine ⟨(riccatiBVPFlux k α β ε / k (1 - y), 1 - y, riccatiBVPSol k α β ε (1 - y)),
        ⟨1 - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, rfl⟩, ?_⟩
      rw [hJ_ref, hρ_ref y hy_01, sub_sub_cancel]
  have hSR_im : phaseReflect '' S_R = S_R_ref := by
    have hkRef_x : k (1 - (1 - xStar)) = k xStar := by ring_nf
    have hkRef_0 : k (1 - 0) = k 1 := by ring_nf
    ext p
    simp only [mem_image, S_R, S_R_ref, mem_union, mem_ofPred_eq, phaseReflect_def, xRef, kRef]
    constructor
    · rintro ⟨q, ⟨ξ, hξ, rfl⟩ | ⟨t, ht, rfl⟩, rfl⟩
      · refine Or.inr ⟨1 - ξ, ⟨by linarith [hξ.2], by linarith [hξ.1]⟩, ?_⟩
        rw [hkRef_x, sub_sub_cancel, canardOrbit_reflect hk, sub_sub_cancel]
      · refine Or.inl ⟨1 - t, ?_, ?_⟩
        · rw [hkRef_x, hkRef_0, canardOrbit_reflect hk, sub_zero]
          rw [mem_uIcc] at ht ⊢
          rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by linarith, by linarith⟩
          · exact Or.inr ⟨by linarith, by linarith⟩
        · rw [hkRef_x, hkRef_0, sub_self]
    · rintro (⟨s, hs, rfl⟩ | ⟨η, hη, rfl⟩)
      · refine ⟨((k xStar / 4) / k 1, 1, 1 - s), Or.inr ⟨1 - s, ?_, rfl⟩, ?_⟩
        · rw [hkRef_x, hkRef_0, canardOrbit_reflect hk, sub_zero] at hs
          rw [mem_uIcc] at hs ⊢
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by linarith, by linarith⟩
          · exact Or.inr ⟨by linarith, by linarith⟩
        · rw [hkRef_x, hkRef_0, sub_self, sub_sub_cancel]
      · refine ⟨((k xStar / 4) / k (1 - η), 1 - η, canardOrbit k xStar (1 - η)),
          Or.inl ⟨1 - η, ⟨by linarith [hη.2], by linarith [hη.1]⟩, rfl⟩, ?_⟩
        rw [hkRef_x, canardOrbit_reflect hk, sub_sub_cancel]
  have hR_hd : Metric.hausdorffDist Γ_R S_R ≤ C_R * Real.sqrt ε := by
    rw [← Metric.hausdorffDist_image isometry_phaseReflect, hΓR_im, hSR_im]
    exact hR_ref_bd
  have hL_R_bd : Metric.hausdorffDist Γ_L S_L ≤ C * Real.sqrt ε :=
    hL_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg ε))
  have hR_R_bd : Metric.hausdorffDist Γ_R S_R ≤ C * Real.sqrt ε :=
    hR_hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg ε))
  have hsub_L : Icc 0 xStar ⊆ Icc 0 1 := Icc_subset_Icc_right hk.mem_Ioo.2.le
  have hsub_R : Icc xStar 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hk.mem_Ioo.1.le
  have hcan_cd_01 : ContinuousOn (canardOrbit k xStar) (Icc 0 1) :=
    canardOrbit_continuousOn hk
  have hbvp := isRiccatiBVPSol_riccatiBVPSol hk_cont (fun _ hx ↦ hk.pos hx) hα_pos hβ_pos hε_pos
  have hρ_cd_01 : ContinuousOn (riccatiBVPSol k α β ε) (Icc 0 1) :=
    hbvp.contDiffOn.continuousOn
  have hΓL_comp : IsCompact Γ_L := by
    have heq : Γ_L = (fun x ↦ (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x)) ''
        Icc 0 xStar := by ext p; simp [Γ_L, eq_comm]
    rw [heq]
    exact isCompact_Icc.image_of_continuousOn
      ((continuousOn_const.div (hk_cont.mono hsub_L)
        (fun x hx ↦ (hk.pos (hsub_L hx)).ne')).prodMk
        (continuousOn_id.prodMk (hρ_cd_01.mono hsub_L)))
  have hΓR_comp : IsCompact Γ_R := by
    have heq : Γ_R = (fun x ↦ (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x)) ''
        Icc xStar 1 := by ext p; simp [Γ_R, eq_comm]
    rw [heq]
    exact isCompact_Icc.image_of_continuousOn
      ((continuousOn_const.div (hk_cont.mono hsub_R)
        (fun x hx ↦ (hk.pos (hsub_R hx)).ne')).prodMk
        (continuousOn_id.prodMk (hρ_cd_01.mono hsub_R)))
  have hSL_comp : IsCompact S_L := by
    have heq : S_L =
        ((fun s ↦ ((k xStar / 4) / k 0, 0, s)) ''
          uIcc (1 - k xStar / (4 * α * k 0)) (canardOrbit k xStar 0)) ∪
        ((fun ξ ↦ ((k xStar / 4) / k ξ, ξ, canardOrbit k xStar ξ)) '' Icc 0 xStar) := by
      ext p; simp [S_L, eq_comm]
    rw [heq]
    exact (isCompact_uIcc.image
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).union
      (isCompact_Icc.image_of_continuousOn
        ((continuousOn_const.div (hk_cont.mono hsub_L)
          (fun x hx ↦ (hk.pos (hsub_L hx)).ne')).prodMk
          (continuousOn_id.prodMk (hcan_cd_01.mono hsub_L))))
  have hSR_comp : IsCompact S_R := by
    have heq : S_R =
        ((fun ξ ↦ ((k xStar / 4) / k ξ, ξ, canardOrbit k xStar ξ)) '' Icc xStar 1) ∪
        ((fun t ↦ ((k xStar / 4) / k 1, 1, t)) ''
          uIcc (canardOrbit k xStar 1) (k xStar / (4 * β * k 1))) := by
      ext p; simp [S_R, eq_comm]
    rw [heq]
    exact (isCompact_Icc.image_of_continuousOn
      ((continuousOn_const.div (hk_cont.mono hsub_R)
        (fun x hx ↦ (hk.pos (hsub_R hx)).ne')).prodMk
        (continuousOn_id.prodMk (hcan_cd_01.mono hsub_R)))).union
      (isCompact_uIcc.image (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hΓL_ne : Γ_L.Nonempty := ⟨_, ⟨0, left_mem_Icc.mpr hk.mem_Ioo.1.le, rfl⟩⟩
  have hΓR_ne : Γ_R.Nonempty := ⟨_, ⟨1, right_mem_Icc.mpr hk.mem_Ioo.2.le, rfl⟩⟩
  have hSL_ne : S_L.Nonempty := ⟨_, Or.inl ⟨_, left_mem_uIcc, rfl⟩⟩
  have hSR_ne : S_R.Nonempty := ⟨_, Or.inr ⟨_, right_mem_uIcc, rfl⟩⟩
  dsimp only
  rw [hJ₀_eq, hρ₀_eq, hρ₁_eq, hslow_eq, singularOrbitTrace_def]
  refine Metric.hausdorffDist_le_of_mem_dist
    (mul_nonneg (lt_of_lt_of_le hCL_pos (le_max_left _ _)).le (Real.sqrt_nonneg ε)) ?_ ?_
  · rintro p ⟨x, hx, rfl⟩
    rcases le_total x xStar with hxL | hxR
    · have hp_mem : (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x) ∈ Γ_L :=
        ⟨x, ⟨hx.1, hxL⟩, rfl⟩
      obtain ⟨q, hq_mem, hq_dist⟩ := exists_mem_dist_le_hausdorffDist_of_isCompact
        hΓL_ne hΓL_comp.isBounded hSL_comp hSL_ne hp_mem
      refine ⟨q, ?_, hq_dist.trans hL_R_bd⟩
      rcases hq_mem with ⟨s, hs, rfl⟩ | ⟨ξ, hξ, rfl⟩
      · exact Or.inl (Or.inl ⟨s, hs, rfl⟩)
      · exact Or.inl (Or.inr ⟨ξ, ⟨hξ.1, hξ.2.trans hk.mem_Ioo.2.le⟩, rfl⟩)
    · have hp_mem : (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x) ∈ Γ_R :=
        ⟨x, ⟨hxR, hx.2⟩, rfl⟩
      obtain ⟨q, hq_mem, hq_dist⟩ := exists_mem_dist_le_hausdorffDist_of_isCompact
        hΓR_ne hΓR_comp.isBounded hSR_comp hSR_ne hp_mem
      refine ⟨q, ?_, hq_dist.trans hR_R_bd⟩
      rcases hq_mem with ⟨ξ, hξ, rfl⟩ | ⟨t, ht, rfl⟩
      · exact Or.inl (Or.inr ⟨ξ, ⟨hk.mem_Ioo.1.le.trans hξ.1, hξ.2⟩, rfl⟩)
      · exact Or.inr ⟨t, ht, rfl⟩
  · rintro q ((⟨s, hs, rfl⟩ | ⟨ξ, hξ, rfl⟩) | ⟨t, ht, rfl⟩)
    · have hq_mem : ((k xStar / 4) / k 0, 0, s) ∈ S_L := Or.inl ⟨s, hs, rfl⟩
      obtain ⟨p, hp_mem, hp_dist⟩ := exists_mem_dist_le_hausdorffDist_of_isCompact'
        hΓL_comp hΓL_ne hSL_ne hSL_comp.isBounded hq_mem
      rcases hp_mem with ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, ⟨hx.1, hx.2.trans hk.mem_Ioo.2.le⟩, rfl⟩, hp_dist.trans hL_R_bd⟩
    · rcases le_total ξ xStar with hξL | hξR
      · have hq_mem : ((k xStar / 4) / k ξ, ξ, canardOrbit k xStar ξ) ∈ S_L :=
          Or.inr ⟨ξ, ⟨hξ.1, hξL⟩, rfl⟩
        obtain ⟨p, hp_mem, hp_dist⟩ := exists_mem_dist_le_hausdorffDist_of_isCompact'
          hΓL_comp hΓL_ne hSL_ne hSL_comp.isBounded hq_mem
        rcases hp_mem with ⟨x, hx, rfl⟩
        exact ⟨_, ⟨x, ⟨hx.1, hx.2.trans hk.mem_Ioo.2.le⟩, rfl⟩, hp_dist.trans hL_R_bd⟩
      · have hq_mem : ((k xStar / 4) / k ξ, ξ, canardOrbit k xStar ξ) ∈ S_R :=
          Or.inl ⟨ξ, ⟨hξR, hξ.2⟩, rfl⟩
        obtain ⟨p, hp_mem, hp_dist⟩ := exists_mem_dist_le_hausdorffDist_of_isCompact'
          hΓR_comp hΓR_ne hSR_ne hSR_comp.isBounded hq_mem
        rcases hp_mem with ⟨x, hx, rfl⟩
        exact ⟨_, ⟨x, ⟨hk.mem_Ioo.1.le.trans hx.1, hx.2⟩, rfl⟩, hp_dist.trans hR_R_bd⟩
    · have hq_mem : ((k xStar / 4) / k 1, 1, t) ∈ S_R := Or.inr ⟨t, ht, rfl⟩
      obtain ⟨p, hp_mem, hp_dist⟩ := exists_mem_dist_le_hausdorffDist_of_isCompact'
        hΓR_comp hΓR_ne hSR_ne hSR_comp.isBounded hq_mem
      rcases hp_mem with ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, ⟨hk.mem_Ioo.1.le.trans hx.1, hx.2⟩, rfl⟩, hp_dist.trans hR_R_bd⟩

end Papers.arxiv_2211_16652

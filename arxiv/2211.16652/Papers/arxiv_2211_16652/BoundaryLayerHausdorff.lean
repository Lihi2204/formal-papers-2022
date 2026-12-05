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

public import Papers.arxiv_2211_16652.RiccatiBlowUp
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2211_16652.SlowFastModel

/-!
# Sharp Boundary-Layer Upper Hausdorff Estimates

Upper `O(ε * log(1 / ε))` Hausdorff distance estimate between perturbed stationary Riccati
trajectories and singular layer-plus-slow concatenations along a left boundary layer.

## Main declarations

- `Papers.arxiv_2211_16652.riccati_leftLayer_hausdorffDist_le_mul_eps_log`

## Source correspondence

- Paper: Annalisa Iuorio, Gaspard Jankowiak, Peter Szmolyan, and Marie-Therese Wolfram,
  *Canards in a bottleneck*, `arXiv:2211.16652v1`, Section 2.

## Formalization notes

- In `arXiv:2211.16652v1`, `\label{thm:k}` states that for parameter regions `i ∈ {1, 2, 7, 8}`
  the perturbed phase-space orbit `Γ^i_ε` lies within `O(ε^μ)` in Hausdorff distance of the
  singular concatenation `Γ^i` with `μ = 1` (`O(ε)`). Exponential relaxation across the
  right-angled fast-slow corner produces an `O(ε * log(1 / ε))` upper Hausdorff bound
  (`riccati_leftLayer_hausdorffDist_le_mul_eps_log`), while `O(ε)` pointwise closeness holds
  uniformly away from the boundary layer (`riccati_attracting_uniform_bound_Icc`).
-/

public section

open Bornology Filter Function Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2211_16652

private lemma eps_mul_log_inv_le_two_sqrt {ε : ℝ} (hε : 0 < ε) :
    ε * Real.log (1 / ε) ≤ 2 * Real.sqrt ε := by
  have hsqrt_pos : 0 < Real.sqrt (1 / ε) := Real.sqrt_pos.mpr (one_div_pos.mpr hε)
  have hlog_sqrt : Real.log (Real.sqrt (1 / ε)) ≤ Real.sqrt (1 / ε) :=
    (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
  have h2 : Real.log (1 / ε) = 2 * Real.log (Real.sqrt (1 / ε)) := by
    have hsq : (1 / ε) = (Real.sqrt (1 / ε)) ^ 2 := (Real.sq_sqrt (one_div_pos.mpr hε).le).symm
    conv_lhs => rw [hsq, Real.log_pow]
    norm_num
  have hsqrt_mul : ε * Real.sqrt (1 / ε) = Real.sqrt ε := by
    have hsq : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε.le
    have hinv : Real.sqrt (1 / ε) = (Real.sqrt ε)⁻¹ := by rw [one_div, Real.sqrt_inv]
    calc ε * Real.sqrt (1 / ε)
      _ = (Real.sqrt ε) ^ 2 * (Real.sqrt ε)⁻¹ := by rw [hsq, hinv]
      _ = Real.sqrt ε := by field_simp [(Real.sqrt_pos.mpr hε).ne']
  nlinarith

private lemma leftLayer_dist_to_singular {k ρSlow ρ : ℝ → ℝ}
    {b x_m J J₀ ρ₀ M_k kMin C_J B_box B_sl ε R : ℝ}
    (hb : 0 < b) (hkMin : 0 < kMin) (hMk : 0 ≤ M_k)
    (hCJ : 0 ≤ C_J) (hBbox : 0 ≤ B_box) (hε : 0 < ε) (hxm_pos : 0 < x_m)
    (hR_xm : x_m ≤ R)
    (hR_flux : (C_J / kMin) * ε + (|J₀| * M_k / kMin ^ 2) * x_m ≤ R)
    (hR_box : B_box ≤ R)
    (hR_tail : (1 + B_sl) * ε ≤ R)
    (hJ_close : |J - J₀| ≤ C_J * ε)
    (hk_ge : ∀ x ∈ Icc 0 b, kMin ≤ k x)
    (hk_lip : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, |k x - k y| ≤ M_k * |x - y|)
    (htail : ∀ x ∈ Icc x_m b, |ρ x - ρSlow x| ≤ (1 + B_sl) * ε)
    (hbox : ∀ x ∈ Icc 0 x_m,
      min ρ₀ (ρSlow 0) - B_box ≤ ρ x ∧ ρ x ≤ max ρ₀ (ρSlow 0) + B_box) :
    ∀ p ∈ { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 b, p = (J / k x, x, ρ x) },
      ∃ q ∈ ({ p : ℝ × ℝ × ℝ | ∃ s ∈ uIcc ρ₀ (ρSlow 0), p = (J₀ / k 0, 0, s) } ∪
        { p : ℝ × ℝ × ℝ | ∃ ξ ∈ Icc 0 b, p = (J₀ / k ξ, ξ, ρSlow ξ) }), dist p q ≤ R := by
  have hflux_diff : ∀ x ∈ Icc 0 b, |J / k x - J₀ / k x| ≤ (C_J / kMin) * ε := fun x hx ↦ by
    have hkx : kMin ≤ k x := hk_ge x hx
    have hkx_pos : 0 < k x := hkMin.trans_le hkx
    have hsub_eq : J / k x - J₀ / k x = (J - J₀) / k x := by ring
    rw [hsub_eq, abs_div, abs_of_pos hkx_pos]
    calc |J - J₀| / k x
      _ ≤ (C_J * ε) / k x := div_le_div_of_nonneg_right hJ_close hkx_pos.le
      _ ≤ (C_J * ε) / kMin := div_le_div_of_nonneg_left (by positivity) hkMin hkx
      _ = (C_J / kMin) * ε := by ring
  have hJ₀_lip : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b,
      |J₀ / k x - J₀ / k y| ≤ (|J₀| * M_k / kMin ^ 2) * |x - y| := fun x hx y hy ↦ by
    have hkx : kMin ≤ k x := hk_ge x hx
    have hky : kMin ≤ k y := hk_ge y hy
    have hkx_pos : 0 < k x := hkMin.trans_le hkx
    have hky_pos : 0 < k y := hkMin.trans_le hky
    have hsub_eq : J₀ / k x - J₀ / k y = J₀ * (k y - k x) / (k x * k y) := by
      field_simp [hkx_pos.ne', hky_pos.ne']
    rw [hsub_eq, abs_div, abs_mul, abs_of_pos (mul_pos hkx_pos hky_pos), abs_sub_comm (k y) (k x)]
    calc |J₀| * |k x - k y| / (k x * k y)
      _ ≤ |J₀| * (M_k * |x - y|) / (k x * k y) := by gcongr; exact hk_lip x hx y hy
      _ ≤ |J₀| * (M_k * |x - y|) / (kMin * kMin) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hkMin hkMin)
            (mul_le_mul hkx hky hkMin.le hkx_pos.le)
      _ = (|J₀| * M_k / kMin ^ 2) * |x - y| := by ring
  have hR_nn : 0 ≤ R := hxm_pos.le.trans hR_xm
  rintro p ⟨x, hx, rfl⟩
  rcases le_total x x_m with hx_le | hx_ge
  · set lo : ℝ := min ρ₀ (ρSlow 0)
    set hi : ℝ := max ρ₀ (ρSlow 0)
    set s : ℝ := max lo (min hi (ρ x))
    have hs_mem : s ∈ uIcc ρ₀ (ρSlow 0) := by
      rw [Set.uIcc, Set.mem_Icc]
      exact ⟨le_max_left _ _, max_le (min_le_max) (min_le_left _ _)⟩
    refine ⟨(J₀ / k 0, 0, s), Or.inl ⟨s, hs_mem, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.dist_eq]
      have h1 : |J / k x - J₀ / k 0| ≤ |J / k x - J₀ / k x| + |J₀ / k x - J₀ / k 0| :=
        abs_sub_le _ _ _
      have h2 : |J₀ / k x - J₀ / k 0| ≤ (|J₀| * M_k / kMin ^ 2) * x := by
        simpa [sub_zero, abs_of_nonneg hx.1] using hJ₀_lip x hx 0 ⟨le_rfl, hb.le⟩
      have h3 : (|J₀| * M_k / kMin ^ 2) * x ≤ (|J₀| * M_k / kMin ^ 2) * x_m :=
        mul_le_mul_of_nonneg_left hx_le (by positivity)
      linarith [hflux_diff x hx]
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact hx_le.trans hR_xm
    · rw [Real.dist_eq]
      have hbox_x := hbox x ⟨hx.1, hx_le⟩
      have hdist_s : |ρ x - s| ≤ B_box := by
        have hlo_le_hi : lo ≤ hi := min_le_max
        rcases le_total (ρ x) lo with h1 | h1
        · have hs_eq : s = lo := by
            dsimp [s]; rw [min_eq_right (h1.trans hlo_le_hi), max_eq_left h1]
          rw [hs_eq, abs_of_nonpos (sub_nonpos.mpr h1)]
          linarith [hbox_x.1]
        · rcases le_total hi (ρ x) with h2 | h2
          · have hs_eq : s = hi := by
              dsimp [s]; rw [min_eq_left h2, max_eq_right hlo_le_hi]
            rw [hs_eq, abs_of_nonneg (sub_nonneg.mpr h2)]
            linarith [hbox_x.2]
          · have hs_eq : s = ρ x := by
              dsimp [s]; rw [min_eq_right h2, max_eq_right h1]
            rw [hs_eq, sub_self, abs_zero]
            exact hBbox
      exact hdist_s.trans hR_box
  · refine ⟨(J₀ / k x, x, ρSlow x), Or.inr ⟨x, hx, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.dist_eq]
      have h2_nn : 0 ≤ (|J₀| * M_k / kMin ^ 2) * x_m := by positivity
      linarith [hflux_diff x hx]
    · rw [dist_self]; exact hR_nn
    · rw [Real.dist_eq]
      exact (htail x ⟨hx_ge, hx.2⟩).trans hR_tail


private lemma singular_dist_to_leftLayer {k ρSlow ρ : ℝ → ℝ}
    {b x_m J J₀ ρ₀ M_s M_k kMin C_J C₀ B_sl ε R : ℝ}
    (hb : 0 < b) (hkMin : 0 < kMin) (hMs : 0 ≤ M_s) (hMk : 0 ≤ M_k)
    (hCJ : 0 ≤ C_J) (hC₀ : 0 ≤ C₀) (hBsl : 0 ≤ B_sl) (hε : 0 < ε) (hxm_pos : 0 < x_m)
    (hxm_le : x_m ≤ b)
    (hR_xm : x_m ≤ R)
    (hR_flux : (C_J / kMin) * ε + (|J₀| * M_k / kMin ^ 2) * x_m ≤ R)
    (hR_err : C₀ * ε + (1 + B_sl) * ε + M_s * x_m ≤ R)
    (hρ_cont_xm : ContinuousOn ρ (Icc 0 x_m))
    (hρ0_close : |ρ 0 - ρ₀| ≤ C₀ * ε)
    (hJ_close : |J - J₀| ≤ C_J * ε)
    (hk_ge : ∀ x ∈ Icc 0 b, kMin ≤ k x)
    (hk_lip : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, |k x - k y| ≤ M_k * |x - y|)
    (hslow_lip : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, |ρSlow x - ρSlow y| ≤ M_s * |x - y|)
    (htail : ∀ x ∈ Icc x_m b, |ρ x - ρSlow x| ≤ (1 + B_sl) * ε) :
    ∀ q ∈ ({ p : ℝ × ℝ × ℝ | ∃ s ∈ uIcc ρ₀ (ρSlow 0), p = (J₀ / k 0, 0, s) } ∪
        { p : ℝ × ℝ × ℝ | ∃ ξ ∈ Icc 0 b, p = (J₀ / k ξ, ξ, ρSlow ξ) }),
      ∃ p ∈ { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 b, p = (J / k x, x, ρ x) }, dist q p ≤ R := by
  have hflux_diff : ∀ x ∈ Icc 0 b, |J / k x - J₀ / k x| ≤ (C_J / kMin) * ε := fun x hx ↦ by
    have hkx : kMin ≤ k x := hk_ge x hx
    have hkx_pos : 0 < k x := hkMin.trans_le hkx
    have hsub_eq : J / k x - J₀ / k x = (J - J₀) / k x := by ring
    rw [hsub_eq, abs_div, abs_of_pos hkx_pos]
    calc |J - J₀| / k x
      _ ≤ (C_J * ε) / k x := div_le_div_of_nonneg_right hJ_close hkx_pos.le
      _ ≤ (C_J * ε) / kMin := div_le_div_of_nonneg_left (by positivity) hkMin hkx
      _ = (C_J / kMin) * ε := by ring
  have hJ₀_lip : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b,
      |J₀ / k x - J₀ / k y| ≤ (|J₀| * M_k / kMin ^ 2) * |x - y| := fun x hx y hy ↦ by
    have hkx : kMin ≤ k x := hk_ge x hx
    have hky : kMin ≤ k y := hk_ge y hy
    have hkx_pos : 0 < k x := hkMin.trans_le hkx
    have hky_pos : 0 < k y := hkMin.trans_le hky
    have hsub_eq : J₀ / k x - J₀ / k y = J₀ * (k y - k x) / (k x * k y) := by
      field_simp [hkx_pos.ne', hky_pos.ne']
    rw [hsub_eq, abs_div, abs_mul, abs_of_pos (mul_pos hkx_pos hky_pos), abs_sub_comm (k y) (k x)]
    calc |J₀| * |k x - k y| / (k x * k y)
      _ ≤ |J₀| * (M_k * |x - y|) / (k x * k y) := by gcongr; exact hk_lip x hx y hy
      _ ≤ |J₀| * (M_k * |x - y|) / (kMin * kMin) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hkMin hkMin)
            (mul_le_mul hkx hky hkMin.le hkx_pos.le)
      _ = (|J₀| * M_k / kMin ^ 2) * |x - y| := by ring
  have hxm_Icc : x_m ∈ Icc 0 b := ⟨hxm_pos.le, hxm_le⟩
  have hR_nn : 0 ≤ R := hxm_pos.le.trans hR_xm
  rintro q (⟨s, hs, rfl⟩ | ⟨ξ, hξ, rfl⟩)
  · have hρ_xm := htail x_m ⟨le_rfl, hxm_le⟩
    have hslow_xm : |ρSlow x_m - ρSlow 0| ≤ M_s * x_m := by
      simpa [sub_zero, abs_of_nonneg hxm_pos.le] using hslow_lip x_m hxm_Icc 0 ⟨le_rfl, hb.le⟩
    set err_end : ℝ := C₀ * ε + (1 + B_sl) * ε + M_s * x_m
    have herr_end_nn : 0 ≤ err_end := by positivity
    have hs_Icc : s ∈ Icc (min ρ₀ (ρSlow 0)) (max ρ₀ (ρSlow 0)) := hs
    set s_c : ℝ := max (min (ρ 0) (ρ x_m)) (min (max (ρ 0) (ρ x_m)) s)
    have hsc_uIcc : s_c ∈ uIcc (ρ 0) (ρ x_m) := by
      rw [Set.uIcc, Set.mem_Icc]
      exact ⟨le_max_left _ _, max_le (min_le_max) (min_le_left _ _)⟩
    have hρ_cont_u : ContinuousOn ρ (uIcc 0 x_m) := by rwa [uIcc_of_le hxm_pos.le]
    obtain ⟨x, hx_0xm_u, hx_eq⟩ := intermediate_value_uIcc hρ_cont_u hsc_uIcc
    have hx_0xm : x ∈ Icc 0 x_m := by rwa [uIcc_of_le hxm_pos.le] at hx_0xm_u
    have hx_0b : x ∈ Icc 0 b := ⟨hx_0xm.1, hx_0xm.2.trans hxm_le⟩
    refine ⟨(J / k x, x, ρ x), ⟨x, hx_0b, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.dist_eq, abs_sub_comm]
      have h1 : |J / k x - J₀ / k 0| ≤ |J / k x - J₀ / k x| + |J₀ / k x - J₀ / k 0| :=
        abs_sub_le _ _ _
      have h2 : |J₀ / k x - J₀ / k 0| ≤ (|J₀| * M_k / kMin ^ 2) * x_m := by
        have hlip := hJ₀_lip x hx_0b 0 ⟨le_rfl, hb.le⟩
        rw [sub_zero, abs_of_nonneg hx_0xm.1] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_left hx_0xm.2 (by positivity))
      linarith [hflux_diff x hx_0b]
    · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hx_0xm.1]
      exact hx_0xm.2.trans hR_xm
    · rw [Real.dist_eq, hx_eq, abs_sub_comm]
      have hlo_close : min (ρ 0) (ρ x_m) ≤ min ρ₀ (ρSlow 0) + err_end := by
        have h1 : ρ 0 ≤ ρ₀ + err_end := by
          linarith [(abs_le.mp hρ0_close).2, show 0 ≤ (1 + B_sl) * ε + M_s * x_m by positivity]
        have h2 : ρ x_m ≤ ρSlow 0 + err_end := by
          linarith [(abs_le.mp hρ_xm).2, (abs_le.mp hslow_xm).2, show 0 ≤ C₀ * ε by positivity]
        rcases le_total ρ₀ (ρSlow 0) with hle | hle
        · rw [min_eq_left hle]; exact (min_le_left _ _).trans h1
        · rw [min_eq_right hle]; exact (min_le_right _ _).trans h2
      have hhi_close : max ρ₀ (ρSlow 0) - err_end ≤ max (ρ 0) (ρ x_m) := by
        have h1 : ρ₀ - err_end ≤ ρ 0 := by
          linarith [(abs_le.mp hρ0_close).1, show 0 ≤ (1 + B_sl) * ε + M_s * x_m by positivity]
        have h2 : ρSlow 0 - err_end ≤ ρ x_m := by
          linarith [(abs_le.mp hρ_xm).1, (abs_le.mp hslow_xm).1, show 0 ≤ C₀ * ε by positivity]
        rcases le_total ρ₀ (ρSlow 0) with hle | hle
        · rw [max_eq_right hle]; exact h2.trans (le_max_right _ _)
        · rw [max_eq_left hle]; exact h1.trans (le_max_left _ _)
      have hdist_sc : |s_c - s| ≤ err_end := by
        set a := min (ρ 0) (ρ x_m)
        set b' := max (ρ 0) (ρ x_m)
        have hab : a ≤ b' := min_le_max
        rcases le_total s a with h1 | h1
        · have hsc_eq : s_c = a := by
            dsimp [s_c, a, b']; rw [min_eq_right (h1.trans hab), max_eq_left h1]
          rw [hsc_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
          linarith [hs_Icc.1]
        · rcases le_total b' s with h2 | h2
          · have hsc_eq : s_c = b' := by
              dsimp [s_c, a, b']; rw [min_eq_left h2, max_eq_right hab]
            rw [hsc_eq, abs_of_nonpos (sub_nonpos.mpr h2)]
            linarith [hs_Icc.2]
          · have hsc_eq : s_c = s := by
              dsimp [s_c, a, b']; rw [min_eq_right h2, max_eq_right h1]
            rw [hsc_eq, sub_self, abs_zero]
            exact herr_end_nn
      exact hdist_sc.trans hR_err
  · rcases le_total x_m ξ with hξ_ge | hξ_le
    · refine ⟨(J / k ξ, ξ, ρ ξ), ⟨ξ, hξ, rfl⟩, ?_⟩
      rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [Real.dist_eq, abs_sub_comm]
        have h2_nn : 0 ≤ (|J₀| * M_k / kMin ^ 2) * x_m := by positivity
        linarith [hflux_diff ξ hξ]
      · rw [dist_self]; exact hR_nn
      · rw [Real.dist_eq, abs_sub_comm]
        have h1_nn : 0 ≤ C₀ * ε + M_s * x_m := by positivity
        linarith [htail ξ ⟨hξ_ge, hξ.2⟩]
    · refine ⟨(J / k x_m, x_m, ρ x_m), ⟨x_m, hxm_Icc, rfl⟩, ?_⟩
      rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [Real.dist_eq, abs_sub_comm]
        have h1 : |J / k x_m - J₀ / k ξ| ≤ |J / k x_m - J₀ / k x_m| + |J₀ / k x_m - J₀ / k ξ| :=
          abs_sub_le _ _ _
        have h2 : |J₀ / k x_m - J₀ / k ξ| ≤ (|J₀| * M_k / kMin ^ 2) * x_m := by
          have hlip := hJ₀_lip x_m hxm_Icc ξ hξ
          have hdist : |x_m - ξ| ≤ x_m := by
            rw [abs_of_nonneg (sub_nonneg.mpr hξ_le)]; linarith [hξ.1]
          exact hlip.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
        linarith [hflux_diff x_m hxm_Icc]
      · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hξ_le)]
        linarith [hξ.1]
      · rw [Real.dist_eq, abs_sub_comm]
        have h1 : |ρ x_m - ρSlow ξ| ≤ |ρ x_m - ρSlow x_m| + |ρSlow x_m - ρSlow ξ| :=
          abs_sub_le _ _ _
        have h2 : |ρSlow x_m - ρSlow ξ| ≤ M_s * x_m := by
          have hlip := hslow_lip x_m hxm_Icc ξ hξ
          have hdist : |x_m - ξ| ≤ x_m := by
            rw [abs_of_nonneg (sub_nonneg.mpr hξ_le)]; linarith [hξ.1]
          exact hlip.trans (mul_le_mul_of_nonneg_left hdist hMs)
        have h3 : |ρ x_m - ρSlow x_m| ≤ (1 + B_sl) * ε := htail x_m ⟨le_rfl, hxm_le⟩
        have hC₀_nn : 0 ≤ C₀ * ε := mul_nonneg hC₀ hε.le
        linarith

private lemma riccati_stay_above_half_plus {k ρ : ℝ → ℝ} {b η ε J a₁ b₁ : ℝ}
    (hsub : Icc 0 b ⊆ Icc 0 1) (hε : 0 < ε) (hη : 0 < η)
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 1))
    (hρ_ode : ∀ x ∈ Icc 0 b, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x)
    (hJk_sub : ∀ x ∈ Icc 0 b, J / k x ≤ 1 / 4 - η ^ 2)
    (ha₁ : 0 ≤ a₁) (hab : a₁ < b₁) (hb₁ : b₁ ≤ b) (ha₁_ge : 1 / 2 + η / 2 ≤ ρ a₁) :
    ∀ x ∈ Icc a₁ b₁, 1 / 2 + η / 2 ≤ ρ x := by
  intro x hx
  refine le_of_forall_pos_lt_add fun τ hτ ↦ ?_
  set τ' : ℝ := min (τ / 2) (η / 4)
  have hτ'_pos : 0 < τ' := lt_min (by positivity) (by positivity)
  have hτ'_lt : τ' < τ := (min_le_left _ _).trans_lt (by linarith)
  have hτ'_le : τ' ≤ η / 4 := min_le_right _ _
  have hsub_ab : Icc a₁ b₁ ⊆ Icc 0 1 := (Icc_subset_Icc ha₁ hb₁).trans hsub
  have hcomp := riccati_ge_of_strict_subsolution (u := fun _ ↦ 1 / 2 + η / 2 - τ')
    hsub_ab hε hρ_cd (fun t ht ↦ hρ_ode t ⟨ha₁.trans ht.1, ht.2.trans hb₁⟩)
    contDiffOn_const (by linarith) (fun t ht ↦ by
      rw [(hasDerivWithinAt_const t (Icc a₁ b₁) (1 / 2 + η / 2 - τ')).derivWithin
        ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt ht), mul_zero]
      have hJk := hJk_sub t ⟨ha₁.trans ht.1, ht.2.trans hb₁⟩
      nlinarith [sq_pos_of_pos hη])
    x hx
  linarith

private lemma riccati_leftLayer_box_bound {k ρ : ℝ → ℝ} {x_m ε J gap₀ m M : ℝ}
    (hsub_0xm : Icc 0 x_m ⊆ Icc 0 1) (hxm : 0 < x_m) (hε : 0 < ε) (hgap : 0 < gap₀)
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 1))
    (hode_0xm : ∀ t ∈ Icc 0 x_m, ε * derivWithin ρ (Icc 0 1) t = ρ t * (1 - ρ t) - J / k t)
    (hρ_01 : ∀ x ∈ Icc 0 x_m, ρ x ∈ Icc 0 1)
    (hm_init : m ≤ ρ 0) (hM_init : ρ 0 ≤ M)
    (h_m_le_u : ∀ t ∈ Icc 0 x_m, m ≤ upperCritRoot (J / k t))
    (h_u_le_M : ∀ t ∈ Icc 0 x_m, upperCritRoot (J / k t) ≤ M)
    (h_1u_lt_m : ∀ t ∈ Icc 0 x_m, 1 - upperCritRoot (J / k t) + gap₀ / 8 ≤ m)
    (hJk_le : ∀ t ∈ Icc 0 x_m, J / k t ≤ 1 / 4) :
    ∀ x ∈ Icc 0 x_m, m ≤ ρ x ∧ ρ x ≤ M := by
  have hm_le : ∀ x ∈ Icc 0 x_m, m ≤ ρ x := fun x hx ↦ by
    refine le_of_forall_pos_lt_add fun τ hτ ↦ ?_
    set τ' : ℝ := min (τ / 2) (gap₀ / 16)
    have hτ'_pos : 0 < τ' := lt_min (by positivity) (by positivity)
    have hτ'_lt : τ' < τ := (min_le_left _ _).trans_lt (by linarith)
    have hτ'_le : τ' ≤ gap₀ / 16 := min_le_right _ _
    have hsub_t : m - τ' ≤ ρ x :=
      riccati_ge_of_strict_subsolution (u := fun _ ↦ m - τ')
        hsub_0xm hε hρ_cd hode_0xm contDiffOn_const (by linarith) (fun t ht ↦ by
          rw [(hasDerivWithinAt_const t (Icc 0 x_m) (m - τ')).derivWithin
            ((uniqueDiffOn_Icc hxm).uniqueDiffWithinAt ht), mul_zero]
          have hprod : upperCritRoot (J / k t) * (1 - upperCritRoot (J / k t)) = J / k t :=
            upperCritRoot_mul_one_sub (hJk_le t ht)
          have hfac : (m - τ') * (1 - (m - τ')) - J / k t =
              (upperCritRoot (J / k t) - (m - τ')) *
                ((m - τ') - (1 - upperCritRoot (J / k t))) := by linarith
          rw [hfac]
          exact mul_pos (sub_pos.mpr (by linarith [h_m_le_u t ht]))
            (sub_pos.mpr (by linarith [h_1u_lt_m t ht]))) x hx
    linarith
  have hM_ge : ∀ x ∈ Icc 0 x_m, ρ x ≤ M := fun x hx ↦ by
    rcases le_total 1 M with h1_le | _
    · exact (hρ_01 x hx).2.trans h1_le
    · refine le_of_forall_pos_le_add fun τ hτ ↦
        riccati_le_of_strict_supersolution (u := fun _ ↦ M + τ)
          hsub_0xm hε hρ_cd hode_0xm contDiffOn_const (by linarith) (fun t ht ↦ by
            rw [(hasDerivWithinAt_const t (Icc 0 x_m) (M + τ)).derivWithin
              ((uniqueDiffOn_Icc hxm).uniqueDiffWithinAt ht), mul_zero]
            have hprod : upperCritRoot (J / k t) * (1 - upperCritRoot (J / k t)) = J / k t :=
              upperCritRoot_mul_one_sub (hJk_le t ht)
            have hfac : (M + τ) * (1 - (M + τ)) - J / k t =
                -((M + τ - upperCritRoot (J / k t)) *
                  (M + τ - (1 - upperCritRoot (J / k t)))) := by linarith
            have hu_ge_half : 1 / 2 ≤ upperCritRoot (J / k t) := half_le_upperCritRoot _
            have h1 : 0 < M + τ - upperCritRoot (J / k t) := by linarith [h_u_le_M t ht]
            have h2 : 0 < M + τ - (1 - upperCritRoot (J / k t)) := by linarith [h_u_le_M t ht]
            rw [hfac, neg_lt_zero]
            exact mul_pos h1 h2) x hx
  exact fun x hx ↦ ⟨hm_le x hx, hM_ge x hx⟩

private lemma riccati_leftLayer_entry_bound {k ρ : ℝ → ℝ}
    {b η ε J J₀ δ₀ s_jump C_ent x_jump ρ_low ρ_minus ρ_plus : ℝ}
    (hsub : Icc 0 b ⊆ Icc 0 1) (hε_pos : 0 < ε) (hη : 0 < η)
    (hδ₀_pos : 0 < δ₀) (hs_pos : 0 < s_jump) (hCent_pos : 0 < C_ent)
    (hCent_lt_b : C_ent * ε < b) (hCent_le_xjump : C_ent * ε ≤ x_jump)
    (hs_eq : s_jump = δ₀ * (η / 8)) (hρ_low_eq : ρ_low = ρ_minus + δ₀)
    (hCent_ge : (1 / 2 + η / 2 - ρ_low) / s_jump + 1 ≤ C_ent)
    (hslow0_ge : 1 / 2 + η ≤ ρ_plus) (hprod0 : ρ_minus * ρ_plus = J₀ / k 0)
    (hsum0 : ρ_minus + ρ_plus = 1) (hρ0_low : ρ_low ≤ ρ 0)
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 1))
    (hρ_ode : ∀ x ∈ Icc 0 b, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x)
    (hJk_sub : ∀ x ∈ Icc 0 b, J / k x ≤ 1 / 4 - η ^ 2)
    (hflux_near0 : ∀ t ∈ Icc 0 x_jump, J / k t ≤ J₀ / k 0 + δ₀ * (η / 4)) :
    ∀ x ∈ Icc (C_ent * ε) b, 1 / 2 + η / 2 ≤ ρ x := by
  have hx_at_Cent : 1 / 2 + η / 2 ≤ ρ (C_ent * ε) := by
    rcases le_or_gt (1 / 2 + η / 2) ρ_low with h_hi | h_lt
    · exact riccati_stay_above_half_plus hsub hε_pos hη hρ_cd hρ_ode hJk_sub
        le_rfl (mul_pos hCent_pos hε_pos) hCent_lt_b.le
        (h_hi.trans hρ0_low) (C_ent * ε) ⟨(mul_pos hCent_pos hε_pos).le, le_rfl⟩
    · set t₁ : ℝ := (1 / 2 + η / 2 - ρ_low) / s_jump * ε
      have ht₁_pos : 0 < t₁ := by
        have : 0 < 1 / 2 + η / 2 - ρ_low := sub_pos.mpr h_lt
        positivity
      have ht₁_lt : t₁ < C_ent * ε := by
        have hlt : (1 / 2 + η / 2 - ρ_low) / s_jump < C_ent := by linarith
        exact mul_lt_mul_of_pos_right hlt hε_pos
      have hsub1 : Icc 0 t₁ ⊆ Icc 0 1 :=
        (Icc_subset_Icc_right (ht₁_lt.le.trans hCent_lt_b.le)).trans hsub
      let u : ℝ → ℝ := fun t ↦ ρ_low + (s_jump / ε) * t
      have hu_cd : ContDiffOn ℝ 1 u (Icc 0 t₁) :=
        contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)
      have hu_t₁ : u t₁ = 1 / 2 + η / 2 := by
        dsimp [u, t₁]; field_simp [hs_pos.ne', hε_pos.ne']; ring
      have hρ_t₁ : 1 / 2 + η / 2 ≤ ρ t₁ := by
        rw [← hu_t₁]
        refine riccati_ge_of_strict_subsolution hsub1 hε_pos hρ_cd
          (fun t ht ↦ hρ_ode t ⟨ht.1, ht.2.trans (ht₁_lt.le.trans hCent_lt_b.le)⟩)
          hu_cd (by dsimp [u]; linarith [hρ0_low]) (fun t ht ↦ ?_) t₁ ⟨ht₁_pos.le, le_rfl⟩
        have hd : HasDerivWithinAt u (s_jump / ε) (Icc 0 t₁) t := by
          have h1 : HasDerivWithinAt (fun x : ℝ ↦ ρ_low + (s_jump / ε) * x)
              (0 + (s_jump / ε) * 1) (Icc 0 t₁) t :=
            (hasDerivWithinAt_const t (Icc 0 t₁) ρ_low).add
              ((hasDerivWithinAt_id t (Icc 0 t₁)).const_mul (s_jump / ε))
          simpa [u] using h1
        rw [hd.derivWithin ((uniqueDiffOn_Icc ht₁_pos).uniqueDiffWithinAt ht)]
        have heps : ε * (s_jump / ε) = s_jump := mul_div_cancel₀ _ hε_pos.ne'
        rw [heps]
        have hu_mem : u t ∈ Icc ρ_low (1 / 2 + η / 2) := by
          refine ⟨by dsimp [u]; linarith [mul_nonneg (div_nonneg hs_pos.le hε_pos.le) ht.1], ?_⟩
          rw [← hu_t₁]; dsimp [u]
          exact add_le_add_right (mul_le_mul_of_nonneg_left ht.2 (by positivity)) _
        have htx : t ∈ Icc 0 x_jump := ⟨ht.1, ht.2.trans (ht₁_lt.le.trans hCent_le_xjump)⟩
        have hfac : u t * (1 - u t) - J₀ / k 0 = (u t - ρ_minus) * (ρ_plus - u t) := by
          rw [← hprod0, ← hsum0]; ring
        have hδ_le_u : δ₀ ≤ u t - ρ_minus := by linarith [hu_mem.1, hρ_low_eq]
        have hprod_ge : δ₀ * (η / 2) ≤ u t * (1 - u t) - J₀ / k 0 := by
          rw [hfac]
          exact mul_le_mul hδ_le_u (by linarith [hu_mem.2, hslow0_ge])
            (by positivity) (hδ₀_pos.le.trans hδ_le_u)
        have hJk_t := hflux_near0 t htx
        have hs_sub : δ₀ * (η / 2) - δ₀ * (η / 4) = 2 * s_jump := by rw [hs_eq]; ring
        linarith [hs_pos]
      exact riccati_stay_above_half_plus hsub hε_pos hη hρ_cd hρ_ode hJk_sub
        ht₁_pos.le ht₁_lt hCent_lt_b.le hρ_t₁ (C_ent * ε) ⟨ht₁_lt.le, le_rfl⟩
  exact riccati_stay_above_half_plus hsub hε_pos hη hρ_cd hρ_ode hJk_sub
    (mul_pos hCent_pos hε_pos).le hCent_lt_b le_rfl hx_at_Cent

private lemma riccati_leftLayer_flux_near_zero {k : ℝ → ℝ}
    {b η kMin M_k C_J δ₀ L_kJ x_jump ε_kJ ε J J₀ : ℝ}
    (hb : 0 < b) (hη : 0 < η) (hkMin : 0 < kMin) (hMk : 0 ≤ M_k)
    (hCJ : 0 ≤ C_J) (hδ₀_pos : 0 < δ₀) (hε_pos : 0 < ε)
    (hx_jump_le_b : x_jump ≤ b) (hε_bd : ε ≤ ε_kJ)
    (hε_kJ_eq : ε_kJ = δ₀ * (η / 8) * kMin / (C_J + 1))
    (hLkJ_eq : L_kJ = |J₀| * M_k / kMin ^ 2)
    (hx_jump_le_rhs : x_jump ≤ δ₀ * (η / 8) / (L_kJ + 1))
    (hk_ge : ∀ x ∈ Icc 0 b, kMin ≤ k x)
    (hk_lip : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, |k x - k y| ≤ M_k * |x - y|)
    (hJ_close : |J - J₀| ≤ C_J * ε) :
    ∀ t ∈ Icc 0 x_jump, J / k t ≤ J₀ / k 0 + δ₀ * (η / 4) := fun t ht ↦ by
  have hb_mem0 : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.mpr hb.le
  have ht0b : t ∈ Icc 0 b := ⟨ht.1, ht.2.trans hx_jump_le_b⟩
  have hkt_ge : kMin ≤ k t := hk_ge t ht0b
  have hkt_pos : 0 < k t := hkMin.trans_le hkt_ge
  have hk0_ge : kMin ≤ k 0 := hk_ge 0 hb_mem0
  have hk0_pos : 0 < k 0 := hkMin.trans_le hk0_ge
  have h1 : J / k t - J₀ / k t ≤ δ₀ * (η / 8) := by
    have heq : J / k t - J₀ / k t = (J - J₀) / k t := by ring
    have hCJ_bd : C_J * ε ≤ δ₀ * (η / 8) * kMin := by
      have h1' : C_J * ε ≤ (C_J + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
      have h2' : (C_J + 1) * ε ≤ (C_J + 1) * ε_kJ :=
        mul_le_mul_of_nonneg_left hε_bd (by positivity)
      have h3' : (C_J + 1) * ε_kJ = δ₀ * (η / 8) * kMin := by
        rw [hε_kJ_eq]; field_simp [(by positivity : 0 < C_J + 1).ne']
      linarith
    rw [heq]
    calc (J - J₀) / k t ≤ |J - J₀| / k t := div_le_div_of_nonneg_right (le_abs_self _) hkt_pos.le
      _ ≤ (C_J * ε) / k t := div_le_div_of_nonneg_right hJ_close hkt_pos.le
      _ ≤ (δ₀ * (η / 8) * kMin) / k t := div_le_div_of_nonneg_right hCJ_bd hkt_pos.le
      _ ≤ (δ₀ * (η / 8) * kMin) / kMin := div_le_div_of_nonneg_left (by positivity) hkMin hkt_ge
      _ = δ₀ * (η / 8) := by field_simp [hkMin.ne']
  have h2 : J₀ / k t - J₀ / k 0 ≤ δ₀ * (η / 8) := by
    have hsub_eq : J₀ / k t - J₀ / k 0 = J₀ * (k 0 - k t) / (k t * k 0) := by
      field_simp [hkt_pos.ne', hk0_pos.ne']
    have hdiff_k : |k t - k 0| ≤ M_k * t := by
      have hlip := hk_lip t ht0b 0 hb_mem0
      rwa [sub_zero, abs_of_nonneg ht.1] at hlip
    have hlt_LkJ : |J₀ / k t - J₀ / k 0| ≤ L_kJ * t := by
      rw [hsub_eq, abs_div, abs_mul, abs_of_pos (mul_pos hkt_pos hk0_pos), abs_sub_comm (k 0) (k t)]
      calc |J₀| * |k t - k 0| / (k t * k 0)
        _ ≤ |J₀| * (M_k * t) / (k t * k 0) := by gcongr
        _ ≤ |J₀| * (M_k * t) / (kMin * kMin) :=
            div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (mul_nonneg hMk ht.1))
              (mul_pos hkMin hkMin) (mul_le_mul hkt_ge hk0_ge hkMin.le hkt_pos.le)
        _ = L_kJ * t := by rw [hLkJ_eq]; ring
    have ht_bd : L_kJ * t ≤ δ₀ * (η / 8) := by
      have hLkJ_nn : 0 ≤ L_kJ := by rw [hLkJ_eq]; positivity
      have h1' : L_kJ * t ≤ (L_kJ + 1) * x_jump :=
        mul_le_mul (by linarith) ht.2 ht.1 (by positivity)
      have h2' : (L_kJ + 1) * x_jump ≤ (L_kJ + 1) * (δ₀ * (η / 8) / (L_kJ + 1)) :=
        mul_le_mul_of_nonneg_left hx_jump_le_rhs (by positivity)
      have h3' : (L_kJ + 1) * (δ₀ * (η / 8) / (L_kJ + 1)) = δ₀ * (η / 8) := by
        field_simp [(by positivity : 0 < L_kJ + 1).ne']
      linarith
    exact (le_abs_self _).trans (hlt_LkJ.trans ht_bd)
  linarith

private lemma riccati_leftLayer_tail_bound {k ρSlow ρ : ℝ → ℝ}
    {b η kMin M_s C_J C_ent B_sl x_m ε J J₀ : ℝ}
    (hsub : Icc 0 b ⊆ Icc 0 1) (hε_pos : 0 < ε) (hη : 0 < η)
    (hkMin : 0 < kMin) (hMs : 0 ≤ M_s) (hCJ : 0 ≤ C_J)
    (hCent_pos : 0 < C_ent) (hCent_lt_b : C_ent * ε < b)
    (hCent_le : C_ent * ε ≤ x_m) (hlog_ge2 : 2 ≤ Real.log (1 / ε))
    (hxm_diff : x_m - C_ent * ε = (1 / η) * ε * Real.log (1 / ε) +
      C_ent * ε * (Real.log (1 / ε) - 1))
    (hBsl_eq : B_sl = (M_s + C_J / kMin) / η)
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 1))
    (hρ_01 : ∀ x ∈ Icc 0 b, ρ x ∈ Icc 0 1)
    (hρ_ode : ∀ x ∈ Icc 0 b, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x)
    (hentry : ∀ x ∈ Icc (C_ent * ε) b, 1 / 2 + η / 2 ≤ ρ x)
    (hslow_cd : ContDiffOn ℝ 1 ρSlow (Icc 0 b))
    (hslow_eq : ∀ x ∈ Icc 0 b, ρSlow x * (1 - ρSlow x) = J₀ / k x)
    (hslow_ge : ∀ x ∈ Icc 0 b, 1 / 2 + η ≤ ρSlow x)
    (hslow_le : ∀ x ∈ Icc 0 b, ρSlow x ≤ 1)
    (hslow_d : ∀ x ∈ Icc 0 b, |derivWithin ρSlow (Icc 0 b) x| ≤ M_s)
    (hk_ge : ∀ x ∈ Icc 0 b, kMin ≤ k x)
    (hJ_close : |J - J₀| ≤ C_J * ε) :
    ∀ x ∈ Icc x_m b, |ρ x - ρSlow x| ≤ (1 + B_sl) * ε := by
  intro x hx
  have hx_cent : x ∈ Icc (C_ent * ε) b := ⟨hCent_le.trans hx.1, hx.2⟩
  have hslow_cd' : ContDiffOn ℝ 1 ρSlow (Icc (C_ent * ε) b) :=
    hslow_cd.mono (Icc_subset_Icc_left (mul_pos hCent_pos hε_pos).le)
  have hslow_d' : ∀ t ∈ Icc (C_ent * ε) b, |derivWithin ρSlow (Icc (C_ent * ε) b) t| ≤ M_s := by
    intro t ht
    have ht0b : t ∈ Icc 0 b := ⟨(mul_pos hCent_pos hε_pos).le.trans ht.1, ht.2⟩
    have hd0 := (hslow_cd.differentiableOn one_ne_zero t ht0b).hasDerivWithinAt
    have hd1 := hd0.mono (Icc_subset_Icc_left (mul_pos hCent_pos hε_pos).le)
    rw [hd1.derivWithin ((uniqueDiffOn_Icc hCent_lt_b).uniqueDiffWithinAt ht)]
    exact hslow_d t ht0b
  have hpt := riccati_attracting_exp_decay
    ((Icc_subset_Icc_left (mul_pos hCent_pos hε_pos).le).trans hsub)
    hCent_lt_b.le hε_pos hη hkMin hMs hCJ hρ_cd
    (fun t ht ↦ hρ_ode t ⟨(mul_pos hCent_pos hε_pos).le.trans ht.1, ht.2⟩)
    hentry hslow_cd'
    (fun t ht ↦ hslow_eq t ⟨(mul_pos hCent_pos hε_pos).le.trans ht.1, ht.2⟩)
    (fun t ht ↦ hslow_ge t ⟨(mul_pos hCent_pos hε_pos).le.trans ht.1, ht.2⟩)
    hslow_d'
    (fun t ht ↦ hk_ge t ⟨(mul_pos hCent_pos hε_pos).le.trans ht.1, ht.2⟩)
    hJ_close x hx_cent
  have hdiff_le1 : |ρ (C_ent * ε) - ρSlow (C_ent * ε)| ≤ 1 := by
    have hx₁_mem : C_ent * ε ∈ Icc 0 b := ⟨(mul_pos hCent_pos hε_pos).le, hCent_lt_b.le⟩
    have h1 := hρ_01 (C_ent * ε) hx₁_mem
    have h2 : ρSlow (C_ent * ε) ∈ Icc 0 1 :=
      ⟨by linarith [hslow_ge _ hx₁_mem], hslow_le _ hx₁_mem⟩
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hlog_step : (1 / η) * ε * Real.log (1 / ε) ≤ x - C_ent * ε := by
    have hnn : 0 ≤ C_ent * ε * (Real.log (1 / ε) - 1) :=
      mul_nonneg (mul_nonneg hCent_pos.le hε_pos.le) (by linarith)
    linarith [hx.1, hxm_diff]
  have hexp_le_ε : exp (-(η * (x - C_ent * ε) / ε)) ≤ ε := by
    have h1 : Real.log (1 / ε) ≤ η * (x - C_ent * ε) / ε := by
      rw [le_div_iff₀ hε_pos]
      calc Real.log (1 / ε) * ε = η * ((1 / η) * ε * Real.log (1 / ε)) := by
            field_simp [hη.ne']
        _ ≤ η * (x - C_ent * ε) := mul_le_mul_of_nonneg_left hlog_step hη.le
    calc exp (-(η * (x - C_ent * ε) / ε))
      _ ≤ exp (-(Real.log (1 / ε))) := exp_le_exp.mpr (neg_le_neg h1)
      _ = ε := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε_pos]
  rw [← hBsl_eq] at hpt
  calc |ρ x - ρSlow x|
    _ ≤ |ρ (C_ent * ε) - ρSlow (C_ent * ε)| * exp (-(η * (x - C_ent * ε) / ε)) + B_sl * ε :=
        hpt
    _ ≤ 1 * ε + B_sl * ε :=
        add_le_add_left (mul_le_mul hdiff_le1 hexp_le_ε (exp_pos _).le zero_le_one) _
    _ = (1 + B_sl) * ε := by ring

private lemma riccati_leftLayer_critRoot_diff {k ρSlow : ℝ → ℝ}
    {b η kMin C_J B_u ε J J₀ : ℝ}
    (hη : 0 < η) (hkMin : 0 < kMin)
    (hBu_mul : η * (B_u * ε) = (C_J / kMin) * ε)
    (hk_ge : ∀ x ∈ Icc 0 b, kMin ≤ k x)
    (hJk_sub : ∀ x ∈ Icc 0 b, J / k x ≤ 1 / 4 - η ^ 2)
    (hslow_eq : ∀ x ∈ Icc 0 b, ρSlow x * (1 - ρSlow x) = J₀ / k x)
    (hslow_ge : ∀ x ∈ Icc 0 b, 1 / 2 + η ≤ ρSlow x)
    (hJ_close : |J - J₀| ≤ C_J * ε) :
    ∀ t ∈ Icc 0 b, |upperCritRoot (J / k t) - ρSlow t| ≤ B_u * ε := fun t ht ↦ by
  have hkt_ge : kMin ≤ k t := hk_ge t ht
  have hkt_pos : 0 < k t := hkMin.trans_le hkt_ge
  have hJk_le : J / k t ≤ 1 / 4 := by linarith [hJk_sub t ht, sq_nonneg η]
  have hprod_u : upperCritRoot (J / k t) * (1 - upperCritRoot (J / k t)) = J / k t :=
    upperCritRoot_mul_one_sub hJk_le
  have hprod_s : ρSlow t * (1 - ρSlow t) = J₀ / k t := hslow_eq t ht
  have hfac : (upperCritRoot (J / k t) - ρSlow t) *
      (upperCritRoot (J / k t) + ρSlow t - 1) = J₀ / k t - J / k t := by linarith
  have hsum_ge : η ≤ upperCritRoot (J / k t) + ρSlow t - 1 := by
    linarith [half_le_upperCritRoot (J / k t), hslow_ge t ht]
  have hdiff_J : |J₀ / k t - J / k t| ≤ (C_J / kMin) * ε := by
    have heq : J₀ / k t - J / k t = -(J - J₀) / k t := by ring
    rw [heq, abs_div, abs_neg, abs_of_pos hkt_pos]
    calc |J - J₀| / k t ≤ (C_J * ε) / k t := div_le_div_of_nonneg_right hJ_close hkt_pos.le
      _ ≤ (C_J * ε) / kMin :=
          div_le_div_of_nonneg_left ((abs_nonneg _).trans hJ_close) hkMin hkt_ge
      _ = (C_J / kMin) * ε := by ring
  have hprod_abs : |upperCritRoot (J / k t) - ρSlow t| *
      (upperCritRoot (J / k t) + ρSlow t - 1) ≤ (C_J / kMin) * ε := by
    have h1 : |upperCritRoot (J / k t) - ρSlow t| * |upperCritRoot (J / k t) + ρSlow t - 1| =
        |J₀ / k t - J / k t| := by rw [← abs_mul, hfac]
    rw [abs_of_pos (lt_of_lt_of_le hη hsum_ge)] at h1
    linarith
  have hle_mul : η * |upperCritRoot (J / k t) - ρSlow t| ≤ η * (B_u * ε) := by
    calc η * |upperCritRoot (J / k t) - ρSlow t|
      _ ≤ (upperCritRoot (J / k t) + ρSlow t - 1) * |upperCritRoot (J / k t) - ρSlow t| :=
          mul_le_mul_of_nonneg_right hsum_ge (abs_nonneg _)
      _ = |upperCritRoot (J / k t) - ρSlow t| * (upperCritRoot (J / k t) + ρSlow t - 1) :=
          mul_comm _ _
      _ ≤ (C_J / kMin) * ε := hprod_abs
      _ = η * (B_u * ε) := hBu_mul.symm
  exact le_of_mul_le_mul_left hle_mul hη

private lemma riccati_leftLayer_layer_and_tail_bounds {k ρSlow : ℝ → ℝ}
    {b η kMin M_k M_s C_J C₀ ρ₀ J₀ : ℝ}
    (hsub : Icc 0 b ⊆ Icc 0 1) (hb : 0 < b) (hη : 0 < η) (hkMin : 0 < kMin)
    (hMk : 0 ≤ M_k) (hMs : 0 ≤ M_s) (hCJ : 0 ≤ C_J) (hC₀ : 0 ≤ C₀)
    (hρ₀_gt : 1 - ρSlow 0 < ρ₀)
    (hk_lip : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, |k x - k y| ≤ M_k * |x - y|)
    (hk_ge : ∀ x ∈ Icc 0 b, kMin ≤ k x)
    (hslow_cd : ContDiffOn ℝ 1 ρSlow (Icc 0 b))
    (hslow_eq : ∀ x ∈ Icc 0 b, ρSlow x * (1 - ρSlow x) = J₀ / k x)
    (hslow_ge : ∀ x ∈ Icc 0 b, 1 / 2 + η ≤ ρSlow x)
    (hslow_le : ∀ x ∈ Icc 0 b, ρSlow x ≤ 1)
    (hslow_d : ∀ x ∈ Icc 0 b, |derivWithin ρSlow (Icc 0 b) x| ≤ M_s) :
    ∃ L_m' > 0, ∃ B_sl ≥ 0, ∃ B_u ≥ 0, ∃ ε₀ ∈ Ioo 0 1, ∀ {ε J : ℝ} {ρ : ℝ → ℝ},
      ε ∈ Ioo 0 ε₀ →
      ContDiffOn ℝ 1 ρ (Icc 0 1) →
      (∀ x ∈ Icc 0 b, ρ x ∈ Icc 0 1) →
      (∀ x ∈ Icc 0 b, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x) →
      (∀ x ∈ Icc 0 b, J / k x ≤ 1 / 4 - η ^ 2) →
      |ρ 0 - ρ₀| ≤ C₀ * ε →
      |J - J₀| ≤ C_J * ε →
      let x_m : ℝ := L_m' * ε * Real.log (1 / ε)
      let B_box : ℝ := C₀ * ε + M_s * x_m + B_u * ε
      0 < x_m ∧ x_m ≤ b ∧
        (∀ x ∈ Icc x_m b, |ρ x - ρSlow x| ≤ (1 + B_sl) * ε) ∧
        (∀ x ∈ Icc 0 x_m,
          min ρ₀ (ρSlow 0) - B_box ≤ ρ x ∧ ρ x ≤ max ρ₀ (ρSlow 0) + B_box) := by
  have hb_mem0 : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.mpr hb.le
  have hslow0_ge : 1 / 2 + η ≤ ρSlow 0 := hslow_ge 0 hb_mem0
  let ρ_minus : ℝ := 1 - ρSlow 0
  let ρ_plus : ℝ := ρSlow 0
  have hprod0 : ρ_minus * ρ_plus = J₀ / k 0 := by rw [mul_comm]; exact hslow_eq 0 hb_mem0
  have hsum0 : ρ_minus + ρ_plus = 1 := by dsimp [ρ_minus, ρ_plus]; ring
  let δ₀ : ℝ := (ρ₀ - ρ_minus) / 2
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀, ρ_minus]; linarith
  let ρ_low : ℝ := ρ_minus + δ₀
  let s_jump : ℝ := δ₀ * (η / 8)
  have hs_pos : 0 < s_jump := by positivity
  let C_ent : ℝ := max 1 ((1 / 2 + η / 2 - ρ_low) / s_jump + 1)
  have hCent_ge1 : 1 ≤ C_ent := le_max_left _ _
  have hCent_pos : 0 < C_ent := lt_of_lt_of_le zero_lt_one hCent_ge1
  let B_sl : ℝ := (M_s + C_J / kMin) / η
  have hBsl_nn : 0 ≤ B_sl := by positivity
  let B_u : ℝ := C_J / (η * kMin)
  have hBu_nn : 0 ≤ B_u := by positivity
  have hslow_lip := lipschitz_of_derivWithin_Icc hslow_cd hslow_d
  let L_m' : ℝ := C_ent + 1 / η
  have hLm'_pos : 0 < L_m' := by positivity
  let L_kJ : ℝ := |J₀| * M_k / kMin ^ 2
  let x_jump : ℝ := min b (δ₀ * (η / 8) / (L_kJ + 1))
  have hx_jump_pos : 0 < x_jump := lt_min hb (by positivity)
  have hx_jump_le_b : x_jump ≤ b := min_le_left _ _
  let gap₀ : ℝ := min (2 * ρSlow 0 - 1) (ρ₀ - (1 - ρSlow 0))
  have hgap₀_pos : 0 < gap₀ := lt_min (by linarith) (sub_pos.mpr hρ₀_gt)
  let err₀_coeff : ℝ := C₀ + B_u + 1
  have herr₀_pos : 0 < err₀_coeff := by positivity
  let xm_thresh : ℝ := gap₀ / (8 * (M_s + 1))
  have hxm_thresh_pos : 0 < xm_thresh := by positivity
  let xm_cap : ℝ := min (b / 2) (min xm_thresh (x_jump / 2))
  have hxm_cap_pos : 0 < xm_cap := lt_min (by positivity) (lt_min hxm_thresh_pos (by positivity))
  let ε_kJ : ℝ := δ₀ * (η / 8) * kMin / (C_J + 1)
  let ε_tail : ℝ := min (gap₀ / (4 * err₀_coeff)) (min (η ^ 2 * kMin / (C_J + 1)) ε_kJ)
  let ε₀ : ℝ := min (exp (-2)) (min ((xm_cap / (2 * L_m')) ^ 2) ε_tail)
  have hε₀_pos : 0 < ε₀ :=
    lt_min (exp_pos _) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have hε₀_lt1 : ε₀ < 1 := (min_le_left _ _).trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨L_m', hLm'_pos, B_sl, hBsl_nn, B_u, hBu_nn, ε₀, ⟨hε₀_pos, hε₀_lt1⟩,
    fun {ε J ρ} hε hρ_cd hρ_01 hρ_ode hJk_sub hρ0_close hJ_close ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt_exp : ε < exp (-2) := hε.2.trans_le (min_le_left _ _)
  have hlog_ge2 : 2 ≤ Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    have h1 : Real.log ε ≤ Real.log (exp (-2)) := Real.log_le_log hε_pos hε_lt_exp.le
    rw [Real.log_exp] at h1; linarith
  let x_m : ℝ := L_m' * ε * Real.log (1 / ε)
  have hxm_pos : 0 < x_m := by positivity
  have hxm_le_cap : x_m ≤ xm_cap := by
    have hε_le_sq : ε ≤ (xm_cap / (2 * L_m')) ^ 2 :=
      (hε.2.trans_le (min_le_right _ _)).le.trans (min_le_left _ _)
    have hsqrt_le : Real.sqrt ε ≤ xm_cap / (2 * L_m') :=
      (Real.sqrt_le_sqrt hε_le_sq).trans_eq (Real.sqrt_sq (by positivity))
    calc x_m = L_m' * (ε * Real.log (1 / ε)) := by dsimp [x_m]; ring
      _ ≤ L_m' * (2 * Real.sqrt ε) :=
          mul_le_mul_of_nonneg_left (eps_mul_log_inv_le_two_sqrt hε_pos) hLm'_pos.le
      _ ≤ L_m' * (2 * (xm_cap / (2 * L_m'))) := by gcongr
      _ = xm_cap := by field_simp [hLm'_pos.ne']
  have hxm_le : x_m ≤ b / 2 := hxm_le_cap.trans (min_le_left _ _)
  have hxm_le_thresh : x_m ≤ xm_thresh :=
    hxm_le_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxm_le_xjump : x_m ≤ x_jump / 2 :=
    hxm_le_cap.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hxm_le_b : x_m ≤ b := hxm_le.trans (by linarith)
  have hCent_le : C_ent * ε ≤ x_m := by
    have h1 : C_ent ≤ L_m' * Real.log (1 / ε) := by
      calc C_ent ≤ L_m' * 1 := by dsimp [L_m']; linarith [show 0 < 1 / η by positivity]
        _ ≤ L_m' * Real.log (1 / ε) := mul_le_mul_of_nonneg_left (by linarith) hLm'_pos.le
    calc C_ent * ε ≤ (L_m' * Real.log (1 / ε)) * ε := mul_le_mul_of_nonneg_right h1 hε_pos.le
      _ = x_m := by dsimp [x_m]; ring
  have hCent_lt_b : C_ent * ε < b := by linarith [hCent_le, hxm_le, hb]
  have hCent_le_xjump : C_ent * ε ≤ x_jump := by linarith [hCent_le, hxm_le_xjump, hx_jump_pos]
  have herr₀_le : err₀_coeff * ε ≤ gap₀ / 4 := by
    have h1 : ε ≤ gap₀ / (4 * err₀_coeff) :=
      (hε.2.trans_le (min_le_right _ _)).le.trans
        ((min_le_right _ _).trans (min_le_left _ _))
    calc err₀_coeff * ε ≤ err₀_coeff * (gap₀ / (4 * err₀_coeff)) :=
          mul_le_mul_of_nonneg_left h1 herr₀_pos.le
      _ = gap₀ / 4 := by field_simp [herr₀_pos.ne']
  have hMs_xm_le : M_s * x_m ≤ gap₀ / 8 := by
    have h1 : M_s * x_m ≤ (M_s + 1) * x_m := mul_le_mul_of_nonneg_right (by linarith) hxm_pos.le
    have h2 : (M_s + 1) * x_m ≤ (M_s + 1) * xm_thresh :=
      mul_le_mul_of_nonneg_left hxm_le_thresh (by positivity)
    have h3 : (M_s + 1) * xm_thresh = gap₀ / 8 := by
      dsimp [xm_thresh]; field_simp [(by positivity : 0 < M_s + 1).ne']
    linarith
  have hρ0_low : ρ_low ≤ ρ 0 := by
    have hC₀_lt : C₀ * ε ≤ gap₀ / 4 := by
      calc C₀ * ε ≤ err₀_coeff * ε := by dsimp [err₀_coeff]; nlinarith [hε_pos, hBu_nn]
        _ ≤ gap₀ / 4 := herr₀_le
    have hgap1 : gap₀ ≤ 2 * δ₀ := by
      dsimp [δ₀]; exact (min_le_right _ _).trans_eq (by dsimp [ρ_minus]; ring)
    linarith [(abs_le.mp hρ0_close).1, show ρ₀ - ρ_low = δ₀ by dsimp [ρ_low, δ₀]; ring]
  have hε_bd_kJ : ε ≤ ε_kJ :=
    (hε.2.trans_le (min_le_right _ _)).le.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hflux_near0 : ∀ t ∈ Icc 0 x_jump, J / k t ≤ J₀ / k 0 + δ₀ * (η / 4) :=
    riccati_leftLayer_flux_near_zero hb hη hkMin hMk hCJ hδ₀_pos hε_pos hx_jump_le_b
      hε_bd_kJ rfl rfl (min_le_right _ _) hk_ge hk_lip hJ_close
  have hentry : ∀ x ∈ Icc (C_ent * ε) b, 1 / 2 + η / 2 ≤ ρ x :=
    riccati_leftLayer_entry_bound hsub hε_pos hη hδ₀_pos hs_pos hCent_pos hCent_lt_b
      hCent_le_xjump rfl rfl (le_max_right _ _) hslow0_ge hprod0 hsum0 hρ0_low
      hρ_cd hρ_ode hJk_sub hflux_near0
  have htail_bound : ∀ x ∈ Icc x_m b, |ρ x - ρSlow x| ≤ (1 + B_sl) * ε :=
    riccati_leftLayer_tail_bound hsub hε_pos hη hkMin hMs hCJ hCent_pos hCent_lt_b
      hCent_le hlog_ge2 (by dsimp [x_m, L_m']; ring) rfl hρ_cd hρ_01 hρ_ode hentry
      hslow_cd hslow_eq hslow_ge hslow_le hslow_d hk_ge hJ_close
  have hcrit_diff : ∀ t ∈ Icc 0 b, |upperCritRoot (J / k t) - ρSlow t| ≤ B_u * ε :=
    riccati_leftLayer_critRoot_diff hη hkMin (by dsimp [B_u]; field_simp [hη.ne', hkMin.ne'])
      hk_ge hJk_sub hslow_eq hslow_ge hJ_close
  let B_box : ℝ := C₀ * ε + M_s * x_m + B_u * ε
  have hsub_0xm : Icc 0 x_m ⊆ Icc 0 1 := (Icc_subset_Icc_right hxm_le_b).trans hsub
  have hode_0xm : ∀ t ∈ Icc 0 x_m, ε * derivWithin ρ (Icc 0 1) t = ρ t * (1 - ρ t) - J / k t :=
    fun t ht ↦ hρ_ode t ⟨ht.1, ht.2.trans hxm_le_b⟩
  have hbox_err_le : B_box + B_u * ε ≤ gap₀ / 2 + gap₀ / 8 := by
    dsimp [B_box]
    have hcoeff : C₀ + B_u + B_u ≤ 2 * err₀_coeff := by dsimp [err₀_coeff]; linarith
    have h1 : C₀ * ε + B_u * ε + B_u * ε ≤ 2 * (err₀_coeff * ε) := by
      calc C₀ * ε + B_u * ε + B_u * ε = (C₀ + B_u + B_u) * ε := by ring
        _ ≤ (2 * err₀_coeff) * ε := mul_le_mul_of_nonneg_right hcoeff hε_pos.le
        _ = 2 * (err₀_coeff * ε) := by ring
    linarith [herr₀_le, hMs_xm_le]
  have hm_init_bd : min ρ₀ (ρSlow 0) - B_box ≤ ρ 0 := by
    dsimp [B_box]
    linarith [(abs_le.mp hρ0_close).1, min_le_left ρ₀ (ρSlow 0), mul_nonneg hMs hxm_pos.le,
      mul_nonneg hBu_nn hε_pos.le]
  have hM_init_bd : ρ 0 ≤ max ρ₀ (ρSlow 0) + B_box := by
    dsimp [B_box]
    linarith [(abs_le.mp hρ0_close).2, le_max_left ρ₀ (ρSlow 0), mul_nonneg hMs hxm_pos.le,
      mul_nonneg hBu_nn hε_pos.le]
  have hm_le_u_bd : ∀ t ∈ Icc 0 x_m, min ρ₀ (ρSlow 0) - B_box ≤ upperCritRoot (J / k t) := by
    intro t ht
    have ht0b : t ∈ Icc 0 b := ⟨ht.1, ht.2.trans hxm_le_b⟩
    have hS_lip : |ρSlow t - ρSlow 0| ≤ M_s * x_m := by
      have h1 := hslow_lip t ht0b 0 hb_mem0
      rw [sub_zero, abs_of_nonneg ht.1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left ht.2 hMs)
    dsimp [B_box]
    linarith [min_le_right ρ₀ (ρSlow 0), (abs_le.mp hS_lip).1,
      (abs_le.mp (hcrit_diff t ht0b)).1, mul_nonneg hC₀ hε_pos.le]
  have hu_le_M_bd : ∀ t ∈ Icc 0 x_m, upperCritRoot (J / k t) ≤ max ρ₀ (ρSlow 0) + B_box := by
    intro t ht
    have ht0b : t ∈ Icc 0 b := ⟨ht.1, ht.2.trans hxm_le_b⟩
    have hS_lip : |ρSlow t - ρSlow 0| ≤ M_s * x_m := by
      have h1 := hslow_lip t ht0b 0 hb_mem0
      rw [sub_zero, abs_of_nonneg ht.1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left ht.2 hMs)
    dsimp [B_box]
    linarith [le_max_right ρ₀ (ρSlow 0), (abs_le.mp hS_lip).2,
      (abs_le.mp (hcrit_diff t ht0b)).2, mul_nonneg hC₀ hε_pos.le]
  have h1u_lt_m_bd : ∀ t ∈ Icc 0 x_m,
      1 - upperCritRoot (J / k t) + gap₀ / 8 ≤ min ρ₀ (ρSlow 0) - B_box := by
    intro t ht
    have ht0b : t ∈ Icc 0 b := ⟨ht.1, ht.2.trans hxm_le_b⟩
    have hS_lip : |ρSlow t - ρSlow 0| ≤ M_s * x_m := by
      have h1 := hslow_lip t ht0b 0 hb_mem0
      rw [sub_zero, abs_of_nonneg ht.1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left ht.2 hMs)
    have h1 : 1 - upperCritRoot (J / k t) ≤ 1 - ρSlow 0 + M_s * x_m + B_u * ε := by
      linarith [(abs_le.mp hS_lip).1, (abs_le.mp (hcrit_diff t ht0b)).1]
    have h3 : gap₀ ≤ min ρ₀ (ρSlow 0) - (1 - ρSlow 0) := by
      rcases le_total ρ₀ (ρSlow 0) with hle | hle
      · rw [min_eq_left hle]; exact min_le_right _ _
      · rw [min_eq_right hle]; exact (min_le_left _ _).trans_eq (by ring)
    linarith [hbox_err_le, hMs_xm_le, hgap₀_pos]
  have hJk_le_xm : ∀ t ∈ Icc 0 x_m, J / k t ≤ 1 / 4 := fun t ht ↦ by
    linarith [hJk_sub t ⟨ht.1, ht.2.trans hxm_le_b⟩, sq_nonneg η]
  exact ⟨hxm_pos, hxm_le_b, htail_bound,
    riccati_leftLayer_box_bound hsub_0xm hxm_pos hε_pos hgap₀_pos hρ_cd hode_0xm
      (fun x hx ↦ hρ_01 x ⟨hx.1, hx.2.trans hxm_le_b⟩)
      hm_init_bd hM_init_bd hm_le_u_bd hu_le_M_bd h1u_lt_m_bd hJk_le_xm⟩

/-- **Upper `O(ε * log(1 / ε))` Hausdorff distance estimate on a left boundary layer `[0, b]`**:
for the phase-space orbit `Γ_ε = { (J / k x, x, ρ x) | x ∈ [0, b] }` and singular concatenation
`L ∪ S_b` where `L = { (J₀ / k 0, 0, s) | s ∈ uIcc ρ₀ (ρSlow 0) }` and
`S_b = { (J₀ / k ξ, ξ, ρSlow ξ) | ξ ∈ [0, b] }`, if `k` and `ρSlow` are Lipschitz on `[0, b]`,
`1 - ρSlow 0 < ρ₀`, and `ρ` satisfies the Riccati ODE with `J / k ≤ 1 / 4 - η ^ 2`, then
`Metric.hausdorffDist Γ_ε (L ∪ S_b) ≤ C * ε * log (1 / ε)` for small `ε`. -/
theorem riccati_leftLayer_hausdorffDist_le_mul_eps_log {k ρSlow : ℝ → ℝ}
    {b η kMin M_k M_s C_J C₀ ρ₀ J₀ : ℝ}
    (hsub : Icc 0 b ⊆ Icc 0 1) (hb : 0 < b) (hη : 0 < η) (hkMin : 0 < kMin)
    (hMk : 0 ≤ M_k) (hMs : 0 ≤ M_s) (hCJ : 0 ≤ C_J) (hC₀ : 0 ≤ C₀)
    (hρ₀_gt : 1 - ρSlow 0 < ρ₀)
    (hk_lip : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, |k x - k y| ≤ M_k * |x - y|)
    (hk_ge : ∀ x ∈ Icc 0 b, kMin ≤ k x)
    (hslow_cd : ContDiffOn ℝ 1 ρSlow (Icc 0 b))
    (hslow_eq : ∀ x ∈ Icc 0 b, ρSlow x * (1 - ρSlow x) = J₀ / k x)
    (hslow_ge : ∀ x ∈ Icc 0 b, 1 / 2 + η ≤ ρSlow x)
    (hslow_le : ∀ x ∈ Icc 0 b, ρSlow x ≤ 1)
    (hslow_d : ∀ x ∈ Icc 0 b, |derivWithin ρSlow (Icc 0 b) x| ≤ M_s) :
    ∃ C > 0, ∃ ε₀ ∈ Ioo 0 1, ∀ {ε J : ℝ} {ρ : ℝ → ℝ},
      ε ∈ Ioo 0 ε₀ →
      ContDiffOn ℝ 1 ρ (Icc 0 1) →
      (∀ x ∈ Icc 0 b, ρ x ∈ Icc 0 1) →
      (∀ x ∈ Icc 0 b, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x) →
      (∀ x ∈ Icc 0 b, J / k x ≤ 1 / 4 - η ^ 2) →
      |ρ 0 - ρ₀| ≤ C₀ * ε →
      |J - J₀| ≤ C_J * ε →
      Metric.hausdorffDist
        { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 b, p = (J / k x, x, ρ x) }
        ({ p : ℝ × ℝ × ℝ | ∃ s ∈ uIcc ρ₀ (ρSlow 0), p = (J₀ / k 0, 0, s) } ∪
          { p : ℝ × ℝ × ℝ | ∃ ξ ∈ Icc 0 b, p = (J₀ / k ξ, ξ, ρSlow ξ) }) ≤
        C * ε * Real.log (1 / ε) := by
  obtain ⟨L_m', hLm'_pos, B_sl, hBsl_nn, B_u, hBu_nn, ε₁, hε₁_mem, hbounds⟩ :=
    riccati_leftLayer_layer_and_tail_bounds hsub hb hη hkMin hMk hMs hCJ hC₀ hρ₀_gt
      hk_lip hk_ge hslow_cd hslow_eq hslow_ge hslow_le hslow_d
  have hslow_lip := lipschitz_of_derivWithin_Icc hslow_cd hslow_d
  let C_kJ : ℝ := C_J / kMin + |J₀| * M_k / (kMin ^ 2)
  have hCkJ_nn : 0 ≤ C_kJ := by positivity
  let C_box : ℝ := C₀ + M_s * L_m' + B_u
  have hCbox_nn : 0 ≤ C_box := by positivity
  let C : ℝ := L_m' + C_box + M_s * L_m' + C₀ + B_sl + 1 + C_kJ + M_k * L_m' * |J₀| / kMin ^ 2 + 1
  have hC_pos : 0 < C := by positivity
  let ε₀ : ℝ := min (exp (-2)) ε₁
  have hε₀_pos : 0 < ε₀ := lt_min (exp_pos _) hε₁_mem.1
  have hε₀_lt1 : ε₀ < 1 := (min_le_left _ _).trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨C, hC_pos, ε₀, ⟨hε₀_pos, hε₀_lt1⟩,
    fun {ε J ρ} hε hρ_cd hρ_01 hρ_ode hJk_sub hρ0_close hJ_close ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt_exp : ε < exp (-2) := hε.2.trans_le (min_le_left _ _)
  have hε_lt_1 : ε < ε₁ := hε.2.trans_le (min_le_right _ _)
  have hlog_ge2 : 2 ≤ Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    have h1 : Real.log ε ≤ Real.log (exp (-2)) := Real.log_le_log hε_pos hε_lt_exp.le
    rw [Real.log_exp] at h1; linarith
  have hlog_pos : 0 < Real.log (1 / ε) := by linarith
  have hε_le_εlog : ε ≤ ε * Real.log (1 / ε) := le_mul_of_one_le_right hε_pos.le (by linarith)
  obtain ⟨hxm_pos, hxm_le_b, htail_bound, h_box⟩ :=
    hbounds ⟨hε_pos, hε_lt_1⟩ hρ_cd hρ_01 hρ_ode hJk_sub hρ0_close hJ_close
  let x_m : ℝ := L_m' * ε * Real.log (1 / ε)
  let B_box : ℝ := C₀ * ε + M_s * x_m + B_u * ε
  have hBbox_nn : 0 ≤ B_box := by positivity
  let R : ℝ := C * ε * Real.log (1 / ε)
  have hC_ge_Lm' : L_m' ≤ C := by
    have hnn : 0 ≤ C_box + M_s * L_m' + C₀ + B_sl + 1 + C_kJ +
        M_k * L_m' * |J₀| / kMin ^ 2 + 1 := by positivity
    dsimp [C]; linarith
  have hC_ge_kJ : C_kJ + M_k * L_m' * |J₀| / kMin ^ 2 ≤ C := by
    have hnn : 0 ≤ L_m' + C_box + M_s * L_m' + C₀ + B_sl + 1 + 1 := by positivity
    dsimp [C]; linarith
  have hC_ge_err : C₀ + (1 + B_sl) + M_s * L_m' ≤ C := by
    have hnn : 0 ≤ L_m' + C_box + C_kJ + M_k * L_m' * |J₀| / kMin ^ 2 + 1 := by positivity
    dsimp [C]; linarith
  have hC_ge_box : C_box ≤ C := by
    have hnn : 0 ≤ L_m' + M_s * L_m' + C₀ + B_sl + 1 + C_kJ +
        M_k * L_m' * |J₀| / kMin ^ 2 + 1 := by positivity
    dsimp [C]; linarith
  have hR_xm : x_m ≤ R := by
    calc x_m = L_m' * (ε * Real.log (1 / ε)) := by dsimp [x_m]; ring
      _ ≤ C * (ε * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_right hC_ge_Lm' (mul_pos hε_pos hlog_pos).le
      _ = R := by dsimp [R]; ring
  have hR_flux : (C_J / kMin) * ε + (|J₀| * M_k / kMin ^ 2) * x_m ≤ R := by
    have h1 : (C_J / kMin) * ε ≤ C_kJ * (ε * Real.log (1 / ε)) := by
      have hterm : 0 ≤ |J₀| * M_k / kMin ^ 2 := by positivity
      have hc : C_J / kMin ≤ C_kJ := by dsimp [C_kJ]; linarith
      exact (mul_le_mul_of_nonneg_right hc hε_pos.le).trans
        (mul_le_mul_of_nonneg_left hε_le_εlog hCkJ_nn)
    have h2 : (|J₀| * M_k / kMin ^ 2) * x_m =
        (M_k * L_m' * |J₀| / kMin ^ 2) * (ε * Real.log (1 / ε)) := by dsimp [x_m]; ring
    calc (C_J / kMin) * ε + (|J₀| * M_k / kMin ^ 2) * x_m
      _ ≤ C_kJ * (ε * Real.log (1 / ε)) + (M_k * L_m' * |J₀| / kMin ^ 2) * (ε * Real.log (1 / ε)) :=
          add_le_add h1 h2.le
      _ = (C_kJ + M_k * L_m' * |J₀| / kMin ^ 2) * (ε * Real.log (1 / ε)) := by ring
      _ ≤ C * (ε * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_right hC_ge_kJ (mul_pos hε_pos hlog_pos).le
      _ = R := by dsimp [R]; ring
  have hR_err : C₀ * ε + (1 + B_sl) * ε + M_s * x_m ≤ R := by
    have h1 : C₀ * ε ≤ C₀ * (ε * Real.log (1 / ε)) := mul_le_mul_of_nonneg_left hε_le_εlog hC₀
    have h2 : (1 + B_sl) * ε ≤ (1 + B_sl) * (ε * Real.log (1 / ε)) :=
      mul_le_mul_of_nonneg_left hε_le_εlog (by linarith)
    have h3 : M_s * x_m = (M_s * L_m') * (ε * Real.log (1 / ε)) := by dsimp [x_m]; ring
    calc C₀ * ε + (1 + B_sl) * ε + M_s * x_m
      _ ≤ C₀ * (ε * Real.log (1 / ε)) + (1 + B_sl) * (ε * Real.log (1 / ε)) +
            (M_s * L_m') * (ε * Real.log (1 / ε)) := add_le_add (add_le_add h1 h2) h3.le
      _ = (C₀ + (1 + B_sl) + M_s * L_m') * (ε * Real.log (1 / ε)) := by ring
      _ ≤ C * (ε * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_right hC_ge_err (mul_pos hε_pos hlog_pos).le
      _ = R := by dsimp [R]; ring
  have hR_box : B_box ≤ R := by
    have h1 : B_box ≤ C_box * (ε * Real.log (1 / ε)) := by
      have ha : C₀ * ε ≤ C₀ * (ε * Real.log (1 / ε)) := mul_le_mul_of_nonneg_left hε_le_εlog hC₀
      have hb' : B_u * ε ≤ B_u * (ε * Real.log (1 / ε)) :=
        mul_le_mul_of_nonneg_left hε_le_εlog hBu_nn
      have hc : M_s * x_m = (M_s * L_m') * (ε * Real.log (1 / ε)) := by dsimp [x_m]; ring
      dsimp [B_box, C_box]; linarith
    calc B_box ≤ C_box * (ε * Real.log (1 / ε)) := h1
      _ ≤ C * (ε * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_right hC_ge_box (mul_pos hε_pos hlog_pos).le
      _ = R := by dsimp [R]; ring
  have hR_tail : (1 + B_sl) * ε ≤ R := by
    linarith [mul_nonneg hC₀ hε_pos.le, mul_nonneg hMs hxm_pos.le]
  have hρ_cont_xm : ContinuousOn ρ (Icc 0 x_m) :=
    hρ_cd.continuousOn.mono ((Icc_subset_Icc_right hxm_le_b).trans hsub)
  exact Metric.hausdorffDist_le_of_mem_dist (by positivity)
    (leftLayer_dist_to_singular hb hkMin hMk hCJ hBbox_nn hε_pos hxm_pos hR_xm hR_flux
      hR_box hR_tail hJ_close hk_ge hk_lip htail_bound h_box)
    (singular_dist_to_leftLayer hb hkMin hMs hMk hCJ hC₀ hBsl_nn hε_pos hxm_pos hxm_le_b
      hR_xm hR_flux hR_err hρ_cont_xm hρ0_close hJ_close hk_ge hk_lip hslow_lip htail_bound)

end Papers.arxiv_2211_16652

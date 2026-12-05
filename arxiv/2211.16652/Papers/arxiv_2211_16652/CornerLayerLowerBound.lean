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

/-!
# Sharp Corner-Layer Lower Hausdorff Estimates

Lower `c * ε * log(1 / ε)` Hausdorff distance bound between perturbed stationary Riccati
trajectories and singular layer-plus-slow concatenations at nontrivial boundary-layer corners,
together with the impossibility of an `O(ε)` Hausdorff rate at such corners.

## Main declarations

- `Papers.arxiv_2211_16652.riccati_corner_hausdorffDist_ge_mul_eps_log`
- `Papers.arxiv_2211_16652.not_exists_riccati_corner_hausdorffDist_le_mul_eps`

## Source correspondence

- Paper: Annalisa Iuorio, Gaspard Jankowiak, Peter Szmolyan, and Marie-Therese Wolfram,
  *Canards in a bottleneck*, `arXiv:2211.16652v1`, Section 2.

## Formalization notes

- In `arXiv:2211.16652v1`, `\label{thm:k}` states that for parameter regions `i ∈ {1, 2, 7, 8}`
  the perturbed phase-space orbit `Γ^i_ε` lies within `O(ε^μ)` in Hausdorff distance of the
  singular concatenation `Γ^i` with `μ = 1` (`O(ε)`). Whenever the singular concatenation includes
  a nontrivial boundary layer (`ρ₀ ≠ ρSlow 0`, which holds throughout the open regions
  `i ∈ {1, 2, 7, 8}`), exponential relaxation across the right-angled fast-slow corner forces
  `riccati_corner_hausdorffDist_ge_mul_eps_log` and rules out any `O(ε)` Hausdorff bound
  (`not_exists_riccati_corner_hausdorffDist_le_mul_eps`).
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

private lemma sqrt_mul_log_inv_le_four_sqrt_sqrt {ε : ℝ} (hε : 0 < ε) :
    Real.sqrt ε * Real.log (1 / ε) ≤ 4 * Real.sqrt (Real.sqrt ε) := by
  have hy_pos : 0 < Real.sqrt (Real.sqrt (1 / ε)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (one_div_pos.mpr hε))
  have hlog_y : Real.log (Real.sqrt (Real.sqrt (1 / ε))) ≤ Real.sqrt (Real.sqrt (1 / ε)) :=
    (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
  have h4log : Real.log (1 / ε) = 4 * Real.log (Real.sqrt (Real.sqrt (1 / ε))) := by
    have h1 : 1 / ε = (Real.sqrt (1 / ε)) ^ 2 := (Real.sq_sqrt (one_div_pos.mpr hε).le).symm
    have h2 : Real.sqrt (1 / ε) = (Real.sqrt (Real.sqrt (1 / ε))) ^ 2 :=
      (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
    conv_lhs => rw [h1, h2, ← pow_mul, Real.log_pow]
    norm_num
  have hprod : Real.sqrt ε * Real.sqrt (Real.sqrt (1 / ε)) = Real.sqrt (Real.sqrt ε) := by
    have hsq2 : (Real.sqrt ε * Real.sqrt (Real.sqrt (1 / ε))) ^ 2 = Real.sqrt ε := by
      have hinv : Real.sqrt (1 / ε) = (Real.sqrt ε)⁻¹ := by rw [one_div, Real.sqrt_inv]
      calc (Real.sqrt ε * Real.sqrt (Real.sqrt (1 / ε))) ^ 2
        _ = (Real.sqrt ε) ^ 2 * (Real.sqrt (Real.sqrt (1 / ε))) ^ 2 := by ring
        _ = ε * Real.sqrt (1 / ε) := by rw [Real.sq_sqrt hε.le, Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = (Real.sqrt ε) ^ 2 * (Real.sqrt ε)⁻¹ := by rw [Real.sq_sqrt hε.le, hinv]
        _ = Real.sqrt ε := by field_simp [(Real.sqrt_pos.mpr hε).ne']
    calc Real.sqrt ε * Real.sqrt (Real.sqrt (1 / ε))
      _ = Real.sqrt ((Real.sqrt ε * Real.sqrt (Real.sqrt (1 / ε))) ^ 2) :=
          (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm
      _ = Real.sqrt (Real.sqrt ε) := by rw [hsq2]
  calc Real.sqrt ε * Real.log (1 / ε)
    _ = 4 * (Real.sqrt ε * Real.log (Real.sqrt (Real.sqrt (1 / ε)))) := by rw [h4log]; ring
    _ ≤ 4 * (Real.sqrt ε * Real.sqrt (Real.sqrt (1 / ε))) := by gcongr
    _ = 4 * Real.sqrt (Real.sqrt ε) := by rw [hprod]

private lemma riccati_corner_hausdorffEDist_ne_top {k jSlow ρSlow : ℝ → ℝ}
    {α β J₀ ρ₀ kMin ε J_ε : ℝ} {M : ℝ≥0} {ρ_ε : ℝ → ℝ}
    (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x) (hk_ge : ∀ x ∈ Icc 0 1, kMin ≤ k x)
    (hkMin : 0 < kMin) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    (hjSlow_bdd : ∃ M_j : ℝ, ∀ ξ ∈ Icc 0 1, |jSlow ξ| ≤ M_j)
    (hρSlow_lip : LipschitzOnWith M ρSlow (Icc 0 1))
    (hsol : IsRiccatiBVPSol k α β ε J_ε ρ_ε) :
    Metric.hausdorffEDist
      { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 1, p = (J_ε / k x, x, ρ_ε x) }
      ({ p : ℝ × ℝ × ℝ | ∃ s ∈ uIcc ρ₀ (ρSlow 0), p = (J₀ / k 0, 0, s) } ∪
        { p : ℝ × ℝ × ℝ | ∃ ξ ∈ Icc 0 1, p = (jSlow ξ, ξ, ρSlow ξ) }) ≠ ⊤ := by
  obtain ⟨M_j, hMj⟩ := hjSlow_bdd
  have hS_lip : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |ρSlow x - ρSlow y| ≤ (M : ℝ) * |x - y| := by
    intro x hx y hy
    simpa only [Real.dist_eq] using hρSlow_lip.dist_le_mul x hx y hy
  have hmem_01 := hsol.mem_Ioo hk_pos hα hβ hε
  have hΓ_ne : ({ p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 1, p = (J_ε / k x, x, ρ_ε x) }).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hLS_ne : ({ p : ℝ × ℝ × ℝ | ∃ s ∈ uIcc ρ₀ (ρSlow 0), p = (J₀ / k 0, 0, s) } ∪
      { p : ℝ × ℝ × ℝ | ∃ ξ ∈ Icc 0 1, p = (jSlow ξ, ξ, ρSlow ξ) }).Nonempty :=
    ⟨(J₀ / k 0, 0, ρ₀), Or.inl ⟨ρ₀, left_mem_uIcc, rfl⟩⟩
  have hΓ_bdd : IsBounded { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 1, p = (J_ε / k x, x, ρ_ε x) } := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max (|J_ε| / kMin) 1, ?_⟩
    rintro p ⟨x, hx, rfl⟩
    have hkx_ge : kMin ≤ k x := hk_ge x hx
    have hkx_pos : 0 < k x := hkMin.trans_le hkx_ge
    have h1 : ‖J_ε / k x‖ ≤ |J_ε| / kMin := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hkx_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hkMin hkx_ge
    have h2 : ‖x‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2
    have h3 : ‖ρ_ε x‖ ≤ 1 := by
      have hmx := hmem_01 x hx
      rw [Real.norm_eq_abs, abs_of_pos hmx.1]
      exact hmx.2.le
    rw [Prod.norm_mk, Prod.norm_mk]
    exact max_le (h1.trans (le_max_left _ _)) ((max_le h2 h3).trans (le_max_right _ _))
  have hLS_bdd : IsBounded
      ({ p : ℝ × ℝ × ℝ | ∃ s ∈ uIcc ρ₀ (ρSlow 0), p = (J₀ / k 0, 0, s) } ∪
        { p : ℝ × ℝ × ℝ | ∃ ξ ∈ Icc 0 1, p = (jSlow ξ, ξ, ρSlow ξ) }) := by
    set R_s : ℝ := max (max |J₀ / k 0| (max |ρ₀| |ρSlow 0|))
      (max M_j (max 1 (|ρSlow 0| + (M : ℝ))))
    refine isBounded_iff_forall_norm_le.mpr ⟨R_s, ?_⟩
    rintro p (⟨s, hs, rfl⟩ | ⟨ξ, hξ, rfl⟩)
    · rw [Set.uIcc, Set.mem_Icc] at hs
      have h1 : ‖J₀ / k 0‖ ≤ R_s :=
        (Real.norm_eq_abs _).le.trans ((le_max_left _ _).trans (le_max_left _ _))
      have h3 : ‖s‖ ≤ max |ρ₀| |ρSlow 0| := by
        rw [Real.norm_eq_abs]
        have hlo : -max |ρ₀| |ρSlow 0| ≤ min ρ₀ (ρSlow 0) :=
          le_min (by linarith [neg_abs_le ρ₀, le_max_left |ρ₀| |ρSlow 0|])
            (by linarith [neg_abs_le (ρSlow 0), le_max_right |ρ₀| |ρSlow 0|])
        have hhi : max ρ₀ (ρSlow 0) ≤ max |ρ₀| |ρSlow 0| :=
          max_le ((le_abs_self ρ₀).trans (le_max_left _ _))
            ((le_abs_self (ρSlow 0)).trans (le_max_right _ _))
        exact abs_le.mpr ⟨hlo.trans hs.1, hs.2.trans hhi⟩
      rw [Prod.norm_mk, Prod.norm_mk, norm_zero]
      exact max_le h1 (max_le (by positivity)
        (h3.trans ((le_max_right _ _).trans (le_max_left _ _))))
    · have h1 : ‖jSlow ξ‖ ≤ M_j := (Real.norm_eq_abs _).le.trans (hMj ξ hξ)
      have h2 : ‖ξ‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hξ.1]; exact hξ.2
      have h3 : ‖ρSlow ξ‖ ≤ |ρSlow 0| + (M : ℝ) := by
        rw [Real.norm_eq_abs]
        have hlip := hS_lip ξ hξ 0 ⟨le_rfl, zero_le_one⟩
        rw [sub_zero, abs_of_nonneg hξ.1] at hlip
        have htri := abs_sub_abs_le_abs_sub (ρSlow ξ) (ρSlow 0)
        nlinarith [htri, hlip, hξ.2, NNReal.coe_nonneg M]
      rw [Prod.norm_mk, Prod.norm_mk]
      exact max_le (h1.trans ((le_max_left _ _).trans (le_max_right _ _)))
        (max_le (h2.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
          (h3.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  exact Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hΓ_ne hLS_ne hΓ_bdd hLS_bdd

private lemma riccati_corner_hausdorffDist_ge_of_match {k jSlow ρSlow : ℝ → ℝ}
    {α β C_J C₀ J₀ ρ₀ kMin : ℝ} {M : ℝ≥0}
    (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x) (hk_ge : ∀ x ∈ Icc 0 1, kMin ≤ k x)
    (hkMin : 0 < kMin)
    (hα : 0 < α) (hβ : 0 < β) (hC_J : 0 ≤ C_J) (hC₀ : 0 ≤ C₀)
    (hjSlow_bdd : ∃ M_j : ℝ, ∀ ξ ∈ Icc 0 1, |jSlow ξ| ≤ M_j)
    (hρSlow_lip : LipschitzOnWith M ρSlow (Icc 0 1)) (hgap : ρ₀ ≠ ρSlow 0)
    (hmatch : ∀ x ∈ Icc 0 1, ρSlow x * (1 - ρSlow x) = J₀ / k x) :
    ∃ c > 0, ∃ ε₀ ∈ Ioo 0 1, ∀ {ε J_ε : ℝ} {ρ_ε : ℝ → ℝ},
      ε ∈ Ioo 0 ε₀ →
      IsRiccatiBVPSol k α β ε J_ε ρ_ε →
      |J_ε - J₀| ≤ C_J * ε →
      |ρ_ε 0 - ρ₀| ≤ C₀ * ε →
      c * ε * Real.log (1 / ε) ≤
        Metric.hausdorffDist
          { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 1, p = (J_ε / k x, x, ρ_ε x) }
          ({ p : ℝ × ℝ × ℝ | ∃ s ∈ uIcc ρ₀ (ρSlow 0), p = (J₀ / k 0, 0, s) } ∪
            { p : ℝ × ℝ × ℝ | ∃ ξ ∈ Icc 0 1, p = (jSlow ξ, ξ, ρSlow ξ) }) := by
  have hS_lip : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |ρSlow x - ρSlow y| ≤ (M : ℝ) * |x - y| := by
    intro x hx y hy
    simpa only [Real.dist_eq] using hρSlow_lip.dist_le_mul x hx y hy
  set Δ : ℝ := |ρ₀ - ρSlow 0| / 2
  have hΔ_pos : 0 < Δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hgap)) two_pos
  set K₁ : ℝ := 2 + |1 - 2 * ρSlow 0| + |ρSlow 0|
  have hK₁_pos : 0 < K₁ := by positivity
  set L_J : ℝ := (1 + 2 * |ρSlow 0| + (M : ℝ)) * (M : ℝ)
  set K₂ : ℝ := C_J / kMin + L_J
  have hK₂_nn : 0 ≤ K₂ := by positivity
  set c₀ : ℝ := 1 / (2 * K₁)
  have hc₀_pos : 0 < c₀ := by positivity
  set A₁ : ℝ := (K₂ / K₁) * (c₀ + 1) + (2 * (M : ℝ) + 1) * c₀ + 1
  have hA₁_pos : 0 < A₁ := by positivity
  set thresh : ℝ := min (Δ / (8 * A₁)) (min (1 / (4 * c₀)) 1)
  have hthresh_pos : 0 < thresh := lt_min (by positivity) (lt_min (by positivity) one_pos)
  set ε₀ : ℝ := min (exp (-2)) (min (thresh ^ 4) (Δ / (C₀ + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min (exp_pos _) (lt_min (by positivity) (by positivity))
  have hε₀_lt1 : ε₀ < 1 := (min_le_left _ _).trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨c₀, hc₀_pos, ε₀, ⟨hε₀_pos, hε₀_lt1⟩, fun {ε J_ε ρ_ε} hε hsol hJ_close hρ_close ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt_exp : ε < exp (-2) := hε.2.trans_le (min_le_left _ _)
  have hlog_ge2 : 2 ≤ Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    have h1 : Real.log ε ≤ Real.log (exp (-2)) := Real.log_le_log hε_pos hε_lt_exp.le
    rw [Real.log_exp] at h1
    linarith
  have hlog_pos : 0 < Real.log (1 / ε) := by linarith
  have hsqrt4 := sqrt_mul_log_inv_le_four_sqrt_sqrt hε_pos
  have hε_le_t4 : ε ≤ thresh ^ 4 :=
    (hε.2.trans_le (min_le_right _ _)).le.trans (min_le_left _ _)
  have hsqrt4_le : Real.sqrt (Real.sqrt ε) ≤ thresh := by
    have hsq : Real.sqrt ε ≤ thresh ^ 2 := by
      have h1 : ε ≤ (thresh ^ 2) ^ 2 := by linarith [show (thresh ^ 2) ^ 2 = thresh ^ 4 by ring]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hthresh_pos.le)
  have hA₁_bound : A₁ * (ε * Real.log (1 / ε)) ≤ (Δ / 2) * Real.sqrt ε := by
    have h1 : A₁ * (Real.sqrt ε * Real.log (1 / ε)) ≤ Δ / 2 := by
      calc A₁ * (Real.sqrt ε * Real.log (1 / ε))
        _ ≤ A₁ * (4 * Real.sqrt (Real.sqrt ε)) := mul_le_mul_of_nonneg_left hsqrt4 hA₁_pos.le
        _ ≤ A₁ * (4 * thresh) := by gcongr
        _ ≤ A₁ * (4 * (Δ / (8 * A₁))) := by gcongr; exact min_le_left _ _
        _ = Δ / 2 := by field_simp [hA₁_pos.ne']; ring
    have hsq_eq : ε * Real.log (1 / ε) = Real.sqrt ε * (Real.sqrt ε * Real.log (1 / ε)) := by
      calc ε * Real.log (1 / ε) = (Real.sqrt ε) ^ 2 * Real.log (1 / ε) := by
            rw [Real.sq_sqrt hε_pos.le]
        _ = Real.sqrt ε * (Real.sqrt ε * Real.log (1 / ε)) := by ring
    rw [hsq_eq]
    calc A₁ * (Real.sqrt ε * (Real.sqrt ε * Real.log (1 / ε)))
      _ = (A₁ * (Real.sqrt ε * Real.log (1 / ε))) * Real.sqrt ε := by ring
      _ ≤ (Δ / 2) * Real.sqrt ε := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  set x_star : ℝ := c₀ * ε * Real.log (1 / ε)
  have hx_star_pos : 0 < x_star := by positivity
  have hx_star_le1 : x_star ≤ 1 := by
    have h1 : Real.sqrt ε * Real.log (1 / ε) ≤ 4 * thresh := hsqrt4.trans (by gcongr)
    have h2 : c₀ * (Real.sqrt ε * Real.log (1 / ε)) ≤ 1 := by
      calc c₀ * (Real.sqrt ε * Real.log (1 / ε))
        _ ≤ c₀ * (4 * thresh) := mul_le_mul_of_nonneg_left h1 hc₀_pos.le
        _ ≤ c₀ * (4 * (1 / (4 * c₀))) := by
            gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
        _ = 1 := by field_simp [hc₀_pos.ne']
    calc x_star = Real.sqrt ε * (c₀ * (Real.sqrt ε * Real.log (1 / ε))) := by
          have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
          dsimp [x_star]
          calc c₀ * ε * Real.log (1 / ε)
            _ = c₀ * (Real.sqrt ε * Real.sqrt ε) * Real.log (1 / ε) := by rw [hsq]
            _ = Real.sqrt ε * (c₀ * (Real.sqrt ε * Real.log (1 / ε))) := by ring
      _ ≤ 1 * 1 :=
        mul_le_mul (Real.sqrt_le_one.mpr (hε.2.trans hε₀_lt1).le) h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hx_star_mem : x_star ∈ Icc 0 1 := ⟨hx_star_pos.le, hx_star_le1⟩
  have hmem_01 := hsol.mem_Ioo hk_pos hα hβ hε_pos
  have h_y0_ge : Δ ≤ |ρ_ε 0 - ρSlow 0| := by
    have hC₀_le : C₀ * ε ≤ Δ := by
      have hε_d : ε ≤ Δ / (C₀ + 1) :=
        (hε.2.trans_le (min_le_right _ _)).le.trans (min_le_right _ _)
      calc C₀ * ε ≤ (C₀ + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
        _ ≤ (C₀ + 1) * (Δ / (C₀ + 1)) := mul_le_mul_of_nonneg_left hε_d (by positivity)
        _ = Δ := mul_div_cancel₀ _ (by positivity)
    have htri : |ρ₀ - ρSlow 0| ≤ |ρ₀ - ρ_ε 0| + |ρ_ε 0 - ρSlow 0| := abs_sub_le _ _ _
    rw [abs_sub_comm ρ₀ (ρ_ε 0)] at htri
    have hΔ_eq : 2 * Δ = |ρ₀ - ρSlow 0| := by dsimp [Δ]; ring
    linarith
  set B : ℝ := (K₂ / K₁) * (x_star + ε)
  have hB_le : B ≤ (Δ / 2) * Real.sqrt ε := by
    have h1 : x_star + ε ≤ (c₀ + 1) * (ε * Real.log (1 / ε)) := by
      have hε_le : ε ≤ ε * Real.log (1 / ε) := le_mul_of_one_le_right hε_pos.le (by linarith)
      dsimp [x_star]
      nlinarith
    have h2 : B ≤ A₁ * (ε * Real.log (1 / ε)) := by
      have hleA : K₂ / K₁ * (c₀ + 1) ≤ A₁ := by
        dsimp [A₁]; linarith [show 0 ≤ (2 * (M : ℝ) + 1) * c₀ + 1 by positivity]
      calc B = (K₂ / K₁) * (x_star + ε) := rfl
        _ ≤ (K₂ / K₁) * ((c₀ + 1) * (ε * Real.log (1 / ε))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (K₂ / K₁ * (c₀ + 1)) * (ε * Real.log (1 / ε)) := by ring
        _ ≤ A₁ * (ε * Real.log (1 / ε)) :=
            mul_le_mul_of_nonneg_right hleA (mul_pos hε_pos hlog_pos).le
    exact h2.trans hA₁_bound
  have hB_exp : ∀ t ∈ Icc 0 x_star,
      |J_ε / k t - J₀ / k 0| ≤ K₂ * (x_star + ε) := fun t ht ↦ by
    have ht01 : t ∈ Icc 0 1 := ⟨ht.1, ht.2.trans hx_star_le1⟩
    have hkt_ge : kMin ≤ k t := hk_ge t ht01
    have hkt_pos : 0 < k t := hkMin.trans_le hkt_ge
    have h1 : |J_ε / k t - J₀ / k t| ≤ (C_J / kMin) * ε := by
      have heq : J_ε / k t - J₀ / k t = (J_ε - J₀) / k t := by ring
      rw [heq, abs_div, abs_of_pos hkt_pos]
      calc |J_ε - J₀| / k t ≤ (C_J * ε) / k t := div_le_div_of_nonneg_right hJ_close hkt_pos.le
        _ ≤ (C_J * ε) / kMin := div_le_div_of_nonneg_left (by positivity) hkMin hkt_ge
        _ = (C_J / kMin) * ε := by ring
    have h2 : |J₀ / k t - J₀ / k 0| ≤ L_J * x_star := by
      rw [← hmatch t ht01, ← hmatch 0 ⟨le_rfl, zero_le_one⟩]
      have hfac : ρSlow t * (1 - ρSlow t) - ρSlow 0 * (1 - ρSlow 0) =
          (1 - ρSlow t - ρSlow 0) * (ρSlow t - ρSlow 0) := by ring
      have hS_diff : |ρSlow t - ρSlow 0| ≤ (M : ℝ) * x_star := by
        have hlip := hS_lip t ht01 0 ⟨le_rfl, zero_le_one⟩
        rw [sub_zero, abs_of_nonneg ht.1] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_left ht.2 (NNReal.coe_nonneg M))
      have hbd1 : |1 - ρSlow t - ρSlow 0| ≤ 1 + 2 * |ρSlow 0| + (M : ℝ) := by
        have htri : |1 - ρSlow t - ρSlow 0| = |(1 - 2 * ρSlow 0) - (ρSlow t - ρSlow 0)| := by
          ring_nf
        have hS_t : |ρSlow t - ρSlow 0| ≤ (M : ℝ) := by
          have hlip := hS_lip t ht01 0 ⟨le_rfl, zero_le_one⟩
          rw [sub_zero, abs_of_nonneg ht.1] at hlip
          calc |ρSlow t - ρSlow 0| ≤ (M : ℝ) * t := hlip
            _ ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left ht01.2 (NNReal.coe_nonneg M)
            _ = (M : ℝ) := mul_one _
        rw [htri]
        calc |(1 - 2 * ρSlow 0) - (ρSlow t - ρSlow 0)|
          _ ≤ |1 - 2 * ρSlow 0| + |ρSlow t - ρSlow 0| := abs_sub _ _
          _ ≤ (1 + 2 * |ρSlow 0|) + (M : ℝ) := by
              gcongr
              calc |1 - 2 * ρSlow 0| ≤ 1 + |2 * ρSlow 0| := by
                    simpa using abs_sub (1 : ℝ) (2 * ρSlow 0)
                _ = 1 + 2 * |ρSlow 0| := by rw [abs_mul, abs_two]
      calc |ρSlow t * (1 - ρSlow t) - ρSlow 0 * (1 - ρSlow 0)|
        _ = |1 - ρSlow t - ρSlow 0| * |ρSlow t - ρSlow 0| := by rw [hfac, abs_mul]
        _ ≤ (1 + 2 * |ρSlow 0| + (M : ℝ)) * ((M : ℝ) * x_star) :=
            mul_le_mul hbd1 hS_diff (abs_nonneg _) (by positivity)
        _ = L_J * x_star := by dsimp [L_J]; ring
    calc |J_ε / k t - J₀ / k 0| ≤ |J_ε / k t - J₀ / k t| + |J₀ / k t - J₀ / k 0| :=
          abs_sub_le _ _ _
      _ ≤ (C_J / kMin) * ε + L_J * x_star := add_le_add h1 h2
      _ ≤ K₂ * (x_star + ε) := by
          have h1_bd : (C_J / kMin) * ε ≤ (C_J / kMin) * (x_star + ε) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have h2_bd : L_J * x_star ≤ L_J * (x_star + ε) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          dsimp [K₂]
          linarith
  have hK₁_ge : ∀ t ∈ Icc 0 x_star, |1 - ρ_ε t - ρSlow 0| ≤ K₁ := fun t ht ↦ by
    have ht01 : t ∈ Icc 0 1 := ⟨ht.1, ht.2.trans hx_star_le1⟩
    have hmem := hmem_01 t ht01
    have hρ_bd : |ρ_ε t| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2.le⟩
    calc |1 - ρ_ε t - ρSlow 0| = |(1 - 2 * ρSlow 0) + (ρSlow 0 - ρ_ε t)| := by ring_nf
      _ ≤ |1 - 2 * ρSlow 0| + |ρSlow 0 - ρ_ε t| := abs_add_le _ _
      _ ≤ |1 - 2 * ρSlow 0| + (|ρSlow 0| + |ρ_ε t|) := by gcongr; exact abs_sub _ _
      _ ≤ K₁ := by dsimp [K₁]; linarith
  have hexp_xstar : exp (-(K₁ * x_star / ε)) = Real.sqrt ε := by
    have hK₁_eq : -(K₁ * x_star / ε) = Real.log (Real.sqrt ε) := by
      have h1 : K₁ * x_star / ε = 1 / 2 * Real.log (1 / ε) := by
        dsimp [x_star, c₀]
        field_simp [hK₁_pos.ne', hε_pos.ne']
      have h2 : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
      rw [h1, h2, Real.log_sqrt hε_pos.le]
      ring
    rw [hK₁_eq, Real.exp_log (Real.sqrt_pos.mpr hε_pos)]
  have hy_star_ge : (Δ / 2) * Real.sqrt ε ≤ |ρ_ε x_star - ρSlow 0| := by
    have hsub_0x : Icc 0 x_star ⊆ Icc 0 1 := Icc_subset_Icc_right hx_star_le1
    have h_for_eps : ∀ τ ∈ Ioo 0 ((Δ / 2) * Real.sqrt ε),
        (Δ / 2) * Real.sqrt ε - τ ≤ |ρ_ε x_star - ρSlow 0| := by
      intro τ hτ
      let w : ℝ → ℝ := fun t ↦ Δ * exp (-(K₁ * t / ε)) - (B + τ)
      have hw_cd : ContDiffOn ℝ 1 w (Icc 0 x_star) := by
        dsimp [w]; fun_prop
      have hw_deriv : ∀ t, HasDerivAt w (-(K₁ / ε) * (Δ * exp (-(K₁ * t / ε)))) t := fun t ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ -(K₁ * s / ε)) (-(K₁ / ε)) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ K₁ * s / ε) (K₁ / ε) t := by
            simpa using ((hasDerivAt_id t).const_mul K₁).div_const ε
          exact h1.neg
        have hexp : HasDerivAt (fun s : ℝ ↦ exp (-(K₁ * s / ε)))
            (exp (-(K₁ * t / ε)) * -(K₁ / ε)) t :=
          HasDerivAt.exp hlin
        exact ((hexp.const_mul Δ).sub_const (B + τ)).congr_deriv (by ring)
      have hw_val : (Δ / 2) * Real.sqrt ε - τ ≤ w x_star := by
        dsimp [w]; rw [hexp_xstar]; linarith
      have hw_pos : ∀ t ∈ Icc 0 x_star, 0 < w t := fun t ht ↦ by
        have hexp_ge : Real.sqrt ε ≤ exp (-(K₁ * t / ε)) := by
          rw [← hexp_xstar]
          exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht.2 hK₁_pos.le) hε_pos.le))
        have hw_ge_xstar : w x_star ≤ w t := by dsimp [w]; nlinarith [hΔ_pos]
        linarith [hτ.2, hw_val]
      rcases le_total 0 (ρ_ε 0 - ρSlow 0) with hy_nn | hy_np
      · have hy0_ge : Δ ≤ ρ_ε 0 - ρSlow 0 := by rwa [abs_of_nonneg hy_nn] at h_y0_ge
        have hcross : w x_star - (ρ_ε x_star - ρSlow 0) ≤ 0 := by
          refine nonpos_of_right_crossing
            (d := fun t ↦ w t - (ρ_ε t - ρSlow 0))
            (d' := fun t ↦ -(K₁ / ε) * (Δ * exp (-(K₁ * t / ε))) -
              derivWithin ρ_ε (Icc 0 1) t)
            (hw_cd.continuousOn.sub ((hsol.continuousOn.mono hsub_0x).sub continuousOn_const))
            (by
              dsimp [w]
              rw [mul_zero, zero_div, neg_zero, exp_zero, mul_one]
              have hB_nn : 0 ≤ B := by positivity
              linarith [hτ.1])
            (fun t ht ht0 ↦ ?_) x_star ⟨hx_star_pos.le, le_rfl⟩
          have ht_ab : t ∈ Icc 0 x_star := ⟨ht.1, ht.2.le⟩
          have hwt : HasDerivWithinAt w (-(K₁ / ε) * (Δ * exp (-(K₁ * t / ε))))
              (Icc 0 x_star) t := (hw_deriv t).hasDerivWithinAt
          have hρt : HasDerivWithinAt (fun s ↦ ρ_ε s - ρSlow 0)
              (derivWithin ρ_ε (Icc 0 1) t) (Icc 0 x_star) t := by
            have h1 := ((hsol.contDiffOn.differentiableOn one_ne_zero t
              (hsub_0x ht_ab)).hasDerivWithinAt).mono hsub_0x
            simpa using h1.sub_const (ρSlow 0)
          have heq : ρ_ε t - ρSlow 0 = w t := by linarith [sub_eq_zero.mp ht0]
          have hwt_pos : 0 < w t := hw_pos t ht_ab
          have hquad : ρ_ε t * (1 - ρ_ε t) - ρSlow 0 * (1 - ρSlow 0) =
              (1 - ρ_ε t - ρSlow 0) * (ρ_ε t - ρSlow 0) := by ring
          have h1_bd : -K₁ * w t ≤ ρ_ε t * (1 - ρ_ε t) - ρSlow 0 * (1 - ρSlow 0) := by
            rw [hquad, heq]
            exact mul_le_mul_of_nonneg_right (abs_le.mp (hK₁_ge t ht_ab)).1 hwt_pos.le
          have hJ_bd : -(J_ε / k t - J₀ / k 0) ≥ -K₂ * (x_star + ε) := by
            linarith [(abs_le.mp (hB_exp t ht_ab)).2]
          have hode_t : ε * derivWithin ρ_ε (Icc 0 1) t =
              (ρ_ε t * (1 - ρ_ε t) - ρSlow 0 * (1 - ρSlow 0)) - (J_ε / k t - J₀ / k 0) := by
            rw [hsol.ode_eq (hsub_0x ht_ab), hmatch 0 ⟨le_rfl, zero_le_one⟩]; ring
          have hε_w' : ε * (-(K₁ / ε) * (Δ * exp (-(K₁ * t / ε)))) =
              -K₁ * w t - K₁ * (B + τ) := by dsimp [w]; field_simp [hε_pos.ne']; ring
          have hKB : K₁ * B = K₂ * (x_star + ε) := by dsimp [B]; field_simp [hK₁_pos.ne']
          have hKτ : 0 < K₁ * τ := mul_pos hK₁_pos hτ.1
          have hneg_mul : ε * (-(K₁ / ε) * (Δ * exp (-(K₁ * t / ε))) -
              derivWithin ρ_ε (Icc 0 1) t) < 0 := by rw [mul_sub, hε_w', hode_t]; linarith
          exact ⟨hwt.sub hρt,
            lt_of_mul_lt_mul_left (by simpa only [mul_zero] using hneg_mul) hε_pos.le⟩
        have hgoal : (Δ / 2) * Real.sqrt ε - τ ≤ ρ_ε x_star - ρSlow 0 := by linarith
        exact hgoal.trans (le_abs_self _)
      · have hy0_ge : Δ ≤ ρSlow 0 - ρ_ε 0 := by rwa [abs_of_nonpos hy_np, neg_sub] at h_y0_ge
        have hcross : w x_star - (ρSlow 0 - ρ_ε x_star) ≤ 0 := by
          refine nonpos_of_right_crossing
            (d := fun t ↦ w t - (ρSlow 0 - ρ_ε t))
            (d' := fun t ↦ -(K₁ / ε) * (Δ * exp (-(K₁ * t / ε))) +
              derivWithin ρ_ε (Icc 0 1) t)
            (hw_cd.continuousOn.sub (continuousOn_const.sub (hsol.continuousOn.mono hsub_0x)))
            (by
              dsimp [w]
              rw [mul_zero, zero_div, neg_zero, exp_zero, mul_one]
              have hB_nn : 0 ≤ B := by positivity
              linarith [hτ.1])
            (fun t ht ht0 ↦ ?_) x_star ⟨hx_star_pos.le, le_rfl⟩
          have ht_ab : t ∈ Icc 0 x_star := ⟨ht.1, ht.2.le⟩
          have hwt : HasDerivWithinAt w (-(K₁ / ε) * (Δ * exp (-(K₁ * t / ε))))
              (Icc 0 x_star) t := (hw_deriv t).hasDerivWithinAt
          have hρt : HasDerivWithinAt (fun s ↦ ρSlow 0 - ρ_ε s)
              (-derivWithin ρ_ε (Icc 0 1) t) (Icc 0 x_star) t := by
            have h1 := ((hsol.contDiffOn.differentiableOn one_ne_zero t
              (hsub_0x ht_ab)).hasDerivWithinAt).mono hsub_0x
            simpa using h1.const_sub (ρSlow 0)
          have heq : ρSlow 0 - ρ_ε t = w t := by linarith [sub_eq_zero.mp ht0]
          have hwt_pos : 0 < w t := hw_pos t ht_ab
          have hquad : ρSlow 0 * (1 - ρSlow 0) - ρ_ε t * (1 - ρ_ε t) =
              (1 - ρ_ε t - ρSlow 0) * (ρSlow 0 - ρ_ε t) := by ring
          have h1_bd : -K₁ * w t ≤ ρSlow 0 * (1 - ρSlow 0) - ρ_ε t * (1 - ρ_ε t) := by
            rw [hquad, heq]
            exact mul_le_mul_of_nonneg_right (abs_le.mp (hK₁_ge t ht_ab)).1 hwt_pos.le
          have hJ_bd : -(K₂ * (x_star + ε)) ≤ J_ε / k t - J₀ / k 0 :=
            (abs_le.mp (hB_exp t ht_ab)).1
          have hode_t : -(ε * derivWithin ρ_ε (Icc 0 1) t) =
              (ρSlow 0 * (1 - ρSlow 0) - ρ_ε t * (1 - ρ_ε t)) + (J_ε / k t - J₀ / k 0) := by
            rw [hsol.ode_eq (hsub_0x ht_ab), hmatch 0 ⟨le_rfl, zero_le_one⟩]; ring
          have hε_w' : ε * (-(K₁ / ε) * (Δ * exp (-(K₁ * t / ε)))) =
              -K₁ * w t - K₁ * (B + τ) := by dsimp [w]; field_simp [hε_pos.ne']; ring
          have hKB : K₁ * B = K₂ * (x_star + ε) := by dsimp [B]; field_simp [hK₁_pos.ne']
          have hKτ : 0 < K₁ * τ := mul_pos hK₁_pos hτ.1
          have hneg_mul : ε * (-(K₁ / ε) * (Δ * exp (-(K₁ * t / ε))) +
              derivWithin ρ_ε (Icc 0 1) t) < 0 := by
            rw [mul_add, hε_w']
            have hpos_ode : ε * derivWithin ρ_ε (Icc 0 1) t ≤ K₁ * w t + K₂ * (x_star + ε) := by
              linarith [hode_t, h1_bd, hJ_bd]
            have hle1 : -K₁ * w t - K₁ * (B + τ) + ε * derivWithin ρ_ε (Icc 0 1) t =
                (ε * derivWithin ρ_ε (Icc 0 1) t - (K₁ * w t + K₂ * (x_star + ε))) - K₁ * τ := by
              rw [← hKB]; ring
            rw [hle1]
            linarith
          exact ⟨(hwt.sub hρt).congr_deriv (by ring),
            lt_of_mul_lt_mul_left (by simpa only [mul_zero] using hneg_mul) hε_pos.le⟩
        have hgoal : (Δ / 2) * Real.sqrt ε - τ ≤ ρSlow 0 - ρ_ε x_star := by linarith
        rw [abs_sub_comm]
        exact hgoal.trans (le_abs_self _)
    by_contra hlt_gap
    push Not at hlt_gap
    set τ : ℝ := ((Δ / 2) * Real.sqrt ε - |ρ_ε x_star - ρSlow 0|) / 2
    have hτ_pos : 0 < τ := by dsimp [τ]; linarith
    have hτ_lt : τ < (Δ / 2) * Real.sqrt ε := by
      have hnn : 0 ≤ |ρ_ε x_star - ρSlow 0| := abs_nonneg _
      have hhalf_pos : 0 < (Δ / 2) * Real.sqrt ε :=
        mul_pos (half_pos hΔ_pos) (Real.sqrt_pos.mpr hε_pos)
      dsimp [τ]; linarith
    have hres := h_for_eps τ ⟨hτ_pos, hτ_lt⟩
    have h_contra : τ = ((Δ / 2) * Real.sqrt ε - |ρ_ε x_star - ρSlow 0|) / 2 := rfl
    linarith
  have hfin := riccati_corner_hausdorffEDist_ne_top (J₀ := J₀) (ρ₀ := ρ₀) hk_pos hk_ge hkMin hα hβ
    hε_pos hjSlow_bdd hρSlow_lip hsol
  have hmem_p : (J_ε / k x_star, x_star, ρ_ε x_star) ∈
      { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 1, p = (J_ε / k x, x, ρ_ε x) } := ⟨x_star, hx_star_mem, rfl⟩
  have hinf_le := Metric.infDist_le_hausdorffDist_of_mem hmem_p hfin
  have hLS_ne : ({ p : ℝ × ℝ × ℝ | ∃ s ∈ uIcc ρ₀ (ρSlow 0), p = (J₀ / k 0, 0, s) } ∪
      { p : ℝ × ℝ × ℝ | ∃ ξ ∈ Icc 0 1, p = (jSlow ξ, ξ, ρSlow ξ) }).Nonempty :=
    ⟨(J₀ / k 0, 0, ρ₀), Or.inl ⟨ρ₀, left_mem_uIcc, rfl⟩⟩
  refine hinf_le.trans' ((Metric.le_infDist hLS_ne).mpr ?_)
  rintro q (⟨s, -, rfl⟩ | ⟨ξ, hξ, rfl⟩)
  · rw [Prod.dist_eq, Prod.dist_eq]
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx_star_pos.le]
  · rcases le_total x_star |ξ - x_star| with hfar | hnear
    · rw [Prod.dist_eq, Prod.dist_eq]
      refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
      rw [Real.dist_eq, abs_sub_comm]
      exact hfar
    · have hξ_le : ξ ≤ 2 * x_star := by linarith [(abs_le.mp hnear).2]
      have hS_near : |ρSlow ξ - ρSlow 0| ≤ 2 * (M : ℝ) * x_star := by
        have hlip := hS_lip ξ hξ 0 ⟨le_rfl, zero_le_one⟩
        rw [sub_zero, abs_of_nonneg hξ.1] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_left hξ_le (NNReal.coe_nonneg M) |>.trans_eq (by
          ring))
      have hdist_ρ : x_star ≤ |ρ_ε x_star - ρSlow ξ| := by
        have htri : |ρ_ε x_star - ρSlow 0| ≤ |ρ_ε x_star - ρSlow ξ| + |ρSlow ξ - ρSlow 0| :=
          abs_sub_le _ _ _
        have hx_small : (2 * (M : ℝ) + 1) * x_star ≤ (Δ / 2) * Real.sqrt ε := by
          calc (2 * (M : ℝ) + 1) * x_star
            _ = ((2 * (M : ℝ) + 1) * c₀) * (ε * Real.log (1 / ε)) := by dsimp [x_star]; ring
            _ ≤ A₁ * (ε * Real.log (1 / ε)) := by
                have hleA : (2 * (M : ℝ) + 1) * c₀ ≤ A₁ := by
                  dsimp [A₁]; linarith [show 0 ≤ K₂ / K₁ * (c₀ + 1) + 1 by positivity]
                exact mul_le_mul_of_nonneg_right hleA (mul_pos hε_pos hlog_pos).le
            _ ≤ (Δ / 2) * Real.sqrt ε := hA₁_bound
        linarith
      rw [Prod.dist_eq, Prod.dist_eq]
      refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
      rwa [Real.dist_eq]

private lemma riccati_corner_hausdorffDist_ge_of_mismatch {k jSlow ρSlow : ℝ → ℝ}
    {α β C_J J₀ ρ₀ kMin : ℝ} {M : ℝ≥0}
    (hk_cont : ContinuousOn k (Icc 0 1))
    (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x) (hk_ge : ∀ x ∈ Icc 0 1, kMin ≤ k x)
    (hkMin : 0 < kMin)
    (hα : 0 < α) (hβ : 0 < β) (hC_J : 0 ≤ C_J)
    (hjSlow_bdd : ∃ M_j : ℝ, ∀ ξ ∈ Icc 0 1, |jSlow ξ| ≤ M_j)
    (hρSlow_lip : LipschitzOnWith M ρSlow (Icc 0 1))
    (hmismatch : ∃ x₀ ∈ Icc 0 1, ρSlow x₀ * (1 - ρSlow x₀) ≠ J₀ / k x₀) :
    ∃ c > 0, ∃ ε₀ ∈ Ioo 0 1, ∀ {ε J_ε : ℝ} {ρ_ε : ℝ → ℝ},
      ε ∈ Ioo 0 ε₀ →
      IsRiccatiBVPSol k α β ε J_ε ρ_ε →
      |J_ε - J₀| ≤ C_J * ε →
      c * ε * Real.log (1 / ε) ≤
        Metric.hausdorffDist
          { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 1, p = (J_ε / k x, x, ρ_ε x) }
          ({ p : ℝ × ℝ × ℝ | ∃ s ∈ uIcc ρ₀ (ρSlow 0), p = (J₀ / k 0, 0, s) } ∪
            { p : ℝ × ℝ × ℝ | ∃ ξ ∈ Icc 0 1, p = (jSlow ξ, ξ, ρSlow ξ) }) := by
  have hS_lip : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |ρSlow x - ρSlow y| ≤ (M : ℝ) * |x - y| := by
    intro x hx y hy
    simpa only [Real.dist_eq] using hρSlow_lip.dist_le_mul x hx y hy
  have hS_cont : ContinuousOn ρSlow (Icc 0 1) := hρSlow_lip.continuousOn
  obtain ⟨x₀, hx₀, hneq⟩ := hmismatch
  let res : ℝ → ℝ := fun x ↦ ρSlow x * (1 - ρSlow x) - J₀ / k x
  have hres_cont : ContinuousOn res (Icc 0 1) :=
    (hS_cont.mul (continuousOn_const.sub hS_cont)).sub
      (continuousOn_const.div hk_cont fun x hx ↦ (hk_pos x hx).ne')
  set γ : ℝ := |res x₀| / 2
  have hγ_pos : 0 < γ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hneq)) two_pos
  have hball : ∃ z₀ ∈ Ioo (0 : ℝ) 1, 3 / 2 * γ < |res z₀| := by
    have hγ_lt : 3 / 2 * γ < |res x₀| := by
      have hres_pos : 0 < |res x₀| := abs_pos.mpr (sub_ne_zero.mpr hneq)
      dsimp [γ]; linarith
    rcases eq_or_lt_of_le hx₀.1 with rfl | hx₀_gt
    · have htend : Tendsto res (𝓝[>] 0) (𝓝 (res 0)) :=
        (hres_cont 0 ⟨le_rfl, zero_le_one⟩).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
      have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), 3 / 2 * γ < |res z| :=
        (continuous_abs.continuousAt.tendsto.comp htend).eventually (lt_mem_nhds hγ_lt)
      obtain ⟨z, hz_gt, hz_mem⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
      exact ⟨z, hz_mem, hz_gt⟩
    · rcases eq_or_lt_of_le hx₀.2 with rfl | hx₀_lt
      · have htend : Tendsto res (𝓝[<] 1) (𝓝 (res 1)) :=
          (hres_cont 1 ⟨zero_le_one, le_rfl⟩).mono_left
            (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
        have hev : ∀ᶠ z in 𝓝[<] (1 : ℝ), 3 / 2 * γ < |res z| :=
          (continuous_abs.continuousAt.tendsto.comp htend).eventually (lt_mem_nhds hγ_lt)
        obtain ⟨z, hz_gt, hz_mem⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
        exact ⟨z, hz_mem, hz_gt⟩
      · exact ⟨x₀, ⟨hx₀_gt, hx₀_lt⟩, hγ_lt⟩
  obtain ⟨z₀, hz₀, hz₀_gt⟩ := hball
  have hres_contAt : ContinuousAt (fun x ↦ |res x|) z₀ :=
    continuous_abs.continuousAt.comp ((hres_cont z₀ (Ioo_subset_Icc_self hz₀)).continuousAt
      (Icc_mem_nhds hz₀.1 hz₀.2))
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.continuousAt_iff.mp hres_contAt (γ / 2) (by positivity)
  set r_int : ℝ := min (δ / 2) (min (z₀ / 2) ((1 - z₀) / 2))
  have hr_int_pos : 0 < r_int :=
    lt_min (by positivity) (lt_min (by linarith [hz₀.1]) (by linarith [hz₀.2]))
  set a₁ : ℝ := z₀ - r_int
  set b₁ : ℝ := z₀ + r_int
  have ha₁_pos : 0 < a₁ := by
    have hr1 : r_int ≤ z₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [a₁]; linarith [hz₀.1]
  have hb₁_lt1 : b₁ < 1 := by
    have hr2 : r_int ≤ (1 - z₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp [b₁]; linarith [hz₀.2]
  have ha₁b₁ : a₁ < b₁ := by dsimp [a₁, b₁]; linarith
  have hsub_ab : Icc a₁ b₁ ⊆ Ioo 0 1 := fun x hx ↦ ⟨ha₁_pos.trans_le hx.1, hx.2.trans_lt hb₁_lt1⟩
  have hres_ab : ∀ x ∈ Icc a₁ b₁, γ < |res x| := fun x hx ↦ by
    have hdist : dist x z₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : r_int ≤ δ / 2 := min_le_left _ _
      dsimp [a₁, b₁] at hx
      constructor <;> linarith [hx.1, hx.2]
    have hclose := hδ_prop hdist
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).1]
  set B_S : ℝ := 1 + |ρSlow 0| + (M : ℝ)
  have hB_S_pos : 0 < B_S := by positivity
  set r₀ : ℝ := min (a₁ / 2) (γ / (4 * (1 + 2 * B_S) * ((M : ℝ) + 1)))
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  set D_mvt : ℝ := (M : ℝ) + 2 * ((M : ℝ) + 1) * r₀ / (b₁ - a₁) + C_J / kMin + 1
  have hDmvt_pos : 0 < D_mvt := by positivity
  set ε₀ : ℝ := min (exp (-2)) (min ((r₀ / 2) ^ 2) (γ / (4 * D_mvt)))
  have hε₀_pos : 0 < ε₀ := lt_min (exp_pos _) (lt_min (by positivity) (by positivity))
  have hε₀_lt1 : ε₀ < 1 := (min_le_left _ _).trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨1, one_pos, ε₀, ⟨hε₀_pos, hε₀_lt1⟩, fun {ε J_ε ρ_ε} hε hsol hJ_close ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hεlog_le_r₀ : 1 * ε * Real.log (1 / ε) ≤ r₀ := by
    have hsq : ε ≤ (r₀ / 2) ^ 2 :=
      (hε.2.trans_le (min_le_right _ _)).le.trans (min_le_left _ _)
    have hrt : Real.sqrt ε ≤ r₀ / 2 :=
      (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    linarith [eps_mul_log_inv_le_two_sqrt hε_pos]
  refine hεlog_le_r₀.trans ?_
  by_contra hlt_hd
  push Not at hlt_hd
  have hfin := riccati_corner_hausdorffEDist_ne_top (J₀ := J₀) (ρ₀ := ρ₀) hk_pos hk_ge hkMin hα hβ
    hε_pos hjSlow_bdd hρSlow_lip hsol
  have hclose_ab : ∀ t ∈ Icc a₁ b₁, |ρ_ε t - ρSlow t| < ((M : ℝ) + 1) * r₀ := by
    intro t ht
    have hmem_t : (J_ε / k t, t, ρ_ε t) ∈
        { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 1, p = (J_ε / k x, x, ρ_ε x) } :=
      ⟨t, Ioo_subset_Icc_self (hsub_ab ht), rfl⟩
    obtain ⟨q, hq, hdist⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hmem_t hlt_hd hfin
    rcases hq with ⟨s, -, rfl⟩ | ⟨ξ, hξ, rfl⟩
    · exfalso
      have hxt : |t - 0| < r₀ := by
        rw [← Real.dist_eq]
        exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hdist
      rw [sub_zero, abs_of_nonneg (ha₁_pos.trans_le ht.1).le] at hxt
      linarith [ht.1, min_le_left (a₁ / 2) (γ / (4 * (1 + 2 * B_S) * ((M : ℝ) + 1)))]
    · have htx : |t - ξ| < r₀ := by
        rw [← Real.dist_eq]
        exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hdist
      have hρx : |ρ_ε t - ρSlow ξ| < r₀ := by
        rw [← Real.dist_eq]
        exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hdist
      have hSlip : |ρSlow ξ - ρSlow t| ≤ (M : ℝ) * r₀ := by
        have h1 := hS_lip ξ hξ t (Ioo_subset_Icc_self (hsub_ab ht))
        rw [abs_sub_comm ξ t] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left htx.le (NNReal.coe_nonneg M))
      have htri : |ρ_ε t - ρSlow t| ≤ |ρ_ε t - ρSlow ξ| + |ρSlow ξ - ρSlow t| :=
        abs_sub_le _ _ _
      linarith
  have hρ_cont_ab : ContinuousOn ρ_ε (Icc a₁ b₁) :=
    hsol.continuousOn.mono (hsub_ab.trans Ioo_subset_Icc_self)
  have hρ_deriv_ab : ∀ t ∈ Ioo a₁ b₁, HasDerivAt ρ_ε (derivWithin ρ_ε (Icc 0 1) t) t := by
    intro t ht
    have ht01 : t ∈ Ioo 0 1 := hsub_ab (Ioo_subset_Icc_self ht)
    exact ((hsol.contDiffOn.differentiableOn one_ne_zero t
      (Ioo_subset_Icc_self ht01)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht01.1 ht01.2)
  obtain ⟨ξ, hξ_Ioo, hξ_slope⟩ :=
    exists_hasDerivAt_eq_slope ρ_ε _ ha₁b₁ hρ_cont_ab hρ_deriv_ab
  have hξ_ab : ξ ∈ Icc a₁ b₁ := Ioo_subset_Icc_self hξ_Ioo
  have hξ_01 : ξ ∈ Icc 0 1 := Ioo_subset_Icc_self (hsub_ab hξ_ab)
  have hslope_bd : |derivWithin ρ_ε (Icc 0 1) ξ| ≤
      (M : ℝ) + 2 * ((M : ℝ) + 1) * r₀ / (b₁ - a₁) := by
    have h1 : |ρ_ε b₁ - ρ_ε a₁| ≤
        |ρSlow b₁ - ρSlow a₁| + |ρ_ε b₁ - ρSlow b₁| + |ρ_ε a₁ - ρSlow a₁| := by
      linarith [abs_sub_le (ρ_ε b₁) (ρSlow b₁) (ρ_ε a₁),
        abs_sub_le (ρSlow b₁) (ρSlow a₁) (ρ_ε a₁), abs_sub_comm (ρSlow a₁) (ρ_ε a₁)]
    have h2 : |ρSlow b₁ - ρSlow a₁| ≤ (M : ℝ) * (b₁ - a₁) := by
      have hlip := hS_lip b₁ (Ioo_subset_Icc_self (hsub_ab ⟨ha₁b₁.le, le_rfl⟩))
        a₁ (Ioo_subset_Icc_self (hsub_ab ⟨le_rfl, ha₁b₁.le⟩))
      rwa [abs_of_pos (sub_pos.mpr ha₁b₁)] at hlip
    have hb_close := hclose_ab b₁ ⟨ha₁b₁.le, le_rfl⟩
    have ha_close := hclose_ab a₁ ⟨le_rfl, ha₁b₁.le⟩
    rw [hξ_slope, abs_div, abs_of_pos (sub_pos.mpr ha₁b₁), div_le_iff₀ (sub_pos.mpr ha₁b₁)]
    have h3 : ((M : ℝ) + 2 * ((M : ℝ) + 1) * r₀ / (b₁ - a₁)) * (b₁ - a₁) =
        (M : ℝ) * (b₁ - a₁) + 2 * ((M : ℝ) + 1) * r₀ := by
      field_simp [(sub_pos.mpr ha₁b₁).ne']
    linarith
  have hode_bd : |ρ_ε ξ * (1 - ρ_ε ξ) - J_ε / k ξ| ≤
      ((M : ℝ) + 2 * ((M : ℝ) + 1) * r₀ / (b₁ - a₁)) * ε := by
    rw [← hsol.ode_eq hξ_01, abs_mul, abs_of_pos hε_pos, mul_comm ε]
    exact mul_le_mul_of_nonneg_right hslope_bd hε_pos.le
  have hdiff_quad : |ρ_ε ξ * (1 - ρ_ε ξ) - ρSlow ξ * (1 - ρSlow ξ)| ≤ γ / 4 := by
    have hmem_ξ := hsol.mem_Ioo hk_pos hα hβ hε_pos ξ hξ_01
    have hS_bd : |ρSlow ξ| ≤ B_S := by
      have hlip := hS_lip ξ hξ_01 0 ⟨le_rfl, zero_le_one⟩
      rw [sub_zero, abs_of_nonneg hξ_01.1] at hlip
      have htri := abs_sub_abs_le_abs_sub (ρSlow ξ) (ρSlow 0)
      dsimp [B_S]
      nlinarith [htri, hlip, hξ_01.2, NNReal.coe_nonneg M]
    have hρ_bd : |ρ_ε ξ| ≤ B_S := by
      rw [abs_of_pos hmem_ξ.1]
      dsimp [B_S]
      linarith [hmem_ξ.2, abs_nonneg (ρSlow 0), NNReal.coe_nonneg M]
    have hfac : ρ_ε ξ * (1 - ρ_ε ξ) - ρSlow ξ * (1 - ρSlow ξ) =
        (1 - ρ_ε ξ - ρSlow ξ) * (ρ_ε ξ - ρSlow ξ) := by ring
    have hbd1 : |1 - ρ_ε ξ - ρSlow ξ| ≤ 1 + 2 * B_S := by
      calc |1 - ρ_ε ξ - ρSlow ξ| ≤ |1 - ρ_ε ξ| + |ρSlow ξ| := abs_sub _ _
        _ ≤ (1 + |ρ_ε ξ|) + |ρSlow ξ| := by
            gcongr; simpa only [abs_one] using abs_sub (1 : ℝ) (ρ_ε ξ)
        _ ≤ 1 + 2 * B_S := by linarith
    have hr₀_bd : r₀ ≤ γ / (4 * (1 + 2 * B_S) * ((M : ℝ) + 1)) := min_le_right _ _
    rw [hfac, abs_mul]
    calc |1 - ρ_ε ξ - ρSlow ξ| * |ρ_ε ξ - ρSlow ξ|
      _ ≤ (1 + 2 * B_S) * (((M : ℝ) + 1) * r₀) :=
          mul_le_mul hbd1 (hclose_ab ξ hξ_ab).le (abs_nonneg _) (by positivity)
      _ ≤ (1 + 2 * B_S) * (((M : ℝ) + 1) * (γ / (4 * (1 + 2 * B_S) * ((M : ℝ) + 1)))) := by
          gcongr
      _ = γ / 4 := by
          field_simp [(by positivity : 0 < 1 + 2 * B_S).ne', (by positivity : 0 < (M : ℝ) + 1).ne']
  have hJ_bd : |J_ε / k ξ - J₀ / k ξ| ≤ (C_J / kMin) * ε := by
    have hkξ : kMin ≤ k ξ := hk_ge ξ hξ_01
    have hkξ_pos : 0 < k ξ := hkMin.trans_le hkξ
    have heq : J_ε / k ξ - J₀ / k ξ = (J_ε - J₀) / k ξ := by ring
    rw [heq, abs_div, abs_of_pos hkξ_pos]
    calc |J_ε - J₀| / k ξ ≤ (C_J * ε) / k ξ := div_le_div_of_nonneg_right hJ_close hkξ_pos.le
      _ ≤ (C_J * ε) / kMin := div_le_div_of_nonneg_left (by positivity) hkMin hkξ
      _ = (C_J / kMin) * ε := by ring
  have hres_tri : |res ξ| ≤ |ρSlow ξ * (1 - ρSlow ξ) - ρ_ε ξ * (1 - ρ_ε ξ)| +
      |ρ_ε ξ * (1 - ρ_ε ξ) - J_ε / k ξ| + |J_ε / k ξ - J₀ / k ξ| := by
    have h1 := abs_sub_le (ρSlow ξ * (1 - ρSlow ξ)) (ρ_ε ξ * (1 - ρ_ε ξ)) (J₀ / k ξ)
    have h2 := abs_sub_le (ρ_ε ξ * (1 - ρ_ε ξ)) (J_ε / k ξ) (J₀ / k ξ)
    dsimp [res]; linarith
  have hD_eps : D_mvt * ε ≤ γ / 4 := by
    have hε_le : ε ≤ γ / (4 * D_mvt) :=
      (hε.2.trans_le (min_le_right _ _)).le.trans (min_le_right _ _)
    calc D_mvt * ε ≤ D_mvt * (γ / (4 * D_mvt)) := mul_le_mul_of_nonneg_left hε_le hDmvt_pos.le
      _ = γ / 4 := by field_simp [hDmvt_pos.ne']
  rw [abs_sub_comm (ρSlow ξ * (1 - ρSlow ξ)) (ρ_ε ξ * (1 - ρ_ε ξ))] at hres_tri
  have h_gt_γ := hres_ab ξ hξ_ab
  dsimp [D_mvt] at hD_eps
  linarith

/-- **Lower `c * ε * log(1 / ε)` Hausdorff bound at a nontrivial boundary-layer corner**:
for `ρSlow` `M`-Lipschitz on `[0, 1]`, bounded `jSlow` on `[0, 1]`,
`L = { (J₀ / k 0, 0, s) | s ∈ uIcc ρ₀ (ρSlow 0) }`, and
`S = { (jSlow ξ, ξ, ρSlow ξ) | ξ ∈ [0, 1] }`, if `ρ₀ ≠ ρSlow 0` and `(J_ε, ρ_ε)` solves
`Papers.arxiv_2211_16652.IsRiccatiBVPSol k α β ε J_ε ρ_ε` with `|J_ε - J₀| ≤
  C_J * ε`, `|ρ_ε 0 - ρ₀| ≤ C₀ * ε`,
`k x ≥ kMin > 0` on `[0, 1]`, then there exist `c > 0` and `ε₀ ∈ (0, 1)` such that for every
`ε ∈ (0, ε₀)`:
`c * ε * Real.log (1 / ε) ≤ Metric.hausdorffDist { (J_ε / k x, x, ρ_ε x) | x ∈ [0, 1] } (L ∪ S)`. -/
theorem riccati_corner_hausdorffDist_ge_mul_eps_log {k jSlow ρSlow : ℝ → ℝ}
    {α β C_J C₀ J₀ ρ₀ kMin : ℝ} {M : ℝ≥0}
    (hk_cont : ContinuousOn k (Icc 0 1))
    (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x) (hk_ge : ∀ x ∈ Icc 0 1, kMin ≤ k x)
    (hkMin : 0 < kMin)
    (hα : 0 < α) (hβ : 0 < β) (hC_J : 0 ≤ C_J) (hC₀ : 0 ≤ C₀)
    (hjSlow_bdd : ∃ M_j : ℝ, ∀ ξ ∈ Icc 0 1, |jSlow ξ| ≤ M_j)
    (hρSlow_lip : LipschitzOnWith M ρSlow (Icc 0 1)) (hgap : ρ₀ ≠ ρSlow 0) :
    ∃ c > 0, ∃ ε₀ ∈ Ioo 0 1, ∀ {ε J_ε : ℝ} {ρ_ε : ℝ → ℝ},
      ε ∈ Ioo 0 ε₀ →
      IsRiccatiBVPSol k α β ε J_ε ρ_ε →
      |J_ε - J₀| ≤ C_J * ε →
      |ρ_ε 0 - ρ₀| ≤ C₀ * ε →
      c * ε * Real.log (1 / ε) ≤
        Metric.hausdorffDist
          { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 1, p = (J_ε / k x, x, ρ_ε x) }
          ({ p : ℝ × ℝ × ℝ | ∃ s ∈ uIcc ρ₀ (ρSlow 0), p = (J₀ / k 0, 0, s) } ∪
            { p : ℝ × ℝ × ℝ | ∃ ξ ∈ Icc 0 1, p = (jSlow ξ, ξ, ρSlow ξ) }) := by
  by_cases hmatch : ∀ x ∈ Icc 0 1, ρSlow x * (1 - ρSlow x) = J₀ / k x
  · exact riccati_corner_hausdorffDist_ge_of_match hk_pos hk_ge hkMin hα hβ hC_J hC₀
      hjSlow_bdd hρSlow_lip hgap hmatch
  · push Not at hmatch
    obtain ⟨c, hc, ε₀, hε₀, hbound⟩ :=
      riccati_corner_hausdorffDist_ge_of_mismatch hk_cont hk_pos hk_ge hkMin hα hβ hC_J
        hjSlow_bdd hρSlow_lip hmatch
    exact ⟨c, hc, ε₀, hε₀, fun hε hsol hJ _ ↦ hbound hε hsol hJ⟩

/-- **Impossibility of an `O(ε)` Hausdorff bound at a nontrivial boundary-layer corner**:
immediate corollary of `Papers.arxiv_2211_16652.riccati_corner_hausdorffDist_ge_mul_eps_log`
obtained by letting
`ε → 0⁺`. -/
theorem not_exists_riccati_corner_hausdorffDist_le_mul_eps {k jSlow ρSlow : ℝ → ℝ}
    {α β C_J C₀ J₀ ρ₀ kMin : ℝ} {M : ℝ≥0}
    (hk_cont : ContinuousOn k (Icc 0 1))
    (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x) (hk_ge : ∀ x ∈ Icc 0 1, kMin ≤ k x)
    (hkMin : 0 < kMin)
    (hα : 0 < α) (hβ : 0 < β) (hC_J : 0 ≤ C_J) (hC₀ : 0 ≤ C₀)
    (hjSlow_bdd : ∃ M_j : ℝ, ∀ ξ ∈ Icc 0 1, |jSlow ξ| ≤ M_j)
    (hρSlow_lip : LipschitzOnWith M ρSlow (Icc 0 1)) (hgap : ρ₀ ≠ ρSlow 0)
    (hex : ∀ ε ∈ Ioo 0 1, ∃ J_ε ρ_ε, IsRiccatiBVPSol k α β ε J_ε ρ_ε ∧
      |J_ε - J₀| ≤ C_J * ε ∧ |ρ_ε 0 - ρ₀| ≤ C₀ * ε) :
    ¬ ∃ C > 0, ∃ ε₁ > 0, ∀ ε ∈ Ioo 0 ε₁,
      ∀ J_ε ρ_ε, IsRiccatiBVPSol k α β ε J_ε ρ_ε →
        |J_ε - J₀| ≤ C_J * ε →
        |ρ_ε 0 - ρ₀| ≤ C₀ * ε →
        Metric.hausdorffDist
          { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 1, p = (J_ε / k x, x, ρ_ε x) }
          ({ p : ℝ × ℝ × ℝ | ∃ s ∈ uIcc ρ₀ (ρSlow 0), p = (J₀ / k 0, 0, s) } ∪
            { p : ℝ × ℝ × ℝ | ∃ ξ ∈ Icc 0 1, p = (jSlow ξ, ξ, ρSlow ξ) }) ≤ C * ε := by
  rintro ⟨C, hC_pos, ε₁, hε₁_pos, hbound⟩
  obtain ⟨c, hc_pos, ε₀, hε₀_mem, hlower⟩ :=
    riccati_corner_hausdorffDist_ge_mul_eps_log hk_cont hk_pos hk_ge hkMin
      hα hβ hC_J hC₀ hjSlow_bdd hρSlow_lip hgap
  set ε : ℝ := min (min ε₀ ε₁ / 2) (exp (-((C + 1) / c)))
  have hε_pos : 0 < ε := lt_min (div_pos (lt_min hε₀_mem.1 hε₁_pos) two_pos) (exp_pos _)
  have hε_lt_ε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith [min_le_left ε₀ ε₁, hε₀_mem.1])
  have hε_lt_ε₁ : ε < ε₁ := (min_le_left _ _).trans_lt (by linarith [min_le_right ε₀ ε₁, hε₁_pos])
  have hε_lt_one : ε < 1 := hε_lt_ε₀.trans hε₀_mem.2
  obtain ⟨J_ε, ρ_ε, hsol, hJ_close, hρ_close⟩ := hex ε ⟨hε_pos, hε_lt_one⟩
  have h_up := hbound ε ⟨hε_pos, hε_lt_ε₁⟩ J_ε ρ_ε hsol hJ_close hρ_close
  have h_lo := hlower ⟨hε_pos, hε_lt_ε₀⟩ hsol hJ_close hρ_close
  have hε_le_exp : ε ≤ exp (-((C + 1) / c)) := min_le_right _ _
  have hlog_ge : (C + 1) / c ≤ Real.log (1 / ε) := by
    rw [one_div, Real.log_inv, le_neg]
    calc Real.log ε ≤ Real.log (exp (-((C + 1) / c))) := Real.log_le_log hε_pos hε_le_exp
      _ = -((C + 1) / c) := Real.log_exp _
  have hc_log : C < c * Real.log (1 / ε) := by
    have h1 : C + 1 ≤ c * Real.log (1 / ε) := by
      calc C + 1 = c * ((C + 1) / c) := by field_simp [hc_pos.ne']
        _ ≤ c * Real.log (1 / ε) := mul_le_mul_of_nonneg_left hlog_ge hc_pos.le
    linarith
  have hmul_lt : C * ε < c * ε * Real.log (1 / ε) := by
    calc C * ε < (c * Real.log (1 / ε)) * ε := mul_lt_mul_of_pos_right hc_log hε_pos
      _ = c * ε * Real.log (1 / ε) := by ring
  linarith

end Papers.arxiv_2211_16652

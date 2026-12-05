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

public import Papers.arxiv_2211_16652.RiccatiBVP
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Supercritical Riccati Blow-Up Obstruction and Exponential Boundary-Layer Relaxation

Arctangent Prüfer blow-up obstruction bounding the conserved flux near a bottleneck minimum,
together with `O(ε)` boundary-layer entry and exponential tracking on attracting slow branches.

## Main declarations

- `Papers.arxiv_2211_16652.not_exists_riccati_supercritical_window`
- `Papers.arxiv_2211_16652.IsRiccatiBVPSol.exists_flux_lt_of_window`
- `Papers.arxiv_2211_16652.riccati_attracting_exp_decay`
- `Papers.arxiv_2211_16652.riccati_attracting_entry`
- `Papers.arxiv_2211_16652.riccati_attracting_entry_and_exp_decay`
- `Papers.arxiv_2211_16652.riccati_attracting_uniform_bound_Icc`

## Source correspondence

- Paper: Annalisa Iuorio, Gaspard Jankowiak, Peter Szmolyan, and Marie-Therese Wolfram,
  *Canards in a bottleneck*, `arXiv:2211.16652v1`, Section 2.

## Formalization notes

- None.
-/

@[expose] public section

open Filter Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2211_16652

/-! ### 4. Supercritical Riccati Blow-Up Obstruction -/

/-- **Supercritical Riccati blow-up obstruction**: if `0 < ε`, `0 < r`,
`[xStar - r, xStar + r] ⊆ [0, 1]`, `0 < k x` on `[0, 1]`, and
`1 / 4 + (π * ε / r) ^ 2 ≤ J / k x` everywhere on `[xStar - r, xStar + r]`, then no
`C¹([0, 1])` function `ρ` can satisfy `ε * ρ'(x) = ρ(x) * (1 - ρ(x)) - J / k(x)` across
`[0, 1]`. -/
theorem not_exists_riccati_supercritical_window {k : ℝ → ℝ} {ε r xStar J : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hsub : Icc (xStar - r) (xStar + r) ⊆ Icc 0 1)
    (hk_pos : ∀ x ∈ Icc (xStar - r) (xStar + r), 0 < k x)
    (hsuper : ∀ x ∈ Icc (xStar - r) (xStar + r), 1 / 4 + (Real.pi * ε / r) ^ 2 ≤ J / k x) :
    ¬ ∃ ρ : ℝ → ℝ, ContDiffOn ℝ 1 ρ (Icc 0 1) ∧
      ∀ x ∈ Icc 0 1, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x := by
  rintro ⟨ρ, hρ_cd, hρ_ode⟩
  set A : ℝ := xStar - r
  set B : ℝ := xStar + r
  have hAB : A < B := by dsimp [A, B]; linarith
  let c : ℝ := r / (Real.pi * ε)
  let φ : ℝ → ℝ := fun x ↦ Real.arctan (c * (ρ x - 1 / 2))
  have hφ_cont : ContinuousOn φ (Icc A B) := by
    have hρ_sub : ContinuousOn ρ (Icc A B) := hρ_cd.continuousOn.mono hsub
    exact Real.continuous_arctan.comp_continuousOn
      (continuousOn_const.mul (hρ_sub.sub continuousOn_const))
  have hφ_deriv : ∀ x ∈ Ioo A B,
      HasDerivAt φ (c / (1 + (c * (ρ x - 1 / 2)) ^ 2) * derivWithin ρ (Icc 0 1) x) x := by
    intro x hx
    have hx_01 : x ∈ Ioo 0 1 := by
      have hA_mem : A ∈ Icc 0 1 := hsub ⟨le_rfl, hAB.le⟩
      have hB_mem : B ∈ Icc 0 1 := hsub ⟨hAB.le, le_rfl⟩
      exact ⟨lt_of_le_of_lt hA_mem.1 hx.1, lt_of_lt_of_le hx.2 hB_mem.2⟩
    have hρ_within : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) x) (Icc 0 1) x :=
      (hρ_cd.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx_01)).hasDerivWithinAt
    have hρ_at : HasDerivAt ρ (derivWithin ρ (Icc 0 1) x) x :=
      hρ_within.hasDerivAt (Icc_mem_nhds hx_01.1 hx_01.2)
    have hlin : HasDerivAt (fun y ↦ c * (ρ y - 1 / 2)) (c * derivWithin ρ (Icc 0 1) x) x :=
      ((hρ_at.sub_const (1 / 2 : ℝ)).const_mul c)
    convert hlin.arctan using 1
    ring
  obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope φ _ hAB hφ_cont hφ_deriv
  have hξ_Icc : ξ ∈ Icc (xStar - r) (xStar + r) := Ioo_subset_Icc_self hξ_mem
  have hode_ξ : ε * derivWithin ρ (Icc 0 1) ξ =
      -((ρ ξ - 1 / 2) ^ 2) + (1 / 4 - J / k ξ) := by
    rw [hρ_ode ξ (hsub hξ_Icc)]
    ring
  have hJξ : (Real.pi * ε / r) ^ 2 ≤ J / k ξ - 1 / 4 := by
    linarith [hsuper ξ hξ_Icc]
  have hupper : derivWithin ρ (Icc 0 1) ξ ≤
      -((ρ ξ - 1 / 2) ^ 2 + (Real.pi * ε / r) ^ 2) / ε := by
    have hkξ_pos := hk_pos ξ hξ_Icc
    rw [le_div_iff₀ hε]
    nlinarith [hkξ_pos]
  have hφ'_le : c / (1 + (c * (ρ ξ - 1 / 2)) ^ 2) * derivWithin ρ (Icc 0 1) ξ ≤
      -Real.pi / r := by
    have hden_pos : 0 < 1 + (c * (ρ ξ - 1 / 2)) ^ 2 := by positivity
    have hnum_id : (ρ ξ - 1 / 2) ^ 2 + (Real.pi * ε / r) ^ 2 =
        (Real.pi * ε / r) ^ 2 * (1 + (c * (ρ ξ - 1 / 2)) ^ 2) := by
      dsimp [c]
      field_simp [hr.ne', Real.pi_pos.ne', hε.ne']
      ring
    have hcoef_nonneg : 0 ≤ c / (1 + (c * (ρ ξ - 1 / 2)) ^ 2) := by positivity
    calc c / (1 + (c * (ρ ξ - 1 / 2)) ^ 2) * derivWithin ρ (Icc 0 1) ξ
      _ ≤ c / (1 + (c * (ρ ξ - 1 / 2)) ^ 2) *
            (-((ρ ξ - 1 / 2) ^ 2 + (Real.pi * ε / r) ^ 2) / ε) :=
          mul_le_mul_of_nonneg_left hupper hcoef_nonneg
      _ = c / (1 + (c * (ρ ξ - 1 / 2)) ^ 2) *
            (-((Real.pi * ε / r) ^ 2 * (1 + (c * (ρ ξ - 1 / 2)) ^ 2)) / ε) := by
          rw [hnum_id]
      _ = -(c * (Real.pi * ε / r) ^ 2 / ε) := by
          field_simp [hden_pos.ne', hε.ne']
      _ = -Real.pi / r := by
          dsimp [c]
          field_simp [hr.ne', Real.pi_pos.ne', hε.ne']
  have hdiff_le : φ B - φ A ≤ -2 * Real.pi := by
    have hBA : B - A = 2 * r := by dsimp [A, B]; ring
    have hmul : (φ B - φ A) / (B - A) * (B - A) = φ B - φ A :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hAB.ne')
    calc φ B - φ A
      _ = (φ B - φ A) / (B - A) * (B - A) := hmul.symm
      _ ≤ (-Real.pi / r) * (2 * r) := by
          rw [← hξ_slope, hBA]
          exact mul_le_mul_of_nonneg_right hφ'_le (by linarith)
      _ = -2 * Real.pi := by field_simp [hr.ne']
  have hB_gt : -(Real.pi / 2) < φ B := Real.neg_pi_div_two_lt_arctan _
  have hA_lt : φ A < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  linarith [Real.pi_pos]

/-- Immediate BVP flux bound forced by
`Papers.arxiv_2211_16652.not_exists_riccati_supercritical_window`: if `0 < k x`
on `[xStar - r, xStar + r] ⊆ [0, 1]`, there exists `x ∈ [xStar - r, xStar + r]` with
`J < k x * (1 / 4 + (π * ε / r) ^ 2)`. -/
theorem IsRiccatiBVPSol.exists_flux_lt_of_window {k : ℝ → ℝ} {α β ε J xStar r : ℝ}
    {ρ : ℝ → ℝ} (h : IsRiccatiBVPSol k α β ε J ρ) (hε : 0 < ε) (hr : 0 < r)
    (hsub : Icc (xStar - r) (xStar + r) ⊆ Icc 0 1)
    (hk_pos : ∀ x ∈ Icc (xStar - r) (xStar + r), 0 < k x) :
    ∃ x ∈ Icc (xStar - r) (xStar + r), J < k x * (1 / 4 + (Real.pi * ε / r) ^ 2) := by
  by_contra hnot
  push Not at hnot
  refine not_exists_riccati_supercritical_window hε hr hsub hk_pos (fun x hx ↦ ?_)
    ⟨ρ, h.contDiffOn, fun x hx ↦ h.ode_eq hx⟩
  rw [le_div_iff₀ (hk_pos x hx), mul_comm]
  exact hnot x hx

/-! ### 5. Exponential Boundary-Layer Relaxation and Corner Hausdorff Estimates -/

/-- **Exponential tracking on an attracting slow branch `[x₁, b] ⊆ [0, 1]`**: if `ρSlow` is `C¹`
and satisfies `ρSlow x * (1 - ρSlow x) = J₀ / k x` and `1 / 2 + η ≤ ρSlow x` (`0 < η`) on
`[x₁, b]`, `|ρSlow'(x)| ≤ M_s`, `|J - J₀| ≤ C_J * ε`, `0 < kMin ≤ k x`, and `1 / 2 + η / 2 ≤ ρ x`
throughout `[x₁, b]`, then for all `x ∈ [x₁, b]`,
`|ρ x - ρSlow x| ≤ |ρ x₁ - ρSlow x₁| * exp (-(η * (x - x₁) / ε)) + (M_s + C_J / kMin) / η * ε`. -/
theorem riccati_attracting_exp_decay {k ρSlow : ℝ → ℝ} {x₁ b ε J J₀ η kMin M_s C_J : ℝ}
    {ρ : ℝ → ℝ} (hsub : Icc x₁ b ⊆ Icc 0 1) (hx₁b : x₁ ≤ b) (hε : 0 < ε) (hη : 0 < η)
    (hkMin : 0 < kMin) (hMs : 0 ≤ M_s) (hCJ : 0 ≤ C_J)
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 1))
    (hρ_ode : ∀ x ∈ Icc x₁ b, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x)
    (hρ_low : ∀ x ∈ Icc x₁ b, 1 / 2 + η / 2 ≤ ρ x)
    (hslow_cd : ContDiffOn ℝ 1 ρSlow (Icc x₁ b))
    (hslow_eq : ∀ x ∈ Icc x₁ b, ρSlow x * (1 - ρSlow x) = J₀ / k x)
    (hslow_ge : ∀ x ∈ Icc x₁ b, 1 / 2 + η ≤ ρSlow x)
    (hslow_d : ∀ x ∈ Icc x₁ b, |derivWithin ρSlow (Icc x₁ b) x| ≤ M_s)
    (hk_ge : ∀ x ∈ Icc x₁ b, kMin ≤ k x)
    (hJ_close : |J - J₀| ≤ C_J * ε) :
    ∀ x ∈ Icc x₁ b,
      |ρ x - ρSlow x| ≤
        |ρ x₁ - ρSlow x₁| * exp (-(η * (x - x₁) / ε)) + (M_s + C_J / kMin) / η * ε := by
  intro x hx
  rcases eq_or_lt_of_le hx₁b with rfl | hlt_ab
  · have hxx₁ : x = x₁ := le_antisymm hx.2 hx.1
    rw [hxx₁, sub_self, mul_zero, zero_div, neg_zero, exp_zero, mul_one]
    linarith [show 0 ≤ (M_s + C_J / kMin) / η * ε by positivity]
  have hB_eps : ∀ B > (M_s + C_J / kMin) / η * ε,
      |ρ x - ρSlow x| ≤ |ρ x₁ - ρSlow x₁| * exp (-(η * (x - x₁) / ε)) + B := by
    intro B hB
    have hB_pos : 0 < B := lt_of_le_of_lt (by positivity) hB
    let δ : ℝ → ℝ := fun t ↦ |ρ x₁ - ρSlow x₁| * exp (-(η * (t - x₁) / ε)) + B
    have hδ_cd : ContDiffOn ℝ 1 δ (Icc x₁ b) := by
      refine ((contDiff_const.mul (Real.contDiff_exp.comp ?_)).add contDiff_const).contDiffOn
      exact ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const ε).neg
    have hδ_deriv : ∀ t, HasDerivAt δ
        (-(η / ε) * (|ρ x₁ - ρSlow x₁| * exp (-(η * (t - x₁) / ε)))) t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(η * (s - x₁) / ε)) (-(η / ε)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ η * (s - x₁) / ε) (η / ε) t := by
          simpa using (((hasDerivAt_id t).sub_const x₁).const_mul η).div_const ε
        exact h1.neg
      exact ((hlin.exp.const_mul |ρ x₁ - ρSlow x₁|).add_const B).congr_deriv (by ring)
    have hδ_sub : ∀ t, δ t - B = |ρ x₁ - ρSlow x₁| * exp (-(η * (t - x₁) / ε)) :=
      fun t ↦ by dsimp [δ]; ring
    have herr_le : ∀ t ∈ Icc x₁ b,
        |J - J₀| / k t + ε * |derivWithin ρSlow (Icc x₁ b) t| < η * B := fun t ht ↦ by
      have hkt_ge : kMin ≤ k t := hk_ge t ht
      have hkt_pos : 0 < k t := hkMin.trans_le hkt_ge
      have h1 : |J - J₀| / k t ≤ C_J / kMin * ε := by
        calc |J - J₀| / k t
          _ ≤ (C_J * ε) / k t := div_le_div_of_nonneg_right hJ_close hkt_pos.le
          _ ≤ (C_J * ε) / kMin := div_le_div_of_nonneg_left (by positivity) hkMin hkt_ge
          _ = C_J / kMin * ε := by ring
      have h2 : ε * |derivWithin ρSlow (Icc x₁ b) t| ≤ M_s * ε :=
        (mul_le_mul_of_nonneg_left (hslow_d t ht) hε.le).trans_eq (mul_comm _ _)
      have h3 : (M_s + C_J / kMin) * ε < η * B := by
        calc (M_s + C_J / kMin) * ε
          _ = η * ((M_s + C_J / kMin) / η * ε) := by field_simp [hη.ne']
          _ < η * B := mul_lt_mul_of_pos_left hB hη
      linarith
    have hupper : ρ x - (ρSlow x + δ x) ≤ 0 := by
      refine nonpos_of_right_crossing
        (d := fun t ↦ ρ t - (ρSlow t + δ t))
        (d' := fun t ↦ derivWithin ρ (Icc 0 1) t -
          (derivWithin ρSlow (Icc x₁ b) t - (η / ε) * (δ t - B)))
        ((hρ_cd.continuousOn.mono hsub).sub (hslow_cd.continuousOn.add hδ_cd.continuousOn))
        (by
          dsimp [δ]
          rw [sub_self, mul_zero, zero_div, neg_zero, exp_zero, mul_one]
          linarith [le_abs_self (ρ x₁ - ρSlow x₁), hB_pos])
        (fun t ht ht0 ↦ ?_) x hx
      have ht_ab : t ∈ Icc x₁ b := ⟨ht.1, ht.2.le⟩
      have hρt : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) t) (Icc x₁ b) t :=
        ((hρ_cd.differentiableOn one_ne_zero t (hsub ht_ab)).hasDerivWithinAt).mono hsub
      have hst : HasDerivWithinAt ρSlow (derivWithin ρSlow (Icc x₁ b) t) (Icc x₁ b) t :=
        (hslow_cd.differentiableOn one_ne_zero t ht_ab).hasDerivWithinAt
      have hδt : HasDerivWithinAt δ (-(η / ε) * (δ t - B)) (Icc x₁ b) t := by
        simpa only [hδ_sub t] using (hδ_deriv t).hasDerivWithinAt
      have heq : ρ t = ρSlow t + δ t := sub_eq_zero.mp ht0
      have hδ_pos : 0 < δ t :=
        lt_of_lt_of_le hB_pos (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (exp_pos _).le))
      have hrate : 1 - (ρ t + ρSlow t) ≤ -η := by
        linarith [hρ_low t ht_ab, hslow_ge t ht_ab, hδ_pos]
      have hquad : ρ t * (1 - ρ t) - ρSlow t * (1 - ρSlow t) =
          (1 - (ρ t + ρSlow t)) * δ t := by
        rw [heq]
        ring
      have hquad_le : ρ t * (1 - ρ t) - ρSlow t * (1 - ρSlow t) ≤ -η * δ t := by
        rw [hquad]
        exact mul_le_mul_of_nonneg_right hrate hδ_pos.le
      have hode_diff : ε * (derivWithin ρ (Icc 0 1) t -
          (derivWithin ρSlow (Icc x₁ b) t - (η / ε) * (δ t - B))) < 0 := by
        have herr_t := herr_le t ht_ab
        have hkt_pos : 0 < k t := hkMin.trans_le (hk_ge t ht_ab)
        have hJ_abs : -((J - J₀) / k t) ≤ |J - J₀| / k t := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right (neg_le_abs (J - J₀)) hkt_pos.le
        have hS_abs : -(ε * derivWithin ρSlow (Icc x₁ b) t) ≤
            ε * |derivWithin ρSlow (Icc x₁ b) t| := by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le_abs _) hε.le
        have hε_eq : ε * ((η / ε) * (δ t - B)) = η * (δ t - B) := by
          field_simp [hε.ne']
        have hdiff_eq : ε * derivWithin ρ (Icc 0 1) t =
            ρ t * (1 - ρ t) - ρSlow t * (1 - ρSlow t) - (J - J₀) / k t := by
          rw [hρ_ode t ht_ab, hslow_eq t ht_ab]
          ring
        rw [mul_sub, mul_sub, hdiff_eq, hε_eq]
        linarith
      exact ⟨hρt.sub (hst.add (hδt.congr_deriv (by ring))),
        lt_of_mul_lt_mul_left (by simpa only [mul_zero] using hode_diff) hε.le⟩
    have hlower : (ρSlow x - δ x) - ρ x ≤ 0 := by
      refine nonpos_of_right_crossing
        (d := fun t ↦ (ρSlow t - δ t) - ρ t)
        (d' := fun t ↦ (derivWithin ρSlow (Icc x₁ b) t - -(η / ε) * (δ t - B)) -
          derivWithin ρ (Icc 0 1) t)
        ((hslow_cd.continuousOn.sub hδ_cd.continuousOn).sub (hρ_cd.continuousOn.mono hsub))
        (by
          dsimp [δ]
          rw [sub_self, mul_zero, zero_div, neg_zero, exp_zero, mul_one]
          linarith [neg_le_abs (ρ x₁ - ρSlow x₁), hB_pos]) (fun t ht ht0 ↦ ?_) x hx
      have ht_ab : t ∈ Icc x₁ b := ⟨ht.1, ht.2.le⟩
      have hρt : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) t) (Icc x₁ b) t :=
        ((hρ_cd.differentiableOn one_ne_zero t (hsub ht_ab)).hasDerivWithinAt).mono hsub
      have hst : HasDerivWithinAt ρSlow (derivWithin ρSlow (Icc x₁ b) t) (Icc x₁ b) t :=
        (hslow_cd.differentiableOn one_ne_zero t ht_ab).hasDerivWithinAt
      have hδt : HasDerivWithinAt δ (-(η / ε) * (δ t - B)) (Icc x₁ b) t := by
        simpa only [hδ_sub t] using (hδ_deriv t).hasDerivWithinAt
      have heq : ρ t = ρSlow t - δ t := by linarith [sub_eq_zero.mp ht0]
      have hδ_pos : 0 < δ t :=
        lt_of_lt_of_le hB_pos (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (exp_pos _).le))
      have hrate : 1 - (ρ t + ρSlow t) ≤ -(3 / 2 * η) := by
        linarith [hρ_low t ht_ab, hslow_ge t ht_ab]
      have hquad : ρSlow t * (1 - ρSlow t) - ρ t * (1 - ρ t) =
          (1 - (ρ t + ρSlow t)) * δ t := by
        rw [heq]
        ring
      have hquad_le : ρSlow t * (1 - ρSlow t) - ρ t * (1 - ρ t) ≤ -η * δ t := by
        rw [hquad]
        exact mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      have hode_diff : ε * ((derivWithin ρSlow (Icc x₁ b) t - -(η / ε) * (δ t - B)) -
          derivWithin ρ (Icc 0 1) t) < 0 := by
        have herr_t := herr_le t ht_ab
        have hkt_pos : 0 < k t := hkMin.trans_le (hk_ge t ht_ab)
        have hJ_abs : (J - J₀) / k t ≤ |J - J₀| / k t :=
          div_le_div_of_nonneg_right (le_abs_self _) hkt_pos.le
        have hS_abs : ε * derivWithin ρSlow (Icc x₁ b) t ≤
            ε * |derivWithin ρSlow (Icc x₁ b) t| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
        have hε_eq : ε * (-(η / ε) * (δ t - B)) = -η * (δ t - B) := by
          field_simp [hε.ne']
        have hdiff_eq : ε * derivWithin ρ (Icc 0 1) t =
            ρ t * (1 - ρ t) - ρSlow t * (1 - ρSlow t) - (J - J₀) / k t := by
          rw [hρ_ode t ht_ab, hslow_eq t ht_ab]
          ring
        rw [mul_sub, mul_sub, hdiff_eq, hε_eq]
        linarith
      exact ⟨(hst.sub hδt).sub hρt,
        lt_of_mul_lt_mul_left (by simpa only [mul_zero] using hode_diff) hε.le⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
  have hB := hB_eps ((M_s + C_J / kMin) / η * ε + τ) (by linarith)
  linarith

/-- **Attracting boundary-layer entry in `O(ε)` space**: if `ρ` satisfies the Riccati equation on
`[0, b] ⊆ [0, 1]`, `J / k x ≤ 1 / 4 - η ^ 2` (`0 < η`) on `[0, b]`, and `ρ 0 ≥ ρ_min` with
`1 / 2 - η < ρ_min`, then `ρ` stays `≥ min (1 / 2 + η / 2) ρ_min` across `[0, b]` and satisfies
`1 / 2 + η / 2 ≤ ρ x` for all `x ∈ [C_entry * ε, b]` whenever
`6 / (min (1 / 2 + η / 2) ρ_min - (1 / 2 - η)) ≤ C_entry`. -/
theorem riccati_attracting_entry {k : ℝ → ℝ} {b ε J η ρ_min C_entry : ℝ} {ρ : ℝ → ℝ}
    (hsub : Icc 0 b ⊆ Icc 0 1) (hε : 0 < ε) (hη : 0 < η)
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 1))
    (hρ_ode : ∀ x ∈ Icc 0 b, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x)
    (hJk_sub : ∀ x ∈ Icc 0 b, J / k x ≤ 1 / 4 - η ^ 2)
    (hρ_min : 1 / 2 - η < ρ_min) (hinit : ρ_min ≤ ρ 0)
    (hC_entry : 6 / (min (1 / 2 + η / 2) ρ_min - (1 / 2 - η)) ≤ C_entry) :
    (∀ x ∈ Icc 0 b, min (1 / 2 + η / 2) ρ_min ≤ ρ x) ∧
      ∀ x ∈ Icc (C_entry * ε) b, 1 / 2 + η / 2 ≤ ρ x := by
  set m : ℝ := min (1 / 2 + η / 2) ρ_min
  have hm_gt : 1 / 2 - η < m := lt_min (by linarith) hρ_min
  have hm_le : m ≤ 1 / 2 + η / 2 := min_le_left _ _
  have hm_init : m ≤ ρ 0 := (min_le_right _ _).trans hinit
  have hge_m : ∀ x ∈ Icc 0 b, m ≤ ρ x := by
    intro x hx
    by_contra hlt
    push Not at hlt
    set τ := min ((m - (1 / 2 - η)) / 2) ((m - ρ x) / 2)
    have hτ_pos : 0 < τ := lt_min (by linarith) (by linarith)
    have h_le := riccati_ge_of_strict_subsolution (u := fun _ ↦ m - τ) hsub hε hρ_cd hρ_ode
      contDiffOn_const (by linarith) (fun t ht ↦ ?_) x hx
    · linarith [min_le_right ((m - (1 / 2 - η)) / 2) ((m - ρ x) / 2)]
    · have hb_ge : 0 ≤ b := hx.1.trans hx.2
      rcases eq_or_lt_of_le hb_ge with rfl | hb_pos
      · have h0x_x : x = 0 := le_antisymm hx.2 hx.1
        exfalso
        rw [h0x_x] at hlt
        linarith [hm_init]
      · rw [(hasDerivWithinAt_const t (Icc 0 b) (m - τ)).derivWithin
          ((uniqueDiffOn_Icc hb_pos).uniqueDiffWithinAt ht), mul_zero]
        have hJk := hJk_sub t ht
        have h1 : 1 / 2 - η < m - τ := by
          linarith [min_le_left ((m - (1 / 2 - η)) / 2) ((m - ρ x) / 2)]
        have h2 : m - τ < 1 / 2 + η := by linarith
        have hfac : (m - τ) * (1 - (m - τ)) - (1 / 4 - η ^ 2) =
            (m - τ - (1 / 2 - η)) * (1 / 2 + η - (m - τ)) := by ring
        have hpos_prod : 0 < (m - τ) * (1 - (m - τ)) - (1 / 4 - η ^ 2) := by
          rw [hfac]
          exact mul_pos (by linarith) (by linarith)
        linarith
  set s : ℝ := (m - (1 / 2 - η)) * (η / 2)
  have hs_pos : 0 < s := mul_pos (by linarith) (by positivity)
  have hC_gt : (3 * η) / s ≤ C_entry := by
    have heq : (3 * η) / s = 6 / (m - (1 / 2 - η)) := by
      dsimp [s]
      field_simp [hη.ne']
      ring
    exact heq ▸ hC_entry
  have hC_pos : 0 < C_entry := lt_of_lt_of_le (by positivity) hC_gt
  refine ⟨hge_m, fun x hx ↦ ?_⟩
  have hx₀_le_b : C_entry * ε ≤ b := hx.1.trans hx.2
  set gap : ℝ := 1 / 2 + η / 2 - m
  have hgap_nn : 0 ≤ gap := by dsimp [gap]; linarith [hm_le]
  set t₁ : ℝ := 2 * gap / s * ε
  have ht₁_nn : 0 ≤ t₁ := by positivity
  have ht₁_lt : t₁ < C_entry * ε := by
    have hgap_lt : 2 * gap < 3 * η := by
      have h1 : 1 / 2 - η < m := hm_gt
      have h2 : gap = 1 / 2 + η / 2 - m := rfl
      linarith
    have hdiv : 2 * gap / s < C_entry := (div_lt_div_of_pos_right hgap_lt hs_pos).trans_le hC_gt
    dsimp [t₁]
    exact mul_lt_mul_of_pos_right hdiv hε
  have hlin_at : 1 / 2 + η / 2 ≤ ρ t₁ := by
    rcases eq_or_lt_of_le ht₁_nn with ht₁0 | ht₁_pos
    · have hm_eq : m = 1 / 2 + η / 2 := by
        have h0 : 2 * gap / s * ε = 0 := ht₁0.symm
        rcases mul_eq_zero.mp h0 with hq | hε0
        · have : 2 * gap = 0 := (div_eq_zero_iff.mp hq).resolve_right hs_pos.ne'
          dsimp [gap] at this
          linarith
        · linarith
      have ht₁_zero : t₁ = 0 := ht₁0.symm
      rw [ht₁_zero]
      linarith
    · have hu_cd : ContDiffOn ℝ 1 (fun t : ℝ ↦ m + (s / (2 * ε)) * t) (Icc 0 t₁) :=
        (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
      have hsub_0t₁ : Icc 0 t₁ ⊆ Icc 0 1 :=
        (Icc_subset_Icc_right (ht₁_lt.le.trans hx₀_le_b)).trans hsub
      have hode_0t₁ : ∀ t ∈ Icc 0 t₁,
          ε * derivWithin ρ (Icc 0 1) t = ρ t * (1 - ρ t) - J / k t :=
        fun t ht ↦ hρ_ode t ⟨ht.1, ht.2.trans (ht₁_lt.le.trans hx₀_le_b)⟩
      have h_comp := riccati_ge_of_strict_subsolution (u := fun t ↦ m + (s / (2 * ε)) * t)
        hsub_0t₁ hε hρ_cd hode_0t₁ hu_cd (by simp [hm_init]) (fun t ht ↦ ?_) t₁ ⟨ht₁_nn, le_rfl⟩
      · have hut₁ : m + (s / (2 * ε)) * t₁ = 1 / 2 + η / 2 := by
          dsimp [t₁, gap]
          field_simp [hs_pos.ne', hε.ne']
          ring
        linarith
      · have hd_at : HasDerivAt (fun r : ℝ ↦ m + (s / (2 * ε)) * r) (s / (2 * ε)) t := by
          simpa using ((hasDerivAt_id t).const_mul (s / (2 * ε))).const_add m
        rw [hd_at.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc ht₁_pos).uniqueDiffWithinAt ht)]
        have hεd : ε * (s / (2 * ε)) = s / 2 := by field_simp [hε.ne']
        rw [hεd]
        set y : ℝ := m + (s / (2 * ε)) * t
        have hy_ge : m ≤ y := by
          have hnn : 0 ≤ (s / (2 * ε)) * t := mul_nonneg (by positivity) ht.1
          dsimp [y]; linarith
        have hy_le : y ≤ 1 / 2 + η / 2 := by
          have hle : (s / (2 * ε)) * t ≤ (s / (2 * ε)) * t₁ :=
            mul_le_mul_of_nonneg_left ht.2 (by positivity)
          have ht₁_val : (s / (2 * ε)) * t₁ = 1 / 2 + η / 2 - m := by
            dsimp [t₁, gap]; field_simp [hs_pos.ne', hε.ne']
          dsimp [y]; linarith
        have hfac : y * (1 - y) - (1 / 4 - η ^ 2) =
            (y - (1 / 2 - η)) * (1 / 2 + η - y) := by ring
        have hprod_ge : s ≤ y * (1 - y) - (1 / 4 - η ^ 2) := by
          rw [hfac]
          exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
        have hJk := hJk_sub t ⟨ht.1, ht.2.trans (ht₁_lt.le.trans hx₀_le_b)⟩
        linarith
  by_contra hlt_x
  push Not at hlt_x
  set τ := min (η / 2) ((1 / 2 + η / 2 - ρ x) / 2)
  have hτ_pos : 0 < τ := lt_min (by positivity) (by linarith)
  have hx_ge_t₁ : t₁ ≤ x := ht₁_lt.le.trans hx.1
  have hsub_t₁b : Icc t₁ b ⊆ Icc 0 1 := (Icc_subset_Icc_left ht₁_nn).trans hsub
  have hode_t₁b : ∀ t ∈ Icc t₁ b,
      ε * derivWithin ρ (Icc 0 1) t = ρ t * (1 - ρ t) - J / k t :=
    fun t ht ↦ hρ_ode t ⟨ht₁_nn.trans ht.1, ht.2⟩
  have ht₁b_lt : t₁ < b := ht₁_lt.trans_le hx₀_le_b
  have h_comp := riccati_ge_of_strict_subsolution (u := fun _ ↦ 1 / 2 + η / 2 - τ)
    hsub_t₁b hε hρ_cd hode_t₁b contDiffOn_const (by linarith) (fun t ht ↦ ?_)
    x ⟨hx_ge_t₁, hx.2⟩
  · linarith [min_le_right (η / 2) ((1 / 2 + η / 2 - ρ x) / 2)]
  · rw [(hasDerivWithinAt_const t (Icc t₁ b) (1 / 2 + η / 2 - τ)).derivWithin
      ((uniqueDiffOn_Icc ht₁b_lt).uniqueDiffWithinAt ht), mul_zero]
    have hJk := hJk_sub t ⟨ht₁_nn.trans ht.1, ht.2⟩
    have hτ_le : τ ≤ η / 2 := min_le_left _ _
    have hfac : (1 / 2 + η / 2 - τ) * (1 - (1 / 2 + η / 2 - τ)) - (1 / 4 - η ^ 2) =
        ((1 / 2 + η / 2 - τ) - (1 / 2 - η)) * (1 / 2 + η - (1 / 2 + η / 2 - τ)) := by ring
    have hpos_prod : 0 < (1 / 2 + η / 2 - τ) * (1 - (1 / 2 + η / 2 - τ)) - (1 / 4 - η ^ 2) := by
      rw [hfac]
      exact mul_pos (by linarith) (by linarith)
    linarith

/-- **Combined entry and exponential relaxation toward an attracting slow curve on `[0, b]`**:
yields `C_entry > 0` and `B_slow ≥ 0` (independent of `ε`) such that whenever
`C_entry * ε ≤ b`, `1 / 2 + η / 2 ≤ ρ x` on `[C_entry * ε, b]` and
`|ρ x - ρSlow x| ≤ |ρ (C_entry * ε) - ρSlow (C_entry * ε)| * exp (-η * (x - C_entry * ε) / ε) +
  B_slow * ε`
for all `x ∈ [C_entry * ε, b]`. -/
theorem riccati_attracting_entry_and_exp_decay {k ρSlow : ℝ → ℝ}
    {b η kMin M_s C_J ρ_min J₀ : ℝ}
    (hsub : Icc 0 b ⊆ Icc 0 1) (hη : 0 < η) (hkMin : 0 < kMin) (hMs : 0 ≤ M_s) (hCJ : 0 ≤ C_J)
    (hρ_min : 1 / 2 - η < ρ_min)
    (hslow_cd : ContDiffOn ℝ 1 ρSlow (Icc 0 b))
    (hslow_eq : ∀ x ∈ Icc 0 b, ρSlow x * (1 - ρSlow x) = J₀ / k x)
    (hslow_ge : ∀ x ∈ Icc 0 b, 1 / 2 + η ≤ ρSlow x)
    (hslow_d : ∀ x ∈ Icc 0 b, |derivWithin ρSlow (Icc 0 b) x| ≤ M_s)
    (hk_ge : ∀ x ∈ Icc 0 b, kMin ≤ k x) :
    ∃ C_entry > 0, ∃ B_slow ≥ 0, ∀ {ε J : ℝ} {ρ : ℝ → ℝ},
      0 < ε →
      ContDiffOn ℝ 1 ρ (Icc 0 1) →
      (∀ x ∈ Icc 0 b, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x) →
      (∀ x ∈ Icc 0 b, J / k x ≤ 1 / 4 - η ^ 2) →
      ρ_min ≤ ρ 0 →
      |J - J₀| ≤ C_J * ε →
      (∀ x ∈ Icc 0 b, min (1 / 2 + η / 2) ρ_min ≤ ρ x) ∧
        (C_entry * ε ≤ b → ∀ x ∈ Icc (C_entry * ε) b,
          1 / 2 + η / 2 ≤ ρ x ∧
            |ρ x - ρSlow x| ≤
              |ρ (C_entry * ε) - ρSlow (C_entry * ε)| *
                exp (-(η * (x - C_entry * ε) / ε)) + B_slow * ε) := by
  set C_entry : ℝ := 6 / (min (1 / 2 + η / 2) ρ_min - (1 / 2 - η))
  have hm_gt : 1 / 2 - η < min (1 / 2 + η / 2) ρ_min := lt_min (by linarith) hρ_min
  have hC_pos : 0 < C_entry := div_pos (by norm_num) (by linarith)
  set B_slow : ℝ := (M_s + C_J / kMin) / η
  have hB_nn : 0 ≤ B_slow := by positivity
  refine ⟨C_entry, hC_pos, B_slow, hB_nn, fun {ε J ρ} hε hρ_cd hρ_ode hJk_sub hinit hJ_close ↦ ?_⟩
  obtain ⟨hge_m, hentry⟩ :=
    riccati_attracting_entry hsub hε hη hρ_cd hρ_ode hJk_sub hρ_min hinit le_rfl
  refine ⟨hge_m, fun hx₁b x hx ↦ ⟨hentry x hx, ?_⟩⟩
  set x₁ : ℝ := C_entry * ε
  have hx₁_nn : 0 ≤ x₁ := (mul_pos hC_pos hε).le
  rcases eq_or_lt_of_le hx₁b with hEq | hx₁_lt
  · have hxx₁ : x = x₁ := le_antisymm (hEq ▸ hx.2) hx.1
    rw [hxx₁, sub_self, mul_zero, zero_div, neg_zero, exp_zero, mul_one]
    linarith [mul_nonneg hB_nn hε.le]
  · have hsub_x₁b : Icc x₁ b ⊆ Icc 0 1 := (Icc_subset_Icc_left hx₁_nn).trans hsub
    have hslow_cd' : ContDiffOn ℝ 1 ρSlow (Icc x₁ b) :=
      hslow_cd.mono (Icc_subset_Icc_left hx₁_nn)
    have hslow_d' : ∀ t ∈ Icc x₁ b, |derivWithin ρSlow (Icc x₁ b) t| ≤ M_s := fun t ht ↦ by
      have ht0b : t ∈ Icc 0 b := ⟨hx₁_nn.trans ht.1, ht.2⟩
      have hd0 := (hslow_cd.differentiableOn one_ne_zero t ht0b).hasDerivWithinAt
      have hd1 := hd0.mono (Icc_subset_Icc_left hx₁_nn)
      have heq_d : derivWithin ρSlow (Icc x₁ b) t = derivWithin ρSlow (Icc 0 b) t :=
        hd1.derivWithin ((uniqueDiffOn_Icc hx₁_lt).uniqueDiffWithinAt ht)
      rw [heq_d]
      exact hslow_d t ht0b
    exact riccati_attracting_exp_decay hsub_x₁b hx₁b hε hη hkMin hMs hCJ hρ_cd
      (fun t ht ↦ hρ_ode t ⟨hx₁_nn.trans ht.1, ht.2⟩) hentry hslow_cd'
      (fun t ht ↦ hslow_eq t ⟨hx₁_nn.trans ht.1, ht.2⟩)
      (fun t ht ↦ hslow_ge t ⟨hx₁_nn.trans ht.1, ht.2⟩) hslow_d'
      (fun t ht ↦ hk_ge t ⟨hx₁_nn.trans ht.1, ht.2⟩) hJ_close x hx

/-- **Uniform `O(ε)` pointwise closeness away from the entrance boundary layer**: under the
hypotheses of `Papers.arxiv_2211_16652.riccati_attracting_entry_and_exp_decay`,
  for any fixed `δ ∈ (0, b]`, if
`0 ≤ ρ x ≤ 1` on `[0, b]` (automatic for BVP solutions), then there exist `C > 0` and `ε₀ > 0`
such that `|ρ x - ρSlow x| ≤ C * ε` uniformly for all `x ∈ [δ, b]` and `ε ∈ (0, ε₀)`. -/
theorem riccati_attracting_uniform_bound_Icc {k ρSlow : ℝ → ℝ}
    {b δ η kMin M_s C_J ρ_min J₀ : ℝ}
    (hsub : Icc 0 b ⊆ Icc 0 1) (hδ : 0 < δ) (hδb : δ ≤ b) (hη : 0 < η) (hkMin : 0 < kMin)
    (hMs : 0 ≤ M_s) (hCJ : 0 ≤ C_J) (hρ_min : 1 / 2 - η < ρ_min)
    (hslow_cd : ContDiffOn ℝ 1 ρSlow (Icc 0 b))
    (hslow_eq : ∀ x ∈ Icc 0 b, ρSlow x * (1 - ρSlow x) = J₀ / k x)
    (hslow_ge : ∀ x ∈ Icc 0 b, 1 / 2 + η ≤ ρSlow x)
    (hslow_le : ∀ x ∈ Icc 0 b, ρSlow x ≤ 1)
    (hslow_d : ∀ x ∈ Icc 0 b, |derivWithin ρSlow (Icc 0 b) x| ≤ M_s)
    (hk_ge : ∀ x ∈ Icc 0 b, kMin ≤ k x) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ {ε J : ℝ} {ρ : ℝ → ℝ},
      ε ∈ Ioo 0 ε₀ →
      ContDiffOn ℝ 1 ρ (Icc 0 1) →
      (∀ x ∈ Icc 0 b, ρ x ∈ Icc 0 1) →
      (∀ x ∈ Icc 0 b, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x) →
      (∀ x ∈ Icc 0 b, J / k x ≤ 1 / 4 - η ^ 2) →
      ρ_min ≤ ρ 0 →
      |J - J₀| ≤ C_J * ε →
      ∀ x ∈ Icc δ b, |ρ x - ρSlow x| ≤ C * ε := by
  obtain ⟨C_entry, hC_pos, B_slow, hB_nn, hdecay⟩ :=
    riccati_attracting_entry_and_exp_decay hsub hη hkMin hMs hCJ hρ_min
      hslow_cd hslow_eq hslow_ge hslow_d hk_ge
  set ε₀ : ℝ := δ / (2 * C_entry)
  have hε₀_pos : 0 < ε₀ := div_pos hδ (by positivity)
  set C : ℝ := B_slow + 2 / (η * δ) + 1
  have hC_bound_pos : 0 < C := by positivity
  refine ⟨C, hC_bound_pos, ε₀, hε₀_pos,
    fun {ε J ρ} hε hρ_cd hρ_01 hρ_ode hJk_sub hinit hJ_close x hx ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hx₁_le_half : C_entry * ε ≤ δ / 2 := by
    have : C_entry * ε < C_entry * ε₀ := mul_lt_mul_of_pos_left hε.2 hC_pos
    have hEq : C_entry * ε₀ = δ / 2 := by dsimp [ε₀]; field_simp [hC_pos.ne']
    linarith
  have hx₁_le_b : C_entry * ε ≤ b := hx₁_le_half.trans (by linarith)
  have hx_mem : x ∈ Icc (C_entry * ε) b := ⟨hx₁_le_half.trans (by linarith [hx.1]), hx.2⟩
  have hpt := (hdecay hε_pos hρ_cd hρ_ode hJk_sub hinit hJ_close).2 hx₁_le_b x hx_mem
  have hx₁_mem : C_entry * ε ∈ Icc 0 b := ⟨(mul_pos hC_pos hε_pos).le, hx₁_le_b⟩
  have hdiff_le1 : |ρ (C_entry * ε) - ρSlow (C_entry * ε)| ≤ 1 := by
    have h1 := hρ_01 (C_entry * ε) hx₁_mem
    have h2 : ρSlow (C_entry * ε) ∈ Icc 0 1 :=
      ⟨by linarith [hslow_ge _ hx₁_mem], hslow_le _ hx₁_mem⟩
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hgap_x : δ / 2 ≤ x - C_entry * ε := by linarith [hx.1, hx₁_le_half]
  have hexp_le : exp (-(η * (x - C_entry * ε) / ε)) ≤ 2 / (η * δ) * ε := by
    have hu_pos : 0 < η * (x - C_entry * ε) / ε :=
      div_pos (mul_pos hη (by linarith)) hε_pos
    have h_ebound : exp (-(η * (x - C_entry * ε) / ε)) ≤ ε / (η * (x - C_entry * ε)) := by
      have h1 : η * (x - C_entry * ε) / ε + 1 ≤ exp (η * (x - C_entry * ε) / ε) := by
        linarith [add_one_le_exp (η * (x - C_entry * ε) / ε)]
      have hexp_inv : exp (-(η * (x - C_entry * ε) / ε)) = (exp (η * (x - C_entry * ε) / ε))⁻¹ :=
        exp_neg _
      rw [hexp_inv]
      calc (exp (η * (x - C_entry * ε) / ε))⁻¹
        _ ≤ (η * (x - C_entry * ε) / ε)⁻¹ := inv_anti₀ hu_pos (by linarith)
        _ = ε / (η * (x - C_entry * ε)) := by field_simp
    calc exp (-(η * (x - C_entry * ε) / ε))
      _ ≤ ε / (η * (x - C_entry * ε)) := h_ebound
      _ ≤ ε / (η * (δ / 2)) :=
          div_le_div_of_nonneg_left hε_pos.le (by positivity) (mul_le_mul_of_nonneg_left hgap_x
            hη.le)
      _ = 2 / (η * δ) * ε := by ring
  calc |ρ x - ρSlow x|
    _ ≤ |ρ (C_entry * ε) - ρSlow (C_entry * ε)| * exp (-(η * (x - C_entry * ε) / ε)) + B_slow * ε :=
        hpt.2
    _ ≤ 1 * (2 / (η * δ) * ε) + B_slow * ε :=
        add_le_add_left (mul_le_mul hdiff_le1 hexp_le (exp_pos _).le zero_le_one) _
    _ ≤ C * ε := by
        dsimp [C]
        nlinarith [hε_pos]

theorem lipschitz_of_derivWithin_Icc {f : ℝ → ℝ} {b M : ℝ}
    (hf_cd : ContDiffOn ℝ 1 f (Icc 0 b))
    (hf_d : ∀ x ∈ Icc 0 b, |derivWithin f (Icc 0 b) x| ≤ M) :
    ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, |f x - f y| ≤ M * |x - y| := by
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hcont := hf_cd.continuousOn.mono (Icc_subset_Icc hx.1 hy.2)
    have hderiv : ∀ t ∈ Ioo x y, HasDerivAt f (derivWithin f (Icc 0 b) t) t := by
      intro t ht
      have ht0b : t ∈ Icc 0 b := ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩
      have ht_int : t ∈ Ioo 0 b := ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩
      exact ((hf_cd.differentiableOn one_ne_zero t ht0b).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht_int.1 ht_int.2)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ hxy hcont hderiv
    have hξ0b : ξ ∈ Icc 0 b := ⟨hx.1.trans hξ.1.le, hξ.2.le.trans hy.2⟩
    have hdiff : f y - f x = derivWithin f (Icc 0 b) ξ * (y - x) := by
      rw [hslope]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')).symm
    rw [abs_sub_comm x y, abs_sub_comm (f x) (f y), hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right (hf_d ξ hξ0b) (abs_nonneg _)
  · simp only [sub_self, abs_zero, mul_zero, le_refl]
  · have hcont := hf_cd.continuousOn.mono (Icc_subset_Icc hy.1 hx.2)
    have hderiv : ∀ t ∈ Ioo y x, HasDerivAt f (derivWithin f (Icc 0 b) t) t := by
      intro t ht
      have ht0b : t ∈ Icc 0 b := ⟨hy.1.trans ht.1.le, ht.2.le.trans hx.2⟩
      have ht_int : t ∈ Ioo 0 b := ⟨lt_of_le_of_lt hy.1 ht.1, lt_of_lt_of_le ht.2 hx.2⟩
      exact ((hf_cd.differentiableOn one_ne_zero t ht0b).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht_int.1 ht_int.2)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ hyx hcont hderiv
    have hξ0b : ξ ∈ Icc 0 b := ⟨hy.1.trans hξ.1.le, hξ.2.le.trans hx.2⟩
    have hdiff : f x - f y = derivWithin f (Icc 0 b) ξ * (x - y) := by
      rw [hslope]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hyx.ne')).symm
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right (hf_d ξ hξ0b) (abs_nonneg _)


end Papers.arxiv_2211_16652

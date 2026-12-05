module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Xi Geng, "On the lack
   of Gaussian tail for rough line integrals along fractional Brownian paths", arXiv:2206.12161,
   https://arxiv.org/abs/2206.12161, DOI: https://doi.org/10.1007/s00440-023-01242-4. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2206_12161.JGrowth
public import Papers.arxiv_2206_12161.SobolevGrowth

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tubular Localization of `J(x)` and Counterexample for Unanchored Continuity

This module completes Section 3.2 of Boedihardjo–Geng (arXiv:2206.12161) by establishing:

1. **Lemma `lem:Local`** (`sobolevTriFunctional_localisation`): for parameters `δ, ε, σ, β`
   satisfying `\label{eq:GamBet}`, there exist `C > 0` and `lam₀ ≥ 1` such that for all
   `lam ≥ lam₀` and all continuous paths `x` on `[0, 1]` with `x 0 = 0`,
   `‖x - lam • h_α‖_{H - δ} ≤ lam^(-ε) → C * lam ^ ((1 - 2H) / α) < J(x)`.
2. **Existence of valid localization parameters** (`exists_localisation_params`): for any
   `H ∈ (1/4, 1/2)` and `α ∈ (H + 1/2, 1)`, there exist `δ, ε, σ, β` simultaneously satisfying
   all constraints of Lemma `lem:Local` together with `δ < H` and `ε / δ < 2`.
3. **Counterexample to unanchored Lemma `lem:CtyEstJ`**
   (`sobolevTriFunctional_counterexample_unanchored`): for `φ = Real.sin`,
   `v(t) = (π / 4) * t`, and `u(t) = v(t) + π / 2`, one has `‖u - v‖_{H - δ} = 0 ≤ 1` while
   `J(u) ≠ J(v)`, confirming that the zero-anchor condition `u 0 = v 0` is essential in
   Lemma `lem:CtyEstJ`.

## Main declarations

* `sobolevTriFunctional_localisation`, `exists_localisation_params`
* `sobolevTriFunctional_counterexample_unanchored`

## Source correspondence

Corresponds to `main.tex`:
* `\label{lem:Local}`, `\label{eq:GamBet}`, `\label{eq:Local}`, `\label{eq:JLower1}`:
  `sobolevTriFunctional_localisation`, `exists_localisation_params`.
* Lemma 3.17 (unanchored counterexample):
  `sobolevTriFunctional_counterexample_unanchored`.

## Formalization notes

See `Papers/arxiv-2206.12161/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2206_12161

/-! ### Lemma `lem:Local`: tubular localization and parameter existence -/

section Localisation

/-- **Lemma `lem:Local`**: let `H ∈ (1/4, 1/2)`, `α ∈ (H + 1/2, 1)`, and let parameters
`δ, ε, σ, β` satisfy `\label{eq:GamBet}`:
* `0 < δ < 2H - 1/2`,
* `0 < ε < 1`,
* `max ((1 + δ - 3H) / α) 0 < σ < (1 - 2H) / α`,
* `(1 - 2H) / (2α) < β < (1 - 2H) / ((2 - ε) α)`.
For any `φ` of class `C²` with bounded values and derivatives (`|φ| ≤ M₀`, `|φ'| ≤ M₁`,
`|φ''| ≤ M₂`) satisfying `\label{eq:NonDegPhi}`, there exist `C > 0` and `lam₀ ≥ 1` such that for
all `lam ≥ lam₀` and all continuous paths `x` on `[0, 1]` with `x 0 = 0`,
`‖x - lam • h_α‖_{H - δ} ≤ lam^(-ε) → C * lam^((1 - 2H) / α) < J(x)`. -/
theorem sobolevTriFunctional_localisation {H α δ ε σ β M₀ M₁ M₂ r η : ℝ}
    (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    (hα0 : H + 1 / 2 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 2 * H - 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hσ_low : max ((1 + δ - 3 * H) / α) 0 < σ) (hσ_high : σ < (1 - 2 * H) / α)
    (hβ_low : (1 - 2 * H) / (2 * α) < β) (hβ_high : β < (1 - 2 * H) / ((2 - ε) * α))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₀ : ∀ y : ℝ, |φ y| ≤ M₀) (hM₁ : ∀ y : ℝ, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y : ℝ, |deriv (deriv φ) y| ≤ M₂)
    (hr : 0 < r) (hη : 0 < η)
    (hnondeg : ∀ x : ℝ, ∃ y ∈ Icc x (x + r), η ≤ |deriv φ y|) :
    ∃ C > 0, ∃ lam₀ : ℝ, 1 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam → ∀ x : ℝ → ℝ,
      ContinuousOn x (Icc (0 : ℝ) 1) → x 0 = 0 →
      HasFiniteHolder01 (H - δ) (fun t ↦ x t - lam * weierstrassPath α t) →
      holderSeminorm01 (H - δ) (fun t ↦ x t - lam * weierstrassPath α t) ≤ lam ^ (-ε) →
      C * lam ^ ((1 - 2 * H) / α) < sobolevTriFunctional H φ x := by
  have hα_pos : 0 < α := by linarith
  have h12H : 0 < 1 - 2 * H := by linarith
  have hσ_lt1 : σ < 1 := lt_trans hσ_high (by rw [div_lt_one hα_pos]; linarith)
  have h2ε : 0 < 2 - ε := by linarith
  have hβ_lt1 : β < 1 := by
    refine lt_trans hβ_high ?_
    rw [div_lt_one (mul_pos h2ε hα_pos)]
    nlinarith
  obtain ⟨C₁, hC₁_pos, lam₁, _, hgrowth⟩ :=
    sobolevTriFunctional_weierstrass_growth_large hH0 hH1 hα0 hα1 hφ hM₁ hM₂ hr hη hnondeg
  obtain ⟨C₂, hC₂_pos, hcty⟩ :=
    sobolevTriFunctional_continuity_est hH1 hα0 hα1 hδ0 hδ1 hσ_low hσ_lt1 hβ_low hβ_lt1
      hφ hM₀ hM₁ hM₂
  have hwh_hol := hasFiniteHolder01_weierstrassPath hα_pos hα1
  set N_h : ℝ := holderSeminorm01 α (weierstrassPath α)
  have hN_h_nn : 0 ≤ N_h := holderSeminorm01_nonneg _ _
  have hwh_cont : ContinuousOn (weierstrassPath α) (Icc (0 : ℝ) 1) :=
    (continuous_weierstrassPath hα_pos hα1).continuousOn
  set p_top : ℝ := (1 - 2 * H) / α
  set p_beta : ℝ := (2 - ε) * β
  have hp_top_pos : 0 < p_top := by positivity
  have hp_σ_lt : σ < p_top := hσ_high
  have hp_β_lt : p_beta < p_top := by
    dsimp only [p_beta, p_top]
    have h2ε : 0 < 2 - ε := by linarith
    have h1 := (lt_div_iff₀ (mul_pos h2ε hα_pos)).mp hβ_high
    rw [lt_div_iff₀ hα_pos]
    linarith
  set E_bound : ℝ := C₂ * (1 + N_h ^ σ + N_h ^ (2 * β))
  have hE_pos : 0 < E_bound := by
    have h1 : 0 ≤ N_h ^ σ := Real.rpow_nonneg hN_h_nn _
    have h2 : 0 ≤ N_h ^ (2 * β) := Real.rpow_nonneg hN_h_nn _
    positivity
  have hlim0 : Tendsto (fun lam : ℝ ↦
      E_bound * (lam ^ (-p_top) + lam ^ (σ - p_top) + lam ^ (p_beta - p_top))) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun lam : ℝ ↦ lam ^ (-p_top)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hp_top_pos
    have ht2 : Tendsto (fun lam : ℝ ↦ lam ^ (σ - p_top)) atTop (𝓝 0) := by
      have : 0 < p_top - σ := sub_pos.mpr hp_σ_lt
      simpa only [neg_sub] using tendsto_rpow_neg_atTop this
    have ht3 : Tendsto (fun lam : ℝ ↦ lam ^ (p_beta - p_top)) atTop (𝓝 0) := by
      have : 0 < p_top - p_beta := sub_pos.mpr hp_β_lt
      simpa only [neg_sub] using tendsto_rpow_neg_atTop this
    have hsum := ((ht1.add ht2).add ht3).const_mul E_bound
    simpa only [add_zero, mul_zero] using hsum
  obtain ⟨lam₂, hlam₂⟩ :=
    (hlim0.eventually (gt_mem_nhds (by positivity : 0 < C₁ / 2))).exists_forall_of_atTop
  set lam₀ : ℝ := max 1 (max lam₁ lam₂)
  refine ⟨C₁ / 4, by positivity, lam₀, le_max_left _ _,
    fun lam hlam x hx_cont hx0 huv_hol huv_le ↦ ?_⟩
  have hlam_ge1 : 1 ≤ lam := le_trans (le_max_left _ _) hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
  have hlam_ge_lam₁ : lam₁ ≤ lam := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlam
  have hlam_ge_lam₂ : lam₂ ≤ lam := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlam
  have huv_le1 : holderSeminorm01 (H - δ) (fun t ↦ x t - lam * weierstrassPath α t) ≤ 1 :=
    huv_le.trans (Real.rpow_le_one_of_one_le_of_nonpos hlam_ge1 (by linarith))
  have hlam_wh_cont : ContinuousOn (fun t ↦ lam * weierstrassPath α t) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul hwh_cont
  have hlam_wh_hol : HasFiniteHolder01 α (fun t ↦ lam * weierstrassPath α t) := by
    obtain ⟨Cw, hCw, hwC⟩ := hwh_hol
    refine ⟨|lam| * Cw, mul_nonneg (abs_nonneg lam) hCw, fun s hs t ht ↦ ?_⟩
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hwC s hs t ht) (abs_nonneg lam)
  have hlam_wh_0 : lam * weierstrassPath α 0 = 0 := by rw [weierstrassPath_zero α, mul_zero]
  have hdiff := hcty x (fun t ↦ lam * weierstrassPath α t) hx_cont hlam_wh_cont
    (by rw [hx0, hlam_wh_0]) huv_hol hlam_wh_hol huv_le1
  have hgrow := hgrowth lam hlam_ge_lam₁
  have hnorm_v : holderSeminorm01 α (fun t ↦ lam * weierstrassPath α t) = lam * N_h := by
    rw [holderSeminorm01_const_mul lam hwh_hol, abs_of_pos hlam_pos]
  rw [hnorm_v] at hdiff
  have hN_uv_nn : 0 ≤ holderSeminorm01 (H - δ) (fun t ↦ x t - lam * weierstrassPath α t) :=
    holderSeminorm01_nonneg _ _
  have hσ0 : 0 < σ := lt_of_le_of_lt (le_max_right _ _) hσ_low
  have hβ0 : 0 < β := lt_trans (div_pos h12H (by positivity)) hβ_low
  have hterm1 : holderSeminorm01 (H - δ) (fun t ↦ x t - lam * weierstrassPath α t) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (holderSeminorm01 (H - δ) (fun t ↦ x t - lam * weierstrassPath α t))]
  have hterm2 : holderSeminorm01 (H - δ) (fun t ↦ x t - lam * weierstrassPath α t) *
      (lam * N_h) ^ σ ≤ lam ^ σ * N_h ^ σ := by
    rw [Real.mul_rpow hlam_pos.le hN_h_nn]
    calc holderSeminorm01 (H - δ) (fun t ↦ x t - lam * weierstrassPath α t) * (lam ^ σ * N_h ^ σ)
        ≤ 1 * (lam ^ σ * N_h ^ σ) :=
            mul_le_mul_of_nonneg_right huv_le1 (by positivity)
      _ = lam ^ σ * N_h ^ σ := one_mul _
  have hterm3 : holderSeminorm01 (H - δ) (fun t ↦ x t - lam * weierstrassPath α t) ^ β *
      (lam * N_h) ^ (2 * β) ≤ lam ^ p_beta * N_h ^ (2 * β) := by
    have h1 : holderSeminorm01 (H - δ) (fun t ↦ x t - lam * weierstrassPath α t) ^ β ≤
        (lam ^ (-ε)) ^ β := Real.rpow_le_rpow hN_uv_nn huv_le hβ0.le
    rw [← Real.rpow_mul hlam_pos.le] at h1
    rw [Real.mul_rpow hlam_pos.le hN_h_nn]
    calc holderSeminorm01 (H - δ) (fun t ↦ x t - lam * weierstrassPath α t) ^ β *
          (lam ^ (2 * β) * N_h ^ (2 * β))
        ≤ lam ^ (-ε * β) * (lam ^ (2 * β) * N_h ^ (2 * β)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (lam ^ (-ε * β) * lam ^ (2 * β)) * N_h ^ (2 * β) := by ring
      _ = lam ^ (-ε * β + 2 * β) * N_h ^ (2 * β) := by rw [← Real.rpow_add hlam_pos]
      _ = lam ^ p_beta * N_h ^ (2 * β) := by congr 2; dsimp only [p_beta]; ring
  have hdiff_le : |sobolevTriFunctional H φ x -
      sobolevTriFunctional H φ (fun t ↦ lam * weierstrassPath α t)| ≤
      E_bound * (1 + lam ^ σ + lam ^ p_beta) := by
    refine hdiff.trans ?_
    have hsum : holderSeminorm01 (H - δ) (fun t ↦ x t - lam * weierstrassPath α t) ^ 2 +
        holderSeminorm01 (H - δ) (fun t ↦ x t - lam * weierstrassPath α t) * (lam * N_h) ^ σ +
        holderSeminorm01 (H - δ) (fun t ↦ x t - lam * weierstrassPath α t) ^ β *
          (lam * N_h) ^ (2 * β) ≤
        (1 + lam ^ σ * N_h ^ σ + lam ^ p_beta * N_h ^ (2 * β)) := by linarith
    have hsum2 : 1 + lam ^ σ * N_h ^ σ + lam ^ p_beta * N_h ^ (2 * β) ≤
        (1 + N_h ^ σ + N_h ^ (2 * β)) * (1 + lam ^ σ + lam ^ p_beta) := by
      have hn1 : 0 ≤ N_h ^ σ := Real.rpow_nonneg hN_h_nn _
      have hn2 : 0 ≤ N_h ^ (2 * β) := Real.rpow_nonneg hN_h_nn _
      have hl1 : 0 ≤ lam ^ σ := Real.rpow_nonneg hlam_pos.le _
      have hl2 : 0 ≤ lam ^ p_beta := Real.rpow_nonneg hlam_pos.le _
      nlinarith
    calc C₂ * _
        ≤ C₂ * (1 + lam ^ σ * N_h ^ σ + lam ^ p_beta * N_h ^ (2 * β)) :=
            mul_le_mul_of_nonneg_left hsum hC₂_pos.le
      _ ≤ C₂ * ((1 + N_h ^ σ + N_h ^ (2 * β)) * (1 + lam ^ σ + lam ^ p_beta)) :=
            mul_le_mul_of_nonneg_left hsum2 hC₂_pos.le
      _ = E_bound * (1 + lam ^ σ + lam ^ p_beta) := by dsimp only [E_bound]; ring
  have hsmall := hlam₂ lam hlam_ge_lam₂
  have hlamp_pos : 0 < lam ^ p_top := Real.rpow_pos_of_pos hlam_pos _
  have hsmall_mul : E_bound * (1 + lam ^ σ + lam ^ p_beta) < C₁ / 2 * lam ^ p_top := by
    have hm := mul_lt_mul_of_pos_right hsmall hlamp_pos
    have heq : E_bound * (lam ^ (-p_top) + lam ^ (σ - p_top) + lam ^ (p_beta - p_top)) *
        lam ^ p_top = E_bound * (1 + lam ^ σ + lam ^ p_beta) := by
      rw [mul_assoc, add_mul, add_mul, ← Real.rpow_add hlam_pos, ← Real.rpow_add hlam_pos,
        ← Real.rpow_add hlam_pos]
      simp only [neg_add_cancel, Real.rpow_zero, sub_add_cancel]
    rwa [heq] at hm
  have hJx_gt : C₁ / 2 * lam ^ p_top < sobolevTriFunctional H φ x := by
    have hdiff_sub := (abs_sub_le_iff.mp hdiff_le).2
    linarith
  have hC14_lt : C₁ / 4 * lam ^ p_top < C₁ / 2 * lam ^ p_top :=
    mul_lt_mul_of_pos_right (by linarith) hlamp_pos
  exact hC14_lt.trans hJx_gt

/-- **Existence of valid localization parameters**: for any `H ∈ (1/4, 1/2)` and
`α > H + 1/2`, there exist parameters `δ, ε, σ, β` satisfying all hypotheses of
Lemma `lem:Local` (`\label{eq:GamBet}`) together with `0 < δ < H` and `ε / δ < 2`. -/
theorem exists_localisation_params {H α : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    (hα0 : H + 1 / 2 < α) :
    ∃ δ ε σ β : ℝ,
      0 < δ ∧ δ < 2 * H - 1 / 2 ∧ δ < H ∧
      0 < ε ∧ ε < 1 ∧ ε / δ < 2 ∧
      max ((1 + δ - 3 * H) / α) 0 < σ ∧ σ < (1 - 2 * H) / α ∧
      (1 - 2 * H) / (2 * α) < β ∧ β < (1 - 2 * H) / ((2 - ε) * α) := by
  set δ : ℝ := (2 * H - 1 / 2) / 2
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ1 : δ < 2 * H - 1 / 2 := by dsimp only [δ]; linarith
  have hδH : δ < H := by dsimp only [δ]; linarith
  set ε : ℝ := min (1 / 2) δ
  have hε0 : 0 < ε := lt_min (by norm_num) hδ0
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hεδ : ε / δ < 2 := by
    rw [div_lt_iff₀ hδ0]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hα_pos : 0 < α := by linarith
  have h12H : 0 < 1 - 2 * H := by linarith
  have hσ_gap : max ((1 + δ - 3 * H) / α) 0 < (1 - 2 * H) / α := by
    rw [max_lt_iff]
    exact ⟨div_lt_div_of_pos_right (by linarith) hα_pos, div_pos h12H hα_pos⟩
  set σ : ℝ := (max ((1 + δ - 3 * H) / α) 0 + (1 - 2 * H) / α) / 2
  have h2ε : 0 < 2 - ε := by linarith
  have hβ_gap : (1 - 2 * H) / (2 * α) < (1 - 2 * H) / ((2 - ε) * α) := by
    refine div_lt_div_of_pos_left h12H (mul_pos h2ε hα_pos) ?_
    exact mul_lt_mul_of_pos_right (by linarith) hα_pos
  set β : ℝ := ((1 - 2 * H) / (2 * α) + (1 - 2 * H) / ((2 - ε) * α)) / 2
  refine ⟨δ, ε, σ, β, hδ0, hδ1, hδH, hε0, hε1, hεδ, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [σ, β] <;> linarith

end Localisation

/-! ### Counterexample: necessity of `u 0 = v 0` in Lemma 3.17 -/

section CounterexampleUnanchored

/-- **Counterexample showing `u 0 = v 0` cannot be omitted from Lemma `lem:CtyEstJ`**:
take `φ = Real.sin` (smooth, `C²`, bounded with `|φ| ≤ 1`, `|φ'| ≤ 1`, `|φ''| ≤ 1`, and
satisfying `\label{eq:NonDegPhi}`), `v(t) = (π / 4) * t`, and `u(t) = v(t) + π / 2`.
Then `u - v = π / 2` is constant, so `‖u - v‖_{H - δ} = 0 ≤ 1`, making the RHS of
`\label{eq:CtyEstJ}` equal to `0`, whereas `J(u) < J(v)` since
`|cos(π t / 4) - cos(π s / 4)| < |sin(π t / 4) - sin(π s / 4)|` pointwise on `{0 < s < t < 1}`.
-/
theorem sobolevTriFunctional_counterexample_unanchored {H δ σ β : ℝ}
    (hH1 : H < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 2 * H - 1 / 2)
    (hβ0 : 0 < β) :
    let φ : ℝ → ℝ := Real.sin
    let u : ℝ → ℝ := fun t ↦ (Real.pi / 4) * t + Real.pi / 2
    let v : ℝ → ℝ := fun t ↦ (Real.pi / 4) * t
    ContDiff ℝ 2 φ ∧
    (∀ y, |φ y| ≤ 1) ∧ (∀ y, |deriv φ y| ≤ 1) ∧ (∀ y, |deriv (deriv φ) y| ≤ 1) ∧
    (∀ x : ℝ, ∃ y ∈ Icc x (x + 2 * Real.pi), (1 : ℝ) ≤ |deriv φ y|) ∧
    ContinuousOn u (Icc (0 : ℝ) 1) ∧ ContinuousOn v (Icc (0 : ℝ) 1) ∧
    HasFiniteHolder01 (H - δ) (fun t ↦ u t - v t) ∧
    HasFiniteHolder01 (3 / 4 : ℝ) v ∧
    holderSeminorm01 (H - δ) (fun t ↦ u t - v t) = 0 ∧
    ∀ C : ℝ, C * (holderSeminorm01 (H - δ) (fun t ↦ u t - v t) ^ 2 +
      holderSeminorm01 (H - δ) (fun t ↦ u t - v t) * holderSeminorm01 (3 / 4 : ℝ) v ^ σ +
      holderSeminorm01 (H - δ) (fun t ↦ u t - v t) ^ β *
        holderSeminorm01 (3 / 4 : ℝ) v ^ (2 * β)) <
      |sobolevTriFunctional H φ u - sobolevTriFunctional H φ v| := by
  intro φ u v
  have hHδ_pos : 0 < H - δ := by linarith
  have hφ_c2 : ContDiff ℝ 2 φ := Real.contDiff_sin.of_le le_top
  have hφ0 : ∀ y, |φ y| ≤ 1 := fun y ↦ Real.abs_sin_le_one y
  have hderiv1 : deriv φ = Real.cos := Real.deriv_sin
  have hderiv2 : deriv (deriv φ) = fun y ↦ -Real.sin y := by
    rw [hderiv1]; funext y; exact Real.deriv_cos
  have hφ1 : ∀ y, |deriv φ y| ≤ 1 := fun y ↦ by rw [hderiv1]; exact Real.abs_cos_le_one y
  have hφ2 : ∀ y, |deriv (deriv φ) y| ≤ 1 := fun y ↦ by
    rw [hderiv2]; simp only [abs_neg]; exact Real.abs_sin_le_one y
  have hnondeg : ∀ x : ℝ, ∃ y ∈ Icc x (x + 2 * Real.pi), (1 : ℝ) ≤ |deriv φ y| := by
    intro x
    rw [hderiv1]
    set k : ℤ := ⌈x / (2 * Real.pi)⌉
    set y : ℝ := (k : ℝ) * (2 * Real.pi)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hxk : x / (2 * Real.pi) ≤ (k : ℝ) := Int.le_ceil _
    have hkx : (k : ℝ) < x / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
    have hy1 : x ≤ y := by
      have := mul_le_mul_of_nonneg_right hxk h2pi_pos.le
      rwa [div_mul_cancel₀ _ h2pi_pos.ne'] at this
    have hy2 : y ≤ x + 2 * Real.pi := by
      have := mul_lt_mul_of_pos_right hkx h2pi_pos
      rw [add_mul, div_mul_cancel₀ _ h2pi_pos.ne', one_mul] at this
      exact this.le
    refine ⟨y, ⟨hy1, hy2⟩, ?_⟩
    have hcos : Real.cos y = 1 := Real.cos_int_mul_two_pi k
    rw [hcos, abs_one]
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  have hv_cont : ContinuousOn v (Icc (0 : ℝ) 1) :=
    (continuous_const.mul continuous_id).continuousOn
  have huv_const : (fun t ↦ u t - v t) = fun _ ↦ Real.pi / 2 := by ext t; dsimp only [u, v]; ring
  have huv_hol : HasFiniteHolder01 (H - δ) (fun t ↦ u t - v t) := by
    rw [huv_const]
    exact ⟨0, le_rfl, fun _ _ _ _ ↦ by rw [sub_self, abs_zero, zero_mul]⟩
  have hnorm_uv : holderSeminorm01 (H - δ) (fun t ↦ u t - v t) = 0 := by
    rw [huv_const]
    exact le_antisymm
      (holderSeminorm01_le fun _ _ _ _ ↦ by rw [sub_self, abs_zero, zero_mul])
      (holderSeminorm01_nonneg _ _)
  have hv_hol : HasFiniteHolder01 (3 / 4 : ℝ) v := by
    refine ⟨Real.pi / 4, by positivity, fun s hs t ht ↦ ?_⟩
    dsimp only [v]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 4)]
    have hd_le1 : |t - s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have hpow : |t - s| ≤ |t - s| ^ (3 / 4 : ℝ) := by
      rcases (abs_nonneg (t - s)).eq_or_lt with heq | hpos
      · rw [← heq, Real.zero_rpow (by norm_num)]
      · have h1 := Real.rpow_le_rpow_of_exponent_ge hpos hd_le1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at h1
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  refine ⟨hφ_c2, hφ0, hφ1, hφ2, hnondeg, hu_cont, hv_cont, huv_hol, hv_hol, hnorm_uv, fun C ↦ ?_⟩
  rw [hnorm_uv, zero_pow two_ne_zero, zero_mul, Real.zero_rpow hβ0.ne', zero_mul,
    add_zero, add_zero, mul_zero]
  refine abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt ?_))
  have hlip_φ : ∀ a b : ℝ, |φ a - φ b| ≤ 1 * |a - b| := fun a b ↦ by
    simpa only [one_mul] using Real.abs_sin_sub_sin_le a b
  have hu_hol : HasFiniteHolder01 (H - δ) u := by
    refine ⟨Real.pi / 4, by positivity, fun s hs t ht ↦ ?_⟩
    dsimp only [u]
    rw [show Real.pi / 4 * t + Real.pi / 2 - (Real.pi / 4 * s + Real.pi / 2) =
      Real.pi / 4 * (t - s) by ring, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 4)]
    have hd_le1 : |t - s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have hpow : |t - s| ≤ |t - s| ^ (H - δ) := by
      rcases (abs_nonneg (t - s)).eq_or_lt with heq | hpos
      · rw [← heq, Real.zero_rpow hHδ_pos.ne']
      · have h1 := Real.rpow_le_rpow_of_exponent_ge hpos hd_le1 (by linarith : H - δ ≤ 1)
        rwa [Real.rpow_one] at h1
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hv_hol_Hδ : HasFiniteHolder01 (H - δ) v := by
    refine ⟨Real.pi / 4, by positivity, fun s hs t ht ↦ ?_⟩
    dsimp only [v]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 4)]
    have hd_le1 : |t - s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have hpow : |t - s| ≤ |t - s| ^ (H - δ) := by
      rcases (abs_nonneg (t - s)).eq_or_lt with heq | hpos
      · rw [← heq, Real.zero_rpow hHδ_pos.ne']
      · have h1 := Real.rpow_le_rpow_of_exponent_ge hpos hd_le1 (by linarith : H - δ ≤ 1)
        rwa [Real.rpow_one] at h1
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hu_outer := integrable_sobolevTriFunctional_outer hH1 hδ1 zero_le_one
    Real.continuous_sin hlip_φ hu_cont hu_hol
  have hv_outer := integrable_sobolevTriFunctional_outer hH1 hδ1 zero_le_one
    Real.continuous_sin hlip_φ hv_cont hv_hol_Hδ
  have hpt_lt : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) t,
      (φ (u t) - φ (u s)) ^ 2 / |t - s| ^ (2 - 2 * H) <
        (φ (v t) - φ (v s)) ^ 2 / |t - s| ^ (2 - 2 * H) := by
    intro t ht s hs
    have hden_pos : 0 < |t - s| ^ (2 - 2 * H) :=
      Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hs.2.ne')) _
    refine div_lt_div_of_pos_right ?_ hden_pos
    have hu_cos : ∀ r : ℝ, φ (u r) = Real.cos ((Real.pi / 4) * r) := fun r ↦ by
      dsimp only [φ, u]; exact Real.sin_add_pi_div_two _
    rw [hu_cos t, hu_cos s]
    dsimp only [φ, v]
    have hcos_sub : Real.cos (Real.pi / 4 * t) - Real.cos (Real.pi / 4 * s) =
        -2 * Real.sin (Real.pi / 8 * (t - s)) * Real.sin (Real.pi / 8 * (t + s)) := by
      have h := Real.cos_sub_cos (Real.pi / 4 * t) (Real.pi / 4 * s)
      rw [show (Real.pi / 4 * t + Real.pi / 4 * s) / 2 = Real.pi / 8 * (t + s) by ring,
        show (Real.pi / 4 * t - Real.pi / 4 * s) / 2 = Real.pi / 8 * (t - s) by ring] at h
      linarith
    have hsin_sub : Real.sin (Real.pi / 4 * t) - Real.sin (Real.pi / 4 * s) =
        2 * Real.sin (Real.pi / 8 * (t - s)) * Real.cos (Real.pi / 8 * (t + s)) := by
      have h := Real.sin_sub_sin (Real.pi / 4 * t) (Real.pi / 4 * s)
      rw [show (Real.pi / 4 * t - Real.pi / 4 * s) / 2 = Real.pi / 8 * (t - s) by ring,
        show (Real.pi / 4 * t + Real.pi / 4 * s) / 2 = Real.pi / 8 * (t + s) by ring] at h
      linarith
    rw [hcos_sub, hsin_sub]
    have h1_pos : 0 < Real.sin (Real.pi / 8 * (t - s)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hs.2]) ?_
      nlinarith [Real.pi_pos, ht.2, hs.1]
    have h2_pos : 0 < Real.sin (Real.pi / 8 * (t + s)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hs.1, hs.2]) ?_
      nlinarith [Real.pi_pos, ht.2, hs.2]
    have h3_lt : Real.sin (Real.pi / 8 * (t + s)) < Real.cos (Real.pi / 8 * (t + s)) := by
      rw [← Real.sin_pi_div_two_sub]
      refine Real.strictMonoOn_sin ⟨by nlinarith [Real.pi_pos, hs.1, hs.2],
        by nlinarith [Real.pi_pos, ht.2, hs.2]⟩
        ⟨by nlinarith [Real.pi_pos, ht.2, hs.2], by nlinarith [Real.pi_pos, hs.1, hs.2]⟩ ?_
      nlinarith [Real.pi_pos, ht.2, hs.2]
    have hsq_lt : (Real.sin (Real.pi / 8 * (t + s))) ^ 2 < (Real.cos (Real.pi / 8 * (t + s))) ^ 2 :=
      pow_lt_pow_left₀ h3_lt h2_pos.le two_ne_zero
    have h4sin_pos : 0 < (2 * Real.sin (Real.pi / 8 * (t - s))) ^ 2 := by positivity
    calc (-2 * Real.sin (Real.pi / 8 * (t - s)) * Real.sin (Real.pi / 8 * (t + s))) ^ 2
        = (2 * Real.sin (Real.pi / 8 * (t - s))) ^ 2 * (Real.sin (Real.pi / 8 * (t + s))) ^ 2 := by
            ring
      _ < (2 * Real.sin (Real.pi / 8 * (t - s))) ^ 2 * (Real.cos (Real.pi / 8 * (t + s))) ^ 2 :=
            mul_lt_mul_of_pos_left hsq_lt h4sin_pos
      _ = (2 * Real.sin (Real.pi / 8 * (t - s)) * Real.cos (Real.pi / 8 * (t + s))) ^ 2 := by
            ring
  have hslice_lt : ∀ t ∈ Ioo (0 : ℝ) 1,
      (∫ s in Ioo (0 : ℝ) t, (φ (u t) - φ (u s)) ^ 2 / |t - s| ^ (2 - 2 * H)) <
        ∫ s in Ioo (0 : ℝ) t, (φ (v t) - φ (v s)) ^ 2 / |t - s| ^ (2 - 2 * H) := by
    intro t ht
    have hu_sl := integrable_sobolevTriFunctional_slice hH1 hδ1 zero_le_one
      Real.continuous_sin hlip_φ hu_cont hu_hol ht
    have hv_sl := integrable_sobolevTriFunctional_slice hH1 hδ1 zero_le_one
      Real.continuous_sin hlip_φ hv_cont hv_hol_Hδ ht
    have hdiff_sl : IntegrableOn (fun s ↦
        (φ (v t) - φ (v s)) ^ 2 / |t - s| ^ (2 - 2 * H) -
          (φ (u t) - φ (u s)) ^ 2 / |t - s| ^ (2 - 2 * H)) (Ioo (0 : ℝ) t) := hv_sl.sub hu_sl
    have hnn_sl : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) t)] (fun s ↦
        (φ (v t) - φ (v s)) ^ 2 / |t - s| ^ (2 - 2 * H) -
          (φ (u t) - φ (u s)) ^ 2 / |t - s| ^ (2 - 2 * H)) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ sub_nonneg.mpr (hpt_lt t ht s hs).le
    have hpos_sl : 0 < ∫ s in Ioo (0 : ℝ) t,
        ((φ (v t) - φ (v s)) ^ 2 / |t - s| ^ (2 - 2 * H) -
          (φ (u t) - φ (u s)) ^ 2 / |t - s| ^ (2 - 2 * H)) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae hnn_sl hdiff_sl]
      have hsub : Ioo (0 : ℝ) t ⊆ Function.support (fun s ↦
          (φ (v t) - φ (v s)) ^ 2 / |t - s| ^ (2 - 2 * H) -
            (φ (u t) - φ (u s)) ^ 2 / |t - s| ^ (2 - 2 * H)) := fun s hs ↦
        ne_of_gt (sub_pos.mpr (hpt_lt t ht s hs))
      refine lt_of_lt_of_le ?_ (measure_mono (Set.subset_inter hsub subset_rfl))
      rw [Real.volume_Ioo]; simp [ht.1]
    rw [integral_sub hv_sl hu_sl] at hpos_sl
    linarith
  rw [sobolevTriFunctional_def, sobolevTriFunctional_def]
  have hdiff_out : IntegrableOn (fun t ↦
      (∫ s in Ioo (0 : ℝ) t, (φ (v t) - φ (v s)) ^ 2 / |t - s| ^ (2 - 2 * H)) -
        (∫ s in Ioo (0 : ℝ) t, (φ (u t) - φ (u s)) ^ 2 / |t - s| ^ (2 - 2 * H)))
      (Ioo (0 : ℝ) 1) := hv_outer.sub hu_outer
  have hnn_out : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun t ↦
      (∫ s in Ioo (0 : ℝ) t, (φ (v t) - φ (v s)) ^ 2 / |t - s| ^ (2 - 2 * H)) -
        (∫ s in Ioo (0 : ℝ) t, (φ (u t) - φ (u s)) ^ 2 / |t - s| ^ (2 - 2 * H))) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ sub_nonneg.mpr (hslice_lt t ht).le
  have hpos_out : 0 < ∫ t in Ioo (0 : ℝ) 1,
      ((∫ s in Ioo (0 : ℝ) t, (φ (v t) - φ (v s)) ^ 2 / |t - s| ^ (2 - 2 * H)) -
        (∫ s in Ioo (0 : ℝ) t, (φ (u t) - φ (u s)) ^ 2 / |t - s| ^ (2 - 2 * H))) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn_out hdiff_out]
    have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun t ↦
        (∫ s in Ioo (0 : ℝ) t, (φ (v t) - φ (v s)) ^ 2 / |t - s| ^ (2 - 2 * H)) -
          (∫ s in Ioo (0 : ℝ) t, (φ (u t) - φ (u s)) ^ 2 / |t - s| ^ (2 - 2 * H))) :=
      fun t ht ↦ ne_of_gt (sub_pos.mpr (hslice_lt t ht))
    refine lt_of_lt_of_le ?_ (measure_mono (Set.subset_inter hsub subset_rfl))
    rw [Real.volume_Ioo]; simp
  rw [integral_sub hv_outer hu_outer] at hpos_out
  linarith

end CounterexampleUnanchored

end Papers.arxiv_2206_12161

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, "On blow-up conditions for
   solutions of differential inequalities with $\varphi$-Laplacian", arXiv:2212.13493v1,
   https://arxiv.org/abs/2212.13493v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13493.Example2Profile

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Example 2: Asymptotic Inversion and Almost Semi-Multiplicativity (1.7)

Asymptotic two-sided bounds for $\varphi^{-1}(y)$ as $y \to \infty$ and $y \to +0$, together with
verification of almost semi-multiplicativity `(1.7)` (`Subadditive.IsAlmostSemiMultiplicative`) for
both general profiles satisfying the repaired Example 2 asymptotics (`ν ≤ 0`) and for the explicit
repaired profile `example2PhiRepaired p ν`.

## Main declarations

* `Papers.«arxiv-2212.13493».phiInv_asymp_top_of_asymp`,
  `Papers.«arxiv-2212.13493».phiInv_asymp_zero_of_asymp`: two-sided asymptotic inversion at
  $\infty$ and $+0$ when $\nu \le 0$.
* `Papers.«arxiv-2212.13493».isAlmostSemiMultiplicative_phiInv_of_asymp`,
  `Papers.«arxiv-2212.13493».isAlmostSemiMultiplicative_phiInv_example2PhiRepaired`:
  almost semi-multiplicativity `(1.7)` of $\varphi^{-1}$.

## Source correspondence

Read against `main.tex` (`arXiv:2212.13493`):

* Section 1 (`\label{1.7}`, lines 460–465) and Section 2, Example 2 (`\label{e2.2.2}`,
  lines 739–779): `phiInv_asymp_top_of_asymp`, `phiInv_asymp_zero_of_asymp`,
  `isAlmostSemiMultiplicative_phiInv_of_asymp`,
  `isAlmostSemiMultiplicative_phiInv_example2PhiRepaired`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace Papers.arxiv_2212_13493

/-! ### 1. Two-sided asymptotic inversion at `∞` and `+0` (`ν ≤ 0`) -/

section PhiInvAsymptotics

lemma phiInv_asymp_top_of_asymp {n : ℕ} {p ν : ℝ} (hp : 1 < p) (hν : ν ≤ 0)
    {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (h_top : ∃ a₁ a₂ T₀ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 1 < T₀ ∧
      ∀ t ≥ T₀, a₁ * t ^ (p - 1) * (Real.log t) ^ ν ≤ φ t ∧
        φ t ≤ a₂ * t ^ (p - 1) * (Real.log t) ^ ν) :
    ∃ c₁ c₂ Y₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 < Y₀ ∧
      ∀ y ≥ Y₀, c₁ * y ^ (1 / (p - 1)) * (Real.log y) ^ (-ν / (p - 1)) ≤ phiInv φ y ∧
        phiInv φ y ≤ c₂ * y ^ (1 / (p - 1)) * (Real.log y) ^ (-ν / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨a₁, a₂, T₀, ha₁, ha₂, hT₀, hφ_top⟩ := h_top
  obtain ⟨C_k, hC_k, hlog_k⟩ :=
    log_rpow_le_const_mul_rpow (α := -ν) (neg_nonneg.mpr hν) (half_pos hp1)
  set T₁ := max T₀ 2
  have hT₁_gt1 : 1 < T₁ := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K_hi : ℝ := (a₂ * (Real.log 2) ^ ν) ^ 2 + 1
  set K_lo : ℝ := (C_k / a₁) ^ 2 + 1
  set Y₀ := max (max (φ T₁) (Real.exp 2)) (max K_hi K_lo)
  have hY₀_gt1 : 1 < Y₀ := by
    have h1 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr zero_lt_two
    exact lt_of_lt_of_le h1 (le_trans (le_max_right _ _) (le_max_left _ _))
  set α₁ : ℝ := 1 / (2 * (p - 1))
  set α₂ : ℝ := 4 / (p - 1)
  have hα₁_pos : 0 < α₁ := by dsimp [α₁]; positivity
  have hα₂_pos : 0 < α₂ := by dsimp [α₂]; positivity
  set c₁ : ℝ := (a₂⁻¹ * α₁ ^ (-ν)) ^ (1 / (p - 1))
  set c₂ : ℝ := (a₁⁻¹ * α₂ ^ (-ν)) ^ (1 / (p - 1))
  refine ⟨c₁, c₂, Y₀, by positivity, by positivity, hY₀_gt1, fun y hy ↦ ?_⟩
  have hy_pos : 0 < y := zero_lt_one.trans (hY₀_gt1.trans_le hy)
  have hy_gt1 : 1 < y := hY₀_gt1.trans_le hy
  have hlog_y_pos : 0 < Real.log y := Real.log_pos hy_gt1
  set x := phiInv φ y
  have hx_pos : 0 < x := phiInv_pos hφ hy_pos
  have hy_ge_φT₁ : φ T₁ ≤ y := (le_max_left _ _).trans ((le_max_left _ _).trans hy)
  have hx_ge_T₁ : T₁ ≤ x := by
    have h1 := monotoneOn_phiInv hφ (mem_Ici.mpr (hφ.map_pos (zero_lt_one.trans hT₁_gt1)).le)
      (mem_Ici.mpr hy_pos.le) hy_ge_φT₁
    rwa [phiInv_phi hφ (zero_lt_one.trans hT₁_gt1)] at h1
  have hx_ge_T₀ : T₀ ≤ x := (le_max_left T₀ 2).trans hx_ge_T₁
  have hx_ge_2 : 2 ≤ x := (le_max_right T₀ 2).trans hx_ge_T₁
  have hlog_x_pos : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx_ge_2)
  have hlog_x_ge2 : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx_ge_2
  obtain ⟨hφ_lo, hφ_hi⟩ := hφ_top x hx_ge_T₀
  rw [phi_phiInv hφ hy_pos] at hφ_lo hφ_hi
  have hx_pow_lower : y ^ (1 / 2 : ℝ) ≤ x ^ (p - 1) := by
    have h1 : y ≤ a₂ * (Real.log 2) ^ ν * x ^ (p - 1) := by
      have hlog_dec : (Real.log x) ^ ν ≤ (Real.log 2) ^ ν :=
        Real.rpow_le_rpow_of_nonpos hlog2_pos hlog_x_ge2 hν
      calc y ≤ a₂ * x ^ (p - 1) * (Real.log x) ^ ν := hφ_hi
        _ ≤ a₂ * x ^ (p - 1) * (Real.log 2) ^ ν :=
            mul_le_mul_of_nonneg_left hlog_dec (mul_nonneg ha₂.le (Real.rpow_nonneg hx_pos.le _))
        _ = a₂ * (Real.log 2) ^ ν * x ^ (p - 1) := by ring
    have hy_ge_Khi : (a₂ * (Real.log 2) ^ ν) ^ 2 ≤ y := by
      have hk : K_hi ≤ y := (le_max_left _ _).trans ((le_max_right _ _).trans hy)
      dsimp only [K_hi] at hk; linarith
    have hsqrt_le : a₂ * (Real.log 2) ^ ν ≤ y ^ (1 / 2 : ℝ) := by
      have hsq : (a₂ * (Real.log 2) ^ ν) ^ (2 : ℕ) ≤ y := hy_ge_Khi
      have h := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
      norm_num at h
      exact h
    have hy_split : y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := by
      rw [← Real.rpow_add hy_pos]; norm_num
    by_contra! hlt
    have hc : (a₂ * (Real.log 2) ^ ν) * x ^ (p - 1) < y := by
      calc (a₂ * (Real.log 2) ^ ν) * x ^ (p - 1)
          ≤ y ^ (1 / 2 : ℝ) * x ^ (p - 1) :=
            mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg hx_pos.le _)
        _ < y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) :=
            mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hy_pos _)
        _ = y := hy_split
    linarith
  have hx_pow_upper : x ^ ((p - 1) / 2) ≤ y ^ (2 : ℝ) := by
    have hlog_x_inv : (Real.log x) ^ (-ν) ≤ C_k * x ^ ((p - 1) / 2) :=
      hlog_k x (one_le_two.trans hx_ge_2)
    have hx_split : x ^ (p - 1) = x ^ ((p - 1) / 2) * x ^ ((p - 1) / 2) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have h1 : x ^ ((p - 1) / 2) ≤ (C_k / a₁) * y := by
      have hlog_inv_pos : 0 < (Real.log x) ^ ν := Real.rpow_pos_of_pos hlog_x_pos _
      have hmul := mul_le_mul_of_nonneg_left hlog_x_inv hlog_inv_pos.le
      rw [← Real.rpow_add hlog_x_pos, add_neg_cancel, Real.rpow_zero] at hmul
      calc x ^ ((p - 1) / 2) = 1 * x ^ ((p - 1) / 2) := by ring
        _ ≤ ((Real.log x) ^ ν * (C_k * x ^ ((p - 1) / 2))) * x ^ ((p - 1) / 2) :=
            mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hx_pos.le _)
        _ = C_k * (x ^ (p - 1) * (Real.log x) ^ ν) := by rw [hx_split]; ring
        _ ≤ C_k * (y / a₁) :=
            mul_le_mul_of_nonneg_left ((le_div_iff₀ ha₁).mpr (by linarith)) hC_k.le
        _ = (C_k / a₁) * y := by ring
    have hy_ge_Klo : C_k / a₁ ≤ y := by
      have hk : K_lo ≤ y := (le_max_right _ _).trans ((le_max_right _ _).trans hy)
      dsimp only [K_lo] at hk
      nlinarith [sq_nonneg (C_k / a₁ - 1)]
    calc x ^ ((p - 1) / 2) ≤ (C_k / a₁) * y := h1
      _ ≤ y * y := mul_le_mul_of_nonneg_right hy_ge_Klo hy_pos.le
      _ = y ^ (2 : ℝ) := by rw [← sq, ← Real.rpow_two y]
  have hlog_lower : α₁ * Real.log y ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hy_pos _) hx_pow_lower
    rw [Real.log_rpow hy_pos, Real.log_rpow hx_pos] at h1
    have h2 : (1 / 2) * Real.log y / (p - 1) ≤ Real.log x := (div_le_iff₀ hp1).mpr (by linarith)
    simpa [α₁, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using h2
  have hlog_upper : Real.log x ≤ α₂ * Real.log y := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hx_pow_upper
    rw [Real.log_rpow hx_pos, Real.log_rpow hy_pos] at h1
    have h2 : Real.log x ≤ 2 * Real.log y / ((p - 1) / 2) :=
      (le_div_iff₀ (half_pos hp1)).mpr (by linarith)
    have h3 : 2 * Real.log y / ((p - 1) / 2) = α₂ * Real.log y := by
      dsimp only [α₂]; field_simp [hp1.ne']; ring
    rwa [h3] at h2
  have hpow_lower : c₁ ^ (p - 1) * y * (Real.log y) ^ (-ν) ≤ x ^ (p - 1) := by
    have hlog_neg_le : (α₁ * Real.log y) ^ (-ν) ≤ (Real.log x) ^ (-ν) :=
      Real.rpow_le_rpow (mul_pos hα₁_pos hlog_y_pos).le hlog_lower (neg_nonneg.mpr hν)
    have hc₁_pow : c₁ ^ (p - 1) = a₂⁻¹ * α₁ ^ (-ν) := by
      dsimp only [c₁]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne', Real.rpow_one]
    have hxy : y * (Real.log x) ^ (-ν) ≤ a₂ * x ^ (p - 1) := by
      have hmul := mul_le_mul_of_nonneg_right hφ_hi (Real.rpow_nonneg hlog_x_pos.le (-ν))
      calc y * (Real.log x) ^ (-ν) ≤ (a₂ * x ^ (p - 1) * (Real.log x) ^ ν) *
            (Real.log x) ^ (-ν) := hmul
        _ = a₂ * x ^ (p - 1) * ((Real.log x) ^ ν * (Real.log x) ^ (-ν)) := by ring
        _ = a₂ * x ^ (p - 1) := by
            rw [← Real.rpow_add hlog_x_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    calc c₁ ^ (p - 1) * y * (Real.log y) ^ (-ν)
        = a₂⁻¹ * (y * (α₁ ^ (-ν) * (Real.log y) ^ (-ν))) := by rw [hc₁_pow]; ring
      _ = a₂⁻¹ * (y * (α₁ * Real.log y) ^ (-ν)) := by
          rw [Real.mul_rpow hα₁_pos.le hlog_y_pos.le]
      _ ≤ a₂⁻¹ * (y * (Real.log x) ^ (-ν)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_neg_le hy_pos.le)
            (inv_nonneg.mpr ha₂.le)
      _ ≤ a₂⁻¹ * (a₂ * x ^ (p - 1)) :=
          mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr ha₂.le)
      _ = x ^ (p - 1) := by field_simp [ha₂.ne']
  have hpow_upper : x ^ (p - 1) ≤ c₂ ^ (p - 1) * y * (Real.log y) ^ (-ν) := by
    have hlog_neg_le : (Real.log x) ^ (-ν) ≤ (α₂ * Real.log y) ^ (-ν) :=
      Real.rpow_le_rpow hlog_x_pos.le hlog_upper (neg_nonneg.mpr hν)
    have hc₂_pow : c₂ ^ (p - 1) = a₁⁻¹ * α₂ ^ (-ν) := by
      dsimp only [c₂]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne', Real.rpow_one]
    have hxy : a₁ * x ^ (p - 1) ≤ y * (Real.log x) ^ (-ν) := by
      have hmul := mul_le_mul_of_nonneg_right hφ_lo (Real.rpow_nonneg hlog_x_pos.le (-ν))
      calc a₁ * x ^ (p - 1) = a₁ * x ^ (p - 1) * ((Real.log x) ^ ν * (Real.log x) ^ (-ν)) := by
            rw [← Real.rpow_add hlog_x_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        _ = (a₁ * x ^ (p - 1) * (Real.log x) ^ ν) * (Real.log x) ^ (-ν) := by ring
        _ ≤ y * (Real.log x) ^ (-ν) := hmul
    calc x ^ (p - 1) = a₁⁻¹ * (a₁ * x ^ (p - 1)) := by field_simp [ha₁.ne']
      _ ≤ a₁⁻¹ * (y * (Real.log x) ^ (-ν)) :=
          mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr ha₁.le)
      _ ≤ a₁⁻¹ * (y * (α₂ * Real.log y) ^ (-ν)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_neg_le hy_pos.le)
            (inv_nonneg.mpr ha₁.le)
      _ = c₂ ^ (p - 1) * y * (Real.log y) ^ (-ν) := by
          rw [hc₂_pow, Real.mul_rpow hα₂_pos.le hlog_y_pos.le]; ring
  refine ⟨?_, ?_⟩
  · have h1 := Real.rpow_le_rpow (by positivity) hpow_lower (one_div_pos.mpr hp1).le
    rw [← Real.rpow_mul hx_pos.le, mul_one_div_cancel hp1.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hlog_y_pos.le _),
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hy_pos.le,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hp1.ne', Real.rpow_one,
      ← Real.rpow_mul hlog_y_pos.le, mul_one_div] at h1
    exact h1
  · have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) hpow_upper
      (one_div_pos.mpr hp1).le
    rw [← Real.rpow_mul hx_pos.le, mul_one_div_cancel hp1.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hlog_y_pos.le _),
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hy_pos.le,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hp1.ne', Real.rpow_one,
      ← Real.rpow_mul hlog_y_pos.le, mul_one_div] at h1
    exact h1

lemma phiInv_asymp_zero_of_asymp {n : ℕ} {p ν : ℝ} (hp : 1 < p) (hν : ν ≤ 0)
    {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (h_zero : ∃ b₁ b₂ δ₀ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ t : ℝ, 0 < t → t ≤ δ₀ →
        b₁ * t ^ (p - 1) * (Real.log t⁻¹) ^ ν ≤ φ t ∧
          φ t ≤ b₂ * t ^ (p - 1) * (Real.log t⁻¹) ^ ν) :
    ∃ d₁ d₂ η₀ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ 0 < η₀ ∧ η₀ < 1 ∧
      ∀ y : ℝ, 0 < y → y ≤ η₀ →
        d₁ * y ^ (1 / (p - 1)) * (Real.log y⁻¹) ^ (-ν / (p - 1)) ≤ phiInv φ y ∧
          phiInv φ y ≤ d₂ * y ^ (1 / (p - 1)) * (Real.log y⁻¹) ^ (-ν / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨b₁, b₂, δ₀, hb₁, hb₂, hδ₀_pos, hδ₀_lt1, hφ_zero⟩ := h_zero
  obtain ⟨C_k, hC_k, hlog_k⟩ :=
    log_rpow_le_const_mul_rpow (α := -ν) (neg_nonneg.mpr hν) (half_pos hp1)
  set δ₁ := min δ₀ (1 / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K_hi : ℝ := (C_k / b₁) ^ 2 + 1
  set K_lo : ℝ := (b₂ * (Real.log 2) ^ ν) ^ 2 + 1
  set W₀ := max (max (φ δ₁)⁻¹ (Real.exp 2)) (max K_hi K_lo)
  have hW₀_gt1 : 1 < W₀ := by
    have h1 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr zero_lt_two
    exact lt_of_lt_of_le h1 (le_trans (le_max_right _ _) (le_max_left _ _))
  set η₀ := W₀⁻¹
  have hη₀_pos : 0 < η₀ := inv_pos.mpr (zero_lt_one.trans hW₀_gt1)
  have hη₀_lt1 : η₀ < 1 := inv_lt_one_of_one_lt₀ hW₀_gt1
  set β₁ : ℝ := 1 / (3 * (p - 1))
  set β₂ : ℝ := 2 / (p - 1)
  have hβ₁_pos : 0 < β₁ := by dsimp [β₁]; positivity
  have hβ₂_pos : 0 < β₂ := by dsimp [β₂]; positivity
  set d₁ : ℝ := (b₂⁻¹ * β₁ ^ (-ν)) ^ (1 / (p - 1))
  set d₂ : ℝ := (b₁⁻¹ * β₂ ^ (-ν)) ^ (1 / (p - 1))
  refine ⟨d₁, d₂, η₀, by positivity, by positivity, hη₀_pos, hη₀_lt1, fun y hy_pos hy_le ↦ ?_⟩
  set W := y⁻¹
  have hW_ge : W₀ ≤ W := (le_inv_comm₀ hy_pos (zero_lt_one.trans hW₀_gt1)).mp hy_le
  have hW_gt1 : 1 < W := hW₀_gt1.trans_le hW_ge
  have hW_pos : 0 < W := zero_lt_one.trans hW_gt1
  have hlog_W_pos : 0 < Real.log W := Real.log_pos hW_gt1
  set x := phiInv φ y
  have hx_pos : 0 < x := phiInv_pos hφ hy_pos
  have hy_le_φδ₁ : y ≤ φ δ₁ := by
    have hW_inv : (φ δ₁)⁻¹ ≤ y⁻¹ := (le_max_left _ _).trans ((le_max_left _ _).trans hW_ge)
    exact (inv_le_inv₀ (hφ.map_pos hδ₁_pos) hy_pos).mp hW_inv
  have hx_le_δ₁ : x ≤ δ₁ := by
    have h1 := monotoneOn_phiInv hφ (mem_Ici.mpr hy_pos.le)
      (mem_Ici.mpr (hφ.map_pos hδ₁_pos).le) hy_le_φδ₁
    rwa [phiInv_phi hφ hδ₁_pos] at h1
  have hx_le_δ₀ : x ≤ δ₀ := hx_le_δ₁.trans (min_le_left _ _)
  have hx_le_half : x ≤ 1 / 2 := hx_le_δ₁.trans (min_le_right _ _)
  set X := x⁻¹
  have hX_ge_2 : 2 ≤ X := by
    rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by norm_num) hx_pos).mpr hx_le_half
  have hX_pos : 0 < X := by linarith
  have hlog_X_pos : 0 < Real.log X := Real.log_pos (one_lt_two.trans_le hX_ge_2)
  have hlog_X_ge2 : Real.log 2 ≤ Real.log X := Real.log_le_log zero_lt_two hX_ge_2
  obtain ⟨hφ_lo, hφ_hi⟩ := hφ_zero x hx_pos hx_le_δ₀
  rw [phi_phiInv hφ hy_pos] at hφ_lo hφ_hi
  have hX_pow_eq_x : X ^ (-(p - 1)) = x ^ (p - 1) := by
    dsimp only [X]
    rw [Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le, neg_neg]
  have hX_pow_lower : W ^ (1 / 2 : ℝ) ≤ X ^ ((3 * (p - 1)) / 2) := by
    have hlog_X_inv : (Real.log X) ^ (-ν) ≤ C_k * X ^ ((p - 1) / 2) :=
      hlog_k X (one_le_two.trans hX_ge_2)
    have hX_pow_eq : X ^ ((3 * (p - 1)) / 2) = X ^ (p - 1) * X ^ ((p - 1) / 2) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    have hW_le : W ≤ (C_k / b₁) * X ^ ((3 * (p - 1)) / 2) := by
      have hlog_inv_pos : 0 < (Real.log X) ^ ν := Real.rpow_pos_of_pos hlog_X_pos _
      have hy_lo : b₁ * X ^ (-(p - 1)) * (Real.log X) ^ ν ≤ y := by
        rw [hX_pow_eq_x]; exact hφ_lo
      have hden_pos : 0 < b₁ * X ^ (-(p - 1)) * (Real.log X) ^ ν :=
        mul_pos (mul_pos hb₁ (Real.rpow_pos_of_pos hX_pos _)) hlog_inv_pos
      have h1 : W * (Real.log X) ^ ν ≤ b₁⁻¹ * X ^ (p - 1) := by
        calc W * (Real.log X) ^ ν
            = y⁻¹ * (Real.log X) ^ ν := rfl
          _ ≤ (b₁ * X ^ (-(p - 1)) * (Real.log X) ^ ν)⁻¹ * (Real.log X) ^ ν :=
              mul_le_mul_of_nonneg_right (inv_anti₀ hden_pos hy_lo) hlog_inv_pos.le
          _ = b₁⁻¹ * X ^ (p - 1) := by
              rw [Real.rpow_neg hX_pos.le]; field_simp [hb₁.ne', hlog_inv_pos.ne']
      calc W = W * ((Real.log X) ^ ν * (Real.log X) ^ (-ν)) := by
            rw [← Real.rpow_add hlog_X_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        _ = (W * (Real.log X) ^ ν) * (Real.log X) ^ (-ν) := by ring
        _ ≤ (b₁⁻¹ * X ^ (p - 1)) * (C_k * X ^ ((p - 1) / 2)) :=
            mul_le_mul h1 hlog_X_inv (Real.rpow_nonneg hlog_X_pos.le _)
              (mul_nonneg (inv_nonneg.mpr hb₁.le) (Real.rpow_nonneg hX_pos.le _))
        _ = (C_k / b₁) * X ^ ((3 * (p - 1)) / 2) := by rw [hX_pow_eq]; ring
    have hW_ge_Khi : (C_k / b₁) ^ 2 ≤ W := by
      have hk : K_hi ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans hW_ge)
      dsimp only [K_hi] at hk; linarith
    have hsqrt_le : C_k / b₁ ≤ W ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hW_ge_Khi (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
      norm_num at h; exact h
    have hW_split : W ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) = W := by
      rw [← Real.rpow_add hW_pos]; norm_num
    by_contra! hlt
    have hc : (C_k / b₁) * X ^ ((3 * (p - 1)) / 2) < W := by
      calc (C_k / b₁) * X ^ ((3 * (p - 1)) / 2)
          ≤ W ^ (1 / 2 : ℝ) * X ^ ((3 * (p - 1)) / 2) :=
            mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg hX_pos.le _)
        _ < W ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) :=
            mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hW_pos _)
        _ = W := hW_split
    linarith
  have hX_pow_upper : X ^ (p - 1) ≤ W ^ (2 : ℝ) := by
    have hlog_dec : (Real.log X) ^ ν ≤ (Real.log 2) ^ ν :=
      Real.rpow_le_rpow_of_nonpos hlog2_pos hlog_X_ge2 hν
    have hy_hi : y ≤ b₂ * (Real.log 2) ^ ν * X ^ (-(p - 1)) := by
      have h1 : y ≤ b₂ * X ^ (-(p - 1)) * (Real.log X) ^ ν := by
        rw [hX_pow_eq_x]; exact hφ_hi
      calc y ≤ b₂ * X ^ (-(p - 1)) * (Real.log X) ^ ν := h1
        _ ≤ b₂ * X ^ (-(p - 1)) * (Real.log 2) ^ ν :=
            mul_le_mul_of_nonneg_left hlog_dec (mul_nonneg hb₂.le (Real.rpow_nonneg hX_pos.le _))
        _ = b₂ * (Real.log 2) ^ ν * X ^ (-(p - 1)) := by ring
    have hX_le : X ^ (p - 1) ≤ (b₂ * (Real.log 2) ^ ν) * W := by
      have hc2_pos : 0 < b₂ * (Real.log 2) ^ ν :=
        mul_pos hb₂ (Real.rpow_pos_of_pos hlog2_pos _)
      have h1 : (b₂ * (Real.log 2) ^ ν)⁻¹ * y ≤ X ^ (-(p - 1)) := by
        rw [inv_mul_le_iff₀ hc2_pos]
        exact hy_hi
      have hinv := inv_anti₀ (mul_pos (inv_pos.mpr hc2_pos) hy_pos) h1
      rw [mul_inv, inv_inv, Real.rpow_neg hX_pos.le, inv_inv] at hinv
      exact hinv
    have hW_ge_Klo : b₂ * (Real.log 2) ^ ν ≤ W := by
      have hk : K_lo ≤ W := (le_max_right _ _).trans ((le_max_right _ _).trans hW_ge)
      dsimp only [K_lo] at hk
      nlinarith [sq_nonneg (b₂ * (Real.log 2) ^ ν - 1)]
    calc X ^ (p - 1) ≤ (b₂ * (Real.log 2) ^ ν) * W := hX_le
      _ ≤ W * W := mul_le_mul_of_nonneg_right hW_ge_Klo hW_pos.le
      _ = W ^ (2 : ℝ) := by rw [← sq, ← Real.rpow_two W]
  have hlog_lower : β₁ * Real.log W ≤ Real.log X := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hW_pos _) hX_pow_lower
    rw [Real.log_rpow hW_pos, Real.log_rpow hX_pos] at h1
    have h2 : (1 / 2) * Real.log W / ((3 * (p - 1)) / 2) ≤ Real.log X :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have h3 : (1 / 2) * Real.log W / ((3 * (p - 1)) / 2) = β₁ * Real.log W := by
      dsimp only [β₁]; field_simp [hp1.ne']
    rwa [h3] at h2
  have hlog_upper : Real.log X ≤ β₂ * Real.log W := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hX_pow_upper
    rw [Real.log_rpow hX_pos, Real.log_rpow hW_pos] at h1
    have h2 : Real.log X ≤ 2 * Real.log W / (p - 1) := (le_div_iff₀ hp1).mpr (by linarith)
    simpa [β₂, div_eq_mul_inv, mul_comm, mul_assoc] using h2
  have hpow_lower : d₁ ^ (p - 1) * y * (Real.log W) ^ (-ν) ≤ x ^ (p - 1) := by
    have hlog_neg_le : (β₁ * Real.log W) ^ (-ν) ≤ (Real.log X) ^ (-ν) :=
      Real.rpow_le_rpow (mul_pos hβ₁_pos hlog_W_pos).le hlog_lower (neg_nonneg.mpr hν)
    have hd₁_pow : d₁ ^ (p - 1) = b₂⁻¹ * β₁ ^ (-ν) := by
      dsimp only [d₁]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne', Real.rpow_one]
    have hxy : y * (Real.log X) ^ (-ν) ≤ b₂ * x ^ (p - 1) := by
      have hmul := mul_le_mul_of_nonneg_right hφ_hi (Real.rpow_nonneg hlog_X_pos.le (-ν))
      calc y * (Real.log X) ^ (-ν) ≤ (b₂ * x ^ (p - 1) * (Real.log X) ^ ν) *
            (Real.log X) ^ (-ν) := hmul
        _ = b₂ * x ^ (p - 1) * ((Real.log X) ^ ν * (Real.log X) ^ (-ν)) := by ring
        _ = b₂ * x ^ (p - 1) := by
            rw [← Real.rpow_add hlog_X_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    calc d₁ ^ (p - 1) * y * (Real.log W) ^ (-ν)
        = b₂⁻¹ * (y * (β₁ ^ (-ν) * (Real.log W) ^ (-ν))) := by rw [hd₁_pow]; ring
      _ = b₂⁻¹ * (y * (β₁ * Real.log W) ^ (-ν)) := by
          rw [Real.mul_rpow hβ₁_pos.le hlog_W_pos.le]
      _ ≤ b₂⁻¹ * (y * (Real.log X) ^ (-ν)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_neg_le hy_pos.le)
            (inv_nonneg.mpr hb₂.le)
      _ ≤ b₂⁻¹ * (b₂ * x ^ (p - 1)) :=
          mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hb₂.le)
      _ = x ^ (p - 1) := by field_simp [hb₂.ne']
  have hpow_upper : x ^ (p - 1) ≤ d₂ ^ (p - 1) * y * (Real.log W) ^ (-ν) := by
    have hlog_neg_le : (Real.log X) ^ (-ν) ≤ (β₂ * Real.log W) ^ (-ν) :=
      Real.rpow_le_rpow hlog_X_pos.le hlog_upper (neg_nonneg.mpr hν)
    have hd₂_pow : d₂ ^ (p - 1) = b₁⁻¹ * β₂ ^ (-ν) := by
      dsimp only [d₂]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne', Real.rpow_one]
    have hxy : b₁ * x ^ (p - 1) ≤ y * (Real.log X) ^ (-ν) := by
      have hmul := mul_le_mul_of_nonneg_right hφ_lo (Real.rpow_nonneg hlog_X_pos.le (-ν))
      calc b₁ * x ^ (p - 1) = b₁ * x ^ (p - 1) * ((Real.log X) ^ ν * (Real.log X) ^ (-ν)) := by
            rw [← Real.rpow_add hlog_X_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        _ = (b₁ * x ^ (p - 1) * (Real.log X) ^ ν) * (Real.log X) ^ (-ν) := by ring
        _ ≤ y * (Real.log X) ^ (-ν) := hmul
    calc x ^ (p - 1) = b₁⁻¹ * (b₁ * x ^ (p - 1)) := by field_simp [hb₁.ne']
      _ ≤ b₁⁻¹ * (y * (Real.log X) ^ (-ν)) :=
          mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hb₁.le)
      _ ≤ b₁⁻¹ * (y * (β₂ * Real.log W) ^ (-ν)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_neg_le hy_pos.le)
            (inv_nonneg.mpr hb₁.le)
      _ = d₂ ^ (p - 1) * y * (Real.log W) ^ (-ν) := by
          rw [hd₂_pow, Real.mul_rpow hβ₂_pos.le hlog_W_pos.le]; ring
  refine ⟨?_, ?_⟩
  · have h1 := Real.rpow_le_rpow (by positivity) hpow_lower (one_div_pos.mpr hp1).le
    rw [← Real.rpow_mul hx_pos.le, mul_one_div_cancel hp1.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hlog_W_pos.le _),
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hy_pos.le,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hp1.ne', Real.rpow_one,
      ← Real.rpow_mul hlog_W_pos.le, mul_one_div] at h1
    exact h1
  · have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) hpow_upper
      (one_div_pos.mpr hp1).le
    rw [← Real.rpow_mul hx_pos.le, mul_one_div_cancel hp1.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hlog_W_pos.le _),
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hy_pos.le,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hp1.ne', Real.rpow_one,
      ← Real.rpow_mul hlog_W_pos.le, mul_one_div] at h1
    exact h1

end PhiInvAsymptotics

/-! ### 2. Almost semi-multiplicativity `(1.7)` of `φ⁻¹` when `ν ≤ 0` -/

section AlmostSemiMultiplicativePhiInv

private lemma isAlmostSemiMultiplicativeWith_log_two_add_inv :
    Subadditive.IsAlmostSemiMultiplicativeWith (Real.log 2 / 2)
      (fun t : ℝ ↦ Real.log (2 + t + t⁻¹)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨half_pos hlog2, fun t ht ↦ Real.log_pos (by have := inv_pos.mpr ht; linarith),
    fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  dsimp only
  have h1 : 0 < 2 + t₁ + t₁⁻¹ := by have := inv_pos.mpr ht₁; linarith
  have h2 : 0 < 2 + t₂ + t₂⁻¹ := by have := inv_pos.mpr ht₂; linarith
  have hlog_add :
      Real.log (2 + t₁ * t₂ + (t₁ * t₂)⁻¹) ≤
        Real.log (2 + t₁ + t₁⁻¹) + Real.log (2 + t₂ + t₂⁻¹) := by
    rw [← Real.log_mul h1.ne' h2.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [mul_inv]
    nlinarith [inv_pos.mpr ht₁, inv_pos.mpr ht₂]
  have hx : Real.log 2 ≤ Real.log (2 + t₁ + t₁⁻¹) :=
    Real.log_le_log zero_lt_two (by have := inv_pos.mpr ht₁; linarith)
  have hy : Real.log 2 ≤ Real.log (2 + t₂ + t₂⁻¹) :=
    Real.log_le_log zero_lt_two (by have := inv_pos.mpr ht₂; linarith)
  have hprod1 : Real.log 2 * Real.log (2 + t₁ + t₁⁻¹) ≤
      Real.log (2 + t₁ + t₁⁻¹) * Real.log (2 + t₂ + t₂⁻¹) := by
    rw [mul_comm (Real.log 2)]
    exact mul_le_mul_of_nonneg_left hy (hlog2.le.trans hx)
  have hprod2 : Real.log 2 * Real.log (2 + t₂ + t₂⁻¹) ≤
      Real.log (2 + t₁ + t₁⁻¹) * Real.log (2 + t₂ + t₂⁻¹) :=
    mul_le_mul_of_nonneg_right hx (hlog2.le.trans hy)
  have hmul : Real.log 2 / 2 * (Real.log (2 + t₁ + t₁⁻¹) + Real.log (2 + t₂ + t₂⁻¹)) ≤
      Real.log (2 + t₁ + t₁⁻¹) * Real.log (2 + t₂ + t₂⁻¹) := by
    linarith
  exact (mul_le_mul_of_nonneg_left hlog_add (half_pos hlog2).le).trans hmul

/-- When $p > 1$, $\nu \le 0$, and $\varphi$ satisfies the repaired Example 2 asymptotics
$\varphi(t) \sim t^{p-1}\log^\nu t$ ($t \to \infty$) and $\varphi(t) \sim t^{p-1}\log^\nu(1/t)$
($t \to +0$), its inverse $\varphi^{-1}$ is almost semi-multiplicative `(1.7)` on $(0, \infty)$. -/
theorem isAlmostSemiMultiplicative_phiInv_of_asymp {n : ℕ} {p ν : ℝ} (hp : 1 < p) (hν : ν ≤ 0)
    {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (h_top : ∃ a₁ a₂ T₀ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 1 < T₀ ∧
      ∀ t ≥ T₀, a₁ * t ^ (p - 1) * (Real.log t) ^ ν ≤ φ t ∧
        φ t ≤ a₂ * t ^ (p - 1) * (Real.log t) ^ ν)
    (h_zero : ∃ b₁ b₂ δ₀ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ t : ℝ, 0 < t → t ≤ δ₀ →
        b₁ * t ^ (p - 1) * (Real.log t⁻¹) ^ ν ≤ φ t ∧
          φ t ≤ b₂ * t ^ (p - 1) * (Real.log t⁻¹) ^ ν) :
    Subadditive.IsAlmostSemiMultiplicative (phiInv φ) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set β : ℝ := -ν / (p - 1)
  have hβ : 0 ≤ β := div_nonneg (neg_nonneg.mpr hν) hp1.le
  obtain ⟨c₁, c₂, Y₀, hc₁, hc₂, hY₀_gt1, hinv_top⟩ := phiInv_asymp_top_of_asymp hp hν hφ h_top
  obtain ⟨d₁, d₂, η₀, hd₁, hd₂, hη₀_pos, hη₀_lt1, hinv_zero⟩ :=
    phiInv_asymp_zero_of_asymp hp hν hφ h_zero
  set Y₁ := max Y₀ 4
  have hY₁_ge_4 : 4 ≤ Y₁ := le_max_right _ _
  have hY₁_gt1 : 1 < Y₁ := lt_of_lt_of_le (by norm_num) hY₁_ge_4
  set η₁ := min η₀ (1 / 4)
  have hη₁_pos : 0 < η₁ := lt_min hη₀_pos (by norm_num)
  have hη₁_le_quarter : η₁ ≤ 1 / 4 := min_le_right _ _
  have hη₁_le_Y₁ : η₁ ≤ Y₁ := hη₁_le_quarter.trans (by linarith)
  let H : ℝ → ℝ := fun y ↦ y ^ (1 / (p - 1)) * (Real.log (2 + y + y⁻¹)) ^ β
  have hH_pos : ∀ y > 0, 0 < H y := fun y hy ↦
    mul_pos (Real.rpow_pos_of_pos hy _)
      (Real.rpow_pos_of_pos (Real.log_pos (by have := inv_pos.mpr hy; linarith)) _)
  have hH_asm : Subadditive.IsAlmostSemiMultiplicative H := by
    have hpow_mono : MonotoneOn (fun u : ℝ ↦ u ^ β) (Ioi 0) :=
      fun _ hu₁ _ _ hle ↦ Real.rpow_le_rpow hu₁.le hle hβ
    have hlog_pow : Subadditive.IsAlmostSemiMultiplicative
        (fun y : ℝ ↦ (Real.log (2 + y + y⁻¹)) ^ β) :=
      (Subadditive.isAlmostSemiMultiplicative_rpow β).comp_of_monotoneOn hpow_mono
        isAlmostSemiMultiplicativeWith_log_two_add_inv.isAlmostSemiMultiplicative
    exact (Subadditive.isAlmostSemiMultiplicative_rpow (1 / (p - 1))).mul hlog_pow
  have hm_top : (c₁ * (2 : ℝ) ^ (-β)) > 0 := by positivity
  have hm_zero : (d₁ * (2 : ℝ) ^ (-β)) > 0 := by positivity
  set m_mid_H : ℝ := η₁ ^ (1 / (p - 1)) * (Real.log 2) ^ β
  set M_mid_H : ℝ := Y₁ ^ (1 / (p - 1)) * (Real.log (2 + Y₁ + η₁⁻¹)) ^ β
  have hm_mid_H_pos : 0 < m_mid_H :=
    mul_pos (Real.rpow_pos_of_pos hη₁_pos _) (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _)
  have hM_mid_H_pos : 0 < M_mid_H :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hY₁_gt1) _)
      (Real.rpow_pos_of_pos (Real.log_pos (by have := inv_pos.mpr hη₁_pos; linarith)) _)
  have hmid_lo_pos : 0 < phiInv φ η₁ / M_mid_H :=
    div_pos (phiInv_pos hφ hη₁_pos) hM_mid_H_pos
  have hmid_hi_pos : 0 < phiInv φ Y₁ / m_mid_H :=
    div_pos (phiInv_pos hφ (zero_lt_one.trans hY₁_gt1)) hm_mid_H_pos
  set m : ℝ := min (min (c₁ * (2 : ℝ) ^ (-β)) (d₁ * (2 : ℝ) ^ (-β))) (phiInv φ η₁ / M_mid_H)
  set M : ℝ := max (max c₂ d₂) (phiInv φ Y₁ / m_mid_H)
  have hm_pos : 0 < m := lt_min (lt_min hm_top hm_zero) hmid_lo_pos
  have hM_pos : 0 < M := lt_max_of_lt_right hmid_hi_pos
  have hcomp : ∀ y > 0, m * H y ≤ phiInv φ y ∧ phiInv φ y ≤ M * H y := by
    intro y hy
    rcases le_or_gt Y₁ y with hy_top | hy_lt_Y₁
    · have hy_ge_Y₀ : Y₀ ≤ y := (le_max_left Y₀ 4).trans hy_top
      have hy_ge_4 : 4 ≤ y := hY₁_ge_4.trans hy_top
      have hy_gt1 : 1 < y := lt_of_lt_of_le (by norm_num) hy_ge_4
      have hlog_y_pos : 0 < Real.log y := Real.log_pos hy_gt1
      have hlog_le : Real.log y ≤ Real.log (2 + y + y⁻¹) :=
        Real.log_le_log (zero_lt_one.trans hy_gt1) (by have := inv_pos.mpr hy; linarith)
      have hlog_ge : Real.log (2 + y + y⁻¹) ≤ 2 * Real.log y := by
        have hsum_le : 2 + y + y⁻¹ ≤ y ^ 2 := by
          have hyinv : y⁻¹ ≤ 1 := (inv_le_one_of_one_le₀ hy_gt1.le)
          nlinarith
        calc Real.log (2 + y + y⁻¹) ≤ Real.log (y ^ 2) :=
              Real.log_le_log (by have := inv_pos.mpr hy; linarith) hsum_le
          _ = 2 * Real.log y := by rw [Real.log_pow]; norm_num
      have hrpow_lo : (Real.log y) ^ β ≤ (Real.log (2 + y + y⁻¹)) ^ β :=
        Real.rpow_le_rpow hlog_y_pos.le hlog_le hβ
      have hrpow_hi : (Real.log (2 + y + y⁻¹)) ^ β ≤ (2 : ℝ) ^ β * (Real.log y) ^ β := by
        calc (Real.log (2 + y + y⁻¹)) ^ β ≤ (2 * Real.log y) ^ β :=
              Real.rpow_le_rpow (hlog_y_pos.le.trans hlog_le) hlog_ge hβ
          _ = (2 : ℝ) ^ β * (Real.log y) ^ β := Real.mul_rpow zero_le_two hlog_y_pos.le
      obtain ⟨hφ_lo, hφ_hi⟩ := hinv_top y hy_ge_Y₀
      have hm_le : m ≤ c₁ * (2 : ℝ) ^ (-β) := (min_le_left _ _).trans (min_le_left _ _)
      have hM_ge : c₂ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      refine ⟨?_, ?_⟩
      · calc m * H y ≤ (c₁ * (2 : ℝ) ^ (-β)) * H y :=
              mul_le_mul_of_nonneg_right hm_le (hH_pos y hy).le
          _ = c₁ * y ^ (1 / (p - 1)) * ((2 : ℝ) ^ (-β) * (Real.log (2 + y + y⁻¹)) ^ β) := by
              dsimp only [H]; ring
          _ ≤ c₁ * y ^ (1 / (p - 1)) * (Real.log y) ^ β := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc₁.le (Real.rpow_nonneg hy.le _))
              have h2neg : (2 : ℝ) ^ (-β) * (2 : ℝ) ^ β = 1 := by
                rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
              calc (2 : ℝ) ^ (-β) * (Real.log (2 + y + y⁻¹)) ^ β
                  ≤ (2 : ℝ) ^ (-β) * ((2 : ℝ) ^ β * (Real.log y) ^ β) :=
                    mul_le_mul_of_nonneg_left hrpow_hi (Real.rpow_nonneg zero_le_two _)
                _ = ((2 : ℝ) ^ (-β) * (2 : ℝ) ^ β) * (Real.log y) ^ β := by ring
                _ = (Real.log y) ^ β := by rw [h2neg, one_mul]
          _ ≤ phiInv φ y := hφ_lo
      · calc phiInv φ y ≤ c₂ * y ^ (1 / (p - 1)) * (Real.log y) ^ β := hφ_hi
          _ ≤ c₂ * y ^ (1 / (p - 1)) * (Real.log (2 + y + y⁻¹)) ^ β :=
              mul_le_mul_of_nonneg_left hrpow_lo (mul_nonneg hc₂.le (Real.rpow_nonneg hy.le _))
          _ = c₂ * H y := by dsimp only [H]; ring
          _ ≤ M * H y := mul_le_mul_of_nonneg_right hM_ge (hH_pos y hy).le
    · rcases le_or_gt y η₁ with hy_zero | hy_mid
      · have hy_le_η₀ : y ≤ η₀ := hy_zero.trans (min_le_left _ _)
        have hy_le_quarter : y ≤ 1 / 4 := hy_zero.trans hη₁_le_quarter
        set W := y⁻¹
        have hW_ge_4 : 4 ≤ W := by
          rw [show (4 : ℝ) = (1 / 4 : ℝ)⁻¹ by norm_num]
          exact (inv_le_inv₀ (by norm_num) hy).mpr hy_le_quarter
        have hW_gt1 : 1 < W := lt_of_lt_of_le (by norm_num) hW_ge_4
        have hlog_W_pos : 0 < Real.log W := Real.log_pos hW_gt1
        have hlog_le : Real.log W ≤ Real.log (2 + y + y⁻¹) :=
          Real.log_le_log (zero_lt_one.trans hW_gt1) (by linarith)
        have hlog_ge : Real.log (2 + y + y⁻¹) ≤ 2 * Real.log W := by
          have hsum_le : 2 + y + W ≤ W ^ 2 := by nlinarith
          calc Real.log (2 + y + y⁻¹) ≤ Real.log (W ^ 2) :=
                Real.log_le_log (by linarith) hsum_le
            _ = 2 * Real.log W := by rw [Real.log_pow]; norm_num
        have hrpow_lo : (Real.log W) ^ β ≤ (Real.log (2 + y + y⁻¹)) ^ β :=
          Real.rpow_le_rpow hlog_W_pos.le hlog_le hβ
        have hrpow_hi : (Real.log (2 + y + y⁻¹)) ^ β ≤ (2 : ℝ) ^ β * (Real.log W) ^ β := by
          calc (Real.log (2 + y + y⁻¹)) ^ β ≤ (2 * Real.log W) ^ β :=
                Real.rpow_le_rpow (hlog_W_pos.le.trans hlog_le) hlog_ge hβ
            _ = (2 : ℝ) ^ β * (Real.log W) ^ β := Real.mul_rpow zero_le_two hlog_W_pos.le
        obtain ⟨hφ_lo, hφ_hi⟩ := hinv_zero y hy hy_le_η₀
        have hm_le : m ≤ d₁ * (2 : ℝ) ^ (-β) := (min_le_left _ _).trans (min_le_right _ _)
        have hM_ge : d₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
        refine ⟨?_, ?_⟩
        · calc m * H y ≤ (d₁ * (2 : ℝ) ^ (-β)) * H y :=
                mul_le_mul_of_nonneg_right hm_le (hH_pos y hy).le
            _ = d₁ * y ^ (1 / (p - 1)) * ((2 : ℝ) ^ (-β) * (Real.log (2 + y + y⁻¹)) ^ β) := by
                dsimp only [H]; ring
            _ ≤ d₁ * y ^ (1 / (p - 1)) * (Real.log W) ^ β := by
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hd₁.le (Real.rpow_nonneg hy.le _))
                have h2neg : (2 : ℝ) ^ (-β) * (2 : ℝ) ^ β = 1 := by
                  rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
                calc (2 : ℝ) ^ (-β) * (Real.log (2 + y + y⁻¹)) ^ β
                    ≤ (2 : ℝ) ^ (-β) * ((2 : ℝ) ^ β * (Real.log W) ^ β) :=
                      mul_le_mul_of_nonneg_left hrpow_hi (Real.rpow_nonneg zero_le_two _)
                  _ = ((2 : ℝ) ^ (-β) * (2 : ℝ) ^ β) * (Real.log W) ^ β := by ring
                  _ = (Real.log W) ^ β := by rw [h2neg, one_mul]
            _ ≤ phiInv φ y := hφ_lo
        · calc phiInv φ y ≤ d₂ * y ^ (1 / (p - 1)) * (Real.log W) ^ β := hφ_hi
            _ ≤ d₂ * y ^ (1 / (p - 1)) * (Real.log (2 + y + y⁻¹)) ^ β :=
                mul_le_mul_of_nonneg_left hrpow_lo (mul_nonneg hd₂.le (Real.rpow_nonneg hy.le _))
            _ = d₂ * H y := by dsimp only [H]; ring
            _ ≤ M * H y := mul_le_mul_of_nonneg_right hM_ge (hH_pos y hy).le
      · have hH_lo : m_mid_H ≤ H y := by
          refine mul_le_mul (Real.rpow_le_rpow hη₁_pos.le hy_mid.le (one_div_pos.mpr hp1).le)
            (Real.rpow_le_rpow (Real.log_pos one_lt_two).le
              (Real.log_le_log zero_lt_two (by have := inv_pos.mpr hy; linarith)) hβ)
            (Real.rpow_nonneg (Real.log_pos one_lt_two).le _) (Real.rpow_nonneg hy.le _)
        have hH_hi : H y ≤ M_mid_H := by
          have hyinv_le : y⁻¹ ≤ η₁⁻¹ := (inv_le_inv₀ hy hη₁_pos).mpr hy_mid.le
          refine mul_le_mul (Real.rpow_le_rpow hy.le hy_lt_Y₁.le (one_div_pos.mpr hp1).le)
            (Real.rpow_le_rpow (Real.log_pos (by have := inv_pos.mpr hy; linarith)).le
              (Real.log_le_log (by have := inv_pos.mpr hy; linarith) (by linarith)) hβ)
            (Real.rpow_nonneg (Real.log_pos (by have := inv_pos.mpr hy; linarith)).le _)
            (Real.rpow_nonneg (zero_lt_one.trans hY₁_gt1).le _)
        have hφ_lo : phiInv φ η₁ ≤ phiInv φ y :=
          (monotoneOn_phiInv hφ) (mem_Ici.mpr hη₁_pos.le) (mem_Ici.mpr hy.le) hy_mid.le
        have hφ_hi : phiInv φ y ≤ phiInv φ Y₁ :=
          (monotoneOn_phiInv hφ) (mem_Ici.mpr hy.le) (mem_Ici.mpr (zero_lt_one.trans hY₁_gt1).le)
            hy_lt_Y₁.le
        refine ⟨?_, ?_⟩
        · calc m * H y ≤ (phiInv φ η₁ / M_mid_H) * M_mid_H :=
                mul_le_mul (min_le_right _ _) hH_hi (hH_pos y hy).le hmid_lo_pos.le
            _ = phiInv φ η₁ := div_mul_cancel₀ _ hM_mid_H_pos.ne'
            _ ≤ phiInv φ y := hφ_lo
        · calc phiInv φ y ≤ phiInv φ Y₁ := hφ_hi
            _ = (phiInv φ Y₁ / m_mid_H) * m_mid_H := (div_mul_cancel₀ _ hm_mid_H_pos.ne').symm
            _ ≤ M * H y := mul_le_mul (le_max_right _ _) hH_lo hm_mid_H_pos.le hM_pos.le
  obtain ⟨cH, hcH⟩ := hH_asm
  have hcH_pos : 0 < cH := hcH.const_pos
  refine ⟨cH * m ^ 2 / M, by positivity, fun t ht ↦ phiInv_pos hφ ht, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have h1 := (hcomp y₁ hy₁).1
  have h2 := (hcomp y₂ hy₂).1
  have h12 := (hcomp (y₁ * y₂) (mul_pos hy₁ hy₂)).2
  have hH_mul := hcH.mul_map_mul_le hy₁ hy₂
  calc (cH * m ^ 2 / M) * phiInv φ (y₁ * y₂)
      ≤ (cH * m ^ 2 / M) * (M * H (y₁ * y₂)) :=
        mul_le_mul_of_nonneg_left h12 (by positivity)
    _ = m ^ 2 * (cH * H (y₁ * y₂)) := by field_simp [hM_pos.ne']
    _ ≤ m ^ 2 * (H y₁ * H y₂) := mul_le_mul_of_nonneg_left hH_mul (sq_nonneg m)
    _ = (m * H y₁) * (m * H y₂) := by ring
    _ ≤ phiInv φ y₁ * phiInv φ y₂ :=
        mul_le_mul h1 h2 (mul_pos hm_pos (hH_pos y₂ hy₂)).le (phiInv_pos hφ hy₁).le

/-- The explicit repaired Example 2 profile `example2PhiRepaired p ν` has an almost
semi-multiplicative inverse `(1.7)` whenever $p > 1$ and $\nu \le 0$. -/
theorem isAlmostSemiMultiplicative_phiInv_example2PhiRepaired {n : ℕ} {p ν : ℝ}
    (hp : 1 < p) (hν : ν ≤ 0) :
    Subadditive.IsAlmostSemiMultiplicative (phiInv (example2PhiRepaired p ν)) :=
  isAlmostSemiMultiplicative_phiInv_of_asymp (n := n) hp hν
    (isPhiProfile_example2PhiRepaired hp ν)
    (example2PhiRepaired_asymp_top p ν)
    (example2PhiRepaired_asymp_zero p ν)

end AlmostSemiMultiplicativePhiInv

end Papers.arxiv_2212_13493

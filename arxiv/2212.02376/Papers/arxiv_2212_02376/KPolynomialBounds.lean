module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiwen Qiu, Yining Li, Zhuqing Liu,
   Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, Kurt Turck, "DIAMOND:
   Taming Sample and Communication Complexities in Decentralized Bilevel Optimization",
   arXiv:2212.02376 (v4), https://arxiv.org/abs/2212.02376. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02376.MomentumTracking
public import Papers.arxiv_2212_02376.StepSizeSchedule

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial `K`-Scaling and Initial Lyapunov Bounds (`arXiv:2212.02376v4`)

Logarithmic-to-polynomial absorption bounds, exact `K`-scaling laws and cancellation invariants for
the `DIAMOND` Lyapunov constants (`L_K²`, `\bar{c}_η`, `\bar{c}_u`, `c_η`, `c_γ`, `α_max`), and the
initial `t = 0` expected base potential bound for `arXiv:2212.02376v4`, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2212_02376.log_add_one_le_inv_mul_rpow`,
  `Papers.arxiv_2212_02376.log_add_one_pow_nine_le`,
  `Papers.arxiv_2212_02376.log_add_one_pow_six_le`,
  `Papers.arxiv_2212_02376.log_add_one_nat_le`,
  `Papers.arxiv_2212_02376.one_lt_two_mul_log_two`: elementary logarithmic bounds.
* `BilevelParams` `K`-scaling and invariance laws (`L_K_sq_one_le`, `L_K_sq_le_L_K_sq_one_mul_cube`,
  `etaFactor`, `cBarEta_eq_L_K_sq_mul`, `cBarU_mul_L_K_sq_eq`, `cBarU_mul_cBarEta_eq`,
  `L_K_sq_div_cBarEta_eq`, `cGamma_eq_one`, `cEta_div_cBarEta_le`, `cEta_sq_div_cBarEta_le`,
  `six_cBarU_cEta_sq_le`, `alphaMax_one_div_cube_le`).
* `Papers.arxiv_2212_02376.integral_potentialBase_zero_le`: initial `t = 0` expected base
  Lyapunov bound `𝔼[𝔅_0]`.

## Source correspondence

Anchored to compiled `arXiv:2212.02376v4`:

* `Sec5_ConvergenceAnalysis.tex:140-163,312-321`: `K`-dependence of
  Lyapunov constants, step-size ceiling `α_max`, and initial base potential `𝔅_0`.
-/

public section

open Filter MeasureTheory Optimization.Bilevel Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2212_02376

/-! ### 1. Logarithmic-to-Polynomial Inequalities -/

section LogBounds

/-- Elementary bound `log x + 1 ≤ p⁻¹ * x^p` for `0 < x` and `0 < p ≤ 1`. -/
theorem log_add_one_le_inv_mul_rpow {x p : ℝ} (hx : 0 < x) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Real.log x + 1 ≤ p⁻¹ * x ^ p := by
  have hexp : Real.log (x ^ p) + 1 ≤ x ^ p := by
    calc Real.log (x ^ p) + 1 ≤ Real.exp (Real.log (x ^ p)) := Real.add_one_le_exp _
      _ = x ^ p := Real.exp_log (Real.rpow_pos_of_pos hx p)
  have hlog_pow : Real.log (x ^ p) = p * Real.log x := by
    rw [Real.log_rpow hx p, mul_comm]
  have hp_mul : p * (Real.log x + 1) ≤ x ^ p := by
    calc p * (Real.log x + 1) = p * Real.log x + p := by ring
      _ ≤ p * Real.log x + 1 := by linarith
      _ = Real.log (x ^ p) + 1 := by rw [hlog_pow]
      _ ≤ x ^ p := hexp
  calc Real.log x + 1 = p⁻¹ * (p * (Real.log x + 1)) := by field_simp [hp0.ne']
    _ ≤ p⁻¹ * x ^ p := mul_le_mul_of_nonneg_left hp_mul (inv_nonneg.mpr hp0.le)

/-- Power-9 logarithmic absorption bound `(log x + 1)^9 ≤ 9^9 * x` for `1 ≤ x`. -/
theorem log_add_one_pow_nine_le {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x + 1) ^ 9 ≤ 9 ^ 9 * x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog0 : 0 ≤ Real.log x + 1 := by linarith [Real.log_nonneg hx]
  have h1 := log_add_one_le_inv_mul_rpow hx0 (by norm_num : (0 : ℝ) < 1 / 9) (by norm_num)
  have h9 : (1 / 9 : ℝ)⁻¹ = 9 := by norm_num
  rw [h9] at h1
  have hpow := pow_le_pow_left₀ hlog0 h1 9
  have hxr : (x ^ (1 / 9 : ℝ)) ^ 9 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  calc (Real.log x + 1) ^ 9 ≤ (9 * x ^ (1 / 9 : ℝ)) ^ 9 := hpow
    _ = 9 ^ 9 * (x ^ (1 / 9 : ℝ)) ^ 9 := by ring
    _ = 9 ^ 9 * x := by rw [hxr]

/-- Power-6 logarithmic absorption bound `(log x + 1)^6 ≤ 6^6 * x` for `1 ≤ x`. -/
theorem log_add_one_pow_six_le {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x + 1) ^ 6 ≤ 6 ^ 6 * x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog0 : 0 ≤ Real.log x + 1 := by linarith [Real.log_nonneg hx]
  have h1 := log_add_one_le_inv_mul_rpow hx0 (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num)
  have h6 : (1 / 6 : ℝ)⁻¹ = 6 := by norm_num
  rw [h6] at h1
  have hpow := pow_le_pow_left₀ hlog0 h1 6
  have hxr : (x ^ (1 / 6 : ℝ)) ^ 6 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  calc (Real.log x + 1) ^ 6 ≤ (6 * x ^ (1 / 6 : ℝ)) ^ 6 := hpow
    _ = 6 ^ 6 * (x ^ (1 / 6 : ℝ)) ^ 6 := by ring
    _ = 6 ^ 6 * x := by rw [hxr]

/-- Elementary logarithm bound `log (T + 1) ≤ log T + 1` for every `T ≥ 1`. -/
theorem log_add_one_nat_le {T : ℕ} (hT : 1 ≤ T) :
    Real.log ((T : ℝ) + 1) ≤ Real.log (T : ℝ) + 1 := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < T := by linarith
  have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmul : (T : ℝ) + 1 ≤ Real.exp 1 * (T : ℝ) := by
    calc (T : ℝ) + 1 ≤ 2 * (T : ℝ) := by linarith
      _ ≤ Real.exp 1 * (T : ℝ) := mul_le_mul_of_nonneg_right hexp2 hT_pos.le
  calc Real.log ((T : ℝ) + 1) ≤ Real.log (Real.exp 1 * (T : ℝ)) :=
        Real.log_le_log (by linarith) hmul
    _ = Real.log (T : ℝ) + 1 := by
        rw [Real.log_mul (Real.exp_pos 1).ne' hT_pos.ne', Real.log_exp]
        ring

/-- Strict lower bound `1 < 2 * log 2` from `exp 1 < 4`. -/
theorem one_lt_two_mul_log_two : (1 : ℝ) < 2 * Real.log 2 := by
  have hneg : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hq : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    rw [Real.exp_neg] at hneg
    have hexp_pos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 3 / 4) hexp_pos] at hneg
    linarith
  have hexp1 : Real.exp 1 = Real.exp (1 / 4 : ℝ) ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hexp4 : Real.exp 1 < (2 : ℝ) ^ 2 := by
    rw [hexp1]
    have hpow : Real.exp (1 / 4 : ℝ) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hq 4
    linarith [show (4 / 3 : ℝ) ^ 4 < (2 : ℝ) ^ 2 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos 1) hexp4
  rw [Real.log_exp, Real.log_pow] at hlog
  simpa using hlog

end LogBounds

/-! ### 2. `K`-Scaling Laws and Cancellations for `BilevelParams` Constants -/

section KScaling

/-- `K`-invariant multiplier `max {32, 160 m, 24 (μ_g + L_g) c_β / \bar{c}_y}` factoring `L_K²`
out of `\bar{c}_η`. -/
noncomputable def BilevelParams.etaFactor (pm : BilevelParams) (m : ℕ) : ℝ :=
  max 32 (max (160 * (m : ℝ)) (24 * (pm.μ_g + pm.L_g) * pm.cBeta m / pm.cBarY m))

theorem BilevelParams.etaFactor_def (pm : BilevelParams) (m : ℕ) :
    pm.etaFactor m =
      max 32 (max (160 * (m : ℝ)) (24 * (pm.μ_g + pm.L_g) * pm.cBeta m / pm.cBarY m)) := by rfl

/-- Uniform lower bound `32 ≤ etaFactor`. -/
theorem BilevelParams.etaFactor_ge_32 (pm : BilevelParams) (m : ℕ) : 32 ≤ pm.etaFactor m := by
  rw [BilevelParams.etaFactor_def pm m]
  exact le_max_left _ _

/-- Strict positivity `0 < etaFactor`. -/
theorem BilevelParams.etaFactor_pos (pm : BilevelParams) (m : ℕ) : 0 < pm.etaFactor m :=
  lt_of_lt_of_le (by norm_num) (pm.etaFactor_ge_32 m)

/-- Monotonicity `L₁² ≤ L_K²` for all `K ≥ 1` when `0 < μ_g < L_g`. -/
theorem BilevelParams.L_K_sq_one_le (pm : BilevelParams) (hμ : 0 < pm.μ_g) (hμL : pm.μ_g < pm.L_g)
    (K : ℕ) [NeZero K] :
    pm.L_K_sq 1 ≤ pm.L_K_sq K := by
  have hsub : 0 < pm.L_g - pm.μ_g := sub_pos.mpr hμL
  have hden : 0 < 2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2 := by nlinarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos K)
  have hK3 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ hK1
  rw [BilevelParams.L_K_sq_def, BilevelParams.L_K_sq_def, neumannLipSqConst_apply,
    neumannLipSqConst_apply]
  simp only [Nat.cast_one, mul_one, one_pow]
  have h1 : 6 * pm.C_gxy ^ 2 * pm.L_fy ^ 2 / (2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2) ≤
      6 * pm.C_gxy ^ 2 * pm.L_fy ^ 2 * (K : ℝ) / (2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2) :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hK1) hden.le
  have h2 : 6 * pm.C_fy ^ 2 * pm.L_gxy ^ 2 / (2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2) ≤
      6 * pm.C_fy ^ 2 * pm.L_gxy ^ 2 * (K : ℝ) / (2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2) :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hK1) hden.le
  have h3 : 6 * pm.C_gxy ^ 2 * pm.C_fy ^ 2 * pm.L_gyy ^ 2 /
        ((pm.L_g - pm.μ_g) ^ 2 * (2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2)) ≤
      6 * pm.C_gxy ^ 2 * pm.C_fy ^ 2 * pm.L_gyy ^ 2 * (K : ℝ) ^ 3 /
        ((pm.L_g - pm.μ_g) ^ 2 * (2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2)) :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hK3) (by positivity)
  linarith

/-- Cubic upper bound `L_K² ≤ L₁² K³` for all `K ≥ 1` when `0 < μ_g < L_g`. -/
theorem BilevelParams.L_K_sq_le_L_K_sq_one_mul_cube (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (K : ℕ) [NeZero K] :
    pm.L_K_sq K ≤ pm.L_K_sq 1 * (K : ℝ) ^ 3 := by
  have hsub : 0 < pm.L_g - pm.μ_g := sub_pos.mpr hμL
  have hden : 0 < 2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2 := by nlinarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos K)
  have hK3 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ hK1
  have hKK3 : (K : ℝ) ≤ (K : ℝ) ^ 3 := by
    calc (K : ℝ) = (K : ℝ) * 1 := (mul_one _).symm
      _ ≤ (K : ℝ) * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hK1) (by linarith)
      _ = (K : ℝ) ^ 3 := by ring
  rw [BilevelParams.L_K_sq_def, BilevelParams.L_K_sq_def, neumannLipSqConst_apply,
    neumannLipSqConst_apply]
  simp only [Nat.cast_one, mul_one, one_pow]
  have h0 : 2 * pm.L_fx ^ 2 ≤ 2 * pm.L_fx ^ 2 * (K : ℝ) ^ 3 :=
    le_mul_of_one_le_right (by positivity) hK3
  have h1 : 6 * pm.C_gxy ^ 2 * pm.L_fy ^ 2 * (K : ℝ) / (2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2) ≤
      6 * pm.C_gxy ^ 2 * pm.L_fy ^ 2 / (2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2) * (K : ℝ) ^ 3 := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left hKK3 (by positivity)
  have h2 : 6 * pm.C_fy ^ 2 * pm.L_gxy ^ 2 * (K : ℝ) / (2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2) ≤
      6 * pm.C_fy ^ 2 * pm.L_gxy ^ 2 / (2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2) * (K : ℝ) ^ 3 := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left hKK3 (by positivity)
  have h3 : 6 * pm.C_gxy ^ 2 * pm.C_fy ^ 2 * pm.L_gyy ^ 2 * (K : ℝ) ^ 3 /
      ((pm.L_g - pm.μ_g) ^ 2 * (2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2)) =
      6 * pm.C_gxy ^ 2 * pm.C_fy ^ 2 * pm.L_gyy ^ 2 /
        ((pm.L_g - pm.μ_g) ^ 2 * (2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2)) * (K : ℝ) ^ 3 := by
    ring
  linarith

/-- Exact factorization `\bar{c}_η(m, K) = L_K² * etaFactor(m)` when `0 < μ_g < L_g`. -/
theorem BilevelParams.cBarEta_eq_L_K_sq_mul (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (m K : ℕ) :
    pm.cBarEta m K = pm.L_K_sq K * pm.etaFactor m := by
  have hnn : 0 ≤ pm.L_K_sq K := by
    rw [BilevelParams.L_K_sq_def]
    exact neumannLipSqConst_nonneg hμ hμL K
  rw [BilevelParams.cBarEta_def, BilevelParams.etaFactor_def,
    mul_max_of_nonneg _ _ hnn, mul_max_of_nonneg _ _ hnn]
  congr 1
  · ring
  · congr 1
    · ring
    · ring

/-- Monotonicity `\bar{c}_η(m, 1) ≤ \bar{c}_η(m, K)` for `K ≥ 1`. -/
theorem BilevelParams.cBarEta_one_le (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (m K : ℕ) [NeZero K] :
    pm.cBarEta m 1 ≤ pm.cBarEta m K := by
  rw [pm.cBarEta_eq_L_K_sq_mul hμ hμL m 1, pm.cBarEta_eq_L_K_sq_mul hμ hμL m K]
  exact mul_le_mul_of_nonneg_right (pm.L_K_sq_one_le hμ hμL K) (pm.etaFactor_pos m).le

/-- Cubic upper bound `\bar{c}_η(m, K) ≤ \bar{c}_η(m, 1) * K³` for `K ≥ 1`. -/
theorem BilevelParams.cBarEta_le_cBarEta_one_mul_cube (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (m K : ℕ) [NeZero K] :
    pm.cBarEta m K ≤ pm.cBarEta m 1 * (K : ℝ) ^ 3 := by
  rw [pm.cBarEta_eq_L_K_sq_mul hμ hμL m K, pm.cBarEta_eq_L_K_sq_mul hμ hμL m 1]
  calc pm.L_K_sq K * pm.etaFactor m
      ≤ (pm.L_K_sq 1 * (K : ℝ) ^ 3) * pm.etaFactor m :=
        mul_le_mul_of_nonneg_right (pm.L_K_sq_le_L_K_sq_one_mul_cube hμ hμL K)
          (pm.etaFactor_pos m).le
    _ = pm.L_K_sq 1 * pm.etaFactor m * (K : ℝ) ^ 3 := by ring

private lemma cBarU_mul_L_K_sq_eq_min (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (m K : ℕ) (hLK : 0 < pm.L_K_sq K) :
    pm.cBarU m K * pm.L_K_sq K = min (1 / 48) (1 / (6 * pm.etaFactor m)) := by
  have heta := pm.etaFactor_pos m
  rw [BilevelParams.cBarU_def, pm.cBarEta_eq_L_K_sq_mul hμ hμL m K, min_mul_of_nonneg _ _ hLK.le]
  congr 1
  · field_simp [hLK.ne']
  · field_simp [hLK.ne', heta.ne']

/-- Exact `K`-invariance `\bar{c}_u(m, K) L_K² = \bar{c}_u(m, 1) L₁²` for all `K ≥ 1`. -/
theorem BilevelParams.cBarU_mul_L_K_sq_eq (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (hLK1 : 0 < pm.L_K_sq 1) (m K : ℕ) [NeZero K] :
    pm.cBarU m K * pm.L_K_sq K = pm.cBarU m 1 * pm.L_K_sq 1 := by
  have hLK : 0 < pm.L_K_sq K := lt_of_lt_of_le hLK1 (pm.L_K_sq_one_le hμ hμL K)
  rw [cBarU_mul_L_K_sq_eq_min pm hμ hμL m K hLK, cBarU_mul_L_K_sq_eq_min pm hμ hμL m 1 hLK1]

/-- Exact `K`-invariance `\bar{c}_u(m, K) \bar{c}_η(m, K) = \bar{c}_u(m, 1) \bar{c}_η(m, 1)`. -/
theorem BilevelParams.cBarU_mul_cBarEta_eq (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (hLK1 : 0 < pm.L_K_sq 1) (m K : ℕ) [NeZero K] :
    pm.cBarU m K * pm.cBarEta m K = pm.cBarU m 1 * pm.cBarEta m 1 := by
  rw [pm.cBarEta_eq_L_K_sq_mul hμ hμL m K, pm.cBarEta_eq_L_K_sq_mul hμ hμL m 1, ← mul_assoc,
    ← mul_assoc, pm.cBarU_mul_L_K_sq_eq hμ hμL hLK1 m K]

/-- Exact `K`-invariance `L_K² / \bar{c}_η(m, K) = L₁² / \bar{c}_η(m, 1)`. -/
theorem BilevelParams.L_K_sq_div_cBarEta_eq (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (hLK1 : 0 < pm.L_K_sq 1) (m K : ℕ) [NeZero K] :
    pm.L_K_sq K / pm.cBarEta m K = pm.L_K_sq 1 / pm.cBarEta m 1 := by
  have hLK : 0 < pm.L_K_sq K := lt_of_lt_of_le hLK1 (pm.L_K_sq_one_le hμ hμL K)
  have heta := pm.etaFactor_pos m
  rw [pm.cBarEta_eq_L_K_sq_mul hμ hμL m K, pm.cBarEta_eq_L_K_sq_mul hμ hμL m 1]
  field_simp [hLK.ne', hLK1.ne', heta.ne']

/-- Exact `K`-invariance `c_γ(m, K) = c_γ(m, 1)` for all `K ≥ 1`. -/
theorem BilevelParams.cGamma_eq_one (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (hLK1 : 0 < pm.L_K_sq 1) (m K : ℕ) [NeZero K] :
    pm.cGamma m K = pm.cGamma m 1 := by
  rw [BilevelParams.cGamma_def, BilevelParams.cGamma_def]
  have h1 : 8 * pm.L_K_sq K * pm.cBeta m ^ 2 / pm.cBarEta m K =
      8 * (pm.L_K_sq K / pm.cBarEta m K) * pm.cBeta m ^ 2 := by ring
  have h2 : 8 * pm.L_K_sq 1 * pm.cBeta m ^ 2 / pm.cBarEta m 1 =
      8 * (pm.L_K_sq 1 / pm.cBarEta m 1) * pm.cBeta m ^ 2 := by ring
  have h3 : 12 * pm.L_K_sq K * pm.cBarU m K * pm.cBeta m ^ 2 =
      12 * (pm.cBarU m K * pm.L_K_sq K) * pm.cBeta m ^ 2 := by ring
  have h4 : 12 * pm.L_K_sq 1 * pm.cBarU m 1 * pm.cBeta m ^ 2 =
      12 * (pm.cBarU m 1 * pm.L_K_sq 1) * pm.cBeta m ^ 2 := by ring
  rw [h1, h2, h3, h4, pm.L_K_sq_div_cBarEta_eq hμ hμL hLK1 m K,
    pm.cBarU_mul_L_K_sq_eq hμ hμL hLK1 m K]

/-- Antitonicity `\bar{c}_u(m, K) ≤ \bar{c}_u(m, 1)` for `K ≥ 1`. -/
theorem BilevelParams.cBarU_le_one (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (hLK1 : 0 < pm.L_K_sq 1) (m K : ℕ) [NeZero K] :
    pm.cBarU m K ≤ pm.cBarU m 1 := by
  have heta1 : 0 < pm.cBarEta m 1 := by
    rw [pm.cBarEta_eq_L_K_sq_mul hμ hμL m 1]
    exact mul_pos hLK1 (pm.etaFactor_pos m)
  rw [BilevelParams.cBarU_def, BilevelParams.cBarU_def]
  exact min_le_min
    (one_div_le_one_div_of_le (by positivity) (by gcongr; exact pm.L_K_sq_one_le hμ hμL K))
    (one_div_le_one_div_of_le (by positivity) (by gcongr; exact pm.cBarEta_one_le hμ hμL m K))

/-- Inverse-cubic lower bound `\bar{c}_u(m, 1) / K³ ≤ \bar{c}_u(m, K)` for `K ≥ 1`. -/
theorem BilevelParams.cBarU_one_div_cube_le (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (hLK1 : 0 < pm.L_K_sq 1) (m K : ℕ) [NeZero K] :
    pm.cBarU m 1 / (K : ℝ) ^ 3 ≤ pm.cBarU m K := by
  have hLK : 0 < pm.L_K_sq K := lt_of_lt_of_le hLK1 (pm.L_K_sq_one_le hμ hμL K)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast NeZero.pos K
  have hK3_pos : (0 : ℝ) < (K : ℝ) ^ 3 := pow_pos hK_pos 3
  rw [div_le_iff₀ hK3_pos]
  calc pm.cBarU m 1
      = (pm.cBarU m 1 * pm.L_K_sq 1) / pm.L_K_sq 1 := by field_simp [hLK1.ne']
    _ = (pm.cBarU m K * pm.L_K_sq K) / pm.L_K_sq 1 := by
        rw [pm.cBarU_mul_L_K_sq_eq hμ hμL hLK1 m K]
    _ ≤ (pm.cBarU m K * (pm.L_K_sq 1 * (K : ℝ) ^ 3)) / pm.L_K_sq 1 := by
        have hcU_nn : 0 ≤ pm.cBarU m K := by
          have heta := pm.etaFactor_pos m
          rw [BilevelParams.cBarU_def, pm.cBarEta_eq_L_K_sq_mul hμ hμL m K]
          exact le_min (by positivity) (by positivity)
        have hle := pm.L_K_sq_le_L_K_sq_one_mul_cube hμ hμL K
        gcongr
    _ = pm.cBarU m K * (K : ℝ) ^ 3 := by field_simp [hLK1.ne']

private lemma one_sub_three_cBarU_cBarEta_pos (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (hLK1 : 0 < pm.L_K_sq 1) (m K : ℕ) [NeZero K] :
    1 / 2 ≤ 1 - 3 * pm.cBarU m K * pm.cBarEta m K := by
  have hcE : 0 < pm.cBarEta m K := by
    have h1 : 0 < pm.cBarEta m 1 := by
      rw [pm.cBarEta_eq_L_K_sq_mul hμ hμL m 1]
      exact mul_pos hLK1 (pm.etaFactor_pos m)
    exact lt_of_lt_of_le h1 (pm.cBarEta_one_le hμ hμL m K)
  have hle : pm.cBarU m K ≤ 1 / (6 * pm.cBarEta m K) := by
    rw [BilevelParams.cBarU_def]
    exact min_le_right _ _
  have hmul : 3 * pm.cBarU m K * pm.cBarEta m K ≤ 1 / 2 := by
    calc 3 * pm.cBarU m K * pm.cBarEta m K
        ≤ 3 * (1 / (6 * pm.cBarEta m K)) * pm.cBarEta m K := by gcongr
      _ = 1 / 2 := by field_simp [hcE.ne']; norm_num
  linarith

/-- Monotonicity `c_η(m, 1) ≤ c_η(m, K)` for `K ≥ 1`. -/
theorem BilevelParams.cEta_one_le (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) (hLK1 : 0 < pm.L_K_sq 1)
    {m : ℕ} (hm : 0 < m) (K : ℕ) [NeZero K] :
    pm.cEta m 1 ≤ pm.cEta m K := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hden1 : 1 / 2 ≤ 1 - 3 * pm.cBarU m 1 * pm.cBarEta m 1 :=
    one_sub_three_cBarU_cBarEta_pos pm hμ hμL hLK1 m 1
  have hcUE : 3 * pm.cBarU m K * pm.cBarEta m K = 3 * pm.cBarU m 1 * pm.cBarEta m 1 := by
    rw [mul_assoc 3, pm.cBarU_mul_cBarEta_eq hμ hμL hLK1 m K, ← mul_assoc 3]
  rw [BilevelParams.cEta_def, BilevelParams.cEta_def, hcUE]
  exact div_le_div_of_nonneg_right
    (by gcongr; exact pm.cBarEta_one_le hμ hμL m K) (by positivity)

/-- Cubic upper bound `c_η(m, K) ≤ c_η(m, 1) * K³` for `K ≥ 1`. -/
theorem BilevelParams.cEta_le_cEta_one_mul_cube (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) (hLK1 : 0 < pm.L_K_sq 1)
    {m : ℕ} (hm : 0 < m) (K : ℕ) [NeZero K] :
    pm.cEta m K ≤ pm.cEta m 1 * (K : ℝ) ^ 3 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos K)
  have hK3 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ hK1
  have hden1 : 1 / 2 ≤ 1 - 3 * pm.cBarU m 1 * pm.cBarEta m 1 :=
    one_sub_three_cBarU_cBarEta_pos pm hμ hμL hLK1 m 1
  have hnum : 6 * pm.L_f * pm.cBarEta m K + (m : ℝ) ≤
      (6 * pm.L_f * pm.cBarEta m 1 + (m : ℝ)) * (K : ℝ) ^ 3 := by
    calc 6 * pm.L_f * pm.cBarEta m K + (m : ℝ)
        ≤ 6 * pm.L_f * (pm.cBarEta m 1 * (K : ℝ) ^ 3) + (m : ℝ) := by
          gcongr; exact pm.cBarEta_le_cBarEta_one_mul_cube hμ hμL m K
      _ ≤ 6 * pm.L_f * (pm.cBarEta m 1 * (K : ℝ) ^ 3) + (m : ℝ) * (K : ℝ) ^ 3 := by
          linarith [le_mul_of_one_le_right hm_pos.le hK3]
      _ = (6 * pm.L_f * pm.cBarEta m 1 + (m : ℝ)) * (K : ℝ) ^ 3 := by ring
  have hcUE : 3 * pm.cBarU m K * pm.cBarEta m K = 3 * pm.cBarU m 1 * pm.cBarEta m 1 := by
    rw [mul_assoc 3, pm.cBarU_mul_cBarEta_eq hμ hμL hLK1 m K, ← mul_assoc 3]
  rw [BilevelParams.cEta_def, BilevelParams.cEta_def, hcUE, ← mul_div_right_comm]
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-- Key `K`-saving bound: `c_η(m, K) / \bar{c}_η(m, K) ≤ c_η(m, 1) / \bar{c}_η(m, 1)`. -/
theorem BilevelParams.cEta_div_cBarEta_le (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) (hLK1 : 0 < pm.L_K_sq 1)
    {m : ℕ} (hm : 0 < m) (K : ℕ) [NeZero K] :
    pm.cEta m K / pm.cBarEta m K ≤ pm.cEta m 1 / pm.cBarEta m 1 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hcE1 : 0 < pm.cBarEta m 1 := by
    rw [pm.cBarEta_eq_L_K_sq_mul hμ hμL m 1]
    exact mul_pos hLK1 (pm.etaFactor_pos m)
  have hcEK : 0 < pm.cBarEta m K := lt_of_lt_of_le hcE1 (pm.cBarEta_one_le hμ hμL m K)
  have hden1 : 1 / 2 ≤ 1 - 3 * pm.cBarU m 1 * pm.cBarEta m 1 :=
    one_sub_three_cBarU_cBarEta_pos pm hμ hμL hLK1 m 1
  have hid : ∀ n : ℕ, 0 < pm.cBarEta m n →
      pm.cEta m n / pm.cBarEta m n =
        (6 * pm.L_f + (m : ℝ) / pm.cBarEta m n) /
          (3 * pm.L_f * (m : ℝ) * (1 - 3 * pm.cBarU m n * pm.cBarEta m n)) := fun n hn ↦ by
    rw [BilevelParams.cEta_def]
    field_simp [hn.ne']
  have hcUE : 3 * pm.cBarU m K * pm.cBarEta m K = 3 * pm.cBarU m 1 * pm.cBarEta m 1 := by
    rw [mul_assoc 3, pm.cBarU_mul_cBarEta_eq hμ hμL hLK1 m K, ← mul_assoc 3]
  rw [hid K hcEK, hid 1 hcE1, hcUE]
  exact div_le_div_of_nonneg_right
    (by gcongr; exact pm.cBarEta_one_le hμ hμL m K) (by positivity)

/-- Cubic bound `c_η(m, K)² / \bar{c}_η(m, K) ≤ (c_η(m, 1)² / \bar{c}_η(m, 1)) K³`. -/
theorem BilevelParams.cEta_sq_div_cBarEta_le (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) (hLK1 : 0 < pm.L_K_sq 1)
    {m : ℕ} (hm : 0 < m) (K : ℕ) [NeZero K] :
    pm.cEta m K ^ 2 / pm.cBarEta m K ≤ (pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (K : ℝ) ^ 3 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hcE1 : 0 < pm.cBarEta m 1 := by
    rw [pm.cBarEta_eq_L_K_sq_mul hμ hμL m 1]
    exact mul_pos hLK1 (pm.etaFactor_pos m)
  have hcEK : 0 < pm.cBarEta m K := lt_of_lt_of_le hcE1 (pm.cBarEta_one_le hμ hμL m K)
  have hden1 : 1 / 2 ≤ 1 - 3 * pm.cBarU m 1 * pm.cBarEta m 1 :=
    one_sub_three_cBarU_cBarEta_pos pm hμ hμL hLK1 m 1
  have hcEta1 : 0 < pm.cEta m 1 := by
    rw [BilevelParams.cEta_def]; positivity
  have hcEtaK : 0 < pm.cEta m K := lt_of_lt_of_le hcEta1 (pm.cEta_one_le hμ hμL hLf hLK1 hm K)
  calc pm.cEta m K ^ 2 / pm.cBarEta m K
      = pm.cEta m K * (pm.cEta m K / pm.cBarEta m K) := by ring
    _ ≤ (pm.cEta m 1 * (K : ℝ) ^ 3) * (pm.cEta m 1 / pm.cBarEta m 1) :=
        mul_le_mul (pm.cEta_le_cEta_one_mul_cube hμ hμL hLf hLK1 hm K)
          (pm.cEta_div_cBarEta_le hμ hμL hLf hLK1 hm K)
          (div_nonneg hcEtaK.le hcEK.le) (by positivity)
    _ = (pm.cEta m 1 ^ 2 / pm.cBarEta m 1) * (K : ℝ) ^ 3 := by ring

/-- Upper bound `6 \bar{c}_u(m, K) c_η(m, K)² ≤ c_η(m, K)² / \bar{c}_η(m, K)`. -/
theorem BilevelParams.six_cBarU_cEta_sq_le (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (hLK1 : 0 < pm.L_K_sq 1) (m K : ℕ) [NeZero K] :
    6 * pm.cBarU m K * pm.cEta m K ^ 2 ≤ pm.cEta m K ^ 2 / pm.cBarEta m K := by
  have hcEK : 0 < pm.cBarEta m K := by
    have hcE1 : 0 < pm.cBarEta m 1 := by
      rw [pm.cBarEta_eq_L_K_sq_mul hμ hμL m 1]
      exact mul_pos hLK1 (pm.etaFactor_pos m)
    exact lt_of_lt_of_le hcE1 (pm.cBarEta_one_le hμ hμL m K)
  have hle : pm.cBarU m K ≤ 1 / (6 * pm.cBarEta m K) := by
    rw [BilevelParams.cBarU_def]
    exact min_le_right _ _
  calc 6 * pm.cBarU m K * pm.cEta m K ^ 2
      ≤ 6 * (1 / (6 * pm.cBarEta m K)) * pm.cEta m K ^ 2 := by gcongr
    _ = pm.cEta m K ^ 2 / pm.cBarEta m K := by field_simp [hcEK.ne']

/-- Inverse-cubic lower bound `α_max(m, 1, λ) / K³ ≤ α_max(m, K, λ)` for all `K ≥ 1`. -/
theorem BilevelParams.alphaMax_one_div_cube_le (pm : BilevelParams) (hμ : 0 < pm.μ_g)
    (hμL : pm.μ_g < pm.L_g) (hC : 0 < pm.C_gxy) (hLf : 0 < pm.L_f)
    (hLK1 : 0 < pm.L_K_sq 1) {m : ℕ} (hm : 0 < m) (K : ℕ) [NeZero K]
    {lam : ℝ} (hlam : lam < 1) :
    pm.alphaMax m 1 lam / (K : ℝ) ^ 3 ≤ pm.alphaMax m K lam := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos K)
  have hK3 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ hK1
  have hK3_pos : (0 : ℝ) < (K : ℝ) ^ 3 := by positivity
  have hL : 0 < pm.L_g := hμ.trans hμL
  have hLy : 0 < pm.L_y := by rw [BilevelParams.L_y_def, argMinLipConst_apply]; positivity
  have hLl : 0 < pm.L_l := by
    rw [BilevelParams.L_l_def, hypergradLipConst_apply, ← BilevelParams.L_f_def]; positivity
  have hLmu : 0 < pm.L_mu_g := by rw [BilevelParams.L_mu_g_def]; positivity
  have hcY : 0 < pm.cBarY m := by
    rw [BilevelParams.cBarY_def, lt_min_iff]
    exact ⟨Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr (by positivity)⟩
  have hcB : 0 < pm.cBeta m := by rw [BilevelParams.cBeta_def]; positivity
  have hcG : 0 < pm.cBarGamma m := by
    rw [BilevelParams.cBarGamma_def]
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hcE1 : 0 < pm.cBarEta m 1 := by
    rw [pm.cBarEta_eq_L_K_sq_mul hμ hμL m 1]
    exact mul_pos hLK1 (pm.etaFactor_pos m)
  have hLK : 0 < pm.L_K_sq K := lt_of_lt_of_le hLK1 (pm.L_K_sq_one_le hμ hμL K)
  have hcEK : 0 < pm.cBarEta m K := lt_of_lt_of_le hcE1 (pm.cBarEta_one_le hμ hμL m K)
  have hcU1 : 0 < pm.cBarU m 1 := by rw [BilevelParams.cBarU_def]; positivity
  have hcUK : 0 < pm.cBarU m K := by rw [BilevelParams.cBarU_def]; positivity
  have hden1 : 1 / 2 ≤ 1 - 3 * pm.cBarU m 1 * pm.cBarEta m 1 :=
    one_sub_three_cBarU_cBarEta_pos pm hμ hμL hLK1 m 1
  have hcEta1 : 0 < pm.cEta m 1 := by rw [BilevelParams.cEta_def]; positivity
  have hcEtaK : 0 < pm.cEta m K := lt_of_lt_of_le hcEta1 (pm.cEta_one_le hμ hμL hLf hLK1 hm K)
  have hcGam1 : 0 < pm.cGamma m 1 := by rw [BilevelParams.cGamma_def]; positivity
  conv_rhs => rw [BilevelParams.alphaMax_def]
  repeat' refine le_min ?_ ?_
  · exact (div_le_self (Real.sqrt_nonneg _) hK3).trans'
      (div_le_div_of_nonneg_right (alphaMax_le_b1 pm m 1 lam) hK3_pos.le)
  · calc pm.alphaMax m 1 lam / (K : ℝ) ^ 3
        ≤ (pm.cBarU m 1 * (1 - lam) ^ 3 / 40) / (K : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (alphaMax_le_b2 pm m 1 lam) hK3_pos.le
      _ = (pm.cBarU m 1 / (K : ℝ) ^ 3) * (1 - lam) ^ 3 / 40 := by ring
      _ ≤ pm.cBarU m K * (1 - lam) ^ 3 / 40 := by
          gcongr; exact pm.cBarU_one_div_cube_le hμ hμL hLK1 m K
  · calc pm.alphaMax m 1 lam / (K : ℝ) ^ 3
        ≤ (pm.cBarU m 1 * (1 - lam) * pm.L_mu_g * pm.cBeta m /
            (40 * pm.L_y ^ 2 * pm.cBarY m)) / (K : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (alphaMax_le_b3 pm m 1 lam) hK3_pos.le
      _ = (pm.cBarU m 1 / (K : ℝ) ^ 3) * (1 - lam) * pm.L_mu_g * pm.cBeta m /
            (40 * pm.L_y ^ 2 * pm.cBarY m) := by ring
      _ ≤ pm.cBarU m K * (1 - lam) * pm.L_mu_g * pm.cBeta m /
            (40 * pm.L_y ^ 2 * pm.cBarY m) := by
          gcongr; exact pm.cBarU_one_div_cube_le hμ hμL hLK1 m K
  · calc pm.alphaMax m 1 lam / (K : ℝ) ^ 3
        ≤ (pm.cBarU m 1 * (1 - lam) * pm.cBarEta m 1 / (80 * pm.L_K_sq 1)) / (K : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (alphaMax_le_b4 pm m 1 lam) hK3_pos.le
      _ = pm.cBarU m 1 * pm.cBarEta m 1 * (1 - lam) / (80 * (pm.L_K_sq 1 * (K : ℝ) ^ 3)) := by
          ring
      _ ≤ pm.cBarU m 1 * pm.cBarEta m 1 * (1 - lam) / (80 * pm.L_K_sq K) := by
          gcongr; exact pm.L_K_sq_le_L_K_sq_one_mul_cube hμ hμL K
      _ = pm.cBarU m K * (1 - lam) * pm.cBarEta m K / (80 * pm.L_K_sq K) := by
          have hinv := pm.cBarU_mul_cBarEta_eq hμ hμL hLK1 m K
          have h1 : pm.cBarU m 1 * pm.cBarEta m 1 * (1 - lam) =
              pm.cBarU m K * pm.cBarEta m K * (1 - lam) := by rw [hinv]
          rw [h1]; ring
  · calc pm.alphaMax m 1 lam / (K : ℝ) ^ 3
        ≤ (pm.cBarU m 1 * (1 - lam) * pm.cBarGamma m / (80 * pm.L_g ^ 2)) / (K : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (alphaMax_le_b5 pm m 1 lam) hK3_pos.le
      _ = (pm.cBarU m 1 / (K : ℝ) ^ 3) * (1 - lam) * pm.cBarGamma m / (80 * pm.L_g ^ 2) := by
          ring
      _ ≤ pm.cBarU m K * (1 - lam) * pm.cBarGamma m / (80 * pm.L_g ^ 2) := by
          gcongr; exact pm.cBarU_one_div_cube_le hμ hμL hLK1 m K
  · exact (div_le_self (by positivity) hK3).trans'
      (div_le_div_of_nonneg_right (alphaMax_le_b6 pm m 1 lam) hK3_pos.le)
  · exact (div_le_self (by positivity) hK3).trans'
      (div_le_div_of_nonneg_right (alphaMax_le_b7 pm m 1 lam) hK3_pos.le)
  · have hsq_le : Real.sqrt ((1 - lam) ^ 2 / (120 * pm.L_K_sq 1)) / (K : ℝ) ^ 3 ≤
        Real.sqrt ((1 - lam) ^ 2 / (120 * pm.L_K_sq K)) := by
      have hsqrtK : Real.sqrt ((K : ℝ) ^ 3) ≤ (K : ℝ) ^ 3 := by
        rw [Real.sqrt_le_iff]
        exact ⟨hK3_pos.le, by nlinarith⟩
      have hdiv_le : Real.sqrt ((1 - lam) ^ 2 / (120 * pm.L_K_sq 1)) / (K : ℝ) ^ 3 ≤
          Real.sqrt ((1 - lam) ^ 2 / (120 * pm.L_K_sq 1)) / Real.sqrt ((K : ℝ) ^ 3) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hK3_pos) hsqrtK
      have hdiv_sqrt : Real.sqrt ((1 - lam) ^ 2 / (120 * pm.L_K_sq 1)) / Real.sqrt ((K : ℝ) ^ 3) =
          Real.sqrt ((1 - lam) ^ 2 / (120 * (pm.L_K_sq 1 * (K : ℝ) ^ 3))) := by
        rw [← Real.sqrt_div (by positivity), div_div]
        congr 2; ring
      have hmono : Real.sqrt ((1 - lam) ^ 2 / (120 * (pm.L_K_sq 1 * (K : ℝ) ^ 3))) ≤
          Real.sqrt ((1 - lam) ^ 2 / (120 * pm.L_K_sq K)) := by
        refine Real.sqrt_le_sqrt ?_
        gcongr
        exact pm.L_K_sq_le_L_K_sq_one_mul_cube hμ hμL K
      exact hdiv_le.trans (hdiv_sqrt ▸ hmono)
    exact (div_le_div_of_nonneg_right (alphaMax_le_b8 pm m 1 lam) hK3_pos.le).trans hsq_le
  · have hinv : 240 * pm.cBarU m K * pm.L_K_sq K * (m : ℝ) =
        240 * pm.cBarU m 1 * pm.L_K_sq 1 * (m : ℝ) := by
      have h1 := pm.cBarU_mul_L_K_sq_eq hμ hμL hLK1 m K
      calc 240 * pm.cBarU m K * pm.L_K_sq K * (m : ℝ)
          = 240 * (pm.cBarU m K * pm.L_K_sq K) * (m : ℝ) := by ring
        _ = 240 * (pm.cBarU m 1 * pm.L_K_sq 1) * (m : ℝ) := by rw [h1]
        _ = 240 * pm.cBarU m 1 * pm.L_K_sq 1 * (m : ℝ) := by ring
    calc pm.alphaMax m 1 lam / (K : ℝ) ^ 3
        ≤ ((1 - lam) / (240 * pm.cBarU m 1 * pm.L_K_sq 1 * (m : ℝ))) / (K : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (alphaMax_le_b9 pm m 1 lam) hK3_pos.le
      _ ≤ (1 - lam) / (240 * pm.cBarU m 1 * pm.L_K_sq 1 * (m : ℝ)) :=
          div_le_self (by positivity) hK3
      _ = (1 - lam) / (240 * pm.cBarU m K * pm.L_K_sq K * (m : ℝ)) := by rw [hinv]
  · have hinv : 36 * (pm.μ_g + pm.L_g) * pm.cBarU m K * pm.L_K_sq K * pm.cBeta m =
        36 * (pm.μ_g + pm.L_g) * pm.cBarU m 1 * pm.L_K_sq 1 * pm.cBeta m := by
      have h1 := pm.cBarU_mul_L_K_sq_eq hμ hμL hLK1 m K
      calc 36 * (pm.μ_g + pm.L_g) * pm.cBarU m K * pm.L_K_sq K * pm.cBeta m
          = 36 * (pm.μ_g + pm.L_g) * (pm.cBarU m K * pm.L_K_sq K) * pm.cBeta m := by ring
        _ = 36 * (pm.μ_g + pm.L_g) * (pm.cBarU m 1 * pm.L_K_sq 1) * pm.cBeta m := by rw [h1]
        _ = 36 * (pm.μ_g + pm.L_g) * pm.cBarU m 1 * pm.L_K_sq 1 * pm.cBeta m := by ring
    calc pm.alphaMax m 1 lam / (K : ℝ) ^ 3
        ≤ (pm.cBarY m * (1 - lam) /
            (36 * (pm.μ_g + pm.L_g) * pm.cBarU m 1 * pm.L_K_sq 1 * pm.cBeta m)) /
            (K : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (alphaMax_le_b10 pm m 1 lam) hK3_pos.le
      _ ≤ pm.cBarY m * (1 - lam) /
            (36 * (pm.μ_g + pm.L_g) * pm.cBarU m 1 * pm.L_K_sq 1 * pm.cBeta m) :=
          div_le_self (by positivity) hK3
      _ = pm.cBarY m * (1 - lam) /
            (36 * (pm.μ_g + pm.L_g) * pm.cBarU m K * pm.L_K_sq K * pm.cBeta m) := by
          rw [hinv]
  · exact (div_le_self (by positivity) hK3).trans'
      (div_le_div_of_nonneg_right (alphaMax_le_b11 pm m 1 lam) hK3_pos.le)
  · have hsqrtK : Real.sqrt ((K : ℝ) ^ 3) ≤ (K : ℝ) ^ 3 := by
      rw [Real.sqrt_le_iff]
      exact ⟨hK3_pos.le, by nlinarith⟩
    have hsqrt_eta : Real.sqrt (pm.cEta m K) ≤ Real.sqrt (pm.cEta m 1) * (K : ℝ) ^ 3 := by
      calc Real.sqrt (pm.cEta m K)
          ≤ Real.sqrt (pm.cEta m 1 * (K : ℝ) ^ 3) :=
            Real.sqrt_le_sqrt (pm.cEta_le_cEta_one_mul_cube hμ hμL hLf hLK1 hm K)
        _ = Real.sqrt (pm.cEta m 1) * Real.sqrt ((K : ℝ) ^ 3) :=
            Real.sqrt_mul hcEta1.le _
        _ ≤ Real.sqrt (pm.cEta m 1) * (K : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left hsqrtK (Real.sqrt_nonneg _)
    calc pm.alphaMax m 1 lam / (K : ℝ) ^ 3
        ≤ (1 / Real.sqrt (pm.cEta m 1)) / (K : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (alphaMax_le_b12 pm m 1 lam) hK3_pos.le
      _ = 1 / (Real.sqrt (pm.cEta m 1) * (K : ℝ) ^ 3) := by ring
      _ ≤ 1 / Real.sqrt (pm.cEta m K) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr hcEtaK) hsqrt_eta
  · rw [pm.cGamma_eq_one hμ hμL hLK1 m K]
    exact (div_le_self (by positivity) hK3).trans'
      (div_le_div_of_nonneg_right (alphaMax_le_b13 pm m 1 lam) hK3_pos.le)
  · exact (div_le_self (by positivity) hK3).trans'
      (div_le_div_of_nonneg_right (alphaMax_le_b14 pm m 1 lam) hK3_pos.le)

end KScaling

/-! ### 3. Initial Base Potential Bound at `t = 0` -/

section InitialPotential

variable {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace Ξ] [MeasurableSpace Ζ]

/-- Explicit `t = 0` upper bound on the expected base Lyapunov potential `𝔼[𝔅_0]` separating
`K`-independent initialization geometry, `ω^{1/3}` consensus weighting, and `σ_f²`. -/
theorem integral_potentialBase_zero_le
    {P : DecentralizedBilevelProblem ι E F}
    (net : ConsensusNetwork ι)
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K]
    (ω_shift : ℝ) (init : DiamondInit ι E F)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    (hlam : net.lam < 1) (hω : 2 ≤ ω_shift) (T : ℕ) :
    let m := Fintype.card ι
    let sched := pm.theoremSchedule m K ω_shift
    let iter := diamondIter net fStoch gStoch pm.L_g K sched init
    let μ := algMeasure T π_f π_g K
    ∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ ≤
      P.globalUpperObj (Matrix.consensusMean init.x0) +
        pm.cBarY m * ‖init.y0 - P.yStarStack init.x0‖ ^ 2 +
        (6 / (1 - net.lam) * ω_shift ^ (1 / 3 : ℝ)) *
          ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2 +
        3 * pm.cBarU m 1 *
          (∑ i : ι, ‖surrogateHypergrad (P.f i) (P.g i) (init.x0 i) (init.y0 i)‖ ^ 2 +
            (m : ℝ) * (pm.C_gxy * pm.C_fy / pm.μ_g) ^ 2 + (m : ℝ) * pm.σ_f ^ 2) := by
  dsimp only
  set m := Fintype.card ι
  set sched := pm.theoremSchedule m K ω_shift
  set iter := diamondIter net fStoch gStoch pm.L_g K sched init
  let μ := algMeasure T π_f π_g K
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have h1lam : 0 < 1 - net.lam := sub_pos.mpr hlam
  have hLK1 : 0 < pm.L_K_sq 1 := pm.L_K_sq_pos hup hlo hμL hLf 1
  have hcU_le1 : pm.cBarU m K ≤ pm.cBarU m 1 :=
    pm.cBarU_le_one hlo.μ_g_pos hμL hLK1 m K
  have hcU_pos : 0 < pm.cBarU m K := pm.cBarU_pos hup hlo hμL hLf m K
  have hcX_eq : cBarX net.lam (alphaSeq ω_shift 0) = 6 / (1 - net.lam) * ω_shift ^ (1 / 3 : ℝ) := by
    have hα0 : 0 < alphaSeq ω_shift 0 := alphaSeq_pos hω (by omega)
    have hinv := one_div_alphaSeq_eq hω (by omega : (-1 : ℤ) ≤ 0)
    simp only [Int.cast_zero, add_zero] at hinv
    rw [cBarX_apply, ← hinv]
    field_simp [h1lam.ne', hα0.ne']
  let s0 : StackVec ι E := WithLp.toLp 2 fun i ↦
    surrogateHypergrad (P.f i) (P.g i) (init.x0 i) (init.y0 i)
  let b0 : StackVec ι E := WithLp.toLp 2 fun i ↦
    biasVec P π_f π_g fStoch gStoch pm.L_g K i (init.x0 i) (init.y0 i)
  have hs0_sq : ‖s0‖ ^ 2 =
      ∑ i : ι, ‖surrogateHypergrad (P.f i) (P.g i) (init.x0 i) (init.y0 i)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
  have hb0_sq : ‖b0‖ ^ 2 ≤ (m : ℝ) * (pm.C_gxy * pm.C_fy / pm.μ_g) ^ 2 := by
    have hL : 0 < pm.L_g := hlo.μ_g_pos.trans hμL
    have hq0 : 0 ≤ 1 - pm.μ_g / pm.L_g := sub_nonneg.mpr ((div_le_one hL).mpr hμL.le)
    have hq1 : 1 - pm.μ_g / pm.L_g ≤ 1 := by
      have : 0 ≤ pm.μ_g / pm.L_g := div_nonneg hlo.μ_g_pos.le hL.le
      linarith
    have hpow1 : (1 - pm.μ_g / pm.L_g) ^ K ≤ 1 := pow_le_one₀ hq0 hq1
    have hconst_nn : 0 ≤ pm.C_gxy * pm.C_fy / pm.μ_g :=
      div_nonneg (mul_nonneg hlo.C_gxy_pos.le hup.C_fy_nonneg) hlo.μ_g_pos.le
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : ι, ‖b0 i‖ ^ 2
        ≤ ∑ _i : ι, (pm.C_gxy * pm.C_fy / pm.μ_g) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          calc ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i (init.x0 i) (init.y0 i)‖
              ≤ pm.C_gxy * pm.C_fy / pm.μ_g * (1 - pm.μ_g / pm.L_g) ^ K :=
                norm_biasVec_le hup hlo hμL.le horacle i (init.x0 i) (init.y0 i)
            _ ≤ pm.C_gxy * pm.C_fy / pm.μ_g * 1 :=
                mul_le_mul_of_nonneg_left hpow1 hconst_nn
            _ = pm.C_gxy * pm.C_fy / pm.μ_g := mul_one _
      _ = (m : ℝ) * (pm.C_gxy * pm.C_fy / pm.μ_g) ^ 2 := by simp [m, nsmul_eq_mul]
  have hp_pt : ∀ ω : AlgSample T ι Ξ Ζ K,
      ‖(iter ω 0).u - Matrix.consensusBroadcast (Matrix.consensusMean (iter ω 0).u)‖ ^ 2 ≤
        3 * ‖errF P π_f π_g fStoch gStoch pm.L_g K (iter ω 0)‖ ^ 2 +
          3 * ‖s0‖ ^ 2 + 3 * ‖b0‖ ^ 2 := fun ω ↦ by
    have hle1 : ‖(iter ω 0).u - Matrix.consensusBroadcast (Matrix.consensusMean (iter ω 0).u)‖ ^ 2 ≤
        ‖(iter ω 0).p‖ ^ 2 := by
      have h_le := Matrix.norm_sub_consensusBroadcast_le (iter ω 0).u
      rw [show (iter ω 0).u = (iter ω 0).p from diamondIter_u_zero _ _ _ _ _ _ _ _] at h_le ⊢
      exact pow_le_pow_left₀ (norm_nonneg _) h_le 2
    have hsplit : (iter ω 0).p =
        errF P π_f π_g fStoch gStoch pm.L_g K (iter ω 0) + s0 + b0 := by
      ext i
      rw [PiLp.add_apply, PiLp.add_apply, errF_apply]
      change (iter ω 0).p i =
        ((iter ω 0).p i -
            surrogateHypergrad (P.f i) (P.g i) ((iter ω 0).x i) ((iter ω 0).y i) -
            biasVec P π_f π_g fStoch gStoch pm.L_g K i ((iter ω 0).x i) ((iter ω 0).y i)) +
          surrogateHypergrad (P.f i) (P.g i) (init.x0 i) (init.y0 i) +
          biasVec P π_f π_g fStoch gStoch pm.L_g K i (init.x0 i) (init.y0 i)
      rw [show (iter ω 0).x = init.x0 from diamondIter_x_zero _ _ _ _ _ _ _ _,
          show (iter ω 0).y = init.y0 from diamondIter_y_zero _ _ _ _ _ _ _ _]
      abel
    have h3 := norm_add3_sq_le_three' (errF P π_f π_g fStoch gStoch pm.L_g K (iter ω 0)) s0 b0
    rw [← hsplit] at h3
    exact hle1.trans h3
  set c_det : ℝ := P.globalUpperObj (Matrix.consensusMean init.x0) +
    pm.cBarY m * ‖init.y0 - P.yStarStack init.x0‖ ^ 2 +
    (6 / (1 - net.lam) * ω_shift ^ (1 / 3 : ℝ)) *
      ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2
  have hpt : ∀ ω : AlgSample T ι Ξ Ζ K,
      potentialBase P net pm K ω_shift 0 (iter ω 0) ≤
        c_det + 3 * pm.cBarU m K * ‖errF P π_f π_g fStoch gStoch pm.L_g K (iter ω 0)‖ ^ 2 +
          pm.cBarU m K * (3 * ‖s0‖ ^ 2 + 3 * ‖b0‖ ^ 2) := fun ω ↦ by
    have hp0 := hp_pt ω
    have hmul := mul_le_mul_of_nonneg_left hp0 hcU_pos.le
    rw [potentialBase_apply, Nat.cast_zero, hcX_eq]
    simp only [iter, diamondIter_x_zero, diamondIter_y_zero]
    change P.globalUpperObj (Matrix.consensusMean init.x0) +
        pm.cBarY m * ‖init.y0 - P.yStarStack init.x0‖ ^ 2 +
        6 / (1 - net.lam) * ω_shift ^ (1 / 3 : ℝ) *
          ‖init.x0 - Matrix.consensusBroadcast (Matrix.consensusMean init.x0)‖ ^ 2 +
        pm.cBarU m K * ‖(iter ω 0).u -
          Matrix.consensusBroadcast (Matrix.consensusMean (iter ω 0).u)‖ ^ 2 ≤ _
    dsimp only [c_det]
    linarith
  have h_lhs : Integrable (fun ω ↦ potentialBase P net pm K ω_shift 0 (iter ω 0)) μ :=
    integrable_potentialBase net sched init ω_shift hup hlo hμL horacle hsf hsg (Nat.zero_le T)
  have hef : Integrable (fun ω ↦ ‖errF P π_f π_g fStoch gStoch pm.L_g K (iter ω 0)‖ ^ 2) μ :=
    integrable_norm_errF_sq net sched init hup hlo hμL horacle hsf hsg (Nat.zero_le T)
  have h_rhs : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      c_det + 3 * pm.cBarU m K * ‖errF P π_f π_g fStoch gStoch pm.L_g K (iter ω 0)‖ ^ 2 +
        pm.cBarU m K * (3 * ‖s0‖ ^ 2 + 3 * ‖b0‖ ^ 2)) μ :=
    ((integrable_const c_det).add (hef.const_mul (3 * pm.cBarU m K))).add (integrable_const _)
  have hint := integral_mono h_lhs h_rhs hpt
  have h_rhs_eq : ∫ ω : AlgSample T ι Ξ Ζ K,
      (c_det + 3 * pm.cBarU m K * ‖errF P π_f π_g fStoch gStoch pm.L_g K (iter ω 0)‖ ^ 2 +
        pm.cBarU m K * (3 * ‖s0‖ ^ 2 + 3 * ‖b0‖ ^ 2)) ∂μ =
      c_det + 3 * pm.cBarU m K *
        (∫ ω, ‖errF P π_f π_g fStoch gStoch pm.L_g K (iter ω 0)‖ ^ 2 ∂μ) +
        pm.cBarU m K * (3 * ‖s0‖ ^ 2 + 3 * ‖b0‖ ^ 2) := by
    have hi1 : Integrable (fun _ : AlgSample T ι Ξ Ζ K ↦ c_det) μ := integrable_const _
    have hi2 : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
        3 * pm.cBarU m K * ‖errF P π_f π_g fStoch gStoch pm.L_g K (iter ω 0)‖ ^ 2) μ :=
      hef.const_mul _
    have hi3 : Integrable (fun _ : AlgSample T ι Ξ Ζ K ↦
        pm.cBarU m K * (3 * ‖s0‖ ^ 2 + 3 * ‖b0‖ ^ 2)) μ := integrable_const _
    have ha1 := integral_add (hi1.add hi2) hi3
    have ha2 := integral_add hi1 hi2
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [ha1, ha2, integral_const_mul, integral_const, integral_const, probReal_univ, one_smul,
      one_smul]
  have hf0 := integral_norm_errF_zero_sq_le net sched init horacle hsg
    (BilevelParams.theoremSchedule_η_zero pm m K ω_shift) T
  have hsum_nn : 0 ≤ ‖s0‖ ^ 2 + (m : ℝ) * (pm.C_gxy * pm.C_fy / pm.μ_g) ^ 2 +
      (m : ℝ) * pm.σ_f ^ 2 := by positivity
  calc ∫ ω, potentialBase P net pm K ω_shift 0 (iter ω 0) ∂μ
      ≤ c_det + 3 * pm.cBarU m K *
          (∫ ω, ‖errF P π_f π_g fStoch gStoch pm.L_g K (iter ω 0)‖ ^ 2 ∂μ) +
          pm.cBarU m K * (3 * ‖s0‖ ^ 2 + 3 * ‖b0‖ ^ 2) := hint.trans_eq h_rhs_eq
    _ ≤ c_det + 3 * pm.cBarU m K * ((m : ℝ) * pm.σ_f ^ 2) +
          pm.cBarU m K * (3 * ‖s0‖ ^ 2 + 3 * ((m : ℝ) * (pm.C_gxy * pm.C_fy / pm.μ_g) ^ 2)) := by
        gcongr
    _ = c_det + 3 * pm.cBarU m K *
          (‖s0‖ ^ 2 + (m : ℝ) * (pm.C_gxy * pm.C_fy / pm.μ_g) ^ 2 + (m : ℝ) * pm.σ_f ^ 2) := by
        ring
    _ ≤ c_det + 3 * pm.cBarU m 1 *
          (‖s0‖ ^ 2 + (m : ℝ) * (pm.C_gxy * pm.C_fy / pm.μ_g) ^ 2 + (m : ℝ) * pm.σ_f ^ 2) := by
        gcongr
    _ = _ := by
        rw [← hs0_sq]

end InitialPotential

end Papers.arxiv_2212_02376

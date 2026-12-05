module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Francisco N. C. Sobral,
   "Polynomial worst-case iteration complexity of quasi-Newton primal-dual interior point
   algorithms for linear programming", arXiv:2208.08771, https://arxiv.org/abs/2208.08771.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08771.InfeasibleBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infeasible Quasi-Newton Polynomial Complexity (`arXiv:2208.08771`)

Implements the second half of Section 4 (`infeas`, `gs2.tex:3227-3599`) of Gondzio and Sobral
(2022) on `PaperLib.Optimization.InteriorPoint.{StandardFormQP, InfeasibleComplexity}`:

1. Complexity constants `infeasibleKappa` (`κ`), `infeasibleC5` (`C_5`),
   `infeasible_constants_valid`, and `infeasibleGammaLowerBound`.
2. Repaired Theorem `t:inf:complex` (`infeasible_qn_step_inequalities`), proving the four step
   inequalities where `t:inf:complex:e3` and `t:inf:complex:e4` use the intended post-QN iterate
   `xk2 i * zk2 i = (xk1 + αbar • dxk1) i * (zk1 + αbar • dzk1) i`.
3. Theorem `t:inf:complex2` (`infeasible_qn_sufficient_decrease`) and the `O(n⁵)` worst-case
   iteration complexity theorem `infeasible_O_n5_complexity`.

See `Papers.arxiv_2208_08771.InfeasibleNonVacuity` for the `Fin 3` joint non-vacuity witness
and `Papers.arxiv_2208_08771.InfeasibleErratum` for the Case-1 disproofs.
-/

public section

namespace Papers.arxiv_2208_08771

open Optimization.InteriorPoint
open scoped Matrix

section ComplexityConstants

/-- Constant `κ = 2 ω² + C₆²` from Theorem `t:inf:complex` (`gs2.tex:3309`). -/
def infeasibleKappa (ω C6 : ℝ) : ℝ :=
  2 * ω ^ 2 + C6 ^ 2

theorem infeasibleKappa_def (ω C6 : ℝ) :
    infeasibleKappa ω C6 = 2 * ω ^ 2 + C6 ^ 2 := by rfl

/-- Positivity of `infeasibleKappa` when `0 < C6`. -/
theorem infeasibleKappa_pos {ω C6 : ℝ} (hC6 : 0 < C6) : 0 < infeasibleKappa ω C6 := by
  rw [infeasibleKappa_def]; positivity

/-- `infeasibleKappa ≥ 1` whenever `1 ≤ C6`. -/
theorem one_le_infeasibleKappa {ω C6 : ℝ} (hC6 : 1 ≤ C6) : 1 ≤ infeasibleKappa ω C6 := by
  rw [infeasibleKappa_def]; nlinarith [sq_nonneg ω]

/-- Constant `C₅ = C₃⁻¹ σ_min (C₃⁻¹ σ_min + ((1 + γ) / (1 - γ)) κ)⁻¹` from Theorem
`t:inf:complex` (`gs2.tex:3456-3457`). -/
noncomputable def infeasibleC5 (γ C3 σMin κ : ℝ) : ℝ :=
  (C3⁻¹ * σMin) * (C3⁻¹ * σMin + ((1 + γ) / (1 - γ)) * κ)⁻¹

theorem infeasibleC5_def (γ C3 σMin κ : ℝ) :
    infeasibleC5 γ C3 σMin κ =
      (C3⁻¹ * σMin) * (C3⁻¹ * σMin + ((1 + γ) / (1 - γ)) * κ)⁻¹ := by rfl

/-- Positivity of `infeasibleC5` under standard parameter assumptions. -/
theorem infeasibleC5_pos {γ C3 σMin κ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hC3 : 0 < C3) (hσMin : 0 < σMin) (hκ : 0 ≤ κ) :
    0 < infeasibleC5 γ C3 σMin κ := by
  rw [infeasibleC5_def]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  positivity

/-- Upper bound `C₅ ≤ σ_min * (1 - γ)` when `0 < γ < 1`, `1 ≤ C₃`, `0 < σ_min`, `1 ≤ κ`. -/
theorem infeasibleC5_le_sigma_mul {γ C3 σMin κ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hC3 : 1 ≤ C3) (hσMin : 0 < σMin) (hκ : 1 ≤ κ) :
    infeasibleC5 γ C3 σMin κ ≤ σMin * (1 - γ) := by
  rw [infeasibleC5_def]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hC3_pos : 0 < C3 := by linarith
  have hinv_le : C3⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC3
  have hnum : C3⁻¹ * σMin ≤ σMin := mul_le_of_le_one_left hσMin.le hinv_le
  have hden_ge : 1 / (1 - γ) ≤ C3⁻¹ * σMin + ((1 + γ) / (1 - γ)) * κ := by
    have h1 : 1 / (1 - γ) ≤ (1 + γ) / (1 - γ) :=
      div_le_div_of_nonneg_right (by linarith) h1γ.le
    have h2 : (1 + γ) / (1 - γ) ≤ ((1 + γ) / (1 - γ)) * κ :=
      le_mul_of_one_le_right (div_nonneg (by positivity) h1γ.le) hκ
    have h3 : 0 ≤ C3⁻¹ * σMin := by positivity
    linarith
  have hinv_den : (C3⁻¹ * σMin + ((1 + γ) / (1 - γ)) * κ)⁻¹ ≤ 1 - γ := by
    have h1 := inv_anti₀ (div_pos one_pos h1γ) hden_ge
    simpa only [one_div, inv_inv] using h1
  exact mul_le_mul hnum hinv_den (by positivity) hσMin.le

/-- Every point `C₅ / n⁵` lies below the Newton stepsize threshold `δ̄ / n²`. -/
theorem infeasibleC5_le_newtonDelta {γ β C3 σMin σMax αDec : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ : 1 ≤ β) (hC3 : 1 ≤ C3)
    (hσMin : 0 < σMin) (_hσMax : σMax < 1) (hσMinMax : σMin ≤ σMax)
    (hαDec : 0 < αDec) (hdec : αDec + σMax ≤ 1 - σMin) :
    let ω := infeasibleOmega γ β
    let C6 := infeasibleC6 γ β σMax C3
    let κ := infeasibleKappa ω C6
    let C5 := infeasibleC5 γ C3 σMin κ
    C5 ≤ infeasibleNewtonDelta γ β σMin σMax αDec ∧
      C5 < ((1 + C3) * ω ^ 2)⁻¹ := by
  intro ω C6 κ C5
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hC3_pos : 0 < C3 := by linarith
  have hσMax_nn : 0 ≤ σMax := hσMin.le.trans hσMinMax
  have hω_pos : 0 < ω := infeasibleOmega_pos hγ0 (by linarith)
  have hC6_ge : 1 ≤ C6 := one_le_infeasibleC6 hγ0 hγ1.le hβ hσMax_nn hC3_pos
  have hκ_ge1 : 1 ≤ κ := one_le_infeasibleKappa hC6_ge
  have hκ_ge2 : 2 * ω ^ 2 < κ := by
    dsimp only [κ, infeasibleKappa]
    linarith [sq_pos_of_pos (by linarith : 0 < C6)]
  have hden_pos : 0 < C3⁻¹ * σMin + ((1 + γ) / (1 - γ)) * κ := by positivity
  have hC5_le_one : C5 ≤ 1 := by
    dsimp only [C5, infeasibleC5]
    rw [← div_eq_mul_inv, div_le_one hden_pos]
    linarith [show 0 ≤ ((1 + γ) / (1 - γ)) * κ by positivity]
  have hC5_nbhd : C5 ≤ σMin * (1 - γ) / (ω ^ 2 * (1 + γ)) := by
    dsimp only [C5, infeasibleC5]
    have hnum : C3⁻¹ * σMin ≤ σMin :=
      mul_le_of_le_one_left hσMin.le (inv_le_one_of_one_le₀ hC3)
    have hden_ge : ((1 + γ) / (1 - γ)) * (2 * ω ^ 2) ≤
        C3⁻¹ * σMin + ((1 + γ) / (1 - γ)) * κ := by
      have h1 := mul_le_mul_of_nonneg_left hκ_ge2.le
        (div_nonneg (by positivity : 0 ≤ 1 + γ) h1γ.le)
      have h2 : 0 ≤ C3⁻¹ * σMin := by positivity
      exact h1.trans (le_add_of_nonneg_left h2)
    have hden_ge2 : ((1 + γ) / (1 - γ)) * ω ^ 2 ≤ C3⁻¹ * σMin + ((1 + γ) / (1 - γ)) * κ := by
      nlinarith [div_pos (by positivity : 0 < 1 + γ) h1γ, sq_pos_of_pos hω_pos]
    have hinv := (inv_anti₀ (mul_pos (div_pos (by positivity) h1γ) (sq_pos_of_pos hω_pos)) hden_ge2)
    have heq : σMin * (((1 + γ) / (1 - γ)) * ω ^ 2)⁻¹ = σMin * (1 - γ) / (ω ^ 2 * (1 + γ)) := by
      have h1γne := h1γ.ne'; have hωne := hω_pos.ne'; have h1pne : 1 + γ ≠ 0 := by linarith
      field_simp
    exact (mul_le_mul hnum hinv (by positivity) hσMin.le).trans_eq heq
  have hnbhd_le_sig : σMin * (1 - γ) / (ω ^ 2 * (1 + γ)) ≤ σMin / ω ^ 2 := by
    have hfrac : (1 - γ) / (1 + γ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hfrac (div_nonneg hσMin.le (sq_nonneg ω))
    have hωne := hω_pos.ne'
    have h1pne : 1 + γ ≠ 0 := by linarith
    refine (h1.trans_eq ?_).trans_eq' ?_
    · rw [mul_one]
    · field_simp
  have hsig_le_dec : σMin / ω ^ 2 ≤ (1 - αDec - σMax) / ω ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg ω)
  have hdelta : C5 ≤ infeasibleNewtonDelta γ β σMin σMax αDec := by
    rw [infeasibleNewtonDelta_def]
    exact le_min (le_min (hC5_nbhd.trans (hnbhd_le_sig.trans hsig_le_dec)) hC5_nbhd)
      (le_min (hC5_nbhd.trans hnbhd_le_sig) hC5_le_one)
  have hC5_lt : C5 < ((1 + C3) * ω ^ 2)⁻¹ := by
    dsimp only [C5, infeasibleC5]
    have hnum_lt : C3⁻¹ * σMin < C3⁻¹ :=
      mul_lt_of_lt_one_right (inv_pos.mpr hC3_pos) (by linarith)
    have hden_gt : 2 * ω ^ 2 < C3⁻¹ * σMin + ((1 + γ) / (1 - γ)) * κ := by
      have h1 : 1 < (1 + γ) / (1 - γ) := (one_lt_div h1γ).mpr (by linarith)
      have h2 : 2 * ω ^ 2 < ((1 + γ) / (1 - γ)) * κ :=
        lt_of_lt_of_le hκ_ge2 (le_mul_of_one_le_left (by positivity) h1.le)
      linarith [show 0 ≤ C3⁻¹ * σMin by positivity]
    have hinv_lt : (C3⁻¹ * σMin + ((1 + γ) / (1 - γ)) * κ)⁻¹ < (2 * ω ^ 2)⁻¹ :=
      inv_strictAnti₀ (by positivity) hden_gt
    have h1 : (C3⁻¹ * σMin) * (C3⁻¹ * σMin + ((1 + γ) / (1 - γ)) * κ)⁻¹ <
        C3⁻¹ * (2 * ω ^ 2)⁻¹ :=
      mul_lt_mul hnum_lt hinv_lt.le (by positivity) (inv_pos.mpr hC3_pos).le
    have h2 : C3⁻¹ * (2 * ω ^ 2)⁻¹ ≤ ((1 + C3) * ω ^ 2)⁻¹ := by
      have hle : (1 + C3) * ω ^ 2 ≤ 2 * C3 * ω ^ 2 := by nlinarith [sq_nonneg ω]
      have heq : C3⁻¹ * (2 * ω ^ 2)⁻¹ = (2 * C3 * ω ^ 2)⁻¹ := by
        have hC3ne := hC3_pos.ne'; have hωne := hω_pos.ne'; field_simp
      exact heq ▸ inv_anti₀ (by positivity) hle
    exact h1.trans_le h2
  exact ⟨hdelta, hC5_lt⟩

/-- Positivity, unit lower bounds, and Newton stepsize comparison for the infeasible complexity
constants `ω`, `C₃`, `C₆`, `κ`, and `C₅`. -/
theorem infeasible_constants_valid {γ β r0Norm ξ σMin σMax αDec : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ : 1 ≤ β)
    (hσMin : 0 < σMin) (hσMax : σMax < 1) (hσMinMax : σMin ≤ σMax)
    (hαDec : 0 < αDec) (hdec : αDec + σMax ≤ 1 - σMin) :
    let ω := infeasibleOmega γ β
    let C3 := infeasibleC3 γ β r0Norm ξ αDec
    let C6 := infeasibleC6 γ β σMax C3
    let κ := infeasibleKappa ω C6
    let C5 := infeasibleC5 γ C3 σMin κ
    0 < ω ∧ 1 ≤ C3 ∧ 0 < C3 ∧ 1 ≤ C6 ∧ 1 ≤ κ ∧ 0 < C5 ∧
      C5 ≤ infeasibleNewtonDelta γ β σMin σMax αDec ∧
      C5 < ((1 + C3) * ω ^ 2)⁻¹ ∧ C5 ≤ 1 := by
  intro ω C3 C6 κ C5
  have hσMax_nn : 0 ≤ σMax := hσMin.le.trans hσMinMax
  have hω_pos : 0 < ω := infeasibleOmega_pos hγ0 (by linarith)
  have hC3_ge1 : 1 ≤ C3 := one_le_infeasibleC3 hγ0 hγ1.le hαDec (by linarith)
  have hC3_pos : 0 < C3 := by linarith
  have hC6_ge1 : 1 ≤ C6 := one_le_infeasibleC6 hγ0 hγ1.le hβ hσMax_nn hC3_pos
  have hκ_ge1 : 1 ≤ κ := one_le_infeasibleKappa hC6_ge1
  have hC5_pos : 0 < C5 := infeasibleC5_pos hγ0 hγ1 hC3_pos hσMin (by linarith : 0 ≤ κ)
  obtain ⟨hdelta, hinv⟩ := infeasibleC5_le_newtonDelta hγ0 hγ1 hβ hC3_ge1 hσMin hσMax hσMinMax
    hαDec hdec
  exact ⟨hω_pos, hC3_ge1, hC3_pos, hC6_ge1, hκ_ge1, hC5_pos, hdelta, hinv,
    hdelta.trans (infeasibleNewtonDelta_le_one γ β σMin σMax αDec)⟩

/-- Quadratic-bound lower threshold on `γ` from Theorem `t:inf:complex2` (`gs2.tex:3516-3517`). -/
noncomputable def infeasibleGammaLowerBound (β σMin : ℝ) : ℝ :=
  2 / (-(8 * β) + Real.sqrt ((8 * β + 2) ^ 2 + 4 / (3 * σMin)))

theorem infeasibleGammaLowerBound_def (β σMin : ℝ) :
    infeasibleGammaLowerBound β σMin =
      2 / (-(8 * β) + Real.sqrt ((8 * β + 2) ^ 2 + 4 / (3 * σMin))) := by rfl

/-- `infeasibleGammaLowerBound β σMin ∈ (0, 1)` whenever `0 ≤ β` and `0 < σMin`. -/
theorem infeasibleGammaLowerBound_mem_Ioo {β σMin : ℝ} (hβ : 0 ≤ β) (hσMin : 0 < σMin) :
    0 < infeasibleGammaLowerBound β σMin ∧ infeasibleGammaLowerBound β σMin < 1 := by
  rw [infeasibleGammaLowerBound_def]
  have h43 : 0 < 4 / (3 * σMin) := by positivity
  have hsq_gt : (8 * β + 2) ^ 2 < (8 * β + 2) ^ 2 + 4 / (3 * σMin) := by linarith
  have hrt_gt : 8 * β + 2 < Real.sqrt ((8 * β + 2) ^ 2 + 4 / (3 * σMin)) := by
    calc
      8 * β + 2 = Real.sqrt ((8 * β + 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < Real.sqrt ((8 * β + 2) ^ 2 + 4 / (3 * σMin)) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_gt
  have hden_gt : 2 < -(8 * β) + Real.sqrt ((8 * β + 2) ^ 2 + 4 / (3 * σMin)) := by linarith
  exact ⟨div_pos two_pos (by linarith), (div_lt_one (by linarith)).mpr hden_gt⟩

end ComplexityConstants

section RepairedComplexTheorem

private lemma abs_apply_le_vecNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ vecNorm v := by
  have hsq : v i ^ 2 ≤ vecNorm v ^ 2 := by
    rw [vecNorm_sq, dotProduct]; simp_rw [← sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs] using
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (vecNorm_nonneg v))

private lemma abs_dotProduct_le_vecNorm {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |u ⬝ᵥ v| ≤ vecNorm u * vecNorm v := by
  have hsq : (u ⬝ᵥ v) ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
    rw [mul_pow, vecNorm_sq, vecNorm_sq]
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simpa only [Real.sqrt_sq_eq_abs] using (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)))

private lemma card_rpow_five_halves {n : Type*} [Fintype n] [Nonempty n] :
    (Fintype.card n : ℝ) ^ (5 / 2 : ℝ) =
      Real.sqrt (Fintype.card n : ℝ) * (Fintype.card n : ℝ) ^ 2 := by
  set N := (Fintype.card n : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  rw [show (5 / 2 : ℝ) = 1 / 2 + 2 by norm_num, Real.rpow_add hN_pos, Real.sqrt_eq_rpow,
    show N ^ (2 : ℝ) = N ^ (2 : ℕ) by norm_cast]

private lemma inf_ratio_from_error {γ αbar x1z1 μ1 x2z2 μ2 σk1 err₁ err₂ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hαbar1 : αbar ≤ 1)
    (hlow1 : γ * μ1 ≤ x1z1) (hupp1 : x1z1 ≤ μ1 / γ) (hσk1 : 0 ≤ σk1) (hαbar0 : 0 ≤ αbar)
    (hμ1 : 0 ≤ μ1) (herr₁ : |err₁| ≤ (1 - γ) * (αbar * σk1 * μ1))
    (herr₂ : |err₂| ≤ (1 - γ) * (αbar * σk1 * μ1))
    (h_γ : x2z2 - γ * μ2 = (1 - αbar) * (x1z1 - γ * μ1) + (1 - γ) * (αbar * σk1 * μ1) + err₁)
    (h_inv : μ2 - γ * x2z2 =
      (1 - αbar) * (μ1 - γ * x1z1) + (1 - γ) * (αbar * σk1 * μ1) + err₂) :
    γ * μ2 ≤ x2z2 ∧ x2z2 ≤ μ2 / γ := by
  have h1α : 0 ≤ 1 - αbar := sub_nonneg.mpr hαbar1
  have h1γ : 0 ≤ 1 - γ := (sub_pos.mpr hγ1).le
  have hd : 0 ≤ αbar * σk1 * μ1 := mul_nonneg (mul_nonneg hαbar0 hσk1) hμ1
  have herr₁_bds := abs_le.mp herr₁
  have herr₂_bds := abs_le.mp herr₂
  have hlow : γ * μ2 ≤ x2z2 := by
    have ha := mul_nonneg h1α (sub_nonneg.mpr hlow1)
    linarith
  have hupp : x2z2 ≤ μ2 / γ := by
    rw [le_div_iff₀ hγ0, mul_comm _ γ]
    have hle : γ * x1z1 ≤ μ1 := by linarith [(le_div_iff₀ hγ0).mp hupp1]
    have ha := mul_nonneg h1α (sub_nonneg.mpr hle)
    linarith
  exact ⟨hlow, hupp⟩

private lemma infeasible_alpha_k_cor_bound {γ β r0Norm ξ σMax αDec αk : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ : 1 ≤ β) (hσMax_nn : 0 ≤ σMax) (hαDec : 0 < αDec)
    (hαk_inv : αk ≤ ((1 + infeasibleC3 γ β r0Norm ξ αDec) * infeasibleOmega γ β ^ 2)⁻¹) :
    αk ≤ (σMax + γ⁻¹ + 8 * β) *
      ((1 + infeasibleC3 γ β r0Norm ξ αDec) * infeasibleOmega γ β ^ 2)⁻¹ := by
  have h1 : 1 ≤ σMax + γ⁻¹ + 8 * β := by
    have := (one_le_inv₀ hγ0).mpr hγ1.le
    linarith
  have hC3_pos := infeasibleC3_pos (r0Norm := r0Norm) (ξ := ξ) (β := β) hγ0 hαDec
  have hω_pos := infeasibleOmega_pos hγ0 (by linarith)
  calc
    αk ≤ 1 * ((1 + infeasibleC3 γ β r0Norm ξ αDec) * infeasibleOmega γ β ^ 2)⁻¹ := by
      simpa only [one_mul] using hαk_inv
    _ ≤ (σMax + γ⁻¹ + 8 * β) *
        ((1 + infeasibleC3 γ β r0Norm ξ αDec) * infeasibleOmega γ β ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right h1 (by positivity)

private lemma infeasible_comb_dir_sq_bounds {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x0 xStar xk dxk xk1 dxk1 xk2 : n → ℝ}
    {lam0 lamStar lamk dlamk lamk1 dlamk1 lamk2 : m → ℝ}
    {z0 zStar zk dzk zk1 dzk1 zk2 : n → ℝ}
    {γ β ξ ν σk αk σk1 αbar σMax αDec : ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ : 1 ≤ β) (hξ : 0 < ξ)
    (hσk0 : 0 ≤ σk) (hσk_hi : σk ≤ σMax) (hσk1_0 : 0 ≤ σk1) (hσk1_hi : σk1 ≤ σMax)
    (hσMax1 : σMax < 1) (hαDec : 0 < αDec) (hαk0 : 0 < αk)
    (hαk_inv : αk ≤ ((1 + infeasibleC3 γ β
      (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec) * infeasibleOmega γ β ^ 2)⁻¹)
    (hαbar_nn : 0 ≤ αbar)
    (hαbar_ub : αbar ≤ (infeasibleC3 γ β
      (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec)⁻¹ * αk)
    (hx0 : x0 = infeasibleStartX n ξ) (hz0 : z0 = infeasibleStartX n ξ)
    (hpStar : A *ᵥ xStar = b) (hdStar : Aᵀ *ᵥ lamStar + zStar = c)
    (hStar : ∀ j, 0 ≤ xStar j ∧ xStar j ≤ ξ ∧ 0 ≤ zStar j ∧ zStar j ≤ ξ)
    (hcompStar : xStar ⬝ᵥ zStar = 0) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hr0 : combinedResidual A b c x0 lam0 z0 ≠ 0)
    (hcomb : combinedResidual A b c xk lamk zk = ν • combinedResidual A b c x0 lam0 z0)
    (hnbhd : InInfeasibleNsNbhd A b c γ β (vecNorm (combinedResidual A b c x0 lam0 z0))
      (ξ ^ 2) xk lamk zk)
    (hsuf : InfSufficientDecrease A b c γ β (vecNorm (combinedResidual A b c x0 lam0 z0))
      (ξ ^ 2) αDec xk lamk zk dxk dlamk dzk αk)
    (hC3_ge1 : 1 ≤ infeasibleC3 γ β
      (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec) :
    let r0Norm := vecNorm (combinedResidual A b c x0 lam0 z0)
    let C3 := infeasibleC3 γ β r0Norm ξ αDec
    let C6 := infeasibleC6 γ β σMax C3
    let N := (Fintype.card n : ℝ)
    let yk := secantY A b c xk lamk zk xk1 lamk1 zk1
    let v := newtonRhs A b c xk1 lamk1 zk1 σk1
    |(yk ⬝ᵥ v) / (yk ⬝ᵥ yk)| ≤ C3 * Real.sqrt N / αk ∧
      (∀ i, |(αk * dxk i + αbar * dxk1 i) * (αk * dzk i + αbar * dzk1 i)| ≤
        C6 ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk) ∧
      |(αk • dxk + αbar • dxk1) ⬝ᵥ (αk • dzk + αbar • dzk1)| ≤
        C6 ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk := by
  intro r0Norm C3 C6 N yk v
  obtain ⟨hxk, hzk, _, _, _, hx1, hlam1, hz1, _, _⟩ := isNewtonQNPair_iff.mp hp
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hμk_pos : 0 < compMeasure xk zk := compMeasure_pos hxk hzk
  have hnbhd1 : InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2) xk1 lamk1 zk1 := by
    simpa only [hx1, hlam1, hz1] using (infSufficientDecrease_iff.mp hsuf).1
  have hμ_dec : compMeasure xk1 zk1 ≤ (1 - αDec * αk) * compMeasure xk zk := by
    simpa only [hx1, hz1] using (infSufficientDecrease_iff.mp hsuf).2
  have hμ_le : compMeasure xk1 zk1 ≤ compMeasure xk zk := by nlinarith [mul_pos hαDec hαk0]
  have hγ1_bd := infeasible_gamma1_le (lamk := lamk) hγ0 hξ hαDec hσk1_0
    (hσk1_hi.trans hσMax1.le) hαk0 hxk hzk hnbhd1 hμ_dec
  have hαk_le_cor := infeasible_alpha_k_cor_bound hγ0 hγ1 hβ (hσk1_0.trans hσk1_hi) hαDec hαk_inv
  have hcomb_bd := infeasible_combined_scaled_dir_cor hA hp hγ0 hγ1.le hβ hξ hσk0 hσk_hi hσk1_0
    hσk1_hi hσMax1.le hαk0 hαk_le_cor hαbar_nn hαbar_ub hμ_le hx0 hz0 hpStar hdStar hStar
    hcompStar hν0 hν1 hr0 hcomb hnbhd hγ1_bd hC3_ge1
  have hB_comb_sq : (C6 * αk * N ^ (5 / 2 : ℝ) * Real.sqrt (compMeasure xk zk)) ^ 2 =
      C6 ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk := by
    have hrpow : (N ^ (5 / 2 : ℝ)) ^ 2 = N ^ 5 := by
      rw [← Real.rpow_natCast (N ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
      norm_num
    rw [mul_pow, mul_pow, mul_pow, hrpow, Real.sq_sqrt hμk_pos.le]
  have hC6_pos : 0 < C6 := infeasibleC6_pos hγ0 (by linarith) (hσk1_0.trans hσk1_hi)
    (infeasibleC3_pos (r0Norm := r0Norm) (ξ := ξ) (β := β) hγ0 hαDec)
  have hB_nn : 0 ≤ C6 * αk * N ^ (5 / 2 : ℝ) * Real.sqrt (compMeasure xk zk) := by positivity
  obtain ⟨_, hcomb_coord, hcomb_dot⟩ := scaled_dir_mul_bounds hxk hzk hB_nn hcomb_bd.1 hcomb_bd.2
  rw [hB_comb_sq] at hcomb_coord hcomb_dot
  refine ⟨hγ1_bd, hcomb_coord, ?_⟩
  simpa only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hcomb_dot

/-- **Theorem (`t:inf:complex`, repaired, `gs2.tex:3227-3505`)**: Along a Newton–quasi-Newton pair
from `(xk, lamk, zk) ∈ 𝒩_s(γ, β)` with stepsizes satisfying `t:inf:complex:lims`, the post-QN
iterate `(xk2, lamk2, zk2)` satisfies armijo/lower complementarity decay (`e1`, `e2`) and the
repaired symmetric complementarity ratios (`e3`, `e4`) using `[x^{k+1} + ᾱ Δx^{k+1}]_i
[z^{k+1} + ᾱ Δz^{k+1}]_i` (`xk2 i * zk2 i`). -/
theorem infeasible_qn_step_inequalities {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x0 xStar xk dxk xk1 dxk1 xk2 : n → ℝ}
    {lam0 lamStar lamk dlamk lamk1 dlamk1 lamk2 : m → ℝ}
    {z0 zStar zk dzk zk1 dzk1 zk2 : n → ℝ}
    {γ β ξ ν σk αk σk1 αbar σMin σMax αDec : ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ : 1 ≤ β) (hξ : 0 < ξ)
    (hσMin : 0 < σMin) (hσk_lo : σMin ≤ σk) (hσk_hi : σk ≤ σMax)
    (hσk1_lo : σMin ≤ σk1) (hσk1_hi : σk1 ≤ σMax)
    (hαDec : 0 < αDec) (hdec_p : αDec + σMax ≤ 1 - σMin)
    (hx0 : x0 = infeasibleStartX n ξ) (hz0 : z0 = infeasibleStartX n ξ)
    (hpStar : A *ᵥ xStar = b) (hdStar : Aᵀ *ᵥ lamStar + zStar = c)
    (hStar : ∀ j, 0 ≤ xStar j ∧ xStar j ≤ ξ ∧ 0 ≤ zStar j ∧ zStar j ≤ ξ)
    (hcompStar : xStar ⬝ᵥ zStar = 0)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hr0 : combinedResidual A b c x0 lam0 z0 ≠ 0)
    (hcomb : combinedResidual A b c xk lamk zk = ν • combinedResidual A b c x0 lam0 z0)
    (hnbhd : InInfeasibleNsNbhd A b c γ β (vecNorm (combinedResidual A b c x0 lam0 z0))
      (ξ ^ 2) xk lamk zk)
    (hsuf : InfSufficientDecrease A b c γ β (vecNorm (combinedResidual A b c x0 lam0 z0))
      (ξ ^ 2) αDec xk lamk zk dxk dlamk dzk αk)
    (hαk0 : 0 < αk)
    (hαk_ub : αk ≤ min 1 (min (((1 + infeasibleC3 γ β
        (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec) * infeasibleOmega γ β ^ 2)⁻¹)
      (infeasibleC5 γ (infeasibleC3 γ β (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec)
        σMin (infeasibleKappa (infeasibleOmega γ β) (infeasibleC6 γ β σMax
          (infeasibleC3 γ β (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec))) /
        (Fintype.card n : ℝ) ^ 5)))
    (hαbar_lb : (infeasibleC3 γ β (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec *
        infeasibleC5 γ (infeasibleC3 γ β (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec)
          σMin (infeasibleKappa (infeasibleOmega γ β) (infeasibleC6 γ β σMax
            (infeasibleC3 γ β (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec))))⁻¹ *
        (Fintype.card n : ℝ) ^ 5 * αk ^ 2 ≤ αbar)
    (hαbar_ub : αbar ≤ (infeasibleC3 γ β
        (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec)⁻¹ * αk) :
    (1 - αbar) * (xk1 ⬝ᵥ zk1) ≤ xk2 ⬝ᵥ zk2 ∧
      xk2 ⬝ᵥ zk2 ≤ (1 - αDec * αbar) * (xk1 ⬝ᵥ zk1) ∧
      (∀ i, γ * compMeasure xk2 zk2 ≤ xk2 i * zk2 i) ∧
      (∀ i, xk2 i * zk2 i ≤ compMeasure xk2 zk2 / γ) := by
  set r0Norm := vecNorm (combinedResidual A b c x0 lam0 z0)
  set C3 := infeasibleC3 γ β r0Norm ξ αDec
  set ω := infeasibleOmega γ β
  set C6 := infeasibleC6 γ β σMax C3
  set κ := infeasibleKappa ω C6
  set C5 := infeasibleC5 γ C3 σMin κ
  set N := (Fintype.card n : ℝ)
  have hσMax1 : σMax < 1 := by linarith
  have hσk0 : 0 ≤ σk := by linarith
  have hσk1_0 : 0 ≤ σk1 := by linarith
  obtain ⟨_, hC3_ge1, hC3_pos, _, _, hC5_pos, hdelta_le, _, _⟩ :=
    infeasible_constants_valid (r0Norm := r0Norm) (ξ := ξ) hγ0 hγ1 hβ hσMin hσMax1
      (hσk_lo.trans hσk_hi) hαDec hdec_p
  have hN_ge1 : 1 ≤ N := show (1 : ℝ) ≤ (Fintype.card n : ℝ) from by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hN_pos : 0 < N := by linarith
  have hN2_le_N5 : N ^ 2 ≤ N ^ 5 := pow_le_pow_right₀ hN_ge1 (by norm_num)
  have hN52_le_N5 : N ^ (5 / 2 : ℝ) ≤ N ^ 5 := by
    have h1 : N ^ (5 / 2 : ℝ) ≤ N ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    simpa only [show N ^ (5 : ℝ) = N ^ (5 : ℕ) by norm_cast] using h1
  have hαk_inv : αk ≤ ((1 + C3) * ω ^ 2)⁻¹ :=
    hαk_ub.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαk_C5 : αk ≤ C5 / N ^ 5 := hαk_ub.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hαbar_nn : 0 ≤ αbar := le_trans (by positivity) hαbar_lb
  have hαbar1 : αbar ≤ 1 := hαbar_ub.trans (by
    have hαk1 := hαk_ub.trans (min_le_left _ _)
    have := inv_le_one_of_one_le₀ hC3_ge1
    nlinarith)
  obtain ⟨hxk, hzk, hxk1, hzk1, hN, hx1, hlam1, hz1, _, _⟩ := isNewtonQNPair_iff.mp hp
  have hnbhd1 : InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2) xk1 lamk1 zk1 := by
    simpa only [hx1, hlam1, hz1] using (infSufficientDecrease_iff.mp hsuf).1
  have hμk_pos : 0 < compMeasure xk zk := compMeasure_pos hxk hzk
  have hμk1_pos : 0 < compMeasure xk1 zk1 := compMeasure_pos hxk1 hzk1
  have hαk_delta : αk ≤ infeasibleNewtonDelta γ β σMin σMax αDec / N ^ 2 := by
    have h1 : C5 / N ^ 5 ≤ C5 / N ^ 2 :=
      div_le_div_of_nonneg_left hC5_pos.le (pow_pos hN_pos 2) hN2_le_N5
    exact hαk_C5.trans (h1.trans (div_le_div_of_nonneg_right hdelta_le (sq_nonneg N)))
  obtain ⟨hdx_bd, hdz_bd⟩ := infeasible_newton_scaled_dir_bound hγ0 hγ1.le hβ hξ hσk0
    (hσk_hi.trans hσMax1.le) hx0 hz0 hpStar hdStar hStar hcompStar hν0 hν1 hr0 hcomb hnbhd hN
  have hnewt_low := infeasible_newton_sufficient_decrease hγ0 hγ1 hβ (vecNorm_nonneg _) hξ hσMin
    hσk_lo hσk_hi hαDec (by linarith) hnbhd hN hdx_bd hdz_bd ⟨hαk0.le, hαk_delta⟩
  have hμ1_low : (1 - αk) * compMeasure xk zk ≤ compMeasure xk1 zk1 := by
    have hdot : (1 - αk) * (xk ⬝ᵥ zk) ≤ xk1 ⬝ᵥ zk1 := by
      simpa only [hx1, hz1] using hnewt_low.2
    rw [compMeasure_eq_div, compMeasure_eq_div]
    exact (div_le_div_of_nonneg_right hdot hN_pos.le).trans_eq' (by ring)
  have hB_newt_sq : (ω * N * Real.sqrt (compMeasure xk zk)) ^ 2 =
      ω ^ 2 * N ^ 2 * compMeasure xk zk := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hμk_pos.le]
  obtain ⟨_, hnewt_coord, hnewt_dot⟩ := scaled_dir_mul_bounds hxk hzk (by positivity) hdx_bd hdz_bd
  rw [hB_newt_sq] at hnewt_coord hnewt_dot
  obtain ⟨hγ1_bd, hcomb_coord, hdot_qn⟩ := infeasible_comb_dir_sq_bounds hA hp hγ0 hγ1 hβ hξ
    hσk0 hσk_hi hσk1_0 hσk1_hi hσMax1 hαDec hαk0 hαk_inv hαbar_nn hαbar_ub hx0 hz0 hpStar hdStar
    hStar hcompStar hν0 hν1 hr0 hcomb hnbhd hsuf hC3_ge1
  set yk := secantY A b c xk lamk zk xk1 lamk1 zk1
  set v := newtonRhs A b c xk1 lamk1 zk1 σk1
  set γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
  have h1γ1 : 1 + αbar * |γ₁| ≤ 2 * Real.sqrt N := by
    have h1 : αbar * |γ₁| ≤ Real.sqrt N := by
      calc
        αbar * |γ₁| ≤ (C3⁻¹ * αk) * (C3 * Real.sqrt N / αk) :=
          mul_le_mul hαbar_ub hγ1_bd (abs_nonneg _) (by positivity)
        _ = Real.sqrt N := by
          have hC3ne : C3 ≠ 0 := hC3_pos.ne'; have hαne := hαk0.ne'; field_simp
    have hsqrt_ge1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN_ge1
    linarith only [h1, hsqrt_ge1]
  have hdot_newt : |(1 + γ₁ * αbar) * αk ^ 2 * (dxk ⬝ᵥ dzk)| ≤
      2 * ω ^ 2 * αk ^ 2 * N ^ (5 / 2 : ℝ) * compMeasure xk zk := by
    have htri : |1 + γ₁ * αbar| ≤ 1 + αbar * |γ₁| := by
      rw [mul_comm γ₁ αbar]
      simpa only [abs_one, abs_mul, abs_of_nonneg hαbar_nn] using abs_add_le (1 : ℝ) (αbar * γ₁)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg αk)]
    have h1 : |1 + γ₁ * αbar| * αk ^ 2 * |dxk ⬝ᵥ dzk| ≤
        (2 * Real.sqrt N) * αk ^ 2 * (ω ^ 2 * N ^ 2 * compMeasure xk zk) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (htri.trans h1γ1) (sq_nonneg αk)) hnewt_dot
        (abs_nonneg _) (by positivity)
    have hr52 : N ^ (5 / 2 : ℝ) = Real.sqrt N * N ^ 2 := card_rpow_five_halves (n := n)
    exact h1.trans_eq (by rw [hr52]; ring)
  have hκ_id : 2 * ω ^ 2 + C6 ^ 2 = κ := by rfl
  have hC5_id : C3⁻¹ * σMin + ((1 + γ) / (1 - γ)) * κ = (C3 * C5)⁻¹ * σMin := by
    dsimp only [C5, infeasibleC5]
    have hden_ne : C3⁻¹ * σMin + ((1 + γ) / (1 - γ)) * κ ≠ 0 := by positivity
    have hC3ne : C3 ≠ 0 := hC3_pos.ne'
    have hσne := hσMin.ne'
    field_simp
  have hkey_le : (C3⁻¹ * σMin + ((1 + γ) / (1 - γ)) * κ) * N ^ 5 * αk ^ 2 ≤ σMin * αbar := by
    rw [hC5_id]
    have := mul_le_mul_of_nonneg_left hαbar_lb hσMin.le
    exact this.trans_eq' (by ring)
  have hkey_le0 : (C3⁻¹ * σMin + κ) * N ^ 5 * αk ^ 2 ≤ σMin * αbar := by
    have h1γ_gt : 1 ≤ (1 + γ) / (1 - γ) := (one_le_div (sub_pos.mpr hγ1)).mpr (by linarith)
    have hκ_le : κ ≤ ((1 + γ) / (1 - γ)) * κ := le_mul_of_one_le_left (by linarith : 0 ≤ κ) h1γ_gt
    have h1 := mul_le_mul_of_nonneg_right (add_le_add_left hκ_le (C3⁻¹ * σMin)) (by positivity :
      0 ≤ N ^ 5 * αk ^ 2)
    exact (h1.trans_eq' (by ring)).trans (hkey_le.trans_eq' (by ring))
  have hsum_card : xk ⬝ᵥ zk = N * compMeasure xk zk := by
    rw [compMeasure_eq_div]; have hNne := hN_pos.ne'; dsimp only [N] at hNne ⊢; field_simp
  have hsum1_card : xk1 ⬝ᵥ zk1 = N * compMeasure xk1 zk1 := by
    rw [compMeasure_eq_div]; have hNne := hN_pos.ne'; dsimp only [N] at hNne ⊢; field_simp
  have hdot_after := qnStep_dotProduct_eq hA hp
  change xk2 ⬝ᵥ zk2 = (1 - αbar * (1 - σk1)) * (xk1 ⬝ᵥ zk1) +
    (αk • dxk + αbar • dxk1) ⬝ᵥ (αk • dzk + αbar • dzk1) -
    (1 + γ₁ * αbar) * αk ^ 2 * (dxk ⬝ᵥ dzk) at hdot_after
  have hdot_lo : -(C6 ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk) ≤
      (αk • dxk + αbar • dxk1) ⬝ᵥ (αk • dzk + αbar • dzk1) := (abs_le.mp hdot_qn).1
  have hdot_hi : (αk • dxk + αbar • dxk1) ⬝ᵥ (αk • dzk + αbar • dzk1) ≤
      C6 ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk := (abs_le.mp hdot_qn).2
  have hnewt_lo : -(2 * ω ^ 2 * αk ^ 2 * N ^ (5 / 2 : ℝ) * compMeasure xk zk) ≤
      -((1 + γ₁ * αbar) * αk ^ 2 * (dxk ⬝ᵥ dzk)) :=
    neg_le_neg (abs_le.mp hdot_newt).2
  have hnewt_hi : -((1 + γ₁ * αbar) * αk ^ 2 * (dxk ⬝ᵥ dzk)) ≤
      2 * ω ^ 2 * αk ^ 2 * N ^ (5 / 2 : ℝ) * compMeasure xk zk :=
    by linarith only [(abs_le.mp hdot_newt).1]
  have hα_term : σMin * αbar * αk * (N * compMeasure xk zk) ≤
      C3⁻¹ * σMin * αk ^ 2 * (N * compMeasure xk zk) := by
    have h1 := mul_le_mul_of_nonneg_right hαbar_ub hαk0.le
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg hσMin.le (mul_nonneg hN_pos.le hμk_pos.le))
    exact h2.trans_eq' (by ring) |>.trans_eq (by ring)
  have hC6_lift : C6 ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk ≤
      C6 ^ 2 * αk ^ 2 * N ^ 5 * (N * compMeasure xk zk) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hμk_pos.le hN_ge1) (by positivity)
  have hω_lift : 2 * ω ^ 2 * αk ^ 2 * N ^ (5 / 2 : ℝ) * compMeasure xk zk ≤
      2 * ω ^ 2 * αk ^ 2 * N ^ 5 * (N * compMeasure xk zk) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hN52_le_N5 (by positivity))
      (le_mul_of_one_le_left hμk_pos.le hN_ge1) hμk_pos.le (by positivity)
  have hN5_lift : C3⁻¹ * σMin * αk ^ 2 * (N * compMeasure xk zk) ≤
      C3⁻¹ * σMin * N ^ 5 * αk ^ 2 * (N * compMeasure xk zk) := by
    have h1 : (1 : ℝ) ≤ N ^ 5 := one_le_pow₀ hN_ge1
    have := mul_le_mul_of_nonneg_left h1 (by positivity :
      0 ≤ C3⁻¹ * σMin * αk ^ 2 * (N * compMeasure xk zk))
    exact this.trans_eq' (by ring) |>.trans_eq (by ring)
  have hcomb_key : ((C3⁻¹ * σMin + κ) * N ^ 5 * αk ^ 2) * (N * compMeasure xk zk) ≤
      (σMin * αbar) * (N * compMeasure xk zk) :=
    mul_le_mul_of_nonneg_right hkey_le0 (mul_nonneg hN_pos.le hμk_pos.le)
  have hcomb_exp : ((C3⁻¹ * σMin + κ) * N ^ 5 * αk ^ 2) * (N * compMeasure xk zk) =
      C3⁻¹ * σMin * N ^ 5 * αk ^ 2 * (N * compMeasure xk zk) +
      (2 * ω ^ 2 * αk ^ 2 * N ^ 5 * (N * compMeasure xk zk) +
        C6 ^ 2 * αk ^ 2 * N ^ 5 * (N * compMeasure xk zk)) := by
    rw [← hκ_id]; ring
  have he1 : (1 - αbar) * (xk1 ⬝ᵥ zk1) ≤ xk2 ⬝ᵥ zk2 := by
    have hlb : σMin * αbar * (1 - αk) * (N * compMeasure xk zk) ≤
        αbar * σk1 * (xk1 ⬝ᵥ zk1) := by
      rw [hsum1_card]
      have h1 : σMin * (1 - αk) * compMeasure xk zk ≤ σk1 * compMeasure xk1 zk1 :=
        (mul_le_mul_of_nonneg_left hμ1_low hσMin.le).trans' (by ring_nf; exact le_rfl)
          |>.trans (mul_le_mul_of_nonneg_right hσk1_lo hμk1_pos.le)
      exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg hαbar_nn hN_pos.le)).trans_eq' (by ring)
        |>.trans_eq (by ring)
    have hdiff_ge : xk2 ⬝ᵥ zk2 - (1 - αbar) * (xk1 ⬝ᵥ zk1) =
        αbar * σk1 * (xk1 ⬝ᵥ zk1) + (αk • dxk + αbar • dxk1) ⬝ᵥ (αk • dzk + αbar • dzk1) -
          (1 + γ₁ * αbar) * αk ^ 2 * (dxk ⬝ᵥ dzk) := by
      rw [hdot_after]; ring
    linarith only [hdiff_ge, hlb, hdot_lo, hnewt_lo, hα_term, hC6_lift, hω_lift, hN5_lift,
      hcomb_key, hcomb_exp]
  have he2 : xk2 ⬝ᵥ zk2 ≤ (1 - αDec * αbar) * (xk1 ⬝ᵥ zk1) := by
    have hdiff_le : xk2 ⬝ᵥ zk2 - (1 - αDec * αbar) * (xk1 ⬝ᵥ zk1) =
        -(1 - αDec - σk1) * αbar * (xk1 ⬝ᵥ zk1) +
          (αk • dxk + αbar • dxk1) ⬝ᵥ (αk • dzk + αbar • dzk1) -
          (1 + γ₁ * αbar) * αk ^ 2 * (dxk ⬝ᵥ dzk) := by
      rw [hdot_after]; ring
    have h1dec : σMin ≤ 1 - αDec - σk1 := by linarith only [hdec_p, hσk1_hi]
    have hneg_term : -(1 - αDec - σk1) * αbar * (xk1 ⬝ᵥ zk1) ≤
        -σMin * αbar * (1 - αk) * (N * compMeasure xk zk) := by
      rw [hsum1_card]
      have h1 : σMin * (1 - αk) * compMeasure xk zk ≤ (1 - αDec - σk1) * compMeasure xk1 zk1 :=
        (mul_le_mul_of_nonneg_left hμ1_low hσMin.le).trans' (by ring_nf; exact le_rfl)
          |>.trans (mul_le_mul_of_nonneg_right h1dec hμk1_pos.le)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hαbar_nn hN_pos.le)
      linarith only [h2]
    linarith only [hdiff_le, hneg_term, hdot_hi, hnewt_hi, hα_term, hC6_lift, hω_lift, hN5_lift,
      hcomb_key, hcomb_exp]
  have hcomp_ratio : ∀ i, γ * compMeasure xk2 zk2 ≤ xk2 i * zk2 i ∧
      xk2 i * zk2 i ≤ compMeasure xk2 zk2 / γ := fun i ↦ by
    have hsingle := qnStep_single_prod hA hp i
    change xk2 i * zk2 i = (1 - αbar) * (xk1 i * zk1 i) +
      (αk * dxk i + αbar * dxk1 i) * (αk * dzk i + αbar * dzk1 i) +
      αbar * σk1 * compMeasure xk1 zk1 -
      (1 + αbar * γ₁) * αk ^ 2 * (dxk i * dzk i) at hsingle
    have hμ2 : compMeasure xk2 zk2 =
        (1 - αbar * (1 - σk1)) * compMeasure xk1 zk1 +
          ((αk • dxk + αbar • dxk1) ⬝ᵥ (αk • dzk + αbar • dzk1)) / N -
          (1 + γ₁ * αbar) * αk ^ 2 * (dxk ⬝ᵥ dzk) / N := by
      rw [compMeasure_eq_div, hdot_after, hsum1_card]
      have hNne := hN_pos.ne'; dsimp only [N] at hNne ⊢; field_simp
    let qComb : ℝ := (αk * dxk i + αbar * dxk1 i) * (αk * dzk i + αbar * dzk1 i)
    let qCombAvg : ℝ := ((αk • dxk + αbar • dxk1) ⬝ᵥ (αk • dzk + αbar • dzk1)) / N
    let qNewt : ℝ := (1 + αbar * γ₁) * αk ^ 2 * (dxk i * dzk i)
    let qNewtAvg : ℝ := (1 + γ₁ * αbar) * αk ^ 2 * (dxk ⬝ᵥ dzk) / N
    let err₁ : ℝ := (qComb - γ * qCombAvg) - (qNewt - γ * qNewtAvg)
    let err₂ : ℝ := (qCombAvg - γ * qComb) - (qNewtAvg - γ * qNewt)
    have h_γ : xk2 i * zk2 i - γ * compMeasure xk2 zk2 =
        (1 - αbar) * (xk1 i * zk1 i - γ * compMeasure xk1 zk1) +
          (1 - γ) * (αbar * σk1 * compMeasure xk1 zk1) + err₁ := by
      rw [hsingle, hμ2]; simp only [err₁, qComb, qCombAvg, qNewt, qNewtAvg]; ring
    have h_inv : compMeasure xk2 zk2 - γ * (xk2 i * zk2 i) =
        (1 - αbar) * (compMeasure xk1 zk1 - γ * (xk1 i * zk1 i)) +
          (1 - γ) * (αbar * σk1 * compMeasure xk1 zk1) + err₂ := by
      rw [hsingle, hμ2]; simp only [err₂, qComb, qCombAvg, qNewt, qNewtAvg]; ring
    have hqComb_bd : |qComb| ≤ C6 ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk := by
      simpa only [qComb] using hcomb_coord i
    have hqCombAvg_bd : |qCombAvg| ≤ C6 ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk := by
      simp only [qCombAvg, abs_div, abs_of_pos hN_pos]
      exact div_le_self (abs_nonneg _) hN_ge1 |>.trans hdot_qn
    have hqNewt_bd : |qNewt| ≤ 2 * ω ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk := by
      have htri : |1 + αbar * γ₁| ≤ 1 + αbar * |γ₁| := by
        simpa only [abs_one, abs_mul, abs_of_nonneg hαbar_nn] using
          abs_add_le (1 : ℝ) (αbar * γ₁)
      have hqN : |qNewt| = |1 + αbar * γ₁| * αk ^ 2 * |dxk i * dzk i| := by
        dsimp only [qNewt]; rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg αk)]
      rw [hqN]
      have h1 : |1 + αbar * γ₁| * αk ^ 2 * |dxk i * dzk i| ≤
          (2 * Real.sqrt N) * αk ^ 2 * (ω ^ 2 * N ^ 2 * compMeasure xk zk) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (htri.trans h1γ1) (sq_nonneg αk))
          (hnewt_coord i) (abs_nonneg _) (by positivity)
      have hr52 : N ^ (5 / 2 : ℝ) = Real.sqrt N * N ^ 2 := card_rpow_five_halves (n := n)
      have h2 : (2 * Real.sqrt N) * αk ^ 2 * (ω ^ 2 * N ^ 2 * compMeasure xk zk) =
          2 * ω ^ 2 * αk ^ 2 * N ^ (5 / 2 : ℝ) * compMeasure xk zk := by rw [hr52]; ring
      exact (h1.trans_eq h2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN52_le_N5 (by positivity))
          hμk_pos.le)
    have hqNewtAvg_bd : |qNewtAvg| ≤ 2 * ω ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk := by
      simp only [qNewtAvg, abs_div, abs_of_pos hN_pos]
      have h1 := (div_le_self (abs_nonneg _) hN_ge1).trans hdot_newt
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN52_le_N5 (by positivity)) hμk_pos.le)
    have herr₁_bd : |err₁| ≤ (1 + γ) * κ * αk ^ 2 * N ^ 5 * compMeasure xk zk := by
      have h1 : |qComb - γ * qCombAvg| ≤ (1 + γ) * (C6 ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk) :=
        (abs_sub qComb (γ * qCombAvg)).trans
          (by rw [abs_mul γ qCombAvg, abs_of_pos hγ0]
              have hγm := mul_le_mul_of_nonneg_left hqCombAvg_bd hγ0.le
              linarith only [hqComb_bd, hγm])
      have h2 : |qNewt - γ * qNewtAvg| ≤
          (1 + γ) * (2 * ω ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk) :=
        (abs_sub qNewt (γ * qNewtAvg)).trans
          (by rw [abs_mul γ qNewtAvg, abs_of_pos hγ0]
              have hγm := mul_le_mul_of_nonneg_left hqNewtAvg_bd hγ0.le
              linarith only [hqNewt_bd, hγm])
      have hexp : (1 + γ) * (C6 ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk) +
          (1 + γ) * (2 * ω ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk) =
          (1 + γ) * κ * αk ^ 2 * N ^ 5 * compMeasure xk zk := by rw [← hκ_id]; ring
      exact (abs_sub _ _).trans (by linarith only [h1, h2, hexp])
    have herr₂_bd : |err₂| ≤ (1 + γ) * κ * αk ^ 2 * N ^ 5 * compMeasure xk zk := by
      have h1 : |qCombAvg - γ * qComb| ≤ (1 + γ) * (C6 ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk) :=
        (abs_sub qCombAvg (γ * qComb)).trans
          (by rw [abs_mul γ qComb, abs_of_pos hγ0]
              have hγm := mul_le_mul_of_nonneg_left hqComb_bd hγ0.le
              linarith only [hqCombAvg_bd, hγm])
      have h2 : |qNewtAvg - γ * qNewt| ≤
          (1 + γ) * (2 * ω ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk) :=
        (abs_sub qNewtAvg (γ * qNewt)).trans
          (by rw [abs_mul γ qNewt, abs_of_pos hγ0]
              have hγm := mul_le_mul_of_nonneg_left hqNewt_bd hγ0.le
              linarith only [hqNewtAvg_bd, hγm])
      have hexp : (1 + γ) * (C6 ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk) +
          (1 + γ) * (2 * ω ^ 2 * αk ^ 2 * N ^ 5 * compMeasure xk zk) =
          (1 + γ) * κ * αk ^ 2 * N ^ 5 * compMeasure xk zk := by rw [← hκ_id]; ring
      exact (abs_sub _ _).trans (by linarith only [h1, h2, hexp])
    have herr_vs_rhs : (1 + γ) * κ * αk ^ 2 * N ^ 5 * compMeasure xk zk ≤
        (1 - γ) * (αbar * σk1 * compMeasure xk1 zk1) := by
      have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
      have h1 : (1 - γ) * ((C3⁻¹ * σMin + ((1 + γ) / (1 - γ)) * κ) * N ^ 5 * αk ^ 2) =
          (1 - γ) * C3⁻¹ * σMin * N ^ 5 * αk ^ 2 + (1 + γ) * κ * N ^ 5 * αk ^ 2 := by
        have h1γne := h1γ.ne'; field_simp
      have h2 : (1 - γ) * (σMin * αbar) =
          (1 - γ) * (σMin * αbar * αk) + (1 - γ) * (σMin * αbar * (1 - αk)) := by ring
      have h3 := mul_le_mul_of_nonneg_left hkey_le h1γ.le
      have h4 : (1 - γ) * (σMin * αbar * αk) ≤ (1 - γ) * C3⁻¹ * σMin * N ^ 5 * αk ^ 2 := by
        have ha : αbar * αk ≤ C3⁻¹ * αk ^ 2 :=
          (mul_le_mul_of_nonneg_right hαbar_ub hαk0.le).trans_eq (by ring)
        have hb : C3⁻¹ * αk ^ 2 ≤ C3⁻¹ * N ^ 5 * αk ^ 2 := by
          have := mul_le_mul_of_nonneg_left (one_le_pow₀ hN_ge1 : (1 : ℝ) ≤ N ^ 5)
            (by positivity : 0 ≤ C3⁻¹ * αk ^ 2)
          exact this.trans_eq' (by ring) |>.trans_eq (by ring)
        have hd := mul_le_mul_of_nonneg_left (ha.trans hb) (mul_pos h1γ hσMin).le
        exact hd.trans_eq' (by ring) |>.trans_eq (by ring)
      have h5 : (1 + γ) * κ * N ^ 5 * αk ^ 2 ≤ (1 - γ) * (σMin * αbar * (1 - αk)) := by
        linarith only [h1, h2, h3, h4]
      have h6 : (1 - γ) * (σMin * αbar * (1 - αk)) * compMeasure xk zk ≤
          (1 - γ) * (αbar * σk1 * compMeasure xk1 zk1) := by
        have ha : σMin * (1 - αk) * compMeasure xk zk ≤ σk1 * compMeasure xk1 zk1 :=
          (mul_le_mul_of_nonneg_left hμ1_low hσMin.le).trans' (by ring_nf; exact le_rfl)
            |>.trans (mul_le_mul_of_nonneg_right hσk1_lo hμk1_pos.le)
        exact (mul_le_mul_of_nonneg_left ha (mul_nonneg h1γ.le hαbar_nn)).trans_eq' (by ring)
          |>.trans_eq (by ring)
      exact ((mul_le_mul_of_nonneg_right h5 hμk_pos.le).trans h6).trans_eq' (by ring)
    exact inf_ratio_from_error hγ0 hγ1 hαbar1 (hnbhd1.comp_lower i) (hnbhd1.comp_upper i) hσk1_0
      hαbar_nn hμk1_pos.le (herr₁_bd.trans herr_vs_rhs) (herr₂_bd.trans herr_vs_rhs) h_γ h_inv
  exact ⟨he1, he2, fun i ↦ (hcomp_ratio i).1, fun i ↦ (hcomp_ratio i).2⟩

/-- **Theorem (`t:inf:complex2`, `gs2.tex:3512-3569`)**: Under the additional neighborhood
lower bound `infeasibleGammaLowerBound β σMin ≤ γ`, the post-QN iterate `(xk2, lamk2, zk2)`
remains strictly positive, belongs to `𝒩_s(γ, β)`, and satisfies `InfSufficientDecrease`. -/
theorem infeasible_qn_sufficient_decrease {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x0 xStar xk dxk xk1 dxk1 xk2 : n → ℝ}
    {lam0 lamStar lamk dlamk lamk1 dlamk1 lamk2 : m → ℝ}
    {z0 zStar zk dzk zk1 dzk1 zk2 : n → ℝ}
    {γ β ξ ν σk αk σk1 αbar σMin σMax αDec : ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ : 1 ≤ β) (hξ : 0 < ξ)
    (hσMin : 0 < σMin) (hσk_lo : σMin ≤ σk) (hσk_hi : σk ≤ σMax)
    (hσk1_lo : σMin ≤ σk1) (hσk1_hi : σk1 ≤ σMax)
    (hαDec : 0 < αDec) (hdec_p : αDec + σMax ≤ 1 - σMin)
    (hγ_low : infeasibleGammaLowerBound β σMin ≤ γ)
    (hx0 : x0 = infeasibleStartX n ξ) (hz0 : z0 = infeasibleStartX n ξ)
    (hpStar : A *ᵥ xStar = b) (hdStar : Aᵀ *ᵥ lamStar + zStar = c)
    (hStar : ∀ j, 0 ≤ xStar j ∧ xStar j ≤ ξ ∧ 0 ≤ zStar j ∧ zStar j ≤ ξ)
    (hcompStar : xStar ⬝ᵥ zStar = 0)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hr0 : combinedResidual A b c x0 lam0 z0 ≠ 0)
    (hcomb : combinedResidual A b c xk lamk zk = ν • combinedResidual A b c x0 lam0 z0)
    (hnbhd : InInfeasibleNsNbhd A b c γ β (vecNorm (combinedResidual A b c x0 lam0 z0))
      (ξ ^ 2) xk lamk zk)
    (hsuf : InfSufficientDecrease A b c γ β (vecNorm (combinedResidual A b c x0 lam0 z0))
      (ξ ^ 2) αDec xk lamk zk dxk dlamk dzk αk)
    (hαk0 : 0 < αk)
    (hαk_ub : αk ≤ min 1 (min (((1 + infeasibleC3 γ β
        (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec) * infeasibleOmega γ β ^ 2)⁻¹)
      (infeasibleC5 γ (infeasibleC3 γ β (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec)
        σMin (infeasibleKappa (infeasibleOmega γ β) (infeasibleC6 γ β σMax
          (infeasibleC3 γ β (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec))) /
        (Fintype.card n : ℝ) ^ 5)))
    (hαbar_lb : (infeasibleC3 γ β (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec *
        infeasibleC5 γ (infeasibleC3 γ β (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec)
          σMin (infeasibleKappa (infeasibleOmega γ β) (infeasibleC6 γ β σMax
            (infeasibleC3 γ β (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec))))⁻¹ *
        (Fintype.card n : ℝ) ^ 5 * αk ^ 2 ≤ αbar)
    (hαbar_ub : αbar ≤ (infeasibleC3 γ β
        (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec)⁻¹ * αk) :
    InfSufficientDecrease A b c γ β (vecNorm (combinedResidual A b c x0 lam0 z0))
      (ξ ^ 2) αDec xk1 lamk1 zk1 dxk1 dlamk1 dzk1 αbar := by
  set r0Norm := vecNorm (combinedResidual A b c x0 lam0 z0)
  set C3 := infeasibleC3 γ β r0Norm ξ αDec
  set ω := infeasibleOmega γ β
  set C6 := infeasibleC6 γ β σMax C3
  set κ := infeasibleKappa ω C6
  set C5 := infeasibleC5 γ C3 σMin κ
  set N := (Fintype.card n : ℝ)
  have hσMax1 : σMax < 1 := by linarith
  have hσk0 : 0 ≤ σk := by linarith
  have hσk1_0 : 0 ≤ σk1 := by linarith
  obtain ⟨_, hC3_ge1, _, _, hκ_ge1, hC5_pos, _, _, _⟩ :=
    infeasible_constants_valid (r0Norm := r0Norm) (ξ := ξ) hγ0 hγ1 hβ hσMin hσMax1
      (hσk_lo.trans hσk_hi) hαDec hdec_p
  have hN_ge1 : 1 ≤ N := show (1 : ℝ) ≤ (Fintype.card n : ℝ) from by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hN_pos : 0 < N := by linarith
  have hαk_inv : αk ≤ ((1 + C3) * ω ^ 2)⁻¹ :=
    hαk_ub.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαk_C5 : αk ≤ C5 / N ^ 5 := hαk_ub.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hαbar_nn : 0 ≤ αbar := le_trans (by positivity) hαbar_lb
  have hαbar_lt1 : αbar < 1 := by
    have hC3_gt2 : 2 < C3 := by
      rw [show C3 = infeasibleC3 γ β r0Norm ξ αDec from rfl, infeasibleC3_def]
      have hga : γ * αDec < 1 := by nlinarith
      have h1 : 2 < 2 / (γ * αDec) := (lt_div_iff₀ (mul_pos hγ0 hαDec)).mpr (by linarith)
      have h2 : 1 ≤ Real.sqrt ((r0Norm * β * γ / ξ ^ 2) ^ 2 + 1) :=
        Real.one_le_sqrt.mpr (by linarith [sq_nonneg (r0Norm * β * γ / ξ ^ 2)])
      nlinarith
    have hinv_lt : C3⁻¹ < 1 / 2 := by
      rw [← one_div]
      exact div_lt_div_of_pos_left one_pos zero_lt_two hC3_gt2
    have hαk_le1 : αk ≤ 1 := hαk_ub.trans (min_le_left _ _)
    nlinarith
  obtain ⟨he1, he2, he3, he4⟩ := infeasible_qn_step_inequalities hA hp hγ0 hγ1 hβ hξ hσMin
    hσk_lo hσk_hi hσk1_lo hσk1_hi hαDec hdec_p hx0 hz0 hpStar hdStar hStar hcompStar hν0 hν1 hr0
    hcomb hnbhd hsuf hαk0 hαk_ub hαbar_lb hαbar_ub
  obtain ⟨hxk, hzk, hxk1, hzk1, hN, hx1, hlam1, hz1, hqn, hx2, hlam2, hz2⟩ :=
    isNewtonQNPair_iff.mp hp
  have hnbhd1 : InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2) xk1 lamk1 zk1 := by
    simpa only [hx1, hlam1, hz1] using (infSufficientDecrease_iff.mp hsuf).1
  have hμk_pos : 0 < compMeasure xk zk := compMeasure_pos hxk hzk
  have hμk1_pos : 0 < compMeasure xk1 zk1 := compMeasure_pos hxk1 hzk1
  have hμk2_pos : 0 < compMeasure xk2 zk2 := by
    have hdot1 : 0 < xk1 ⬝ᵥ zk1 := by
      rw [compMeasure_eq_div] at hμk1_pos; exact (div_pos_iff_of_pos_right hN_pos).mp hμk1_pos
    have hdot2 : 0 < xk2 ⬝ᵥ zk2 := lt_of_lt_of_le (mul_pos (sub_pos.mpr hαbar_lt1) hdot1) he1
    rw [compMeasure_eq_div]; exact div_pos hdot2 hN_pos
  obtain ⟨_, hcomb_coord, _⟩ := infeasible_comb_dir_sq_bounds hA hp hγ0 hγ1 hβ hξ hσk0 hσk_hi
    hσk1_0 hσk1_hi hσMax1 hαDec hαk0 hαk_inv hαbar_nn hαbar_ub hx0 hz0 hpStar hdStar hStar
    hcompStar hν0 hν1 hr0 hcomb hnbhd hsuf hC3_ge1
  have hpos_all : ∀ i, 0 < xk2 i ∧ 0 < zk2 i := fun i ↦ by
    have hprod_pos : 0 < xk2 i * zk2 i := lt_of_lt_of_le (mul_pos hγ0 hμk2_pos) (he3 i)
    by_contra hneg
    have hboth_neg : xk2 i < 0 ∧ zk2 i < 0 := by
      rcases not_and_or.mp hneg with hxle | hzle
      · have hxn : xk2 i < 0 := lt_of_le_of_ne (le_of_not_gt hxle) fun h0 ↦ by
          rw [h0, zero_mul] at hprod_pos; exact lt_irrefl 0 hprod_pos
        exact ⟨hxn, neg_of_mul_pos_right hprod_pos hxn.le⟩
      · have hzn : zk2 i < 0 := lt_of_le_of_ne (le_of_not_gt hzle) fun h0 ↦ by
          rw [h0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
        exact ⟨neg_of_mul_pos_left hprod_pos hzn.le, hzn⟩
    have hx_lt : xk i < -(αk * dxk i + αbar * dxk1 i) := by
      have h1 : xk2 i = xk i + (αk * dxk i + αbar * dxk1 i) := by
        simp only [hx2, hx1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      linarith [hboth_neg.1]
    have hz_lt : zk i < -(αk * dzk i + αbar * dzk1 i) := by
      have h1 : zk2 i = zk i + (αk * dzk i + αbar * dzk1 i) := by
        simp only [hz2, hz1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      linarith [hboth_neg.2]
    have hxz_lt : xk i * zk i < (αk * dxk i + αbar * dxk1 i) * (αk * dzk i + αbar * dzk1 i) := by
      have hm := mul_lt_mul'' hx_lt hz_lt (hxk i).le (hzk i).le; linarith
    have hγ_lt_quad : γ < C6 ^ 2 * αk ^ 2 * N ^ 5 := by
      have h1 := (hnbhd.comp_lower i).trans_lt (hxz_lt.trans_le
        ((le_abs_self _).trans (hcomb_coord i)))
      exact lt_of_mul_lt_mul_right h1 hμk_pos.le
    have hC6_le : C6 ≤ 3 * (1 + γ⁻¹ + 8 * β) / Real.sqrt γ := by
      rw [show C6 = infeasibleC6 γ β σMax C3 from rfl, infeasibleC6_def]
      have ha : σMax + γ⁻¹ + 8 * β ≤ 1 + γ⁻¹ + 8 * β := by linarith only [hσMax1]
      have hb : 1 + 2 * C3⁻¹ ≤ 3 := by linarith only [inv_le_one_of_one_le₀ hC3_ge1]
      have hm := mul_le_mul ha hb (by positivity) (by positivity)
      refine (div_le_div_of_nonneg_right hm (Real.sqrt_nonneg γ)).trans_eq ?_
      ring
    have hC5_le : C5 ≤ σMin * (1 - γ) := infeasibleC5_le_sigma_mul hγ0 hγ1 hC3_ge1 hσMin hκ_ge1
    have hC5C6_le : C5 * C6 ≤ 3 * (1 + γ⁻¹ + 8 * β) * (1 - γ) * σMin / Real.sqrt γ := by
      have h1 := mul_le_mul hC5_le hC6_le (by positivity) (by positivity)
      exact h1.trans_eq (by ring)
    have hγ_lt_sq : γ < (3 * (1 + γ⁻¹ + 8 * β) * (1 - γ) * σMin / Real.sqrt γ) ^ 2 := by
      have hα_sq : αk ^ 2 ≤ C5 ^ 2 / N ^ 10 := by
        have := pow_le_pow_left₀ hαk0.le hαk_C5 2
        exact this.trans_eq (by rw [div_pow]; ring)
      have hN5_le : N ^ 5 ≤ N ^ 10 := pow_le_pow_right₀ hN_ge1 (by norm_num)
      have hquad_le : C6 ^ 2 * αk ^ 2 * N ^ 5 ≤ (C5 * C6) ^ 2 := by
        have h1 : αk ^ 2 * N ^ 5 ≤ C5 ^ 2 / N ^ 5 := by
          have hN5ne : N ^ 5 ≠ 0 := (pow_pos hN_pos 5).ne'
          calc
            αk ^ 2 * N ^ 5 ≤ (C5 ^ 2 / N ^ 10) * N ^ 5 :=
              mul_le_mul_of_nonneg_right hα_sq (by positivity)
            _ = C5 ^ 2 / N ^ 5 := by rw [show N ^ 10 = N ^ 5 * N ^ 5 by ring]; field_simp
        have h2 : C5 ^ 2 / N ^ 5 ≤ C5 ^ 2 := div_le_self (sq_nonneg _) (one_le_pow₀ hN_ge1)
        exact (mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg C6)).trans_eq' (by ring)
          |>.trans_eq (by ring)
      have h3 := pow_le_pow_left₀ (mul_nonneg hC5_pos.le (by positivity)) hC5C6_le 2
      exact hγ_lt_quad.trans_le (hquad_le.trans h3)
    have hγ_lt_lin : γ < 3 * (1 + γ⁻¹ + 8 * β) * (1 - γ) * σMin := by
      have hsq : γ ^ 2 < (3 * (1 + γ⁻¹ + 8 * β) * (1 - γ) * σMin) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hγ0.le, lt_div_iff₀ hγ0] at hγ_lt_sq
        linarith only [hγ_lt_sq]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    set t : ℝ := γ⁻¹
    have ht_gt1 : 1 < t := (one_lt_inv₀ hγ0).mpr hγ1
    have hquad_t : 1 / (3 * σMin) < (1 + t + 8 * β) * (t - 1) := by
      have h1 : (1 - γ) / γ = t - 1 := by
        have hγne := hγ0.ne'; dsimp only [t]; field_simp
      have h2 := div_lt_div_of_pos_right hγ_lt_lin
        (mul_pos hγ0 (mul_pos (by norm_num : (0 : ℝ) < 3) hσMin))
      have hγne := hγ0.ne'; have hσne := hσMin.ne'
      rw [← h1]
      dsimp only [t] at h2 ⊢
      refine (h2.trans_eq' ?_).trans_eq ?_
      · field_simp
      · field_simp
    have hsq_t : (8 * β + 2) ^ 2 + 4 / (3 * σMin) < (2 * t + 8 * β) ^ 2 := by
      have hid : (2 * t + 8 * β) ^ 2 - ((8 * β + 2) ^ 2 + 4 / (3 * σMin)) =
          4 * ((1 + t + 8 * β) * (t - 1) - 1 / (3 * σMin)) := by ring
      linarith only [hid, hquad_t]
    have hrt_lt : Real.sqrt ((8 * β + 2) ^ 2 + 4 / (3 * σMin)) < 2 * t + 8 * β := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * t + 8 * β)]
      exact Real.sqrt_lt_sqrt (by positivity) hsq_t
    have hγ_lt_lb : γ < infeasibleGammaLowerBound β σMin := by
      rw [infeasibleGammaLowerBound_def]
      have hden_pos : 0 < -(8 * β) + Real.sqrt ((8 * β + 2) ^ 2 + 4 / (3 * σMin)) := by
        have h43 : 0 < 4 / (3 * σMin) := by positivity
        have h1 : 8 * β + 2 < Real.sqrt ((8 * β + 2) ^ 2 + 4 / (3 * σMin)) := by
          calc
            8 * β + 2 = Real.sqrt ((8 * β + 2) ^ 2) := (Real.sqrt_sq (by linarith only [hβ])).symm
            _ < Real.sqrt ((8 * β + 2) ^ 2 + 4 / (3 * σMin)) :=
              Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith only [h43])
        linarith only [h1]
      have hlt_t : (-(8 * β) + Real.sqrt ((8 * β + 2) ^ 2 + 4 / (3 * σMin))) / 2 < t := by
        linarith only [hrt_lt]
      have heq : γ = (t)⁻¹ := (inv_inv γ).symm
      rw [heq, show 2 / (-(8 * β) + Real.sqrt ((8 * β + 2) ^ 2 + 4 / (3 * σMin))) =
          ((-(8 * β) + Real.sqrt ((8 * β + 2) ^ 2 + 4 / (3 * σMin))) / 2)⁻¹ by
        have hden_ne := hden_pos.ne'; field_simp]
      exact inv_strictAnti₀ (by positivity) hlt_t
    linarith only [hγ_low, hγ_lt_lb]
  have hjac := hqn.kktJacobian_prev_mulVec hA hxk hzk hx1 hlam1 hz1
  have hr_eq : combinedResidual A b c xk2 lamk2 zk2 =
      (1 - αbar) • combinedResidual A b c xk1 lamk1 zk1 := by
    rw [hx2, hlam2, hz2]
    exact combinedResidual_smul A b c (primalResidual_step_eq hjac.2.1)
      (dualResidual_step_eq hjac.1)
  have hr_norm : vecNorm (combinedResidual A b c xk2 lamk2 zk2) ≤
      (r0Norm / ξ ^ 2) * β * compMeasure xk2 zk2 := by
    rw [hr_eq, vecNorm_smul, abs_of_nonneg (sub_nonneg.mpr hαbar_lt1.le)]
    have hr0_nn : 0 ≤ r0Norm := vecNorm_nonneg _
    have hμ_low2 : (1 - αbar) * compMeasure xk1 zk1 ≤ compMeasure xk2 zk2 := by
      rw [compMeasure_eq_div, compMeasure_eq_div]
      exact (div_le_div_of_nonneg_right he1 hN_pos.le).trans_eq' (by ring)
    calc
      (1 - αbar) * vecNorm (combinedResidual A b c xk1 lamk1 zk1)
          ≤ (1 - αbar) * ((r0Norm / ξ ^ 2) * β * compMeasure xk1 zk1) :=
        mul_le_mul_of_nonneg_left hnbhd1.residual_le (sub_nonneg.mpr hαbar_lt1.le)
      _ = ((r0Norm / ξ ^ 2) * β) * ((1 - αbar) * compMeasure xk1 zk1) := by ring
      _ ≤ ((r0Norm / ξ ^ 2) * β) * compMeasure xk2 zk2 :=
        mul_le_mul_of_nonneg_left hμ_low2 (by positivity)
  have hdec2 : compMeasure xk2 zk2 ≤ (1 - αDec * αbar) * compMeasure xk1 zk1 := by
    rw [compMeasure_eq_div, compMeasure_eq_div]
    exact (div_le_div_of_nonneg_right he2 hN_pos.le).trans_eq (by ring)
  rw [infSufficientDecrease_iff, inInfeasibleNsNbhd_iff, ← hx2, ← hlam2, ← hz2]
  exact ⟨⟨hr_norm, fun i ↦ (hpos_all i).1, fun i ↦ (hpos_all i).2,
    fun i ↦ ⟨he3 i, he4 i⟩⟩, hdec2⟩

end RepairedComplexTheorem

section PolynomialComplexity

/-- **Worst-case `O(n⁵)` iteration complexity (`gs2.tex:3582-3599`)**: Starting from the special
box point `(ξ e, λ⁰, ξ e)` with `‖(x^*, z^*)‖_∞ ≤ ξ` and taking Algorithm 1 steps of size
`α_{2j} = min {1, ((1 + C₃) ω²)⁻¹, C₅ / n⁵}` and `α_{2j+1} = C₃⁻¹ α_{2j}`, every iterate remains
in `𝒩_s(γ, β)`, every step decreases `μ_k` by at least `(1 - α_dec C₃⁻¹ C₅ / n⁵)`, and the
algorithm reaches `μ_k ≤ ν` within `⌈((τ + 1) |log ν| / (α_dec C₃⁻¹ C₅)) n⁵⌉` iterations. -/
theorem infeasible_O_n5_complexity {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c xStar zStar : n → ℝ} {lamStar : m → ℝ}
    {x : ℕ → n → ℝ} {lam : ℕ → m → ℝ} {z : ℕ → n → ℝ}
    {dx : ℕ → n → ℝ} {dlam : ℕ → m → ℝ} {dz : ℕ → n → ℝ}
    {α σ : ℕ → ℝ} {γ β ξ σMin σMax αDec : ℝ}
    (hA : A.HasFullRowRank) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ : 1 ≤ β) (hξ : 0 < ξ)
    (hσMin : 0 < σMin) (hσMax : σMax < 1) (hσ : ∀ k, σMin ≤ σ k ∧ σ k ≤ σMax)
    (hαDec : 0 < αDec) (hdec_p : αDec + σMax ≤ 1 - σMin)
    (hγ_low : infeasibleGammaLowerBound β σMin ≤ γ)
    (hx0 : x 0 = infeasibleStartX n ξ) (hz0 : z 0 = infeasibleStartX n ξ)
    (hpStar : A *ᵥ xStar = b) (hdStar : Aᵀ *ᵥ lamStar + zStar = c)
    (hStar : ∀ j, 0 ≤ xStar j ∧ xStar j ≤ ξ ∧ 0 ≤ zStar j ∧ zStar j ≤ ξ)
    (hcompStar : xStar ⬝ᵥ zStar = 0)
    (hr0 : combinedResidual A b c (x 0) (lam 0) (z 0) ≠ 0)
    (ht : IsAlgo1Trace A b c x lam z dx dlam dz α σ)
    (hα_even : ∀ j, α (2 * j) =
      min 1 (min (((1 + infeasibleC3 γ β (vecNorm (combinedResidual A b c (x 0) (lam 0) (z 0)))
        ξ αDec) * infeasibleOmega γ β ^ 2)⁻¹)
        (infeasibleC5 γ (infeasibleC3 γ β (vecNorm (combinedResidual A b c (x 0) (lam 0) (z 0)))
          ξ αDec) σMin (infeasibleKappa (infeasibleOmega γ β) (infeasibleC6 γ β σMax
            (infeasibleC3 γ β (vecNorm (combinedResidual A b c (x 0) (lam 0) (z 0))) ξ αDec))) /
          (Fintype.card n : ℝ) ^ 5)))
    (hα_odd : ∀ j, α (2 * j + 1) =
      (infeasibleC3 γ β (vecNorm (combinedResidual A b c (x 0) (lam 0) (z 0))) ξ αDec)⁻¹ *
        α (2 * j)) :
    let r0Norm := vecNorm (combinedResidual A b c (x 0) (lam 0) (z 0))
    let C3 := infeasibleC3 γ β r0Norm ξ αDec
    let ω := infeasibleOmega γ β
    let C6 := infeasibleC6 γ β σMax C3
    let κ := infeasibleKappa ω C6
    let C5 := infeasibleC5 γ C3 σMin κ
    (∀ k, InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2) (x k) (lam k) (z k)) ∧
    (∀ k, compMeasure (x (k + 1)) (z (k + 1)) ≤
      (1 - αDec * C3⁻¹ * C5 / (Fintype.card n : ℝ) ^ 5) * compMeasure (x k) (z k)) ∧
    (∀ {ν τ : ℝ}, 0 < ν → ν < 1 → compMeasure (x 0) (z 0) ≤ ν ^ (-τ) →
      ∀ {k : ℕ},
        Nat.ceil (((τ + 1) * |Real.log ν| / (αDec * C3⁻¹ * C5)) *
          (Fintype.card n : ℝ) ^ 5) ≤ k →
        compMeasure (x k) (z k) ≤ ν) := by
  intro r0Norm C3 ω C6 κ C5
  obtain ⟨hω_pos, hC3_ge1, hC3_pos, _, _, hC5_pos, hdelta_le, hC5_inv_lt, hC5_le1⟩ :=
    infeasible_constants_valid (r0Norm := r0Norm) (ξ := ξ) hγ0 hγ1 hβ hσMin hσMax
      ((hσ 0).1.trans (hσ 0).2) hαDec hdec_p
  have hN_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hN_pos : (0 : ℝ) < (Fintype.card n : ℝ) := by linarith
  have hN2_le_N5 : (Fintype.card n : ℝ) ^ 2 ≤ (Fintype.card n : ℝ) ^ 5 :=
    pow_le_pow_right₀ hN_ge1 (by norm_num)
  have hα_even_eq : ∀ j, α (2 * j) = C5 / (Fintype.card n : ℝ) ^ 5 := fun j ↦ by
    rw [hα_even j]
    have hN5_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) ^ 5 := one_le_pow₀ hN_ge1
    have hle1 : C5 / (Fintype.card n : ℝ) ^ 5 ≤ 1 :=
      (div_le_self hC5_pos.le hN5_ge1).trans hC5_le1
    have hle2 : C5 / (Fintype.card n : ℝ) ^ 5 ≤ ((1 + C3) * ω ^ 2)⁻¹ :=
      (div_le_self hC5_pos.le hN5_ge1).trans hC5_inv_lt.le
    rw [min_eq_right hle2, min_eq_right hle1]
  have h0_nbhd : InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2) (x 0) (lam 0) (z 0) := by
    have hμ0 : compMeasure (x 0) (z 0) = ξ ^ 2 := by
      rw [hx0, hz0]; exact infeasibleStartComp ξ
    rw [inInfeasibleNsNbhd_iff, hμ0]
    refine ⟨?_, fun j ↦ by rw [hx0, infeasibleStartX_apply]; exact hξ,
      fun j ↦ by rw [hz0, infeasibleStartX_apply]; exact hξ, fun j ↦ ?_⟩
    · have hξne := hξ.ne'
      have heq : (r0Norm / ξ ^ 2) * β * ξ ^ 2 = r0Norm * β := by field_simp
      rw [heq]; exact le_mul_of_one_le_right (vecNorm_nonneg _) hβ
    · rw [hx0, hz0, infeasibleStartX_apply, ← sq]
      exact ⟨mul_le_of_le_one_left (sq_nonneg ξ) hγ1.le,
        (le_div_iff₀ hγ0).mpr (mul_le_of_le_one_right (sq_nonneg ξ) hγ1.le)⟩
  have hsteps := (isAlgo1Trace_iff.mp ht).2.2
  have h_even_step : ∀ j,
      InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2)
        (x (2 * j)) (lam (2 * j)) (z (2 * j)) →
      InfSufficientDecrease A b c γ β r0Norm (ξ ^ 2) αDec
        (x (2 * j)) (lam (2 * j)) (z (2 * j)) (dx (2 * j)) (dlam (2 * j)) (dz (2 * j))
        (α (2 * j)) ∧
      InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2)
        (x (2 * j + 1)) (lam (2 * j + 1)) (z (2 * j + 1)) := fun j hnbhd_j ↦ by
    have hray := algo1Trace_residual_ray hA ht (2 * j)
    have hν0 : 0 ≤ nuSeq α (2 * j) :=
      nuSeq_nonneg (fun i ↦ (isAlgo1Step_iff.mp (hsteps i)).2.2.2.2.2.1.2) _
    have hν1 : nuSeq α (2 * j) ≤ 1 :=
      nuSeq_le_one (fun i ↦ (isAlgo1Step_iff.mp (hsteps i)).2.2.2.2.2.1) _
    rcases isAlgo1Step_iff.mp (hsteps (2 * j)) with ⟨hN0, _, hx1, hlam1, hz1, _⟩
    have hN := hN0 ⟨j, by ring⟩
    have hα_pos : 0 < α (2 * j) := by rw [hα_even_eq j]; positivity
    have hα_delta : α (2 * j) ≤
        infeasibleNewtonDelta γ β σMin σMax αDec / (Fintype.card n : ℝ) ^ 2 := by
      rw [hα_even_eq j]
      exact (div_le_div_of_nonneg_left hC5_pos.le (pow_pos hN_pos 2) hN2_le_N5).trans
        (div_le_div_of_nonneg_right hdelta_le (sq_nonneg _))
    obtain ⟨hdx, hdz⟩ := infeasible_newton_scaled_dir_bound hγ0 hγ1.le hβ hξ
      (by linarith [hσ (2 * j)]) ((hσ (2 * j)).2.trans hσMax.le) hx0 hz0 hpStar hdStar hStar
      hcompStar hν0 hν1 hr0 hray.2.2 hnbhd_j hN
    have hsuf := (infeasible_newton_sufficient_decrease hγ0 hγ1 hβ (vecNorm_nonneg _) hξ hσMin
      (hσ (2 * j)).1 (hσ (2 * j)).2 hαDec (by linarith) hnbhd_j hN hdx hdz
      ⟨hα_pos.le, hα_delta⟩).1
    have h1 : InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2)
        (x (2 * j + 1)) (lam (2 * j + 1)) (z (2 * j + 1)) := by
      simpa only [hx1, hlam1, hz1] using (infSufficientDecrease_iff.mp hsuf).1
    exact ⟨hsuf, h1⟩
  have h_odd_step : ∀ j,
      InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2)
        (x (2 * j)) (lam (2 * j)) (z (2 * j)) →
      InfSufficientDecrease A b c γ β r0Norm (ξ ^ 2) αDec
        (x (2 * j)) (lam (2 * j)) (z (2 * j)) (dx (2 * j)) (dlam (2 * j)) (dz (2 * j))
        (α (2 * j)) →
      InfSufficientDecrease A b c γ β r0Norm (ξ ^ 2) αDec
        (x (2 * j + 1)) (lam (2 * j + 1)) (z (2 * j + 1))
        (dx (2 * j + 1)) (dlam (2 * j + 1)) (dz (2 * j + 1)) (α (2 * j + 1)) := by
    intro j hnbhd_j hsuf_j
    have hray := algo1Trace_residual_ray hA ht (2 * j)
    have hν0 : 0 ≤ nuSeq α (2 * j) :=
      nuSeq_nonneg (fun i ↦ (isAlgo1Step_iff.mp (hsteps i)).2.2.2.2.2.1.2) _
    have hν1 : nuSeq α (2 * j) ≤ 1 :=
      nuSeq_le_one (fun i ↦ (isAlgo1Step_iff.mp (hsteps i)).2.2.2.2.2.1) _
    have hqn := ht.newtonQNPair_at_two_mul j
    have hα2j_pos : 0 < α (2 * j) := by rw [hα_even_eq j]; positivity
    have hα_odd_lb : (C3 * C5)⁻¹ * (Fintype.card n : ℝ) ^ 5 * α (2 * j) ^ 2 ≤
        α (2 * j + 1) := by
      rw [hα_odd j, hα_even_eq j]
      rw [show infeasibleC3 γ β (vecNorm (combinedResidual A b c (x 0) (lam 0) (z 0))) ξ αDec =
        C3 from rfl]
      have hC3ne := hC3_pos.ne'; have hC5ne := hC5_pos.ne'
      have hNne : (Fintype.card n : ℝ) ^ 5 ≠ 0 := by positivity
      field_simp
      exact le_rfl
    have hα_odd_ub : α (2 * j + 1) ≤ C3⁻¹ * α (2 * j) := (hα_odd j).le
    exact infeasible_qn_sufficient_decrease hA hqn hγ0 hγ1 hβ hξ hσMin
      (hσ (2 * j)).1 (hσ (2 * j)).2 (hσ (2 * j + 1)).1 (hσ (2 * j + 1)).2 hαDec hdec_p
      hγ_low hx0 hz0 hpStar hdStar hStar hcompStar hν0 hν1 hr0 hray.2.2 hnbhd_j hsuf_j
      hα2j_pos (hα_even j).le hα_odd_lb hα_odd_ub
  have hpair : ∀ j,
      InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2) (x (2 * j)) (lam (2 * j)) (z (2 * j)) ∧
      InfSufficientDecrease A b c γ β r0Norm (ξ ^ 2) αDec
        (x (2 * j)) (lam (2 * j)) (z (2 * j)) (dx (2 * j)) (dlam (2 * j)) (dz (2 * j))
        (α (2 * j)) ∧
      InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2)
        (x (2 * j + 1)) (lam (2 * j + 1)) (z (2 * j + 1)) := by
    intro j
    induction j with
    | zero => exact ⟨h0_nbhd, h_even_step 0 h0_nbhd⟩
    | succ j ih =>
      have hsuf_qn := h_odd_step j ih.1 ih.2.1
      have h2j2 : InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2)
          (x (2 * (j + 1))) (lam (2 * (j + 1))) (z (2 * (j + 1))) := by
        rcases isAlgo1Step_iff.mp (hsteps (2 * j + 1)) with ⟨_, _, hx2, hlam2, hz2, _⟩
        rw [show 2 * (j + 1) = 2 * j + 2 by ring]
        simpa only [hx2, hlam2, hz2] using (infSufficientDecrease_iff.mp hsuf_qn).1
      exact ⟨h2j2, h_even_step (j + 1) h2j2⟩
  have hnbhd_all : ∀ k, InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2) (x k) (lam k) (z k) :=
    fun k ↦ by rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩; exacts [(hpair j).1, (hpair j).2.2]
  have hstep_all : ∀ k, compMeasure (x (k + 1)) (z (k + 1)) ≤
      (1 - αDec * C3⁻¹ * C5 / (Fintype.card n : ℝ) ^ 5) * compMeasure (x k) (z k) := by
    intro k
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rcases isAlgo1Step_iff.mp (hsteps (2 * j)) with ⟨_, _, hx1, _, hz1, _⟩
      have hdec := (infSufficientDecrease_iff.mp (hpair j).2.1).2
      rw [← hx1, ← hz1, hα_even_eq j] at hdec
      have hμ_pos := compMeasure_pos (ht.x_pos (2 * j)) (ht.z_pos (2 * j))
      have hinv_le : C3⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC3_ge1
      have hle : αDec * C3⁻¹ * C5 / (Fintype.card n : ℝ) ^ 5 ≤
          αDec * (C5 / (Fintype.card n : ℝ) ^ 5) := by
        have h1 := mul_le_mul_of_nonneg_right hinv_le hαDec.le
        have h2 := mul_le_mul_of_nonneg_right h1
          (div_nonneg hC5_pos.le (by positivity : (0 : ℝ) ≤ (Fintype.card n : ℝ) ^ 5))
        exact h2.trans_eq' (by ring) |>.trans_eq (by ring)
      exact hdec.trans (mul_le_mul_of_nonneg_right (by linarith) hμ_pos.le)
    · have hsuf_qn := h_odd_step j (hpair j).1 (hpair j).2.1
      rcases isAlgo1Step_iff.mp (hsteps (2 * j + 1)) with ⟨_, _, hx2, _, hz2, _⟩
      have hdec := (infSufficientDecrease_iff.mp hsuf_qn).2
      rw [← hx2, ← hz2, hα_odd j, hα_even_eq j] at hdec
      rw [show infeasibleC3 γ β (vecNorm (combinedResidual A b c (x 0) (lam 0) (z 0))) ξ αDec =
        C3 from rfl] at hdec
      exact hdec.trans_eq (by ring)
  refine ⟨hnbhd_all, hstep_all, ?_⟩
  intro ν τ hν0 hν1 hμ0 k hk
  set r : ℝ := αDec * C3⁻¹ * C5 / (Fintype.card n : ℝ) ^ 5
  have hr0_pos : 0 < r := by dsimp only [r]; positivity
  have hr1_lt : r < 1 := by
    dsimp only [r]
    have hinv_le1 : C3⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC3_ge1
    have hN5_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) ^ 5 := one_le_pow₀ hN_ge1
    have hnum_lt : αDec * C3⁻¹ * C5 < 1 := by
      have h1 : αDec * C3⁻¹ ≤ αDec := mul_le_of_le_one_right hαDec.le hinv_le1
      have h2 : αDec * C3⁻¹ * C5 ≤ αDec * 1 := mul_le_mul h1 hC5_le1 hC5_pos.le hαDec.le
      linarith [show αDec < 1 by linarith [hσ 0]]
    exact (div_le_self (by positivity) hN5_ge1).trans_lt hnum_lt
  have hr_eq : ((τ + 1) * |Real.log ν|) / r =
      ((τ + 1) * |Real.log ν| / (αDec * C3⁻¹ * C5)) * (Fintype.card n : ℝ) ^ 5 := by
    dsimp only [r]
    have hne1 : αDec * C3⁻¹ * C5 ≠ 0 := by positivity
    have hne2 : (Fintype.card n : ℝ) ^ 5 ≠ 0 := by positivity
    field_simp
  rw [← hr_eq] at hk
  exact armijo_geometric_iter_bound (μ := fun k ↦ compMeasure (x k) (z k))
    hν0 hν1 hr0_pos hr1_lt hμ0 hstep_all hk

end PolynomialComplexity

end Papers.arxiv_2208_08771

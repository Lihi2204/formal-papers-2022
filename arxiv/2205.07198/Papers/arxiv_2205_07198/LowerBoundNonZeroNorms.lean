module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katsuaki Morisawa, Takiko Sasaki, Hiroyuki
   Takamura, "The combined effect in one space dimension beyond the general theory for nonlinear
   wave equations", arXiv:2205.07198, https://arxiv.org/abs/2205.07198, DOI:
   https://doi.org/10.3934/cpaa.2023040. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07198.NonZeroPicard

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scaling and Uniform Iterate Norm Bounds for Non-Zero Velocity Mass

Establishes the Section 3 lifespan time-scaling inequalities, weighted norm additivity bounds for
the Duhamel operators `duhamelOp`, `duhamelDt`, and `duhamelDx`, lightcone preservation for
power-weighted functions, and the uniform `3 M ε` norm bounds along the global Picard iterates
`(uSeq, wSeq, uxSeq, wxSeq)` of `arXiv:2205.07198v3`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_07198.nonZero_time_scaling`: time-scaling inequalities for `p ≤ (q+1)/2`
  and `(q+1)/2 < p`.
- `Papers.arxiv_2205_07198.normOne_duhamelOp_le_add`, `normTwo_duhamelDt_le_add`,
  `normOne_duhamelDx_le_add`: two-term linear splitting bounds for Duhamel operators.
- `Papers.arxiv_2205_07198.inLightConeOn_mul_rpow`, `inLightConeOn_rpow`: lightcone closure
  under positive real powers.
- `Papers.arxiv_2205_07198.nonZero_picard_norms_le`: uniform `3 M ε` bounds for all Picard
  iterates.
- `Papers.arxiv_2205_07198.normTwoPow_add_nonneg_le`, `normTwo_const_mul_le`,
  `normTwo_duhamelDt_le_abs`: auxiliary `normTwoPow` and `normTwo` estimates.

## Source correspondence

- Section 3 (`Proof of Theorem \ref{thm:lower-bound_non-zero}`, lines 671–830) in
  `MST_arXiv3.tex` (`arXiv:2205.07198v3`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_07198

open Set

public section

/-! ### Scaling Constants and Weighted Norm Comparison Helpers -/

/-- Lifespan time-scaling inequalities for `T ≤ c ε^{-(p-1)}` (when `p ≤ (q + 1)/2`) and
`T ≤ c ε^{-(q-1)/2}` (when `(q + 1)/2 < p`). -/
theorem nonZero_time_scaling {p q R C₀ : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hR : 1 ≤ R) (hC₀ : 1 ≤ C₀) :
    ∃ ε₁ > 0, ∃ c > 0, ∀ {ε T : ℝ}, 0 < ε → ε ≤ ε₁ → 0 < T →
      T ≤ (if p ≤ (q + 1) / 2 then c * ε ^ (-(p - 1)) else c * ε ^ (-((q - 1) / 2))) →
      C₀ * ε ^ (p - 1) * (T + R) ≤ 1 ∧ C₀ * ε ^ (q - 1) * (T + R) ^ 2 ≤ 1 := by
  have hC₀_pos : 0 < C₀ := by linarith
  have h2CR_pos : 0 < 2 * C₀ * R := by positivity
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  let c : ℝ := (1 / 2 : ℝ) * C₀⁻¹
  let ε₁ : ℝ :=
    min 1 (min ((2 * C₀ * R) ^ (-(1 / (p - 1)))) ((2 * C₀ * R) ^ (-(2 / (q - 1)))))
  have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one
    (lt_min (Real.rpow_pos_of_pos h2CR_pos _) (Real.rpow_pos_of_pos h2CR_pos _))
  refine ⟨ε₁, hε₁_pos, c, by positivity, fun {ε T} hε hε_le hT hT_le ↦ ?_⟩
  have hε1 : ε ≤ 1 := le_trans hε_le (min_le_left _ _)
  have hεp : ε ≤ (2 * C₀ * R) ^ (-(1 / (p - 1))) :=
    le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεq : ε ≤ (2 * C₀ * R) ^ (-(2 / (q - 1))) :=
    le_trans hε_le (le_trans (min_le_right _ _) (min_le_right _ _))
  by_cases hpq : p ≤ (q + 1) / 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpq h] at hT_le
    have hεp_pow : ε ^ (p - 1) ≤ (2 * C₀ * R)⁻¹ := by
      have h1 := Real.rpow_le_rpow (le_of_lt hε) hεp (le_of_lt hp1)
      rw [← Real.rpow_mul (le_of_lt h2CR_pos), neg_mul,
        one_div_mul_cancel (ne_of_gt hp1), Real.rpow_neg_one] at h1
      exact h1
    have hR_bd : 2 * C₀ * R * ε ^ (p - 1) ≤ 1 := by
      calc 2 * C₀ * R * ε ^ (p - 1)
          ≤ (2 * C₀ * R) * (2 * C₀ * R)⁻¹ :=
            mul_le_mul_of_nonneg_left hεp_pow (le_of_lt h2CR_pos)
        _ = 1 := mul_inv_cancel₀ (ne_of_gt h2CR_pos)
    have hT_bd : 2 * C₀ * T * ε ^ (p - 1) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right hT_le (Real.rpow_nonneg (le_of_lt hε) (p - 1))
      rw [mul_assoc c, ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, mul_one] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C₀)
      calc 2 * C₀ * T * ε ^ (p - 1)
          = 2 * C₀ * (T * ε ^ (p - 1)) := by ring
        _ ≤ 2 * C₀ * c := h2
        _ = 1 := by dsimp only [c]; field_simp [ne_of_gt hC₀_pos]
    have hP : C₀ * ε ^ (p - 1) * (T + R) ≤ 1 := by linarith
    have hP_nn : 0 ≤ C₀ * ε ^ (p - 1) * (T + R) := by positivity
    have hexp : 0 ≤ q - 1 - 2 * (p - 1) := by linarith
    have hε_extra : ε ^ (q - 1 - 2 * (p - 1)) ≤ 1 :=
      Real.rpow_le_one (le_of_lt hε) hε1 hexp
    have hC₀_inv : C₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC₀
    have hQ_eq : C₀ * ε ^ (q - 1) * (T + R) ^ 2 =
        C₀⁻¹ * ε ^ (q - 1 - 2 * (p - 1)) * (C₀ * ε ^ (p - 1) * (T + R)) ^ 2 := by
      have hr : ε ^ (q - 1) = ε ^ (q - 1 - 2 * (p - 1)) * (ε ^ (p - 1)) ^ 2 := by
        rw [← Real.rpow_natCast (ε ^ (p - 1)) 2, ← Real.rpow_mul (le_of_lt hε),
          ← Real.rpow_add hε]
        congr 1; ring
      rw [hr]
      have hne : C₀ ≠ 0 := ne_of_gt hC₀_pos
      field_simp [hne]
    have hQ : C₀ * ε ^ (q - 1) * (T + R) ^ 2 ≤ 1 := by
      rw [hQ_eq]
      calc C₀⁻¹ * ε ^ (q - 1 - 2 * (p - 1)) * (C₀ * ε ^ (p - 1) * (T + R)) ^ 2
          ≤ 1 * 1 * 1 ^ 2 := by
            gcongr
        _ = 1 := by norm_num
    exact ⟨hP, hQ⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq] at hT_le
    have hqp : (q + 1) / 2 < p := lt_of_not_ge hpq
    have hq2_pos : 0 < (q - 1) / 2 := by linarith
    have hεq_pow : ε ^ ((q - 1) / 2) ≤ (2 * C₀ * R)⁻¹ := by
      have h1 := Real.rpow_le_rpow (le_of_lt hε) hεq (le_of_lt hq2_pos)
      rw [← Real.rpow_mul (le_of_lt h2CR_pos), neg_mul, div_mul_div_cancel₀ (ne_of_gt hq1),
        div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_neg_one] at h1
      exact h1
    have hR_bd : 2 * C₀ * R * ε ^ ((q - 1) / 2) ≤ 1 := by
      calc 2 * C₀ * R * ε ^ ((q - 1) / 2)
          ≤ (2 * C₀ * R) * (2 * C₀ * R)⁻¹ :=
            mul_le_mul_of_nonneg_left hεq_pow (le_of_lt h2CR_pos)
        _ = 1 := mul_inv_cancel₀ (ne_of_gt h2CR_pos)
    have hT_bd : 2 * C₀ * T * ε ^ ((q - 1) / 2) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right hT_le (Real.rpow_nonneg (le_of_lt hε) ((q - 1) / 2))
      rw [mul_assoc c, ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, mul_one] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C₀)
      calc 2 * C₀ * T * ε ^ ((q - 1) / 2)
          = 2 * C₀ * (T * ε ^ ((q - 1) / 2)) := by ring
        _ ≤ 2 * C₀ * c := h2
        _ = 1 := by dsimp only [c]; field_simp [ne_of_gt hC₀_pos]
    have hQhalf : C₀ * ε ^ ((q - 1) / 2) * (T + R) ≤ 1 := by linarith
    have hQhalf_nn : 0 ≤ C₀ * ε ^ ((q - 1) / 2) * (T + R) := by positivity
    have hQ_sq : C₀ ^ 2 * ε ^ (q - 1) * (T + R) ^ 2 ≤ 1 := by
      have heq : C₀ ^ 2 * ε ^ (q - 1) * (T + R) ^ 2 =
          (C₀ * ε ^ ((q - 1) / 2) * (T + R)) ^ 2 := by
        have hε_sq : (ε ^ ((q - 1) / 2)) ^ 2 = ε ^ (q - 1) := by
          rw [← Real.rpow_natCast (ε ^ ((q - 1) / 2)) 2, ← Real.rpow_mul (le_of_lt hε)]
          congr 1; ring
        rw [← hε_sq]; ring
      rw [heq]
      nlinarith
    have hQ : C₀ * ε ^ (q - 1) * (T + R) ^ 2 ≤ 1 := by
      have hC_sq : C₀ ≤ C₀ ^ 2 := by nlinarith
      calc C₀ * ε ^ (q - 1) * (T + R) ^ 2
          ≤ C₀ ^ 2 * ε ^ (q - 1) * (T + R) ^ 2 := by gcongr
        _ ≤ 1 := hQ_sq
    have hP_eq : C₀ * ε ^ (p - 1) * (T + R) =
        ε ^ (p - 1 - (q - 1) / 2) * (C₀ * ε ^ ((q - 1) / 2) * (T + R)) := by
      have hr : ε ^ (p - 1) = ε ^ (p - 1 - (q - 1) / 2) * ε ^ ((q - 1) / 2) := by
        rw [← Real.rpow_add hε]; congr 1; ring
      rw [hr]; ring
    have hε_extra : ε ^ (p - 1 - (q - 1) / 2) ≤ 1 :=
      Real.rpow_le_one (le_of_lt hε) hε1 (by linarith)
    have hP : C₀ * ε ^ (p - 1) * (T + R) ≤ 1 := by
      rw [hP_eq]
      calc ε ^ (p - 1 - (q - 1) / 2) * (C₀ * ε ^ ((q - 1) / 2) * (T + R))
          ≤ 1 * 1 := mul_le_mul hε_extra hQhalf hQhalf_nn zero_le_one
        _ = 1 := one_mul 1
    exact ⟨hP, hQ⟩

/-- Two-term linear splitting bound for `normOne` of `duhamelOp v`. -/
theorem normOne_duhamelOp_le_add {R T c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {v h₁ h₂ : ℝ × ℝ → ℝ}
    (hv : Continuous v) (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (hs₁ : InLightConeOn R T h₁) (hs₂ : InLightConeOn R T h₂)
    (hh₁_nn : ∀ z, 0 ≤ h₁ z) (hh₂_nn : ∀ z, 0 ≤ h₂ z)
    (hle : ∀ z, |v z| ≤ c₁ * h₁ z + c₂ * h₂ z) :
    normOne T (fun r ↦ duhamelOp v r.1 r.2) ≤
      c₁ * normOne T (fun r ↦ duhamelOp (fun z ↦ |h₁ z|) r.1 r.2) +
        c₂ * normOne T (fun r ↦ duhamelOp (fun z ↦ |h₂ z|) r.1 r.2) := by
  have h1_c : ContinuousOn (fun r ↦ duhamelOp (fun z ↦ |h₁ z|) r.1 r.2)
      (univ ×ˢ Icc (0 : ℝ) T) := (continuous_duhamelOp hh₁.abs).continuousOn
  have h2_c : ContinuousOn (fun r ↦ duhamelOp (fun z ↦ |h₂ z|) r.1 r.2)
      (univ ×ˢ Icc (0 : ℝ) T) := (continuous_duhamelOp hh₂.abs).continuousOn
  have h1_s : InLightConeOn R T (fun r ↦ duhamelOp (fun z ↦ |h₁ z|) r.1 r.2) :=
    duhamelOp_inLightConeOn (inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      simp [inLightConeOn_iff.mp hs₁ x t ht hgt])
  have h2_s : InLightConeOn R T (fun r ↦ duhamelOp (fun z ↦ |h₂ z|) r.1 r.2) :=
    duhamelOp_inLightConeOn (inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      simp [inLightConeOn_iff.mp hs₂ x t ht hgt])
  have h_nn : 0 ≤ c₁ * normOne T (fun r ↦ duhamelOp (fun z ↦ |h₁ z|) r.1 r.2) +
      c₂ * normOne T (fun r ↦ duhamelOp (fun z ↦ |h₂ z|) r.1 r.2) :=
    add_nonneg (mul_nonneg hc₁ (normOne_nonneg T _)) (mul_nonneg hc₂ (normOne_nonneg T _))
  refine normOne_le_of_forall h_nn fun x t ht ↦ ?_
  have hdom : Continuous (fun z ↦ c₁ * |h₁ z| + c₂ * |h₂ z|) :=
    (continuous_const.mul hh₁.abs).add (continuous_const.mul hh₂.abs)
  have hm1 : |duhamelOp v x t| ≤ duhamelOp (fun z ↦ c₁ * |h₁ z| + c₂ * |h₂ z|) x t := by
    refine le_trans (abs_duhamelOp_le hv ht.1) (duhamelOp_mono hv.abs hdom ht.1 fun y s _ _ ↦ ?_)
    simpa [abs_of_nonneg (hh₁_nn _), abs_of_nonneg (hh₂_nn _)] using hle (y, s)
  rw [duhamelOp_add (v₁ := fun z ↦ c₁ * |h₁ z|) (v₂ := fun z ↦ c₂ * |h₂ z|)
      (continuous_const.mul hh₁.abs) (continuous_const.mul hh₂.abs),
    duhamelOp_smul, duhamelOp_smul] at hm1
  have hb1 := abs_le_normOne h1_c h1_s (x := x) ht
  have hb2 := abs_le_normOne h2_c h2_s (x := x) ht
  rw [abs_of_nonneg (duhamelOp_nonneg ht.1 fun _ _ _ _ ↦ abs_nonneg _)] at hb1 hb2
  exact le_trans hm1 (add_le_add (mul_le_mul_of_nonneg_left hb1 hc₁)
    (mul_le_mul_of_nonneg_left hb2 hc₂))

/-- Two-term linear splitting bound for `normTwo` of `duhamelDt v`. -/
theorem normTwo_duhamelDt_le_add {R T c₁ c₂ : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {v h₁ h₂ : ℝ × ℝ → ℝ}
    (hv : Continuous v) (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (hvs : InLightConeOn R T v) (hs₁ : InLightConeOn R T h₁) (hs₂ : InLightConeOn R T h₂)
    (hh₁_nn : ∀ z, 0 ≤ h₁ z) (hh₂_nn : ∀ z, 0 ≤ h₂ z)
    (hle : ∀ z, |v z| ≤ c₁ * h₁ z + c₂ * h₂ z) :
    normTwo R T (fun r ↦ duhamelDt v r.1 r.2) ≤
      c₁ * normTwo R T (fun r ↦ duhamelDt (fun z ↦ |h₁ z|) r.1 r.2) +
        c₂ * normTwo R T (fun r ↦ duhamelDt (fun z ↦ |h₂ z|) r.1 r.2) := by
  have h1_c : ContinuousOn (fun r ↦ duhamelDt (fun z ↦ |h₁ z|) r.1 r.2)
      (univ ×ˢ Icc (0 : ℝ) T) := (continuous_duhamelDt hh₁.abs).continuousOn
  have h2_c : ContinuousOn (fun r ↦ duhamelDt (fun z ↦ |h₂ z|) r.1 r.2)
      (univ ×ˢ Icc (0 : ℝ) T) := (continuous_duhamelDt hh₂.abs).continuousOn
  have h1_s : InLightConeOn R T (fun r ↦ duhamelDt (fun z ↦ |h₁ z|) r.1 r.2) :=
    duhamelDt_inLightConeOn (inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      simp [inLightConeOn_iff.mp hs₁ x t ht hgt])
  have h2_s : InLightConeOn R T (fun r ↦ duhamelDt (fun z ↦ |h₂ z|) r.1 r.2) :=
    duhamelDt_inLightConeOn (inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      simp [inLightConeOn_iff.mp hs₂ x t ht hgt])
  have hv_s : InLightConeOn R T (fun r ↦ duhamelDt v r.1 r.2) := duhamelDt_inLightConeOn hvs
  have h_nn : 0 ≤ c₁ * normTwo R T (fun r ↦ duhamelDt (fun z ↦ |h₁ z|) r.1 r.2) +
      c₂ * normTwo R T (fun r ↦ duhamelDt (fun z ↦ |h₂ z|) r.1 r.2) :=
    add_nonneg (mul_nonneg hc₁ (normTwo_nonneg hR hT h1_c h1_s))
      (mul_nonneg hc₂ (normTwo_nonneg hR hT h2_c h2_s))
  refine normTwo_le_of_forall h_nn fun x t ht ↦ ?_
  by_cases hcone : t + R < |x|
  · rw [inLightConeOn_iff.mp hv_s x t ht hcone, abs_zero, mul_zero]; exact h_nn
  · push Not at hcone
    have hw_nn : 0 ≤ t - |x| + 2 * R := by linarith
    have hdom : Continuous (fun z ↦ c₁ * |h₁ z| + c₂ * |h₂ z|) :=
      (continuous_const.mul hh₁.abs).add (continuous_const.mul hh₂.abs)
    have hm1 : |duhamelDt v x t| ≤ duhamelDt (fun z ↦ c₁ * |h₁ z| + c₂ * |h₂ z|) x t := by
      refine le_trans (abs_duhamelDt_le hv ht.1) (duhamelDt_mono hv.abs hdom ht.1 fun y s _ ↦ ?_)
      simpa [abs_of_nonneg (hh₁_nn _), abs_of_nonneg (hh₂_nn _)] using hle (y, s)
    rw [duhamelDt_add (v₁ := fun z ↦ c₁ * |h₁ z|) (v₂ := fun z ↦ c₂ * |h₂ z|)
        (continuous_const.mul hh₁.abs) (continuous_const.mul hh₂.abs),
      duhamelDt_smul, duhamelDt_smul] at hm1
    have hb1 := mul_abs_le_normTwo h1_c h1_s (x := x) ht
    have hb2 := mul_abs_le_normTwo h2_c h2_s (x := x) ht
    rw [abs_of_nonneg (duhamelDt_nonneg ht.1 fun _ _ _ ↦ abs_nonneg _)] at hb1 hb2
    calc (t - |x| + 2 * R) * |duhamelDt v x t|
        ≤ (t - |x| + 2 * R) * (c₁ * duhamelDt (fun z ↦ |h₁ z|) x t +
            c₂ * duhamelDt (fun z ↦ |h₂ z|) x t) :=
          mul_le_mul_of_nonneg_left hm1 hw_nn
      _ = c₁ * ((t - |x| + 2 * R) * duhamelDt (fun z ↦ |h₁ z|) x t) +
            c₂ * ((t - |x| + 2 * R) * duhamelDt (fun z ↦ |h₂ z|) x t) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hb1 hc₁) (mul_le_mul_of_nonneg_left hb2 hc₂)

/-- Two-term linear splitting bound for `normOne` of `duhamelDx v`. -/
theorem normOne_duhamelDx_le_add {R T c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {v h₁ h₂ : ℝ × ℝ → ℝ}
    (hv : Continuous v) (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (hs₁ : InLightConeOn R T h₁) (hs₂ : InLightConeOn R T h₂)
    (hh₁_nn : ∀ z, 0 ≤ h₁ z) (hh₂_nn : ∀ z, 0 ≤ h₂ z)
    (hle : ∀ z, |v z| ≤ c₁ * h₁ z + c₂ * h₂ z) :
    normOne T (fun r ↦ duhamelDx v r.1 r.2) ≤
      c₁ * normOne T (fun r ↦ duhamelDt (fun z ↦ |h₁ z|) r.1 r.2) +
        c₂ * normOne T (fun r ↦ duhamelDt (fun z ↦ |h₂ z|) r.1 r.2) := by
  have h1_c : ContinuousOn (fun r ↦ duhamelDt (fun z ↦ |h₁ z|) r.1 r.2)
      (univ ×ˢ Icc (0 : ℝ) T) := (continuous_duhamelDt hh₁.abs).continuousOn
  have h2_c : ContinuousOn (fun r ↦ duhamelDt (fun z ↦ |h₂ z|) r.1 r.2)
      (univ ×ˢ Icc (0 : ℝ) T) := (continuous_duhamelDt hh₂.abs).continuousOn
  have h1_s : InLightConeOn R T (fun r ↦ duhamelDt (fun z ↦ |h₁ z|) r.1 r.2) :=
    duhamelDt_inLightConeOn (inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      simp [inLightConeOn_iff.mp hs₁ x t ht hgt])
  have h2_s : InLightConeOn R T (fun r ↦ duhamelDt (fun z ↦ |h₂ z|) r.1 r.2) :=
    duhamelDt_inLightConeOn (inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      simp [inLightConeOn_iff.mp hs₂ x t ht hgt])
  have h_nn : 0 ≤ c₁ * normOne T (fun r ↦ duhamelDt (fun z ↦ |h₁ z|) r.1 r.2) +
      c₂ * normOne T (fun r ↦ duhamelDt (fun z ↦ |h₂ z|) r.1 r.2) :=
    add_nonneg (mul_nonneg hc₁ (normOne_nonneg T _)) (mul_nonneg hc₂ (normOne_nonneg T _))
  refine normOne_le_of_forall h_nn fun x t ht ↦ ?_
  have hdom : Continuous (fun z ↦ c₁ * |h₁ z| + c₂ * |h₂ z|) :=
    (continuous_const.mul hh₁.abs).add (continuous_const.mul hh₂.abs)
  have hm1 : |duhamelDx v x t| ≤ duhamelDt (fun z ↦ c₁ * |h₁ z| + c₂ * |h₂ z|) x t := by
    refine le_trans (abs_duhamelDx_le hv ht.1) (duhamelDt_mono hv.abs hdom ht.1 fun y s _ ↦ ?_)
    simpa [abs_of_nonneg (hh₁_nn _), abs_of_nonneg (hh₂_nn _)] using hle (y, s)
  rw [duhamelDt_add (v₁ := fun z ↦ c₁ * |h₁ z|) (v₂ := fun z ↦ c₂ * |h₂ z|)
      (continuous_const.mul hh₁.abs) (continuous_const.mul hh₂.abs),
    duhamelDt_smul, duhamelDt_smul] at hm1
  have hb1 := abs_le_normOne h1_c h1_s (x := x) ht
  have hb2 := abs_le_normOne h2_c h2_s (x := x) ht
  rw [abs_of_nonneg (duhamelDt_nonneg ht.1 fun _ _ _ ↦ abs_nonneg _)] at hb1 hb2
  exact le_trans hm1 (add_le_add (mul_le_mul_of_nonneg_left hb1 hc₁)
    (mul_le_mul_of_nonneg_left hb2 hc₂))

/-- Lightcone preservation for `|u|^e * |v|` when `e > 0`. -/
theorem inLightConeOn_mul_rpow {R T e : ℝ} (he : 0 < e) {u v : ℝ × ℝ → ℝ}
    (hu : InLightConeOn R T u) :
    InLightConeOn R T (fun z ↦ |u z| ^ e * |v z|) := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
  simp [inLightConeOn_iff.mp hu x t ht hgt, Real.zero_rpow (ne_of_gt he)]

/-- Lightcone preservation for `|u|^e` when `e > 0`. -/
theorem inLightConeOn_rpow {R T e : ℝ} (he : 0 < e) {u : ℝ × ℝ → ℝ}
    (hu : InLightConeOn R T u) :
    InLightConeOn R T (fun z ↦ |u z| ^ e) := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
  simp [inLightConeOn_iff.mp hu x t ht hgt, Real.zero_rpow (ne_of_gt he)]

/-! ### Uniform Iterate Bounds -/

/-- Uniform `3 M ε` norm bounds along all Picard iterates `(uSeq, wSeq, uxSeq, wxSeq)`. -/
theorem nonZero_picard_norms_le {A B p q R T ε C M : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R) (hT : 0 < T) (hε : 0 < ε)
    (hC : 0 < C) (hM : 1 ≤ M) (hM_eq : M = nonZeroDataBound R f g)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R)
    (hC_ap1 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun r ↦ duhamelOp (fun z ↦ |v z|) r.1 r.2) ≤ C * normTwoPow R T p v * (T + R))
    (hC_ap2 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun r ↦ duhamelOp (fun z ↦ |v z|) r.1 r.2) ≤ C * normOne T v * (T + R) ^ 2)
    (hC_ap3 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normTwo R T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) ≤ C * normTwoPow R T p v * (T + R))
    (hC_ap4 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normTwo R T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) ≤ C * normOne T v * (T + R) ^ 2)
    (hC_ap5 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) ≤ C * normTwoPow R T p v * (T + R))
    (hC_ap6 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) ≤ C * normOne T v * (T + R) ^ 2)
    (hbd_p : p * A * C * (3 : ℝ) ^ p * M ^ (p - 1) * ε ^ (p - 1) * (T + R) ≤ 1)
    (hbd_q : q * B * C * (3 : ℝ) ^ q * M ^ (q - 1) * ε ^ (q - 1) * (T + R) ^ 2 ≤ 1)
    (j : ℕ) :
    normOne T (uSeq A B p q f g ε j) ≤ 3 * M * ε ∧
      normTwo R T (wSeq A B p q f g ε j) ≤ 3 * M * ε ∧
      normOne T (uxSeq A B p q f g ε j) ≤ 3 * M * ε ∧
      normTwo R T (wxSeq A B p q f g ε j) ≤ 3 * M * ε := by
  have hRpos : 0 < R := by linarith
  have hMε_nn : 0 ≤ 3 * M * ε := by positivity
  have hMe_le : M * ε ≤ 3 * M * ε := by linarith [show 0 ≤ M * ε by positivity]
  have hp_bd : A * C * (3 * M * ε) ^ p * (T + R) ≤ M * ε := by
    have heq : A * C * (3 * M * ε) ^ p * (T + R) =
        (p⁻¹) * (p * A * C * (3 : ℝ) ^ p * M ^ (p - 1) * ε ^ (p - 1) * (T + R)) * (M * ε) := by
      have hp_ne : p ≠ 0 := by linarith
      rw [Real.mul_rpow (by positivity) (le_of_lt hε),
        Real.mul_rpow (by norm_num) (by positivity)]
      have hMp : M ^ p = M ^ (p - 1) * M := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add (by linarith), Real.rpow_one]
      have hεp : ε ^ p = ε ^ (p - 1) * ε := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hε, Real.rpow_one]
      rw [hMp, hεp]; field_simp [hp_ne]
    rw [heq]
    calc (p⁻¹) * (p * A * C * (3 : ℝ) ^ p * M ^ (p - 1) * ε ^ (p - 1) * (T + R)) * (M * ε)
        ≤ 1 * 1 * (M * ε) := by
          gcongr; exact inv_le_one_of_one_le₀ (le_of_lt hp)
      _ = M * ε := by ring
  have hq_bd : B * C * (3 * M * ε) ^ q * (T + R) ^ 2 ≤ M * ε := by
    have heq : B * C * (3 * M * ε) ^ q * (T + R) ^ 2 =
        (q⁻¹) * (q * B * C * (3 : ℝ) ^ q * M ^ (q - 1) * ε ^ (q - 1) * (T + R) ^ 2) * (M * ε) := by
      have hq_ne : q ≠ 0 := by linarith
      rw [Real.mul_rpow (by positivity) (le_of_lt hε),
        Real.mul_rpow (by norm_num) (by positivity)]
      have hMq : M ^ q = M ^ (q - 1) * M := by
        conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add (by linarith), Real.rpow_one]
      have hεq : ε ^ q = ε ^ (q - 1) * ε := by
        conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hε, Real.rpow_one]
      rw [hMq, hεq]; field_simp [hq_ne]
    rw [heq]
    calc (q⁻¹) * (q * B * C * (3 : ℝ) ^ q * M ^ (q - 1) * ε ^ (q - 1) * (T + R) ^ 2) * (M * ε)
        ≤ 1 * 1 * (M * ε) := by
          gcongr; exact inv_le_one_of_one_le₀ (le_of_lt hq)
      _ = M * ε := by ring
  have hpx_bd : p * A * C * (3 * M * ε) ^ (p - 1) * (3 * M * ε) * (T + R) ≤ M * ε := by
    have heq : p * A * C * (3 * M * ε) ^ (p - 1) * (3 * M * ε) * (T + R) =
        (p * A * C * (3 : ℝ) ^ p * M ^ (p - 1) * ε ^ (p - 1) * (T + R)) * (M * ε) := by
      rw [Real.mul_rpow (by positivity) (le_of_lt hε),
        Real.mul_rpow (by norm_num) (by positivity)]
      have h3p : (3 : ℝ) ^ p = (3 : ℝ) ^ (p - 1) * 3 := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add (by norm_num), Real.rpow_one]
      rw [h3p]; ring
    rw [heq]
    calc (p * A * C * (3 : ℝ) ^ p * M ^ (p - 1) * ε ^ (p - 1) * (T + R)) * (M * ε)
        ≤ 1 * (M * ε) := mul_le_mul_of_nonneg_right hbd_p (by positivity)
      _ = M * ε := one_mul _
  have hqx_bd : q * B * C * (3 * M * ε) ^ (q - 1) * (3 * M * ε) * (T + R) ^ 2 ≤ M * ε := by
    have heq : q * B * C * (3 * M * ε) ^ (q - 1) * (3 * M * ε) * (T + R) ^ 2 =
        (q * B * C * (3 : ℝ) ^ q * M ^ (q - 1) * ε ^ (q - 1) * (T + R) ^ 2) * (M * ε) := by
      rw [Real.mul_rpow (by positivity) (le_of_lt hε),
        Real.mul_rpow (by norm_num) (by positivity)]
      have h3q : (3 : ℝ) ^ q = (3 : ℝ) ^ (q - 1) * 3 := by
        conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add (by norm_num), Real.rpow_one]
      rw [h3q]; ring
    rw [heq]
    calc (q * B * C * (3 : ℝ) ^ q * M ^ (q - 1) * ε ^ (q - 1) * (T + R) ^ 2) * (M * ε)
        ≤ 1 * (M * ε) := mul_le_mul_of_nonneg_right hbd_q (by positivity)
      _ = M * ε := one_mul _
  induction j with
  | zero =>
    have h01 := freeWave_normOne_le (T := T) hR hε hf hg hsupp
    have h02 := freeWaveDt_normTwo_le (T := T) hR hε hf hg hsupp
    have h03 := freeWaveDx_normOne_le (T := T) hR hε hf hg hsupp
    have h04 := freeWaveDtx_normTwo_le (T := T) hR hε hf hg hsupp
    rw [← hM_eq] at h01 h02 h03 h04
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show uSeq A B p q f g ε 0 = fun r ↦ ε * freeWave f g r.1 r.2 from
        funext (uSeq_zero A B p q f g ε)]; linarith
    · rw [show wSeq A B p q f g ε 0 = fun r ↦ ε * freeWaveDt f g r.1 r.2 from
        funext (wSeq_zero A B p q f g ε)]; linarith
    · rw [show uxSeq A B p q f g ε 0 = fun r ↦ ε * freeWaveDx f g r.1 r.2 from
        funext (uxSeq_zero A B p q f g ε)]; linarith
    · rw [show wxSeq A B p q f g ε 0 = fun r ↦ ε * freeWaveDtx f g r.1 r.2 from
        funext (wxSeq_zero A B p q f g ε)]; linarith
  | succ j ih =>
    rcases ih with ⟨ihu, ihw, ihux, ihwx⟩
    obtain ⟨hu_c, hw_c, hux_c, hwx_c⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε)
      hp hq hf hg j
    obtain ⟨hu_s, hw_s, hux_s, hwx_s⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T)
      (ε := ε) hp hq (by linarith) hsupp j
    let src : ℝ × ℝ → ℝ := fun z ↦
      A * |wSeq A B p q f g ε j z| ^ p + B * |uSeq A B p q f g ε j z| ^ q
    have hsrc_c : Continuous src := (continuous_const.mul (hw_c.abs.rpow_const fun _ ↦
      Or.inr (by linarith))).add (continuous_const.mul (hu_c.abs.rpow_const fun _ ↦
      Or.inr (by linarith)))
    have hwp_c : Continuous (fun z ↦ |wSeq A B p q f g ε j z| ^ p) :=
      hw_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have huq_c : Continuous (fun z ↦ |uSeq A B p q f g ε j z| ^ q) :=
      hu_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have hwp_s := inLightConeOn_rpow (by linarith : 0 < p) hw_s
    have huq_s := inLightConeOn_rpow (by linarith : 0 < q) hu_s
    have hsrc_s : InLightConeOn R T src := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      dsimp only [src]
      rw [inLightConeOn_iff.mp hw_s x t ht hgt, inLightConeOn_iff.mp hu_s x t ht hgt]
      simp [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : q ≠ 0)]
    have hsrc_le : ∀ z, |src z| ≤ A * |wSeq A B p q f g ε j z| ^ p +
        B * |uSeq A B p q f g ε j z| ^ q := fun z ↦ by
      dsimp only [src]
      rw [abs_of_nonneg (add_nonneg (mul_nonneg (le_of_lt hA) (Real.rpow_nonneg (abs_nonneg _) p))
        (mul_nonneg (le_of_lt hB) (Real.rpow_nonneg (abs_nonneg _) q)))]
    have hwp_n : normTwoPow R T p (fun z ↦ |wSeq A B p q f g ε j z| ^ p) =
        (normTwo R T (wSeq A B p q f g ε j)) ^ p :=
      normTwoPow_rpow_eq hRpos (le_of_lt hT) (by linarith) hw_c.continuousOn hw_s
    have huq_n : normOne T (fun z ↦ |uSeq A B p q f g ε j z| ^ q) =
        (normOne T (uSeq A B p q f g ε j)) ^ q :=
      normOne_rpow_eq (by linarith) hu_c.continuousOn hu_s
    have hwp_abs : (fun z ↦ |(|wSeq A B p q f g ε j z| ^ p)|) =
        fun z ↦ |wSeq A B p q f g ε j z| ^ p := by
      ext z; exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
    have huq_abs : (fun z ↦ |(|uSeq A B p q f g ε j z| ^ q)|) =
        fun z ↦ |uSeq A B p q f g ε j z| ^ q := by
      ext z; exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
    have h_u : normOne T (uSeq A B p q f g ε (j + 1)) ≤ 3 * M * ε := by
      have h0 := freeWave_normOne_le (T := T) hR hε hf hg hsupp
      rw [← hM_eq] at h0
      have hdu := normOne_duhamelOp_le_add (le_of_lt hA) (le_of_lt hB) hsrc_c
        hwp_c huq_c hwp_s huq_s (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q) hsrc_le
      have h1 := hC_ap1 hwp_c.continuousOn hwp_s
      have h2 := hC_ap2 huq_c.continuousOn huq_s
      rw [hwp_abs, hwp_n] at h1; rw [huq_abs, huq_n] at h2
      rw [hwp_abs, huq_abs] at hdu
      have h1p : (normTwo R T (wSeq A B p q f g ε j)) ^ p ≤ (3 * M * ε) ^ p :=
        Real.rpow_le_rpow (normTwo_nonneg (by linarith) (le_of_lt hT) hw_c.continuousOn hw_s)
          ihw (by linarith)
      have h2q : (normOne T (uSeq A B p q f g ε j)) ^ q ≤ (3 * M * ε) ^ q :=
        Real.rpow_le_rpow (normOne_nonneg T _) ihu (by linarith)
      have hnl1 : A * normOne T (fun r ↦ duhamelOp (fun z ↦ |wSeq A B p q f g ε j z| ^ p)
          r.1 r.2) ≤ M * ε := by
        calc A * normOne T (fun r ↦ duhamelOp (fun z ↦ |wSeq A B p q f g ε j z| ^ p) r.1 r.2)
            ≤ A * (C * normTwo R T (wSeq A B p q f g ε j) ^ p * (T + R)) :=
              mul_le_mul_of_nonneg_left h1 (le_of_lt hA)
          _ = A * C * (normTwo R T (wSeq A B p q f g ε j) ^ p) * (T + R) := by ring
          _ ≤ A * C * (3 * M * ε) ^ p * (T + R) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1p (by positivity))
                (by positivity)
          _ ≤ M * ε := hp_bd
      have hnl2 : B * normOne T (fun r ↦ duhamelOp (fun z ↦ |uSeq A B p q f g ε j z| ^ q)
          r.1 r.2) ≤ M * ε := by
        calc B * normOne T (fun r ↦ duhamelOp (fun z ↦ |uSeq A B p q f g ε j z| ^ q) r.1 r.2)
            ≤ B * (C * normOne T (uSeq A B p q f g ε j) ^ q * (T + R) ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (le_of_lt hB)
          _ = B * C * (normOne T (uSeq A B p q f g ε j) ^ q) * (T + R) ^ 2 := by ring
          _ ≤ B * C * (3 * M * ε) ^ q * (T + R) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2q (by positivity))
                (by positivity)
          _ ≤ M * ε := hq_bd
      have hsum := normOne_add_le
        (u₁ := fun r ↦ ε * freeWave f g r.1 r.2)
        ((continuous_const.mul (continuous_freeWave hf.continuous hg.continuous)).continuousOn)
        (inLightCone_to_inLightConeOn (inLightCone_iff.mpr fun x t ht hgt ↦
          mul_eq_zero_of_right ε
            (inLightCone_iff.mp (freeWave_inLightCone (by linarith) hsupp) x t ht hgt)))
        (continuous_duhamelOp hsrc_c).continuousOn (duhamelOp_inLightConeOn hsrc_s)
      rw [show uSeq A B p q f g ε (j + 1) = fun r ↦ ε * freeWave f g r.1 r.2 +
          duhamelOp src r.1 r.2 from funext (uSeq_succ A B p q f g ε j)]
      linarith
    have h_w : normTwo R T (wSeq A B p q f g ε (j + 1)) ≤ 3 * M * ε := by
      have h0 := freeWaveDt_normTwo_le (T := T) hR hε hf hg hsupp
      rw [← hM_eq] at h0
      have hdu := normTwo_duhamelDt_le_add (by linarith) (le_of_lt hT) (le_of_lt hA) (le_of_lt hB)
        hsrc_c hwp_c huq_c hsrc_s hwp_s huq_s (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q) hsrc_le
      have h3 := hC_ap3 hwp_c.continuousOn hwp_s
      have h4 := hC_ap4 huq_c.continuousOn huq_s
      rw [hwp_abs, hwp_n] at h3; rw [huq_abs, huq_n] at h4
      rw [hwp_abs, huq_abs] at hdu
      have h1p : (normTwo R T (wSeq A B p q f g ε j)) ^ p ≤ (3 * M * ε) ^ p :=
        Real.rpow_le_rpow (normTwo_nonneg (by linarith) (le_of_lt hT) hw_c.continuousOn hw_s)
          ihw (by linarith)
      have h2q : (normOne T (uSeq A B p q f g ε j)) ^ q ≤ (3 * M * ε) ^ q :=
        Real.rpow_le_rpow (normOne_nonneg T _) ihu (by linarith)
      have hnl1 : A * normTwo R T (fun r ↦ duhamelDt (fun z ↦ |wSeq A B p q f g ε j z| ^ p)
          r.1 r.2) ≤ M * ε := by
        calc A * normTwo R T (fun r ↦ duhamelDt (fun z ↦ |wSeq A B p q f g ε j z| ^ p) r.1 r.2)
            ≤ A * (C * normTwo R T (wSeq A B p q f g ε j) ^ p * (T + R)) :=
              mul_le_mul_of_nonneg_left h3 (le_of_lt hA)
          _ = A * C * (normTwo R T (wSeq A B p q f g ε j) ^ p) * (T + R) := by ring
          _ ≤ A * C * (3 * M * ε) ^ p * (T + R) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1p (by positivity))
                (by positivity)
          _ ≤ M * ε := hp_bd
      have hnl2 : B * normTwo R T (fun r ↦ duhamelDt (fun z ↦ |uSeq A B p q f g ε j z| ^ q)
          r.1 r.2) ≤ M * ε := by
        calc B * normTwo R T (fun r ↦ duhamelDt (fun z ↦ |uSeq A B p q f g ε j z| ^ q) r.1 r.2)
            ≤ B * (C * normOne T (uSeq A B p q f g ε j) ^ q * (T + R) ^ 2) :=
              mul_le_mul_of_nonneg_left h4 (le_of_lt hB)
          _ = B * C * (normOne T (uSeq A B p q f g ε j) ^ q) * (T + R) ^ 2 := by ring
          _ ≤ B * C * (3 * M * ε) ^ q * (T + R) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2q (by positivity))
                (by positivity)
          _ ≤ M * ε := hq_bd
      have hsum := normTwo_add_le (by linarith) (le_of_lt hT)
        (w₁ := fun r ↦ ε * freeWaveDt f g r.1 r.2)
        ((continuous_const.mul (continuous_freeWaveDt hf1 hg.continuous)).continuousOn)
        (inLightCone_to_inLightConeOn (inLightCone_iff.mpr fun x t ht hgt ↦
          mul_eq_zero_of_right ε (inLightCone_iff.mp (freeWaveDt_inLightCone hsupp) x t ht hgt)))
        (continuous_duhamelDt hsrc_c).continuousOn (duhamelDt_inLightConeOn hsrc_s)
      rw [show wSeq A B p q f g ε (j + 1) = fun r ↦ ε * freeWaveDt f g r.1 r.2 +
          duhamelDt src r.1 r.2 from funext (wSeq_succ A B p q f g ε j)]
      linarith
    have h_ux : normOne T (uxSeq A B p q f g ε (j + 1)) ≤ 3 * M * ε := by
      have h0 := freeWaveDx_normOne_le (T := T) hR hε hf hg hsupp
      rw [← hM_eq] at h0
      have hdu := normOne_duhamelDx_le_add (le_of_lt hA) (le_of_lt hB) hsrc_c
        hwp_c huq_c hwp_s huq_s (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q) hsrc_le
      have h5 := hC_ap5 hwp_c.continuousOn hwp_s
      have h6 := hC_ap6 huq_c.continuousOn huq_s
      rw [hwp_abs, hwp_n] at h5; rw [huq_abs, huq_n] at h6
      rw [hwp_abs, huq_abs] at hdu
      have h1p : (normTwo R T (wSeq A B p q f g ε j)) ^ p ≤ (3 * M * ε) ^ p :=
        Real.rpow_le_rpow (normTwo_nonneg (by linarith) (le_of_lt hT) hw_c.continuousOn hw_s)
          ihw (by linarith)
      have h2q : (normOne T (uSeq A B p q f g ε j)) ^ q ≤ (3 * M * ε) ^ q :=
        Real.rpow_le_rpow (normOne_nonneg T _) ihu (by linarith)
      have hnl1 : A * normOne T (fun r ↦ duhamelDt (fun z ↦ |wSeq A B p q f g ε j z| ^ p)
          r.1 r.2) ≤ M * ε := by
        calc A * normOne T (fun r ↦ duhamelDt (fun z ↦ |wSeq A B p q f g ε j z| ^ p) r.1 r.2)
            ≤ A * (C * normTwo R T (wSeq A B p q f g ε j) ^ p * (T + R)) :=
              mul_le_mul_of_nonneg_left h5 (le_of_lt hA)
          _ = A * C * (normTwo R T (wSeq A B p q f g ε j) ^ p) * (T + R) := by ring
          _ ≤ A * C * (3 * M * ε) ^ p * (T + R) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1p (by positivity))
                (by positivity)
          _ ≤ M * ε := hp_bd
      have hnl2 : B * normOne T (fun r ↦ duhamelDt (fun z ↦ |uSeq A B p q f g ε j z| ^ q)
          r.1 r.2) ≤ M * ε := by
        calc B * normOne T (fun r ↦ duhamelDt (fun z ↦ |uSeq A B p q f g ε j z| ^ q) r.1 r.2)
            ≤ B * (C * normOne T (uSeq A B p q f g ε j) ^ q * (T + R) ^ 2) :=
              mul_le_mul_of_nonneg_left h6 (le_of_lt hB)
          _ = B * C * (normOne T (uSeq A B p q f g ε j) ^ q) * (T + R) ^ 2 := by ring
          _ ≤ B * C * (3 * M * ε) ^ q * (T + R) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2q (by positivity))
                (by positivity)
          _ ≤ M * ε := hq_bd
      have hsum := normOne_add_le
        (u₁ := fun r ↦ ε * freeWaveDx f g r.1 r.2)
        ((continuous_const.mul (continuous_freeWaveDx hf1 hg.continuous)).continuousOn)
        (inLightCone_to_inLightConeOn (inLightCone_iff.mpr fun x t ht hgt ↦
          mul_eq_zero_of_right ε (inLightCone_iff.mp (freeWaveDx_inLightCone hsupp) x t ht hgt)))
        (continuous_duhamelDx hsrc_c).continuousOn (duhamelDx_inLightConeOn hsrc_s)
      rw [show uxSeq A B p q f g ε (j + 1) = fun r ↦ ε * freeWaveDx f g r.1 r.2 +
          duhamelDx src r.1 r.2 from funext (uxSeq_succ A B p q f g ε j)]
      linarith
    have h_wx : normTwo R T (wxSeq A B p q f g ε (j + 1)) ≤ 3 * M * ε := by
      have h0 := freeWaveDtx_normTwo_le (T := T) hR hε hf hg hsupp
      rw [← hM_eq] at h0
      let srcX : ℝ × ℝ → ℝ := fun z ↦
        A * p * signedPow p (wSeq A B p q f g ε j z) * wxSeq A B p q f g ε j z +
        B * q * signedPow q (uSeq A B p q f g ε j z) * uxSeq A B p q f g ε j z
      let hw_prod : ℝ × ℝ → ℝ := fun z ↦ |wSeq A B p q f g ε j z| ^ (p - 1) *
        |wxSeq A B p q f g ε j z|
      let hu_prod : ℝ × ℝ → ℝ := fun z ↦ |uSeq A B p q f g ε j z| ^ (q - 1) *
        |uxSeq A B p q f g ε j z|
      have hsrcX_c : Continuous srcX :=
        ((continuous_const.mul ((continuous_signedPow hp).comp hw_c)).mul hwx_c).add
        ((continuous_const.mul ((continuous_signedPow hq).comp hu_c)).mul hux_c)
      have hwp_c' : Continuous hw_prod :=
        (hw_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hwx_c.abs
      have huq_c' : Continuous hu_prod :=
        (hu_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hux_c.abs
      have hwp_s' : InLightConeOn R T hw_prod :=
        inLightConeOn_mul_rpow (v := wxSeq A B p q f g ε j) (by linarith : 0 < p - 1) hw_s
      have huq_s' : InLightConeOn R T hu_prod :=
        inLightConeOn_mul_rpow (v := uxSeq A B p q f g ε j) (by linarith : 0 < q - 1) hu_s
      have hsrcX_s : InLightConeOn R T srcX := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
        dsimp only [srcX]
        rw [inLightConeOn_iff.mp hw_s x t ht hgt, inLightConeOn_iff.mp hu_s x t ht hgt,
          inLightConeOn_iff.mp hwx_s x t ht hgt, inLightConeOn_iff.mp hux_s x t ht hgt,
          signedPow_zero hp, signedPow_zero hq]; ring
      have hsrcX_le : ∀ z, |srcX z| ≤ (A * p) * hw_prod z + (B * q) * hu_prod z := fun z ↦ by
        dsimp only [srcX, hw_prod, hu_prod]
        refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hA, abs_of_pos (by linarith : 0 < p),
            abs_signedPow]; ring_nf; rfl
        · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hB, abs_of_pos (by linarith : 0 < q),
            abs_signedPow]; ring_nf; rfl
      have hdu := normTwo_duhamelDt_le_add (by linarith) (le_of_lt hT) (by positivity)
        (by positivity) hsrcX_c hwp_c' huq_c' hsrcX_s hwp_s' huq_s'
        (fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
        (fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)) hsrcX_le
      have h3 := hC_ap3 hwp_c'.continuousOn hwp_s'
      have h4 := hC_ap4 huq_c'.continuousOn huq_s'
      have hwp_abs' : (fun z ↦ |hw_prod z|) = hw_prod := by
        ext z; exact abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
      have huq_abs' : (fun z ↦ |hu_prod z|) = hu_prod := by
        ext z; exact abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
      rw [hwp_abs'] at h3; rw [huq_abs'] at h4
      have h_mul1 := normTwoPow_mul_le hRpos (le_of_lt hT) hp hw_c.continuousOn hw_s
        hwx_c.continuousOn hwx_s
      have h_mul2 := normOne_mul_le (by linarith : 0 ≤ q - 1) hu_c.continuousOn hu_s
        hux_c.continuousOn hux_s
      have h3' : normTwo R T (fun r ↦ duhamelDt (fun z ↦ |hw_prod z|) r.1 r.2) ≤
          C * ((3 * M * ε) ^ (p - 1) * (3 * M * ε)) * (T + R) := by
        rw [hwp_abs']
        refine le_trans h3 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_trans h_mul1 (mul_le_mul (Real.rpow_le_rpow (normTwo_nonneg (by linarith)
            (le_of_lt hT) hw_c.continuousOn hw_s) ihw (by linarith)) ihwx
            (normTwo_nonneg (by linarith) (le_of_lt hT) hwx_c.continuousOn hwx_s)
            (by positivity))) (le_of_lt hC)) (by positivity))
      have h4' : normTwo R T (fun r ↦ duhamelDt (fun z ↦ |hu_prod z|) r.1 r.2) ≤
          C * ((3 * M * ε) ^ (q - 1) * (3 * M * ε)) * (T + R) ^ 2 := by
        rw [huq_abs']
        refine le_trans h4 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_trans h_mul2 (mul_le_mul (Real.rpow_le_rpow (normOne_nonneg T _) ihu
            (by linarith)) ihux (normOne_nonneg T _) (by positivity))) (le_of_lt hC))
          (by positivity))
      have hnl1 : (A * p) * normTwo R T (fun r ↦ duhamelDt (fun z ↦ |hw_prod z|) r.1 r.2) ≤
          M * ε := le_trans (mul_le_mul_of_nonneg_left h3' (by positivity))
        (by convert hpx_bd using 1; ring)
      have hnl2 : (B * q) * normTwo R T (fun r ↦ duhamelDt (fun z ↦ |hu_prod z|) r.1 r.2) ≤
          M * ε := le_trans (mul_le_mul_of_nonneg_left h4' (by positivity))
        (by convert hqx_bd using 1; ring)
      have hsum := normTwo_add_le (by linarith) (le_of_lt hT)
        (w₁ := fun r ↦ ε * freeWaveDtx f g r.1 r.2)
        ((continuous_const.mul (continuous_freeWaveDtx hf hg)).continuousOn)
        (inLightCone_to_inLightConeOn (inLightCone_iff.mpr fun x t ht hgt ↦
          mul_eq_zero_of_right ε
            (inLightCone_iff.mp (freeWaveDtx_inLightCone hsupp) x t ht hgt)))
        (continuous_duhamelDt hsrcX_c).continuousOn (duhamelDt_inLightConeOn hsrcX_s)
      rw [show wxSeq A B p q f g ε (j + 1) = fun r ↦ ε * freeWaveDtx f g r.1 r.2 +
          duhamelDt srcX r.1 r.2 from funext (wxSeq_succ A B p q f g ε j)]
      linarith
    exact ⟨h_u, h_w, h_ux, h_wx⟩

/-- Subadditivity of `normTwoPow` on `ℝ × [0, T]`. -/
theorem normTwoPow_add_nonneg_le {R T p : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    {h₁ h₂ : ℝ × ℝ → ℝ} (hh₁_c : ContinuousOn h₁ (univ ×ˢ Icc (0 : ℝ) T))
    (hh₁_s : InLightConeOn R T h₁) (hh₂_c : ContinuousOn h₂ (univ ×ˢ Icc (0 : ℝ) T))
    (hh₂_s : InLightConeOn R T h₂) :
    normTwoPow R T p (fun z ↦ h₁ z + h₂ z) ≤ normTwoPow R T p h₁ + normTwoPow R T p h₂ := by
  have hnn := add_nonneg (normTwoPow_nonneg (p := p) hR hT hh₁_c hh₁_s)
    (normTwoPow_nonneg (p := p) hR hT hh₂_c hh₂_s)
  refine normTwoPow_le_of_forall hnn fun x t ht ↦ ?_
  by_cases hcone : t + R < |x|
  · rw [inLightConeOn_iff.mp hh₁_s x t ht hcone, inLightConeOn_iff.mp hh₂_s x t ht hcone,
      add_zero, abs_zero, mul_zero]; exact hnn
  · push Not at hcone
    have hw_nn : 0 ≤ (t - |x| + 2 * R) ^ p := Real.rpow_nonneg (by linarith) p
    calc (t - |x| + 2 * R) ^ p * |h₁ (x, t) + h₂ (x, t)|
        ≤ (t - |x| + 2 * R) ^ p * (|h₁ (x, t)| + |h₂ (x, t)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hw_nn
      _ = (t - |x| + 2 * R) ^ p * |h₁ (x, t)| + (t - |x| + 2 * R) ^ p * |h₂ (x, t)| := by ring
      _ ≤ normTwoPow R T p h₁ + normTwoPow R T p h₂ :=
          add_le_add (mul_abs_le_normTwoPow hR hh₁_c hh₁_s ht)
            (mul_abs_le_normTwoPow hR hh₂_c hh₂_s ht)

/-- Nonnegative scalar scaling bound for `normTwo`. -/
theorem normTwo_const_mul_le {R T c : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) (hc : 0 ≤ c)
    {w : ℝ × ℝ → ℝ} (hw_c : ContinuousOn w (univ ×ˢ Icc (0 : ℝ) T))
    (hw_s : InLightConeOn R T w) :
    normTwo R T (fun r ↦ c * w r) ≤ c * normTwo R T w := by
  refine normTwo_le_of_forall (mul_nonneg hc (normTwo_nonneg hR hT hw_c hw_s)) fun x t ht ↦ ?_
  rw [abs_mul, abs_of_nonneg hc, ← mul_assoc, mul_comm (t - |x| + 2 * R) c, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_abs_le_normTwo hw_c hw_s ht) hc

/-- Comparison `normTwo R T (duhamelDt v) ≤ normTwo R T (duhamelDt |v|)`. -/
theorem normTwo_duhamelDt_le_abs {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) {v : ℝ × ℝ → ℝ}
    (hv : Continuous v) (hv_s : InLightConeOn R T v) :
    normTwo R T (fun r ↦ duhamelDt v r.1 r.2) ≤
      normTwo R T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) := by
  have h_c : ContinuousOn (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2)
      (univ ×ˢ Icc (0 : ℝ) T) := (continuous_duhamelDt hv.abs).continuousOn
  have h_s : InLightConeOn R T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) :=
    duhamelDt_inLightConeOn (inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      simp [inLightConeOn_iff.mp hv_s x t ht hgt])
  refine normTwo_le_of_forall (normTwo_nonneg hR hT h_c h_s) fun x t ht ↦ ?_
  by_cases hcone : t + R < |x|
  · rw [inLightConeOn_iff.mp (duhamelDt_inLightConeOn hv_s) x t ht hcone, abs_zero, mul_zero]
    exact normTwo_nonneg hR hT h_c h_s
  · push Not at hcone
    have h1 := mul_le_mul_of_nonneg_left (abs_duhamelDt_le hv (x := x) ht.1)
      (by linarith : 0 ≤ t - |x| + 2 * R)
    have h2 := mul_abs_le_normTwo h_c h_s (x := x) ht
    rw [abs_of_nonneg (duhamelDt_nonneg ht.1 fun _ _ _ ↦ abs_nonneg _)] at h2
    exact le_trans h1 h2

end

end Papers.arxiv_2205_07198

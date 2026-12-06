module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Sébastien Bubeck, Sinho
   Chewi, Yin Tat Lee, Felipe Suarez, Yi Zhang, "Learning threshold neurons via the "edge of
   stability"", arXiv:2212.07469 (v1), https://arxiv.org/abs/2212.07469v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.Calculus.Gradient
public import Papers.arxiv_2212_07469.Losses
public import Papers.arxiv_2212_07469.SingleNeuronBasic
public import Papers.arxiv_2212_07469.SingleNeuronCrossing
public import Papers.arxiv_2212_07469.SingleNeuronPhase3

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Single-Neuron Linear Network: Upper Quasi-Static Analysis and Unified EoS Theorem

Formalization under standard Lean axioms of $\delta_t = \eta y_t^2 - 2$ (`gdDelta`), the upper
quasi-static bound (`quasi_static_upper_invariant`, `quasi_static_upper_of_small_delta`,
`singleNeuron_quasi_static_upper`), and the unified
edge-of-stability theorem (`singleNeuron_eos_finite`, `singleNeuron_eos`,
`singleNeuron_eos_of_lipschitz_deriv`) for all $\beta \in (1, \infty]$
(`main_neurips.tex`, `arXiv:2212.07469v1`, Sections 3.3 and C.3; see `Losses.lean` for Note 2).
-/

public section

noncomputable section

open Filter InnerProductSpace Module Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2212_07469

/-! ### Excess-Sharpness Sequence $\delta_t = \eta y_t^2 - 2$ -/

section ExcessSharpness

/-- Excess sharpness $\delta_t = \eta y_t^2 - 2$ along gradient descent. -/
def gdDelta (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) (t : ℕ) : ℝ := η * gdY ℓ η x₀ y₀ t ^ 2 - 2

/-- Definitional unfolding of `gdDelta`. -/
theorem gdDelta_def (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) (t : ℕ) :
    gdDelta ℓ η x₀ y₀ t = η * gdY ℓ η x₀ y₀ t ^ 2 - 2 := by unfold gdDelta; rfl

/-- Simplification rule for `gdDelta`. -/
@[simp]
theorem gdDelta_eq (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) (t : ℕ) :
    gdDelta ℓ η x₀ y₀ t = η * gdY ℓ η x₀ y₀ t ^ 2 - 2 := by unfold gdDelta; rfl

/-- Identity $y_t^2 = (2 + \delta_t) / \eta$ for $\eta \ne 0$. -/
theorem gdY_sq_eq_two_add_gdDelta {ℓ : ℝ → ℝ} {η : ℝ} (hη : η ≠ 0) (x₀ y₀ : ℝ) (t : ℕ) :
    gdY ℓ η x₀ y₀ t ^ 2 = (2 + gdDelta ℓ η x₀ y₀ t) / η := by
  rw [gdDelta_def]; field_simp [hη]; ring

/-- Along gradient descent with $\eta \in (0, 1)$ and $|x_0| < y_0$, $\delta_t$ is antitone. -/
theorem gdDelta_antitone {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {η x₀ y₀ : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hxy : |x₀| < y₀) : Antitone (gdDelta ℓ η x₀ y₀) := by
  intro a b hab
  have hyb := (gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη₁ hxy b).1
  have hsq := pow_le_pow_left₀ hyb.le (gdY_antitone hη₀ hη₁ hxy hab) 2
  rw [gdDelta_def, gdDelta_def]; linarith [mul_le_mul_of_nonneg_left hsq hη₀.le]

/-- One-step lower bound $\delta_t - 2\eta^2 s_t^2 \le \delta_{t+1}$ along gradient descent. -/
theorem gdDelta_succ_ge {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {β : WithTop ℝ}
    (hβ : HasOriginRate ℓ β) {η : ℝ} (hη : 0 ≤ η) (x₀ y₀ : ℝ) (t : ℕ) :
    gdDelta ℓ η x₀ y₀ t - 2 * η ^ 2 * (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) ^ 2 ≤
      gdDelta ℓ η x₀ y₀ (t + 1) := by
  have hmul := mul_le_mul_of_nonneg_left (gdY_sq_succ_ge (x₀ := x₀) (y₀ := y₀) hβ hη t) hη
  rw [gdDelta_def, gdDelta_def]; linarith

end ExcessSharpness

/-! ### Upper Quasi-Static Invariant and Proposition -/

section QuasiStaticUpper

private lemma rpow_le_of_pow_le {b p A d s : ℝ} (hb : 0 < b) (hp : 0 ≤ p)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hs : |s| ^ b ≤ A * d) :
    |s| ^ p ≤ A ^ (p / b) * d ^ (p / b) := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg s) _) hs (div_nonneg hp hb.le)
  have h2 : (|s| ^ b) ^ (p / b) = |s| ^ p := by
    rw [← Real.rpow_mul (abs_nonneg s), mul_div_cancel₀ _ hb.ne']
  rwa [h2, Real.mul_rpow hA hd] at h1

private lemma sq_le_of_pow_le {b A d s : ℝ} (hb : 0 < b) (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hs : |s| ^ b ≤ A * d) : s ^ 2 ≤ A ^ (2 / b) * d ^ (2 / b) :=
  (by rw [← sq_abs s, Real.rpow_two] : s ^ 2 = |s| ^ (2 : ℝ)) ▸
    rpow_le_of_pow_le hb (by norm_num) hA hd hs

private lemma sq_le_of_le_sqrt {a η : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (h : η ≤ Real.sqrt a) :
    η ^ 2 ≤ a := by simpa [Real.sq_sqrt ha] using pow_le_pow_left₀ hη h 2

private lemma sq_le_M_rpow_mul_b {b M s : ℝ} (hs_pos : 0 < |s|) (hs_M : |s| ≤ M)
    (hb2 : b ≤ 2) : s ^ 2 ≤ M ^ (2 - b) * |s| ^ b := by
  have hsq : s ^ 2 = |s| ^ (2 - b) * |s| ^ b := by
    rw [← sq_abs, ← Real.rpow_natCast |s| 2, ← Real.rpow_add hs_pos]; congr 1; norm_num
  exact hsq ▸ mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hs_pos.le hs_M (sub_nonneg.mpr hb2)) (Real.rpow_nonneg hs_pos.le b)

private lemma exists_secant_lower_bound_on_Icc {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    {M : ℝ} (hM : 0 < M) :
    ∃ r_min > 0, r_min ≤ 1 / 2 ∧
      ∀ s : ℝ, s ≠ 0 → |s| ≤ M → r_min ≤ deriv ℓ s / s := by
  obtain ⟨ε₀, hε₀, hlin⟩ := exists_pos_linear_lower_bound_deriv (ℓ := ℓ)
  set r_min : ℝ := min (1 / 2) (deriv ℓ ε₀ / M)
  refine ⟨r_min, lt_min (by norm_num) (div_pos (deriv_pos_of_pos hε₀) hM), min_le_left _ _,
    fun s hs_ne hs_M ↦ ?_⟩
  rw [show deriv ℓ s / s = |deriv ℓ s| / |s| by
    rw [← abs_of_nonneg (deriv_div_nonneg (ℓ := ℓ) s), abs_div]]
  by_cases hs_lt : |s| < ε₀
  · exact (min_le_left _ _).trans ((le_div_iff₀ (abs_pos.mpr hs_ne)).mpr (hlin s hs_lt))
  · push Not at hs_lt
    have habs_eq : |deriv ℓ s| = deriv ℓ |s| := by
      rcases le_total 0 s with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (deriv_nonneg_of_nonneg h0)]
      · rw [abs_of_nonpos h0, show deriv ℓ s = -deriv ℓ (-s) by rw [even_deriv_odd, neg_neg],
          abs_neg, abs_of_nonneg (deriv_nonneg_of_nonneg (neg_nonneg.mpr h0))]
    exact (min_le_right _ _).trans
      (div_le_div₀ (abs_nonneg _) (habs_eq ▸ monotone_deriv hs_lt) (abs_pos.mpr hs_ne) hs_M)

private lemma exists_secant_bounds_on_Icc {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) (h_lt : ∀ s ≠ 0, deriv ℓ s / s < 1)
    {M : ℝ} (hM : 0 < M) :
    ∃ c_M > 0, ∃ r_min > 0, r_min ≤ 1 / 2 ∧
      ∀ s : ℝ, s ≠ 0 → |s| ≤ M →
        r_min ≤ deriv ℓ s / s ∧ deriv ℓ s / s ≤ 1 - c_M * |s| ^ b := by
  obtain ⟨c_M, hc_M, h_up⟩ := hasOriginRate_strong hb h_lt M
  obtain ⟨r_min, hr_min, hr_half, hr_lb⟩ := exists_secant_lower_bound_on_Icc (ℓ := ℓ) hM
  exact ⟨c_M, hc_M, r_min, hr_min, hr_half,
    fun s hs_ne hs_M ↦ ⟨hr_lb s hs_ne hs_M, h_up s (abs_pos.mpr hs_ne) hs_M⟩⟩

private lemma delta_hat_step_lb {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) {M C C' η x₀ y₀ : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hC' : 0 < C') (hη₀ : 0 < η) (hη₁ : η < 1)
    (h_b2 : 2 < b → 8 * C ^ (2 / b) ≤ C' ^ (1 - 2 / b))
    (h_ble2 : b ≤ 2 → 8 * C * M ^ (2 - b) * η ^ 2 ≤ 1)
    {t : ℕ} (hδ_nn : 0 ≤ gdDelta ℓ η x₀ y₀ t)
    (hs_M : |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ≤ M)
    (hs_b : |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ^ b ≤
      C * (gdDelta ℓ η x₀ y₀ t + C' * η ^ (b / (b - 1)))) :
    let d_hat := gdDelta ℓ η x₀ y₀ t + C' * η ^ (b / (b - 1))
    let d_hat' := gdDelta ℓ η x₀ y₀ (t + 1) + C' * η ^ (b / (b - 1))
    0 < d_hat ∧ (3 / 4 : ℝ) * d_hat ≤ d_hat' ∧ 0 < d_hat' := by
  have hb1 : 1 < b := (hasOriginRate_coe_iff.mp hb).1
  have hb0 : 0 < b := one_pos.trans hb1; have hb_sub : 0 < b - 1 := sub_pos.mpr hb1
  set s := gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t
  set d_hat := gdDelta ℓ η x₀ y₀ t + C' * η ^ (b / (b - 1))
  set d_hat' := gdDelta ℓ η x₀ y₀ (t + 1) + C' * η ^ (b / (b - 1))
  have hd_pos : 0 < d_hat := add_pos_of_nonneg_of_pos hδ_nn (by positivity)
  have hstep : d_hat - 2 * η ^ 2 * s ^ 2 ≤ d_hat' := by
    have := gdDelta_succ_ge hb hη₀.le x₀ y₀ t; dsimp [d_hat, d_hat', s]; linarith
  have hdrop : 2 * η ^ 2 * s ^ 2 ≤ (1 / 4 : ℝ) * d_hat := by
    by_cases hs0 : s = 0
    · simp [hs0]; linarith
    · rcases le_or_gt b 2 with hb2 | hb2
      · have hsq := (sq_le_M_rpow_mul_b (abs_pos.mpr hs0) hs_M hb2).trans
          (mul_le_mul_of_nonneg_left hs_b (Real.rpow_nonneg hM.le _))
        have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * η ^ 2)
        have h2 := mul_le_mul_of_nonneg_right (h_ble2 hb2) (by positivity : 0 ≤ (1 / 4 : ℝ) * d_hat)
        linarith
      · have hsq := sq_le_of_pow_le hb0 hC.le hd_pos.le hs_b
        have hη_pow : η ^ (2 : ℝ) ≤ η ^ ((b - 2) / (b - 1)) :=
          Real.rpow_le_rpow_of_exponent_ge hη₀ hη₁.le ((div_le_iff₀ hb_sub).mpr (by linarith))
        have h3 := Real.rpow_le_rpow (by positivity)
          (by dsimp [d_hat]; linarith : C' * η ^ (b / (b - 1)) ≤ d_hat)
          (sub_nonneg.mpr ((div_le_one hb0).mpr hb2.le))
        rw [Real.mul_rpow hC'.le (Real.rpow_nonneg hη₀.le _), ← Real.rpow_mul hη₀.le,
          show (b / (b - 1)) * (1 - 2 / b) = (b - 2) / (b - 1) by
            field_simp [hb0.ne', hb_sub.ne']] at h3
        calc 2 * η ^ 2 * s ^ 2 ≤ 2 * η ^ 2 * (C ^ (2 / b) * d_hat ^ (2 / b)) := by gcongr
          _ = (1 / 4 : ℝ) * (8 * C ^ (2 / b) * η ^ (2 : ℝ)) * d_hat ^ (2 / b) := by
              rw [Real.rpow_two]; ring
          _ ≤ (1 / 4 : ℝ) * (C' ^ (1 - 2 / b) * η ^ ((b - 2) / (b - 1))) * d_hat ^ (2 / b) := by
              have := h_b2 hb2; gcongr
          _ ≤ (1 / 4 : ℝ) * d_hat ^ (1 - 2 / b) * d_hat ^ (2 / b) := by gcongr
          _ = (1 / 4 : ℝ) * d_hat := by
              rw [mul_assoc, ← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
  exact ⟨hd_pos, by linarith, by linarith⟩

private lemma quasi_static_upper_step {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) {M c_M r_min C C' κ η x₀ y₀ : ℝ}
    (hM : 0 < M) (hc_M : 0 < c_M) (hr_min : 0 < r_min) (hr_half : r_min ≤ 1 / 2)
    (hC_ge : 2 / c_M ≤ C) (hC' : 0 < C') (hκ_pos : 0 < κ) (hκ_c : κ ≤ c_M / 2)
    (hκ_r : κ ≤ r_min / M ^ b) (hη₀ : 0 < η) (hη₁ : η < 1) (hxy : |x₀| < y₀)
    (h_b2 : 2 < b → 8 * C ^ (2 / b) ≤ C' ^ (1 - 2 / b))
    (h_ble2 : b ≤ 2 → 8 * C * M ^ (2 - b) * η ^ 2 ≤ 1)
    (h_condB : (8 / 3 : ℝ) * C ^ (2 / b - 1) ≤ κ * C' ^ (2 - 2 / b))
    {t : ℕ} (hδ_nn : 0 ≤ gdDelta ℓ η x₀ y₀ t)
    (hδ_max : gdDelta ℓ η x₀ y₀ t ≤ Real.log (3 / 2) / b)
    (hs_M : |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ≤ M)
    (hs_bd : |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ^ b ≤
      C * (gdDelta ℓ η x₀ y₀ t + C' * η ^ (b / (b - 1))))
    (hsec : ∀ s : ℝ, s ≠ 0 → |s| ≤ M →
      r_min ≤ deriv ℓ s / s ∧ deriv ℓ s / s ≤ 1 - c_M * |s| ^ b) :
    |gdX ℓ η x₀ y₀ (t + 1) * gdY ℓ η x₀ y₀ (t + 1)| ^ b ≤
      C * (gdDelta ℓ η x₀ y₀ (t + 1) + C' * η ^ (b / (b - 1))) := by
  have hb1 : 1 < b := (hasOriginRate_coe_iff.mp hb).1
  have hb0 : 0 < b := one_pos.trans hb1; have hb_sub : 0 < b - 1 := sub_pos.mpr hb1
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos two_pos hc_M) hC_ge
  obtain ⟨hd_pos, hd_34, hd'_pos⟩ :=
    delta_hat_step_lb hb hM hC_pos hC' hη₀ hη₁ h_b2 h_ble2 hδ_nn hs_M hs_bd
  set x := gdX ℓ η x₀ y₀ t; set y := gdY ℓ η x₀ y₀ t; set s := x * y
  set x' := gdX ℓ η x₀ y₀ (t + 1); set y' := gdY ℓ η x₀ y₀ (t + 1); set s' := x' * y'
  set δ := gdDelta ℓ η x₀ y₀ t; set d_hat := δ + C' * η ^ (b / (b - 1))
  set d_hat' := gdDelta ℓ η x₀ y₀ (t + 1) + C' * η ^ (b / (b - 1))
  have hprop := gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη₁ hxy t
  have hy_pos := hprop.1
  have hy'_pos := (gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη₁ hxy (t + 1)).1
  by_cases hs0 : s = 0
  · have hx0 : x = 0 := (mul_eq_zero.mp hs0).resolve_right hy_pos.ne'
    have hx'0 : x' = 0 := by
      dsimp [x']; rw [gdX_succ, gdStepX_def]
      change x - η * deriv ℓ (x * y) * y = 0; rw [hx0, zero_mul, deriv_zero_eq_zero]; ring
    rw [show s' = 0 by dsimp [s']; rw [hx'0, zero_mul], abs_zero, Real.zero_rpow hb0.ne']
    exact mul_nonneg hC_pos.le hd'_pos.le
  · have hs_pos : 0 < |s| := abs_pos.mpr hs0; have hx0 : x ≠ 0 := left_ne_zero_of_mul hs0
    obtain ⟨hr_lb, hr_ub⟩ := hsec s hs0 hs_M; set r := deriv ℓ s / s
    have hηy2 : η * y ^ 2 = 2 + δ := by dsimp [δ, y]; rw [gdDelta_def]; ring
    have hx'_eq : x' = (1 - η * y ^ 2 * r) * x := by
      dsimp [x']; rw [gdX_succ, gdStepX_def]; change x - η * deriv ℓ (x * y) * y = _
      have : η * y ^ 2 * r * x = η * deriv ℓ s * y := by dsimp [r, s]; field_simp [hx0, hy_pos.ne']
      linarith
    have hs'_le : |s'| ≤ |1 - η * y ^ 2 * r| * |s| := by
      calc |s'| = |x'| * y' := by dsimp [s']; rw [abs_mul, abs_of_pos hy'_pos]
        _ ≤ (|1 - η * y ^ 2 * r| * |x|) * y := by
          rw [hx'_eq, abs_mul]; exact mul_le_mul_of_nonneg_left hprop.2.2.2.1 (by positivity)
        _ = |1 - η * y ^ 2 * r| * |s| := by dsimp [s]; rw [abs_mul, abs_of_pos hy_pos]; ring
    by_cases hcase : (C / 2) * d_hat < |s| ^ b
    · have hC_d : C * d_hat ≤ 2 * M ^ b := by
        linarith [hcase.le.trans (Real.rpow_le_rpow hs_pos.le hs_M hb0.le)]
      have hκ_2r : κ * C * d_hat ≤ 2 * r_min :=
        (mul_assoc κ C d_hat ▸ mul_le_mul hκ_r hC_d (by positivity) (by positivity)).trans_eq
          (by field_simp [(Real.rpow_pos_of_pos hM b).ne'])
      have hθ_nn : 0 ≤ 1 - κ * C * d_hat := by linarith
      have hθ_le1 : 1 - κ * C * d_hat ≤ 1 := sub_le_self 1 (by positivity)
      have h_upper : η * y ^ 2 * r - 1 ≤ 1 - κ * C * d_hat := by
        have h1 : η * y ^ 2 * r ≤ (2 + d_hat) * (1 - (c_M / 2) * C * d_hat) := by
          rw [hηy2]; refine mul_le_mul ?_ (by linarith [mul_le_mul_of_nonneg_left hcase.le hc_M.le])
            (hr_min.le.trans hr_lb) (by positivity)
          dsimp [d_hat]; linarith [show 0 ≤ C' * η ^ (b / (b - 1)) by positivity]
        have h4 : 1 ≤ (c_M / 2) * C := by
          have := mul_le_mul_of_nonneg_left hC_ge hc_M.le
          rw [mul_div_cancel₀ _ hc_M.ne'] at this; linarith
        have hκC := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ_c hC_pos.le) hd_pos.le
        have h12 := mul_le_mul_of_nonneg_right (by linarith : 1 - 2 * ((c_M / 2) * C) ≤
          -((c_M / 2) * C)) hd_pos.le
        linarith [show 0 ≤ (c_M / 2) * C * d_hat ^ 2 by positivity,
          show (2 + d_hat) * (1 - (c_M / 2) * C * d_hat) =
            2 + (1 - 2 * ((c_M / 2) * C)) * d_hat - (c_M / 2) * C * d_hat ^ 2 by ring]
      have h_lower : 1 - η * y ^ 2 * r ≤ 1 - κ * C * d_hat := by
        have := hηy2 ▸ mul_le_mul (by linarith : 2 ≤ 2 + δ) hr_lb hr_min.le (by linarith); linarith
      have hs'_b : |s'| ^ b ≤ (1 - κ * C * d_hat) * |s| ^ b := by
        have h1 := Real.rpow_le_rpow (abs_nonneg _) (hs'_le.trans (mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith, h_lower⟩) (abs_nonneg _))) hb0.le
        rw [Real.mul_rpow hθ_nn (abs_nonneg _)] at h1
        have hpow : (1 - κ * C * d_hat) ^ b ≤ 1 - κ * C * d_hat := by
          simpa [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge' hθ_nn hθ_le1 zero_le_one hb1.le
        exact h1.trans (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (abs_nonneg _) _))
      have hdrop_B : 2 * η ^ 2 * s ^ 2 ≤ κ * C * d_hat * d_hat' := by
        have hsq := sq_le_of_pow_le hb0 hC_pos.le hd_pos.le hs_bd
        have h1 := Real.rpow_le_rpow (by positivity)
          (by dsimp [d_hat]; linarith : C' * η ^ (b / (b - 1)) ≤ d_hat)
          (sub_nonneg.mpr ((div_le_iff₀ hb0).mpr (by linarith)) : 0 ≤ 2 - 2 / b)
        rw [Real.mul_rpow hC'.le (Real.rpow_nonneg hη₀.le _), ← Real.rpow_mul hη₀.le,
          show (b / (b - 1)) * (2 - 2 / b) = 2 by field_simp [hb0.ne', hb_sub.ne'],
          Real.rpow_two] at h1
        calc 2 * η ^ 2 * s ^ 2
            ≤ 2 * η ^ 2 * (C ^ (2 / b) * d_hat ^ (2 / b)) := by gcongr
          _ = (3 / 4 : ℝ) * ((8 / 3 : ℝ) * C ^ (2 / b - 1) * η ^ 2) * C * d_hat ^ (2 / b) := by
              rw [show C ^ (2 / b) = C ^ (2 / b - 1) * C by
                rw [← Real.rpow_add_one hC_pos.ne', sub_add_cancel]]; ring
          _ ≤ (3 / 4 : ℝ) * (κ * (C' ^ (2 - 2 / b) * η ^ 2)) * C * d_hat ^ (2 / b) := by
              have h_cη := mul_le_mul_of_nonneg_right h_condB (sq_nonneg η)
              rw [mul_assoc κ] at h_cη; gcongr
          _ ≤ (3 / 4 : ℝ) * (κ * d_hat ^ (2 - 2 / b)) * C * d_hat ^ (2 / b) := by gcongr
          _ = κ * C * d_hat * ((3 / 4 : ℝ) * d_hat) := by
              rw [show (3 / 4 : ℝ) * (κ * d_hat ^ (2 - 2 / b)) * C * d_hat ^ (2 / b) =
                κ * C * ((3 / 4 : ℝ) * (d_hat ^ (2 - 2 / b) * d_hat ^ (2 / b))) by ring,
                ← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_two, sq]; ring
          _ ≤ κ * C * d_hat * d_hat' := by gcongr
      set C_t : ℝ := |s| ^ b / d_hat
      have hstep_d : d_hat ≤ d_hat' + 2 * η ^ 2 * s ^ 2 := by
        have := gdDelta_succ_ge hb hη₀.le x₀ y₀ t; dsimp [d_hat, d_hat', s] at this ⊢; linarith
      have h1 := mul_le_mul_of_nonneg_left hstep_d hθ_nn
      have h2 := mul_le_mul_of_nonneg_right hθ_le1 (by positivity : 0 ≤ 2 * η ^ 2 * s ^ 2)
      calc |s'| ^ b ≤ C_t * ((1 - κ * C * d_hat) * d_hat) := hs'_b.trans_eq (by
            rw [show |s| ^ b = C_t * d_hat from (div_mul_cancel₀ _ hd_pos.ne').symm]; ring)
        _ ≤ C_t * d_hat' := mul_le_mul_of_nonneg_left (by linarith [show
            (1 - κ * C * d_hat) * d_hat' + κ * C * d_hat * d_hat' = d_hat' by ring])
            (div_pos (Real.rpow_pos_of_pos hs_pos _) hd_pos).le
        _ ≤ C * d_hat' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd_pos).mpr hs_bd) hd'_pos.le
    · push Not at hcase
      have habs_fac : |1 - η * y ^ 2 * r| ≤ 1 + δ := by
        have hr1 := deriv_div_le_one_of_hasOriginRate hb s
        have hr0 := deriv_div_nonneg (ℓ := ℓ) s
        rw [hηy2, abs_le]
        exact ⟨by linarith [mul_le_of_le_one_right (by linarith : 0 ≤ 2 + δ) hr1],
          by linarith [mul_nonneg (by linarith : 0 ≤ 2 + δ) hr0]⟩
      have hexp_le : (1 + δ) ^ b ≤ 3 / 2 := by
        have h1 := Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ 1 + δ)
          (by linarith [Real.add_one_le_exp δ] : 1 + δ ≤ Real.exp δ) hb0.le
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm] at h1
        exact h1.trans ((Real.exp_le_exp.mpr ((le_div_iff₀' hb0).mp hδ_max)).trans_eq
          (Real.exp_log (by norm_num)))
      have hs'_b : |s'| ^ b ≤ (1 + δ) ^ b * |s| ^ b := by
        simpa [Real.mul_rpow (by linarith : 0 ≤ 1 + δ) (abs_nonneg s)] using Real.rpow_le_rpow
          (abs_nonneg _) (hs'_le.trans (mul_le_mul_of_nonneg_right habs_fac (abs_nonneg _))) hb0.le
      exact (hs'_b.trans (mul_le_mul hexp_le (hcase.trans (mul_le_mul_of_nonneg_left
        (by linarith : d_hat ≤ (4 / 3 : ℝ) * d_hat') (by positivity)))
        (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num))).trans_eq (by ring)

private lemma quasi_static_upper_invariant_of_secant {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) {M c_M r_min : ℝ}
    (hM : 0 < M) (hc_M : 0 < c_M) (hr_min : 0 < r_min) (hr_half : r_min ≤ 1 / 2)
    (hsec : ∀ s : ℝ, s ≠ 0 → |s| ≤ M →
      r_min ≤ deriv ℓ s / s ∧ deriv ℓ s / s ≤ 1 - c_M * |s| ^ b) :
    ∃ C₀ > 0, ∃ δ_max > 0, ∀ {C : ℝ}, C₀ ≤ C →
      ∃ C' > 0, ∃ η₀ ∈ Ioo (0 : ℝ) 1,
        ∀ {η x₀ y₀ : ℝ} {t₀ : ℕ},
          0 < η → η ≤ η₀ → |x₀| < y₀ →
          0 ≤ gdDelta ℓ η x₀ y₀ t₀ →
          gdDelta ℓ η x₀ y₀ t₀ ≤ δ_max →
          |gdX ℓ η x₀ y₀ t₀ * gdY ℓ η x₀ y₀ t₀| ^ b ≤
            C * (gdDelta ℓ η x₀ y₀ t₀ + C' * η ^ (b / (b - 1))) →
          ∀ u : ℕ, t₀ ≤ u →
            (∀ j : ℕ, t₀ ≤ j → j < u → |gdX ℓ η x₀ y₀ j * gdY ℓ η x₀ y₀ j| ≤ M) →
            (u = t₀ ∨ 0 ≤ gdDelta ℓ η x₀ y₀ (u - 1)) →
            |gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u| ^ b ≤
              C * (gdDelta ℓ η x₀ y₀ u + C' * η ^ (b / (b - 1))) := by
  have hb1 : 1 < b := (hasOriginRate_coe_iff.mp hb).1
  have hb0 : 0 < b := one_pos.trans hb1; have hb_sub : 0 < b - 1 := sub_pos.mpr hb1
  set δ_max : ℝ := Real.log (3 / 2) / b
  refine ⟨2 / c_M, div_pos two_pos hc_M, δ_max, div_pos (Real.log_pos (by norm_num)) hb0,
    fun {C} hC_ge ↦ ?_⟩
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos two_pos hc_M) hC_ge
  set κ : ℝ := min (c_M / 2) (r_min / M ^ b)
  have hκ_pos : 0 < κ := lt_min (half_pos hc_M) (div_pos hr_min (Real.rpow_pos_of_pos hM b))
  set B_req : ℝ := (8 / (3 * κ)) * C ^ (2 / b - 1)
  set C'_B : ℝ := max 1 (B_req ^ (b / (2 * (b - 1))))
  set C' : ℝ := if 2 < b then max C'_B ((8 * C ^ (2 / b)) ^ (b / (b - 2))) else C'_B
  have hC'_pos : 0 < C' :=
    lt_of_lt_of_le zero_lt_one (by dsimp [C']; split_ifs <;> simp [C'_B])
  set η₀ : ℝ := min (1 / 2) (Real.sqrt (1 / (8 * C * M ^ (2 - b))))
  have h_condB : (8 / 3 : ℝ) * C ^ (2 / b - 1) ≤ κ * C' ^ (2 - 2 / b) := by
    have hC'_B : B_req ^ (b / (2 * (b - 1))) ≤ C' := by
      dsimp [C']; split_ifs; exacts [(le_max_right _ _).trans (le_max_left _ _), le_max_right _ _]
    have hpow := Real.rpow_le_rpow (by positivity) hC'_B
      (sub_nonneg.mpr ((div_le_iff₀ hb0).mpr (by linarith)) : 0 ≤ 2 - 2 / b)
    rw [← Real.rpow_mul (by positivity : 0 ≤ B_req),
      show (b / (2 * (b - 1))) * (2 - 2 / b) = 1 by field_simp [hb0.ne', hb_sub.ne'],
      Real.rpow_one] at hpow
    linarith [mul_le_mul_of_nonneg_left hpow hκ_pos.le,
      show κ * B_req = (8 / 3 : ℝ) * C ^ (2 / b - 1) by dsimp [B_req]; field_simp [hκ_pos.ne']]
  have h_b2 : 2 < b → 8 * C ^ (2 / b) ≤ C' ^ (1 - 2 / b) := fun hb2 ↦ by
    have hpow := Real.rpow_le_rpow (by positivity)
      (by dsimp [C']; split_ifs; exact le_max_right _ _ : (8 * C ^ (2 / b)) ^ (b / (b - 2)) ≤ C')
      (sub_nonneg.mpr ((div_le_one hb0).mpr hb2.le))
    rwa [← Real.rpow_mul (by positivity),
      show (b / (b - 2)) * (1 - 2 / b) = 1 by field_simp [hb0.ne', (sub_pos.mpr hb2).ne'],
      Real.rpow_one] at hpow
  refine ⟨C', hC'_pos, η₀, ⟨lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩,
    fun {η x₀ y₀ t₀} hη_pos hη_le hxy hδ₀_nn hδ₀_max hs₀ u hu hM_lt hprev ↦ ?_⟩
  have hη_lt1 : η < 1 := hη_le.trans_lt (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  have h_ble2 : b ≤ 2 → 8 * C * M ^ (2 - b) * η ^ 2 ≤ 1 := fun _ ↦
    (mul_le_mul_of_nonneg_left (sq_le_of_le_sqrt (by positivity) hη_pos.le
      (hη_le.trans (min_le_right _ _))) (by positivity)).trans_eq
      (by field_simp [hC_pos.ne', (Real.rpow_pos_of_pos hM (2 - b)).ne'])
  have hanti : Antitone (gdDelta ℓ η x₀ y₀) := gdDelta_antitone hη_pos hη_lt1 hxy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu
  have hmain : ∀ m : ℕ, m ≤ k → (m = 0 ∨ 0 ≤ gdDelta ℓ η x₀ y₀ (t₀ + m - 1)) →
      |gdX ℓ η x₀ y₀ (t₀ + m) * gdY ℓ η x₀ y₀ (t₀ + m)| ^ b ≤
        C * (gdDelta ℓ η x₀ y₀ (t₀ + m) + C' * η ^ (b / (b - 1))) := by
    intro m; induction m with
    | zero => intro _ _; rw [Nat.add_zero]; exact hs₀
    | succ m ih =>
      intro hm hprev_m1
      have hδm_nn : 0 ≤ gdDelta ℓ η x₀ y₀ (t₀ + m) := hprev_m1.elim (fun h ↦ by omega)
        (fun h ↦ by rwa [show t₀ + (m + 1) - 1 = t₀ + m by omega] at h)
      have hprev_m : m = 0 ∨ 0 ≤ gdDelta ℓ η x₀ y₀ (t₀ + m - 1) := by
        rcases Nat.eq_zero_or_pos m with rfl | _
        exacts [Or.inl rfl, Or.inr (hδm_nn.trans (hanti (by omega)))]
      rw [← Nat.add_assoc]
      exact quasi_static_upper_step hb hM hc_M hr_min hr_half hC_ge hC'_pos hκ_pos
        (min_le_left _ _) (min_le_right _ _) hη_pos hη_lt1 hxy h_b2 h_ble2 h_condB hδm_nn
        ((hanti (Nat.le_add_right t₀ m)).trans hδ₀_max)
        (hM_lt (t₀ + m) (Nat.le_add_right t₀ m) (by omega)) (ih (Nat.le_of_succ_le hm) hprev_m) hsec
  exact hmain k le_rfl (hprev.imp (fun h0 ↦ by omega) id)

/-- Inductive upper quasi-static invariant for a uniform
product bound `M > 0`, propagating `|s_u|^b ≤ C * (δ_u + C' * η^(b/(b-1)))` while `0 ≤ δ_{u-1}`. -/
theorem quasi_static_upper_invariant {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) (h_lt : ∀ s ≠ 0, deriv ℓ s / s < 1)
    {M : ℝ} (hM : 0 < M) :
    ∃ C₀ > 0, ∃ δ_max > 0, ∀ {C : ℝ}, C₀ ≤ C →
      ∃ C' > 0, ∃ η₀ ∈ Ioo (0 : ℝ) 1,
        ∀ {η x₀ y₀ : ℝ} {t₀ : ℕ},
          0 < η → η ≤ η₀ → |x₀| < y₀ →
          0 ≤ gdDelta ℓ η x₀ y₀ t₀ →
          gdDelta ℓ η x₀ y₀ t₀ ≤ δ_max →
          |gdX ℓ η x₀ y₀ t₀ * gdY ℓ η x₀ y₀ t₀| ^ b ≤
            C * (gdDelta ℓ η x₀ y₀ t₀ + C' * η ^ (b / (b - 1))) →
          ∀ u : ℕ, t₀ ≤ u →
            (∀ j : ℕ, t₀ ≤ j → j < u → |gdX ℓ η x₀ y₀ j * gdY ℓ η x₀ y₀ j| ≤ M) →
            (u = t₀ ∨ 0 ≤ gdDelta ℓ η x₀ y₀ (u - 1)) →
            |gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u| ^ b ≤
              C * (gdDelta ℓ η x₀ y₀ u + C' * η ^ (b / (b - 1))) := by
  obtain ⟨c_M, hc_M, r_min, hr_min, hr_half, hsec⟩ := exists_secant_bounds_on_Icc hb h_lt hM
  exact quasi_static_upper_invariant_of_secant hb hM hc_M hr_min hr_half hsec

/-- General-trajectory upper quasi-static bound for small excess sharpness $\delta_{t_0} \le
\delta_{\max}$ under `(A1)` and `(A2)`, propagating $|s_u| \le c_{\mathrm{rad}}$ automatically
within the origin-rate radius without an external uniform bound. -/
theorem quasi_static_upper_of_small_delta {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) {C_init : ℝ} (hC_init : 0 < C_init) :
    ∃ C > 0, ∃ C' > 0, ∃ η₀ ∈ Ioo (0 : ℝ) 1, ∃ δ_max > 0,
      ∀ {η x₀ y₀ : ℝ} {t₀ : ℕ},
        0 < η → η ≤ η₀ → |x₀| < y₀ →
        0 ≤ gdDelta ℓ η x₀ y₀ t₀ →
        gdDelta ℓ η x₀ y₀ t₀ ≤ δ_max →
        |gdX ℓ η x₀ y₀ t₀ * gdY ℓ η x₀ y₀ t₀| ^ b ≤
          C_init * (gdDelta ℓ η x₀ y₀ t₀ + C' * η ^ (b / (b - 1))) →
        ∀ u : ℕ, t₀ ≤ u → (u = t₀ ∨ 0 ≤ gdDelta ℓ η x₀ y₀ (u - 1)) →
          |gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u| ^ b ≤
            C * (gdDelta ℓ η x₀ y₀ u + C' * η ^ (b / (b - 1))) := by
  obtain ⟨hb1, c_rad, hc_rad, hbound⟩ := hasOriginRate_coe_iff.mp hb
  have hb0 : 0 < b := one_pos.trans hb1
  obtain ⟨r_min, hr_min, hr_half, hr_lb⟩ := exists_secant_lower_bound_on_Icc (ℓ := ℓ) hc_rad
  have hsec : ∀ s : ℝ, s ≠ 0 → |s| ≤ c_rad →
      r_min ≤ deriv ℓ s / s ∧ deriv ℓ s / s ≤ 1 - c_rad * |s| ^ b :=
    fun s hs_ne hs_le ↦ ⟨hr_lb s hs_ne hs_le, by simpa [hs_le] using hbound s hs_ne⟩
  obtain ⟨C₀, _, δ_upper, hδ_upper, hinv⟩ :=
    quasi_static_upper_invariant_of_secant hb hc_rad hc_rad hr_min hr_half hsec
  set C : ℝ := max C₀ C_init; have hC_pos : 0 < C := lt_of_lt_of_le hC_init (le_max_right _ _)
  obtain ⟨C', hC', η₁, hη₁, hstmt⟩ := hinv (le_max_left C₀ C_init)
  set δ_max : ℝ := min δ_upper (c_rad ^ b / (2 * C))
  set η₀ : ℝ := min η₁ (min (1 / 2) ((c_rad ^ b / (2 * C * C')) ^ ((b - 1) / b)))
  have hη₀_pos : 0 < η₀ :=
    lt_min hη₁.1 (lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _))
  refine ⟨C, hC_pos, C', hC', η₀, ⟨hη₀_pos, (min_le_left _ _).trans_lt hη₁.2⟩,
    δ_max, lt_min hδ_upper (by positivity),
    fun {η x₀ y₀ t₀} hη_pos hη_le hxy hδ₀_nn hδ₀_max hs₀ u hu hprev ↦ ?_⟩
  have hη_le1 := hη_le.trans (min_le_left _ _)
  have hη_lt1 : η < 1 := hη_le.trans_lt ((min_le_left _ _).trans_lt hη₁.2)
  have hCC' : C * C' * η ^ (b / (b - 1)) ≤ c_rad ^ b / 2 := by
    have hpow := Real.rpow_le_rpow hη_pos.le
      (hη_le.trans ((min_le_right _ _).trans (min_le_right _ _))) (div_pos hb0 (sub_pos.mpr hb1)).le
    rw [← Real.rpow_mul (by positivity),
      show ((b - 1) / b) * (b / (b - 1)) = 1 by field_simp [hb0.ne', (sub_pos.mpr hb1).ne'],
      Real.rpow_one] at hpow
    exact (mul_le_mul_of_nonneg_left hpow (mul_pos hC_pos hC').le).trans_eq
      (by field_simp [hC_pos.ne', hC'.ne'])
  have hCδ : C * δ_max ≤ c_rad ^ b / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le).trans_eq (by field_simp [hC_pos.ne'])
  have hs₀_C := hs₀.trans (mul_le_mul_of_nonneg_right (le_max_right C₀ C_init) (by positivity))
  have hanti : Antitone (gdDelta ℓ η x₀ y₀) := gdDelta_antitone hη_pos hη_lt1 hxy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu
  have hmain : ∀ m : ℕ, (m = 0 ∨ 0 ≤ gdDelta ℓ η x₀ y₀ (t₀ + m - 1)) →
      |gdX ℓ η x₀ y₀ (t₀ + m) * gdY ℓ η x₀ y₀ (t₀ + m)| ^ b ≤
        C * (gdDelta ℓ η x₀ y₀ (t₀ + m) + C' * η ^ (b / (b - 1))) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hprev_m
      have hM_lt : ∀ j : ℕ, t₀ ≤ j → j < t₀ + m →
          |gdX ℓ η x₀ y₀ j * gdY ℓ η x₀ y₀ j| ≤ c_rad := by
        intro j hj1 hj2; obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj1
        have hl_nn : 0 ≤ gdDelta ℓ η x₀ y₀ (t₀ + l) :=
          hprev_m.elim (fun h ↦ by omega) (fun h ↦ h.trans (hanti (by omega)))
        have hbd := ih l (by omega) <| by
          rcases Nat.eq_zero_or_pos l with rfl | _
          exacts [Or.inl rfl, Or.inr (hl_nn.trans (hanti (by omega)))]
        have hδl :=
          mul_le_mul_of_nonneg_left ((hanti (Nat.le_add_right t₀ l)).trans hδ₀_max) hC_pos.le
        have hbd1 : |gdX ℓ η x₀ y₀ (t₀ + l) * gdY ℓ η x₀ y₀ (t₀ + l)| ^ b ≤ c_rad ^ b := by
          linarith
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge hbd1 (Real.rpow_lt_rpow hc_rad.le hgt hb0)
      exact hstmt hη_pos hη_le1 hxy hδ₀_nn (hδ₀_max.trans (min_le_left _ _)) hs₀_C
        (t₀ + m) (Nat.le_add_right t₀ m) hM_lt (hprev_m.imp (fun h0 ↦ by omega) id)
  exact hmain k (hprev.imp (fun h0 ↦ by omega) id)

private lemma sqrt_init_props {xTil yTil δ η : ℝ} (hx : 0 < xTil) (hyx : xTil < yTil)
    (hdiff : yTil ^ 2 - xTil ^ 2 = 1) (hδ : 0 < δ) (hη : 0 < η) :
    let x₀ := Real.sqrt ((2 + δ) / η) * xTil; let y₀ := Real.sqrt ((2 + δ) / η) * yTil
    0 < Real.sqrt ((2 + δ) / η) ∧ 0 < x₀ ∧ |x₀| < y₀ ∧
      y₀ ^ 2 - x₀ ^ 2 = (2 + δ) / η ∧ 2 / η < y₀ ^ 2 := by
  have hrt := Real.sqrt_pos.mpr (div_pos (by linarith : 0 < 2 + δ) hη)
  have hx₀ := mul_pos hrt hx
  have hD₀ : (Real.sqrt ((2 + δ) / η) * yTil) ^ 2 - (Real.sqrt ((2 + δ) / η) * xTil) ^ 2 =
      (2 + δ) / η := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos (by linarith) hη).le, ← mul_sub, hdiff, mul_one]
  refine ⟨hrt, hx₀, by rw [abs_of_pos hx₀]; exact mul_lt_mul_of_pos_left hyx hrt, hD₀, ?_⟩
  linarith [sq_nonneg (Real.sqrt ((2 + δ) / η) * xTil),
    div_lt_div_of_pos_right (by linarith : (2 : ℝ) < 2 + δ) hη]

private lemma singleNeuron_quasi_static_upper_core {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) (h_lt : ∀ s ≠ 0, deriv ℓ s / s < 1)
    {xTil yTil δ : ℝ} (hx : 0 < xTil) (hyx : xTil < yTil) (hdiff : yTil ^ 2 - xTil ^ 2 = 1)
    (hδ : 0 < δ) :
    ∃ δ_max > 0, ∃ M > 0, ∃ C > 0, ∃ C' > 0, ∃ η₀ ∈ Ioo (0 : ℝ) 1,
      ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
        let x₀ := Real.sqrt ((2 + δ) / η) * xTil
        let y₀ := Real.sqrt ((2 + δ) / η) * yTil
        ∃ t₀ : ℕ, (∀ u ≤ t₀, δ_max < gdDelta ℓ η x₀ y₀ u) ∧
          (∀ u ≥ t₀, |gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u| ≤ M) ∧
          (∀ u : ℕ, 1 ≤ u → 0 ≤ gdDelta ℓ η x₀ y₀ (u - 1) →
            gdDelta ℓ η x₀ y₀ u ≤ δ_max →
            |gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u| ^ b ≤
              C * (gdDelta ℓ η x₀ y₀ u + C' * η ^ (b / (b - 1)))) := by
  classical
  have hb1 : 1 < b := (hasOriginRate_coe_iff.mp hb).1; have hb0 : 0 < b := one_pos.trans hb1
  obtain ⟨η_cq, hη_cq, _, _, C₂, _, C₃, hC₃, hcq⟩ :=
    singleNeuron_app_conserved_quantity (ℓ := ℓ) hx hyx hdiff
  set γ : ℝ := 2 + δ; have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  set M : ℝ := C₂ * Real.sqrt (max γ⁻¹ γ * γ) * yTil
  have hM : 0 < M := by
    have : 0 < max γ⁻¹ γ := lt_max_of_lt_right hγ_pos; have := hx.trans hyx; dsimp [M]; positivity
  obtain ⟨C₀, hC₀, δ_upper, hδ_upper, hinv⟩ := quasi_static_upper_invariant hb h_lt hM
  set δ_max : ℝ := min δ_upper (δ / 2); have hδ_max : 0 < δ_max := lt_min hδ_upper (half_pos hδ)
  set C : ℝ := max C₀ (2 * M ^ b / δ_max)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  obtain ⟨C', hC', η_inv, hη_inv, hstmt⟩ := hinv (le_max_left _ _)
  set η₀ : ℝ :=
    min (η_cq / 2) (min η_inv (min (δ / (4 * C₃ * γ)) (Real.sqrt (δ_max / (4 * M ^ 2)))))
  have hη₀_pos : 0 < η₀ := by have := hη_cq.1; have := hη_inv.1; dsimp [η₀]; positivity
  refine ⟨δ_max, hδ_max, M, hM, C, hC_pos, C', hC', η₀,
    ⟨hη₀_pos, (min_le_left _ _).trans_lt (by linarith [hη_cq.2])⟩, fun {η} hη_pos hη_le ↦ ?_⟩
  dsimp only; set x₀ := Real.sqrt (γ / η) * xTil; set y₀ := Real.sqrt (γ / η) * yTil
  have hη_lt1 : η < 1 := hη_le.trans_lt ((min_le_left _ _).trans_lt (by linarith [hη_cq.2]))
  obtain ⟨_, _, hxy, hD₀_eq, _⟩ := sqrt_init_props hx hyx hdiff hδ hη_pos
  obtain ⟨t₀, _, hx_t₀_ge, hDiff_lb, _⟩ :=
    hcq hγ_pos hη_pos (by linarith [hη_le.trans (min_le_left _ _), hη_cq.1])
  have hC₃η : C₃ * η * γ ≤ δ / 4 := by
    have hη_c3 := hη_le.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc C₃ * η * γ ≤ C₃ * (δ / (4 * C₃ * γ)) * γ := by gcongr
      _ = δ / 4 := by field_simp [hC₃.ne', hγ_pos.ne']
  have hpre : ∀ u ≤ t₀, δ_max < gdDelta ℓ η x₀ y₀ u := fun u hu ↦ by
    have hD_le := gdDiff_antitone (ℓ := ℓ) hη_pos hη_lt1 hxy hu; rw [gdDiff_def (t := u)] at hD_le
    dsimp [γ] at hDiff_lb ⊢
    have hD_rhs : gdDiff ℓ η x₀ y₀ t₀ ≤ gdY ℓ η x₀ y₀ u ^ 2 := by
      linarith [hD_le, sq_nonneg (gdX ℓ η x₀ y₀ u)]
    have h1 := mul_le_mul_of_nonneg_left ((hD₀_eq ▸ hDiff_lb).trans hD_rhs) hη_pos.le
    rw [show η * ((1 - C₃ * η) * ((2 + δ) / η)) = (2 + δ) - C₃ * η * (2 + δ) by
      field_simp [hη_pos.ne']] at h1
    rw [gdDelta_def]; linarith [show δ_max ≤ δ / 2 from min_le_right _ _]
  have hs_M : ∀ u ≥ t₀, |gdX ℓ η x₀ y₀ u * gdY ℓ η x₀ y₀ u| ≤ M := fun u hu ↦ by
    have hyu := (gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη_pos hη_lt1 hxy u).1
    have hy_le : gdY ℓ η x₀ y₀ u ≤ Real.sqrt (γ / η) * yTil := by
      simpa [gdY_zero] using gdY_antitone (ℓ := ℓ) hη_pos hη_lt1 hxy (Nat.zero_le u)
    rw [abs_mul, abs_of_pos hyu]
    calc |gdX ℓ η x₀ y₀ u| * gdY ℓ η x₀ y₀ u
        ≤ (C₂ * Real.sqrt (max γ⁻¹ γ * η)) * (Real.sqrt (γ / η) * yTil) :=
          mul_le_mul (hx_t₀_ge u hu) hy_le hyu.le (by positivity)
      _ = C₂ * (Real.sqrt (max γ⁻¹ γ * η) * Real.sqrt (γ / η)) * yTil := by ring
      _ = M := by
          dsimp [M]; rw [← Real.sqrt_mul (mul_nonneg (le_max_of_le_right hγ_pos.le) hη_pos.le),
            show max γ⁻¹ γ * η * (γ / η) = max γ⁻¹ γ * γ by field_simp [hη_pos.ne']]
  have hη_step : 2 * η ^ 2 * M ^ 2 ≤ δ_max / 2 := by
    have hsq := sq_le_of_le_sqrt (by positivity) hη_pos.le
      (hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    calc 2 * η ^ 2 * M ^ 2 ≤ 2 * (δ_max / (4 * M ^ 2)) * M ^ 2 := by gcongr
      _ = δ_max / 2 := by field_simp [hM.ne']; ring
  refine ⟨t₀, hpre, hs_M, fun u hu1 hδ_prev hδ_u ↦ ?_⟩
  have hu_ge : t₀ ≤ u := by by_contra hlt; push Not at hlt; linarith [hpre u hlt.le]
  have hex : ∃ v : ℕ, t₀ ≤ v ∧ gdDelta ℓ η x₀ y₀ v ≤ δ_max := ⟨u, hu_ge, hδ_u⟩
  set t₁ : ℕ := Nat.find hex; have ht₁_spec := Nat.find_spec hex
  have ht₁_gt : t₀ < t₁ := by
    by_contra hle; push Not at hle; linarith [hpre t₁ (le_antisymm hle ht₁_spec.1 ▸ le_rfl)]
  have ht₁_lb : δ_max / 2 ≤ gdDelta ℓ η x₀ y₀ t₁ := by
    have h_gt : δ_max < gdDelta ℓ η x₀ y₀ (t₁ - 1) := by
      by_contra hle; push Not at hle
      exact Nat.find_min hex (show t₁ - 1 < t₁ by omega) ⟨by omega, hle⟩
    have hstep := gdDelta_succ_ge hb hη_pos.le x₀ y₀ (t₁ - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t₁)] at hstep
    have hsm1 : (gdX ℓ η x₀ y₀ (t₁ - 1) * gdY ℓ η x₀ y₀ (t₁ - 1)) ^ 2 ≤ M ^ 2 :=
      sq_abs (gdX ℓ η x₀ y₀ (t₁ - 1) * gdY ℓ η x₀ y₀ (t₁ - 1)) ▸
        pow_le_pow_left₀ (abs_nonneg _) (hs_M (t₁ - 1) (by omega)) 2
    linarith [mul_le_mul_of_nonneg_left hsm1 (by positivity : 0 ≤ 2 * η ^ 2)]
  have hs₁_bd : |gdX ℓ η x₀ y₀ t₁ * gdY ℓ η x₀ y₀ t₁| ^ b ≤
      C * (gdDelta ℓ η x₀ y₀ t₁ + C' * η ^ (b / (b - 1))) := by
    have h1 := Real.rpow_le_rpow (abs_nonneg _) (hs_M t₁ ht₁_spec.1) hb0.le
    have h2 : M ^ b ≤ C * (δ_max / 2) :=
      ((by field_simp [hδ_max.ne'] : M ^ b = (2 * M ^ b / δ_max) * (δ_max / 2)).symm ▸
        mul_le_mul_of_nonneg_right (le_max_right C₀ (2 * M ^ b / δ_max)) (half_pos hδ_max).le)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
      (by linarith [show 0 ≤ C' * η ^ (b / (b - 1)) by positivity]) hC_pos.le))
  exact hstmt hη_pos (hη_le.trans ((min_le_right _ _).trans (min_le_left _ _))) hxy
    ((half_pos hδ_max).le.trans ht₁_lb) (ht₁_spec.2.trans (min_le_left _ _)) hs₁_bd
    u (Nat.find_min' hex ⟨hu_ge, hδ_u⟩) (fun j hj _ ↦ hs_M j (ht₁_spec.1.trans hj)) (Or.inr hδ_prev)

/-- Upper quasi-static proposition from initialization
$(x_0, y_0) = \sqrt{(2+\delta)/\eta}(\tilde x, \tilde y)$: for all $t \ge 1$ with
$0 \le \delta_{t-1} \le \delta_{\max}$, we have
$|s_t|^\beta \le C(\delta_t + C' \eta^{\beta/(\beta-1)})$. -/
theorem singleNeuron_quasi_static_upper {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) (h_lt : ∀ s ≠ 0, deriv ℓ s / s < 1)
    {xTil yTil δ : ℝ} (hx : 0 < xTil) (hyx : xTil < yTil) (hdiff : yTil ^ 2 - xTil ^ 2 = 1)
    (hδ : 0 < δ) :
    ∃ δ_max > 0, ∃ C > 0, ∃ C' > 0, ∃ η₀ ∈ Ioo (0 : ℝ) 1,
      ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
        let x₀ := Real.sqrt ((2 + δ) / η) * xTil
        let y₀ := Real.sqrt ((2 + δ) / η) * yTil
        ∀ t : ℕ, 1 ≤ t →
          0 ≤ gdDelta ℓ η x₀ y₀ (t - 1) →
          gdDelta ℓ η x₀ y₀ (t - 1) ≤ δ_max →
          |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ^ b ≤
            C * (gdDelta ℓ η x₀ y₀ t + C' * η ^ (b / (b - 1))) := by
  obtain ⟨δ_max, hδ_max, _, _, C, hC, C', hC', η₀, hη₀, hcore⟩ :=
    singleNeuron_quasi_static_upper_core hb h_lt hx hyx hdiff hδ
  refine ⟨δ_max, hδ_max, C, hC, C', hC', η₀, hη₀, fun {η} hη_pos hη_le ↦ ?_⟩
  obtain ⟨_, _, _, hbd⟩ := hcore hη_pos hη_le
  obtain ⟨_, _, hxy, _, _⟩ := sqrt_init_props hx hyx hdiff hδ hη_pos
  exact fun t ht1 hnn hle ↦
    hbd t ht1 hnn ((gdDelta_antitone hη_pos (hη_le.trans_lt hη₀.2) hxy (Nat.sub_le t 1)).trans hle)

end QuasiStaticUpper

/-! ### Full Unified Edge-of-Stability Theorem -/

section UnifiedEOS

private lemma rpow_le_eta_of_pow_le {b p A η s : ℝ} (hb : 0 < b) (hb1 : 1 < b) (hp : 0 ≤ p)
    (hA : 0 ≤ A) (hη : 0 < η) (hs : |s| ^ b ≤ A * η ^ (b / (b - 1))) :
    |s| ^ p ≤ A ^ (p / b) * η ^ (p / (b - 1)) := by
  have hexp : (b / (b - 1)) * (p / b) = p / (b - 1) := by
    field_simp [hb.ne', (sub_pos.mpr hb1).ne']
  have h1 := rpow_le_of_pow_le hb hp hA (Real.rpow_nonneg hη.le _) hs
  rwa [← Real.rpow_mul hη.le, hexp] at h1

/-- Edge-of-stability theorem for finite $\beta \in (1, \infty)$: under
`(A1)`, `(A2)` with finite exponent $\beta$, and $\ell'(s)/s < 1$ for $s \ne 0$, if iterates do
not hit $x_t = 0$ while $y_t^2 > 2/\eta$, gradient descent converges to $(0, y_\infty)$ with
top Hessian eigenvalue $y_\infty^2 \in [2/\eta - C\eta^{1/(\beta-1)}, 2/\eta]$. -/
theorem singleNeuron_eos_finite {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) (h_lt : ∀ s ≠ 0, deriv ℓ s / s < 1)
    {xTil yTil δ : ℝ} (hx : 0 < xTil) (hyx : xTil < yTil) (hdiff : yTil ^ 2 - xTil ^ 2 = 1)
    (hδ : 0 < δ) :
    ∃ η₀ ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
        let x₀ := Real.sqrt ((2 + δ) / η) * xTil
        let y₀ := Real.sqrt ((2 + δ) / η) * yTil
        (∀ t : ℕ, 1 ≤ t → 2 / η < gdY ℓ η x₀ y₀ t ^ 2 → gdX ℓ η x₀ y₀ t ≠ 0) →
        ∃ y_inf > 0,
          Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) ∧
          Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 y_inf) ∧
          ((isSymmetric_hessian_singleNeuronObj (ℓ := ℓ) (z := !₂[0, y_inf])
            (by simpa using IsSingleNeuronLoss.contDiffAt_zero (ℓ := ℓ))).eigenvalues
            (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) 0 = y_inf ^ 2 ∧
          2 / η - C * η ^ eosRateExponent (b : WithTop ℝ) ≤ y_inf ^ 2 ∧
          y_inf ^ 2 ≤ 2 / η := by
  have hb1 : 1 < b := (hasOriginRate_coe_iff.mp hb).1
  have hb0 : 0 < b := one_pos.trans hb1; have hb_sub : 0 < b - 1 := sub_pos.mpr hb1
  obtain ⟨δ_max, hδ_max, M, hM, C_qs, hC_qs, C', hC', η_qs, hη_qs, hcore⟩ :=
    singleNeuron_quasi_static_upper_core hb h_lt hx hyx hdiff hδ
  obtain ⟨η_p3, hη_p3, C_p3, hC_p3, hp3⟩ := singleNeuron_phase3 (ℓ := ℓ) hb hM
  set η₀ : ℝ := min η_qs (min η_p3
    (min (Real.sqrt (1 / (4 * C_qs * M ^ (2 - b)))) (Real.sqrt (δ_max / (4 * M ^ 2)))))
  have hη₀_pos : 0 < η₀ := by have := hη_qs.1; have := hη_p3.1; dsimp [η₀]; positivity
  have hη₀_lt1 : η₀ < 1 := (min_le_left _ _).trans_lt hη_qs.2
  set C_tot : ℝ :=
    C_p3 * (C_qs * C') ^ (1 / b) + max (2 * M ^ 2) (2 * (2 * C_qs * C') ^ (2 / b))
  refine ⟨η₀, ⟨hη₀_pos, hη₀_lt1⟩, C_tot, by dsimp [C_tot]; positivity, fun {η} hη_pos hη_le ↦ ?_⟩
  dsimp only; set x₀ := Real.sqrt ((2 + δ) / η) * xTil; set y₀ := Real.sqrt ((2 + δ) / η) * yTil
  intro h_nz
  obtain ⟨t₀, hpre_strict, hs_M, hqs⟩ := hcore hη_pos (hη_le.trans (min_le_left _ _))
  have hη_le_p3 : η ≤ η_p3 := hη_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_lt1 : η < 1 := hη_le.trans_lt hη₀_lt1
  obtain ⟨_, hx₀_pos, hxy, _, hy₀_gt⟩ := sqrt_init_props hx hyx hdiff hδ hη_pos
  rcases gd_crossing_time_or_limit hη_pos hη_lt1 hxy hx₀_pos.ne' hy₀_gt h_nz with
      ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, hy_eq⟩ |
      ⟨t_cr, ht_cr_ge1, hy_cr_lt, hy_prev_ge, _⟩
  · have heig := maxEigenvalue_hessian_singleNeuronObj_zero_left y_inf
      (IsSingleNeuronLoss.contDiffAt_zero (ℓ := ℓ))
      (deriv_zero_eq_zero (ℓ := ℓ)) (IsSingleNeuronLoss.secondDeriv_zero (ℓ := ℓ))
    exact ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, heig,
      by linarith [show 0 ≤ C_tot * η ^ eosRateExponent (b : WithTop ℝ) by positivity], hy_eq.le⟩
  · have hδ_cr_neg : gdDelta ℓ η x₀ y₀ t_cr < 0 := by
      rw [gdDelta_def]; linarith [(lt_div_iff₀ hη_pos).mp hy_cr_lt]
    have hδ_prev_nn : 0 ≤ gdDelta ℓ η x₀ y₀ (t_cr - 1) := by
      rw [gdDelta_def]; linarith [(div_le_iff₀ hη_pos).mp hy_prev_ge]
    have ht₀_lt_cr : t₀ < t_cr := by
      by_contra hle; push Not at hle; linarith [hpre_strict t_cr hle]
    have hs_prev := hs_M (t_cr - 1) (by omega); have hs_cr := hs_M t_cr (by omega)
    have hs_cr_lin : |gdX ℓ η x₀ y₀ t_cr * gdY ℓ η x₀ y₀ t_cr| ≤
        (C_qs * C') ^ (1 / b) * η ^ (1 / (b - 1)) := by
      have h1 := hqs t_cr ht_cr_ge1 hδ_prev_nn (hδ_cr_neg.le.trans hδ_max.le)
      simpa using rpow_le_eta_of_pow_le hb0 hb1 zero_le_one (by positivity) hη_pos
        (by linarith [mul_nonpos_of_nonneg_of_nonpos hC_qs.le hδ_cr_neg.le] :
          |gdX ℓ η x₀ y₀ t_cr * gdY ℓ η x₀ y₀ t_cr| ^ b ≤ C_qs * C' * η ^ (b / (b - 1)))
    have h_prejump : 2 * η * (gdX ℓ η x₀ y₀ (t_cr - 1) * gdY ℓ η x₀ y₀ (t_cr - 1)) ^ 2 ≤
        max (2 * M ^ 2) (2 * (2 * C_qs * C') ^ (2 / b)) * η ^ (1 / (b - 1)) := by
      set s_prev := gdX ℓ η x₀ y₀ (t_cr - 1) * gdY ℓ η x₀ y₀ (t_cr - 1)
      have hs_sq : s_prev ^ 2 ≤ M ^ 2 :=
        sq_abs s_prev ▸ pow_le_pow_left₀ (abs_nonneg s_prev) hs_prev 2
      rcases le_or_gt b 2 with hb2 | hb2
      · have hδ_prev_ub : gdDelta ℓ η x₀ y₀ (t_cr - 1) ≤ 2 * η ^ 2 * s_prev ^ 2 := by
          have hstep := gdDelta_succ_ge hb hη_pos.le x₀ y₀ (t_cr - 1)
          rw [Nat.sub_add_cancel ht_cr_ge1] at hstep; dsimp [s_prev]; linarith
        have hδ_prev_max : gdDelta ℓ η x₀ y₀ (t_cr - 1) ≤ δ_max := by
          have hsq := sq_le_of_le_sqrt (by positivity) hη_pos.le (hη_le.trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
          have hη_step : 2 * η ^ 2 * M ^ 2 ≤ δ_max / 2 :=
            calc 2 * η ^ 2 * M ^ 2 ≤ 2 * (δ_max / (4 * M ^ 2)) * M ^ 2 := by gcongr
              _ = δ_max / 2 := by field_simp [hM.ne']; ring
          linarith [mul_le_mul_of_nonneg_left hs_sq (by positivity : 0 ≤ 2 * η ^ 2)]
        have ht₀_lt_prev : t₀ < t_cr - 1 := by
          by_contra hle; push Not at hle; linarith [hpre_strict (t_cr - 1) hle]
        have h_prev_bd := hqs (t_cr - 1) (by omega)
          (hδ_prev_nn.trans (gdDelta_antitone hη_pos hη_lt1 hxy (by omega))) hδ_prev_max
        have hsq_le : 2 * C_qs * η ^ 2 * s_prev ^ 2 ≤ (1 / 2 : ℝ) * |s_prev| ^ b := by
          by_cases hs0 : s_prev = 0
          · rw [hs0, abs_zero, Real.zero_rpow hb0.ne']; simp
          · have hsp : 0 < |s_prev| := abs_pos.mpr hs0
            have hsq := sq_le_of_le_sqrt (by positivity) hη_pos.le (hη_le.trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
            have hη_qs2 : 2 * C_qs * M ^ (2 - b) * η ^ 2 ≤ 1 / 2 :=
              calc 2 * C_qs * M ^ (2 - b) * η ^ 2
                  ≤ 2 * C_qs * M ^ (2 - b) * (1 / (4 * C_qs * M ^ (2 - b))) := by gcongr
                _ = 1 / 2 := by
                    field_simp [hC_qs.ne', (Real.rpow_pos_of_pos hM (2 - b)).ne']; ring
            linarith [mul_le_mul_of_nonneg_left (sq_le_M_rpow_mul_b hsp hs_prev hb2)
              (by positivity : 0 ≤ 2 * C_qs * η ^ 2),
              mul_le_mul_of_nonneg_right hη_qs2 (Real.rpow_nonneg hsp.le b)]
        have hsq_ub : s_prev ^ 2 ≤ (2 * C_qs * C') ^ (2 / b) * η ^ (2 / (b - 1)) :=
          (by rw [← sq_abs s_prev, Real.rpow_two] : s_prev ^ 2 = |s_prev| ^ (2 : ℝ)) ▸
            rpow_le_eta_of_pow_le hb0 hb1 (by norm_num) (by positivity) hη_pos
              (by linarith [mul_le_mul_of_nonneg_left hδ_prev_ub hC_qs.le])
        have hη_exp : η ^ (1 + 2 / (b - 1)) ≤ η ^ (1 / (b - 1)) :=
          Real.rpow_le_rpow_of_exponent_ge hη_pos hη_lt1.le
            (by linarith [div_pos one_pos hb_sub, show 2 / (b - 1) = 2 * (1 / (b - 1)) by ring])
        calc 2 * η * s_prev ^ 2
            ≤ 2 * (2 * C_qs * C') ^ (2 / b) * η ^ (1 + 2 / (b - 1)) := by
                rw [Real.rpow_add hη_pos, Real.rpow_one]
                have := mul_le_mul_of_nonneg_left hsq_ub (by positivity : 0 ≤ 2 * η); linarith
          _ ≤ max (2 * M ^ 2) (2 * (2 * C_qs * C') ^ (2 / b)) * η ^ (1 / (b - 1)) := by
                gcongr; exact le_max_right _ _
      · have hη_exp : η ≤ η ^ (1 / (b - 1)) := by
          simpa using Real.rpow_le_rpow_of_exponent_ge hη_pos hη_lt1.le
            ((div_le_one hb_sub).mpr (by linarith : 1 ≤ b - 1))
        calc 2 * η * s_prev ^ 2 ≤ 2 * M ^ 2 * η := by
                have := mul_le_mul_of_nonneg_left hs_sq (by positivity : 0 ≤ 2 * η); linarith
          _ ≤ max (2 * M ^ 2) (2 * (2 * C_qs * C') ^ (2 / b)) * η ^ (1 / (b - 1)) := by
                gcongr; exact le_max_left _ _
    obtain ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, hy_lb, hy_ub⟩ :=
      hp3 hη_pos hη_le_p3 hxy ht_cr_ge1 hy_cr_lt hy_prev_ge hs_prev hs_cr
    have heig := maxEigenvalue_hessian_singleNeuronObj_zero_left y_inf
      (IsSingleNeuronLoss.contDiffAt_zero (ℓ := ℓ)) (deriv_zero_eq_zero (ℓ := ℓ))
      (IsSingleNeuronLoss.secondDeriv_zero (ℓ := ℓ))
    refine ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, heig, ?_, hy_ub⟩
    rw [eosRateExponent_coe]
    have hterm_cr := mul_le_mul_of_nonneg_left hs_cr_lin hC_p3.le
    dsimp [C_tot]; linarith

/-- Unified edge-of-stability theorem for all $\beta \in (1, \infty]$. -/
theorem singleNeuron_eos {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    {β : WithTop ℝ} (hβ : HasOriginRate ℓ β)
    (h_lt : ∀ b : ℝ, β = (b : WithTop ℝ) → ∀ s ≠ 0, deriv ℓ s / s < 1)
    {xTil yTil δ : ℝ} (hx : 0 < xTil) (hyx : xTil < yTil) (hdiff : yTil ^ 2 - xTil ^ 2 = 1)
    (hδ : 0 < δ) :
    ∃ η₀ ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
        let x₀ := Real.sqrt ((2 + δ) / η) * xTil; let y₀ := Real.sqrt ((2 + δ) / η) * yTil
        (∀ t : ℕ, 1 ≤ t → 2 / η < gdY ℓ η x₀ y₀ t ^ 2 → gdX ℓ η x₀ y₀ t ≠ 0) →
        ∃ y_inf > 0,
          Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) ∧ Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 y_inf) ∧
          ((isSymmetric_hessian_singleNeuronObj (ℓ := ℓ) (z := !₂[0, y_inf])
            (by simpa using IsSingleNeuronLoss.contDiffAt_zero (ℓ := ℓ))).eigenvalues
            (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) 0 = y_inf ^ 2 ∧
          2 / η - C * η ^ eosRateExponent β ≤ y_inf ^ 2 ∧ y_inf ^ 2 ≤ 2 / η := by
  cases β with
  | top => exact singleNeuron_eos_top hβ hx hyx hdiff hδ
  | coe b => exact singleNeuron_eos_finite hβ (h_lt b rfl) hx hyx hdiff hδ

/-- Unified edge-of-stability theorem under `LipschitzWith 1 (deriv ℓ)` instead of an explicit
strict secant hypothesis for finite $\beta$. -/
theorem singleNeuron_eos_of_lipschitz_deriv {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    (hlip' : LipschitzWith 1 (deriv ℓ)) {β : WithTop ℝ} (hβ : HasOriginRate ℓ β)
    {xTil yTil δ : ℝ} (hx : 0 < xTil) (hyx : xTil < yTil) (hdiff : yTil ^ 2 - xTil ^ 2 = 1)
    (hδ : 0 < δ) :
    ∃ η₀ ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
        let x₀ := Real.sqrt ((2 + δ) / η) * xTil; let y₀ := Real.sqrt ((2 + δ) / η) * yTil
        (∀ t : ℕ, 1 ≤ t → 2 / η < gdY ℓ η x₀ y₀ t ^ 2 → gdX ℓ η x₀ y₀ t ≠ 0) →
        ∃ y_inf > 0,
          Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) ∧ Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 y_inf) ∧
          ((isSymmetric_hessian_singleNeuronObj (ℓ := ℓ) (z := !₂[0, y_inf])
            (by simpa using IsSingleNeuronLoss.contDiffAt_zero (ℓ := ℓ))).eigenvalues
            (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) 0 = y_inf ^ 2 ∧
          2 / η - C * η ^ eosRateExponent β ≤ y_inf ^ 2 ∧ y_inf ^ 2 ≤ 2 / η :=
  singleNeuron_eos hβ (fun _ hb_eq ↦ (hasOriginRate_strong_iff (hb_eq ▸ hβ)).mp
    (fun r _ ↦ hasOriginRate_strong_of_lipschitz_deriv hlip' (hb_eq ▸ hβ) r)) hx hyx hdiff hδ

end UnifiedEOS

end Papers.arxiv_2212_07469

end
end

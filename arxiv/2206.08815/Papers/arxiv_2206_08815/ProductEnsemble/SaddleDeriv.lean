module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2206_08815.ProductEnsemble.SaddleLimit

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# First-Derivative Saddle-Point Error Step for Product Kernels

Formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the tilted
integration-by-parts identity for `deriv (prodLog (m + 1))` and the inductive first-derivative
bound `deriv (prodLog (m + 1)) u - exp (u / (m + 1)) = O(1)` as $u \to \infty$.

## Main declarations

- `Papers.arxiv_2206_08815.deriv_prodLog_succ_isBigO_step`

## Source correspondence

- `ABEv2.tex`, Section 1.3 (`\eqref{Q products}`, lines 608–615)
  and Definition 1.1.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2206_08815

private lemma deriv_prodLog_succ_eq_integral {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    let p : ℝ → ℝ := fun v ↦ prodPhi m v * Real.exp (-Real.exp (u - v)) / prodPhi (m + 1) u
    Integrable (fun v ↦ deriv (prodLog m) v * p v) ∧
      deriv (prodLog (m + 1)) u = ∫ v : ℝ, deriv (prodLog m) v * p v := by
  intro p
  obtain ⟨hcd_m, ⟨C₀, hC₀, hbd₀⟩, ⟨C₁, hC₁, hbd₁⟩, _⟩ := prodPhi_contDiff_and_bounds hm
  have hZ := prodPhi_pos (by omega : 1 ≤ m + 1) u
  have hp_bot_top : Tendsto p atTop (𝓝 0) ∧ Tendsto p atBot (𝓝 0) := by
    have h1 : Tendsto (fun v ↦ (C₀ / prodPhi (m + 1) u) * Real.exp (-v / 2)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.atBot_div_const two_pos)).const_mul (C₀ / prodPhi (m + 1) u)
    have h2 : Tendsto (fun v ↦ (C₀ * Real.exp (-u) / prodPhi (m + 1) u) * Real.exp (v / 2))
        atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const two_pos)).const_mul
        (C₀ * Real.exp (-u) / prodPhi (m + 1) u)
    refine ⟨squeeze_zero (fun v ↦ div_nonneg (mul_nonneg (prodPhi_pos hm v).le
      (Real.exp_pos _).le) hZ.le) (fun v ↦ ?_) h1,
      squeeze_zero (fun v ↦ div_nonneg (mul_nonneg (prodPhi_pos hm v).le
        (Real.exp_pos _).le) hZ.le) (fun v ↦ ?_) h2⟩
    · dsimp [p]; refine (div_le_div_of_nonneg_right (mul_le_mul ((le_abs_self _).trans (hbd₀ v))
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le))
        (Real.exp_pos (-Real.exp (u - v))).le (by positivity)) hZ.le).trans_eq (by ring)
    · dsimp [p]
      have hke : Real.exp (-Real.exp (u - v)) ≤ Real.exp (-(u - v)) :=
        Real.exp_le_exp.mpr (neg_le_neg (by linarith [Real.add_one_le_exp (u - v)]))
      refine (div_le_div_of_nonneg_right (mul_le_mul ((le_abs_self _).trans (hbd₀ v)) hke
        (Real.exp_pos (-Real.exp (u - v))).le (by positivity)) hZ.le).trans_eq ?_
      rw [mul_assoc C₀, ← Real.exp_add, show -v / 2 + -(u - v) = -u + v / 2 by ring,
        Real.exp_add]; ring
  have hint_dL : Integrable (fun v ↦ deriv (prodLog m) v * p v) := by
    have hcd_L1 : ContDiff ℝ 1 (deriv (prodLog m)) :=
      (contDiff_succ_iff_deriv.mp (prodLog_contDiff hm : ContDiff ℝ (1 + 1) (prodLog m))).2.2
    refine ((integrable_exp_neg_half_mul_pow_ker u 0).const_mul (C₁ / prodPhi (m + 1) u)).mono'
      (hcd_L1.continuous.mul
        (hcd_m.continuous.mul (by fun_prop) |>.div_const _)).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ ?_)
    have heq : deriv (prodLog m) v * p v =
        (-deriv (prodPhi m) v) * Real.exp (-Real.exp (u - v)) / prodPhi (m + 1) u := by
      dsimp [p]; rw [deriv_prodPhi_eq_neg_mul hm v]; ring
    rw [heq, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
      abs_of_pos (Real.exp_pos _), abs_of_pos hZ]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hbd₁ v)
      (Real.exp_pos (-Real.exp (u - v))).le) hZ.le).trans_eq ?_
    simp only [pow_zero, mul_one]; ring
  refine ⟨hint_dL, ?_⟩
  have hsucc := deriv2_prodLog_succ_eq_sub_exp hm u
  have hp_deriv : ∀ v, HasDerivAt p ((Real.exp (u - v) - deriv (prodLog m) v) * p v) v :=
    fun v ↦ by
      have hd1 : HasDerivAt (prodPhi m) (-deriv (prodLog m) v * prodPhi m v) v := by
        rw [← deriv_prodPhi_eq_neg_mul hm v]
        exact (hcd_m.differentiable (by decide) v).hasDerivAt
      have hd2 : HasDerivAt (fun t ↦ Real.exp (-Real.exp (u - t)))
          (Real.exp (u - v) * Real.exp (-Real.exp (u - v))) v := by
        refine ((((hasDerivAt_const v u).sub (hasDerivAt_id v)).exp).neg.exp).congr_deriv ?_
        dsimp; ring
      refine ((hd1.mul hd2).div_const (prodPhi (m + 1) u)).congr_deriv ?_
      dsimp [p]; ring
  have hint_diff : Integrable (fun v ↦ (Real.exp (u - v) - deriv (prodLog m) v) * p v) :=
    (hsucc.2.2.1.sub hint_dL).congr (Eventually.of_forall fun _ ↦ by dsimp; ring)
  have h0 := integral_of_hasDerivAt_of_tendsto hp_deriv hint_diff hp_bot_top.2 hp_bot_top.1
  rw [sub_self, show (fun v ↦ (Real.exp (u - v) - deriv (prodLog m) v) * p v) =
    fun v ↦ Real.exp (u - v) * p v - deriv (prodLog m) v * p v from funext fun _ ↦ by ring,
    integral_sub hsucc.2.2.1 hint_dL] at h0
  linarith [hsucc.2.2.2.2.1]

/-- Inductive step for the bounded first-derivative error
`deriv (prodLog (m + 1)) u - exp (u / (m + 1)) = O(1)` as `u → +∞`. -/
theorem deriv_prodLog_succ_isBigO_step {m : ℕ} (hm : 1 ≤ m)
    (ih₁ : Tendsto (fun u : ℝ ↦ prodLog m u - (m : ℝ) * Real.exp (u / (m : ℝ)) -
      ((m : ℝ) - 1) / (2 * (m : ℝ)) * u) atTop (𝓝 (prodLogAsympConst m)))
    (ih₂ : (fun u : ℝ ↦ deriv (prodLog m) u - Real.exp (u / (m : ℝ))) =O[atTop] fun _ ↦ (1 : ℝ))
    (hI_lim : Tendsto (fun u : ℝ ↦
      Real.exp (((m + 1 : ℕ) : ℝ) * Real.exp (u / ((m + 1 : ℕ) : ℝ)) +
        (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) * u) * prodPhi (m + 1) u)
      atTop (𝓝 (Real.exp (-prodLogAsympConst m) *
        Real.sqrt (2 * Real.pi * (m : ℝ) / ((m + 1 : ℕ) : ℝ))))) :
    (fun u : ℝ ↦ deriv (prodLog (m + 1)) u - Real.exp (u / ((m + 1 : ℕ) : ℝ)))
      =O[atTop] fun _ ↦ (1 : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨V_err, hV_err⟩ := eventually_atTop.mp (ih₁.eventually
    (Metric.closedBall_mem_nhds (prodLogAsympConst m) zero_lt_one))
  obtain ⟨M₁, hM₁, hV_d1⟩ := ih₂.exists_pos
  obtain ⟨V_d1, hV_d1⟩ := eventually_atTop.mp hV_d1.bound
  let V₀ : ℝ := max V_err (max V_d1 0)
  have hV0_err : ∀ v ≥ V₀, |prodLog m v - (m : ℝ) * Real.exp (v / (m : ℝ)) -
      ((m : ℝ) - 1) / (2 * (m : ℝ)) * v - prodLogAsympConst m| ≤ 1 := fun v hv ↦ by
    have h := hV_err v ((le_max_left _ _).trans hv)
    rwa [Real.dist_eq] at h
  have hV0_d1 : ∀ v ≥ V₀, |deriv (prodLog m) v - Real.exp (v / (m : ℝ))| ≤ M₁ := fun v hv ↦ by
    simpa using hV_d1 v (((le_max_left V_d1 0).trans (le_max_right _ _)).trans hv)
  obtain ⟨hcd_m, ⟨C₀, hC₀, hbd₀⟩, ⟨C₁, hC₁, hbd₁⟩, _⟩ := prodPhi_contDiff_and_bounds hm
  let R : ℝ → ℝ := fun u ↦ Real.exp (u / ((m + 1 : ℕ) : ℝ))
  let r : ℝ → ℝ := fun u ↦ Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))
  let v₀ : ℝ → ℝ := fun u ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ) * u
  let scale : ℝ → ℝ := fun u ↦
    Real.exp (((m + 1 : ℕ) : ℝ) * R u + (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) * u)
  let L_const : ℝ := Real.exp (-prodLogAsympConst m) *
    Real.sqrt (2 * Real.pi * (m : ℝ) / ((m + 1 : ℕ) : ℝ))
  have hL_pos : 0 < L_const := by positivity
  let p : ℝ → ℝ → ℝ := fun u v ↦ prodPhi m v * Real.exp (-Real.exp (u - v)) / prodPhi (m + 1) u
  have hI_half : ∀ᶠ u in atTop, L_const / 2 ≤ scale u * prodPhi (m + 1) u :=
    hI_lim.eventually (eventually_ge_nhds (by linarith : L_const / 2 < L_const))
  have hinv_Z : ∀ᶠ u in atTop, (prodPhi (m + 1) u)⁻¹ ≤ (2 / L_const) * scale u :=
    hI_half.mono fun u hu ↦ by
      have h1 : prodPhi (m + 1) u = (scale u * prodPhi (m + 1) u) / scale u := by
        rw [mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
      rw [h1, inv_div]
      exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hu).trans_eq (by ring)
  have hint_diff_p : ∀ u, Integrable (fun v ↦
      (deriv (prodLog m) v - Real.exp (v / (m : ℝ))) * p u v) := fun u ↦ by
    have hZ := prodPhi_pos (by omega : 1 ≤ m + 1) u
    have hcd_L1 : ContDiff ℝ 1 (deriv (prodLog m)) :=
      (contDiff_succ_iff_deriv.mp (prodLog_contDiff hm : ContDiff ℝ (1 + 1) (prodLog m))).2.2
    have hcont : Continuous fun v ↦ (deriv (prodLog m) v - Real.exp (v / (m : ℝ))) * p u v :=
      (hcd_L1.continuous.sub (by fun_prop)).mul
        (hcd_m.continuous.mul (by fun_prop) |>.div_const _)
    have hk0 : Integrable (fun v ↦ Real.exp (-v / 2) * Real.exp (-Real.exp (u - v))) :=
      (integrable_exp_neg_half_mul_pow_ker u 0).congr
        (Eventually.of_forall fun _ ↦ by simp only [pow_zero, mul_one])
    have hsupp : Integrable (fun v ↦ M₁ * p u v +
        ((C₁ + Real.exp (V₀ / (m : ℝ)) * C₀) / prodPhi (m + 1) u) *
          (Real.exp (-v / 2) * Real.exp (-Real.exp (u - v)))) :=
      ((deriv2_prodLog_succ_eq_sub_exp hm u).1.const_mul M₁).add (hk0.const_mul _)
    refine hsupp.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs]; rcases le_or_gt V₀ v with hv | hv
    · have h1 : |(deriv (prodLog m) v - Real.exp (v / (m : ℝ))) * p u v| ≤ M₁ * p u v := by
        have hp_nn : 0 ≤ p u v := div_nonneg (mul_nonneg (prodPhi_pos hm v).le
          (Real.exp_pos _).le) hZ.le
        rw [abs_mul, abs_of_nonneg hp_nn]
        exact mul_le_mul_of_nonneg_right (hV0_d1 v hv) hp_nn
      exact h1.trans (le_add_of_nonneg_right (by positivity))
    · have heq : (deriv (prodLog m) v - Real.exp (v / (m : ℝ))) * p u v =
          (-deriv (prodPhi m) v - Real.exp (v / (m : ℝ)) * prodPhi m v) *
            Real.exp (-Real.exp (u - v)) / prodPhi (m + 1) u := by
        dsimp [p]; rw [deriv_prodPhi_eq_neg_mul hm v]; ring
      rw [heq, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hZ]
      have h1 : |-deriv (prodPhi m) v - Real.exp (v / (m : ℝ)) * prodPhi m v| ≤
          (C₁ + Real.exp (V₀ / (m : ℝ)) * C₀) * Real.exp (-v / 2) := by
        have hv_le := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hv.le hm_pos.le)
        calc |-deriv (prodPhi m) v - Real.exp (v / (m : ℝ)) * prodPhi m v|
            ≤ |deriv (prodPhi m) v| + Real.exp (v / (m : ℝ)) * |prodPhi m v| := by
              simpa [abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)] using
                abs_sub (-deriv (prodPhi m) v) (Real.exp (v / (m : ℝ)) * prodPhi m v)
          _ ≤ C₁ * Real.exp (-v / 2) + Real.exp (V₀ / (m : ℝ)) * (C₀ * Real.exp (-v / 2)) :=
              add_le_add (hbd₁ v) (mul_le_mul hv_le (hbd₀ v) (abs_nonneg _) (Real.exp_pos _).le)
          _ = _ := by ring
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
        hZ.le).trans_eq (by ring) |>.trans (le_add_of_nonneg_left (mul_nonneg hM₁.le
          (div_nonneg (mul_nonneg (prodPhi_pos hm v).le (Real.exp_pos _).le) hZ.le)))
  have hint_sad_p : ∀ u, Integrable (fun v ↦ ((m : ℝ) * Real.exp (v / (m : ℝ)) +
      Real.exp (u - v) - ((m + 1 : ℕ) : ℝ) * R u) * p u v) := fun u ↦ by
    have hsucc := deriv2_prodLog_succ_eq_sub_exp hm u
    have h_exp_p : Integrable (fun v ↦ Real.exp (v / (m : ℝ)) * p u v) :=
      (((deriv_prodLog_succ_eq_integral hm u).1).sub (hint_diff_p u)).congr
        (Eventually.of_forall fun _ ↦ by dsimp; ring)
    exact (((h_exp_p.const_mul (m : ℝ)).add hsucc.2.2.1).sub
      (hsucc.1.const_mul (((m + 1 : ℕ) : ℝ) * R u))).congr
      (Eventually.of_forall fun _ ↦ by dsimp; ring)
  have hdecomp : ∀ u, deriv (prodLog (m + 1)) u - R u =
      (m : ℝ) / ((m + 1 : ℕ) : ℝ) *
        (∫ v, (deriv (prodLog m) v - Real.exp (v / (m : ℝ))) * p u v) +
      1 / ((m + 1 : ℕ) : ℝ) *
        ∫ v, ((m : ℝ) * Real.exp (v / (m : ℝ)) + Real.exp (u - v) -
          ((m + 1 : ℕ) : ℝ) * R u) * p u v := fun u ↦ by
    have hint_dL : Integrable (fun v ↦ deriv (prodLog m) v * p u v) :=
      (deriv_prodLog_succ_eq_integral hm u).1
    have hd_eq : deriv (prodLog (m + 1)) u = ∫ v : ℝ, deriv (prodLog m) v * p u v :=
      (deriv_prodLog_succ_eq_integral hm u).2
    have hsucc := deriv2_prodLog_succ_eq_sub_exp hm u
    have h_sum1 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) = 1 := by
      field_simp [hm1_pos.ne']; push_cast; ring
    have h1 : deriv (prodLog (m + 1)) u - R u =
        (m : ℝ) / ((m + 1 : ℕ) : ℝ) * (∫ v, deriv (prodLog m) v * p u v) +
        1 / ((m + 1 : ℕ) : ℝ) * (∫ v, Real.exp (u - v) * p u v) -
        (∫ v, R u * p u v) := by
      rw [← hd_eq, ← hsucc.2.2.2.2.1, ← add_mul, h_sum1, one_mul,
        integral_const_mul, hsucc.2.1, mul_one]
    have hi1 : Integrable (fun v ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ) * (deriv (prodLog m) v * p u v)) :=
      hint_dL.const_mul _
    have hi2 : Integrable (fun v ↦ 1 / ((m + 1 : ℕ) : ℝ) * (Real.exp (u - v) * p u v)) :=
      (hsucc.2.2.1 : Integrable (fun v ↦ Real.exp (u - v) * p u v)).const_mul _
    have hi3 : Integrable (fun v ↦ R u * p u v) := (hsucc.1 : Integrable (p u)).const_mul _
    have hi12 : Integrable (fun v ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ) * (deriv (prodLog m) v * p u v) +
        1 / ((m + 1 : ℕ) : ℝ) * (Real.exp (u - v) * p u v)) := hi1.add hi2
    have hLHS : ∫ v, ((m : ℝ) / ((m + 1 : ℕ) : ℝ) * (deriv (prodLog m) v * p u v) +
          1 / ((m + 1 : ℕ) : ℝ) * (Real.exp (u - v) * p u v) - R u * p u v) =
        (m : ℝ) / ((m + 1 : ℕ) : ℝ) * (∫ v, deriv (prodLog m) v * p u v) +
        1 / ((m + 1 : ℕ) : ℝ) * (∫ v, Real.exp (u - v) * p u v) -
        (∫ v, R u * p u v) := by
      rw [integral_sub hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    have hi4 : Integrable (fun v ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ) *
        ((deriv (prodLog m) v - Real.exp (v / (m : ℝ))) * p u v)) :=
      (hint_diff_p u).const_mul _
    have hi5 : Integrable (fun v ↦ 1 / ((m + 1 : ℕ) : ℝ) *
        (((m : ℝ) * Real.exp (v / (m : ℝ)) + Real.exp (u - v) -
          ((m + 1 : ℕ) : ℝ) * R u) * p u v)) :=
      (hint_sad_p u).const_mul _
    have hRHS : ∫ v, ((m : ℝ) / ((m + 1 : ℕ) : ℝ) *
            ((deriv (prodLog m) v - Real.exp (v / (m : ℝ))) * p u v) +
          1 / ((m + 1 : ℕ) : ℝ) *
            (((m : ℝ) * Real.exp (v / (m : ℝ)) + Real.exp (u - v) -
              ((m + 1 : ℕ) : ℝ) * R u) * p u v)) =
        (m : ℝ) / ((m + 1 : ℕ) : ℝ) *
          (∫ v, (deriv (prodLog m) v - Real.exp (v / (m : ℝ))) * p u v) +
        1 / ((m + 1 : ℕ) : ℝ) *
          ∫ v, ((m : ℝ) * Real.exp (v / (m : ℝ)) + Real.exp (u - v) -
            ((m + 1 : ℕ) : ℝ) * R u) * p u v := by
      rw [integral_add hi4 hi5, integral_const_mul, integral_const_mul]
    rw [h1, ← hLHS, ← hRHS]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only; field_simp [hm1_pos.ne']; push_cast; ring
  have hterm1_bd : ∀ᶠ u in atTop,
      |∫ v, (deriv (prodLog m) v - Real.exp (v / (m : ℝ))) * p u v| ≤ M₁ + 1 := by
    have ht0 : Tendsto (fun u ↦ (2 / L_const * (C₁ + Real.exp (V₀ / (m : ℝ)) * C₀)) *
        (scale u * ∫ v in Iic V₀, Real.exp (-v / 2) * Real.exp (u - v) ^ 0 *
          Real.exp (-Real.exp (u - v)))) atTop (𝓝 0) := by
      simpa [scale, R, mul_zero] using (tendsto_Iic_tail_zero hm V₀ 0 0).const_mul
        (2 / L_const * (C₁ + Real.exp (V₀ / (m : ℝ)) * C₀))
    filter_upwards [hinv_Z, ht0.eventually (eventually_le_nhds zero_lt_one)] with u huZ hut
    rw [← integral_add_compl (s := Iic V₀) measurableSet_Iic (hint_diff_p u), compl_Iic]
    have hIoi : |∫ v in Ioi V₀, (deriv (prodLog m) v - Real.exp (v / (m : ℝ))) * p u v| ≤ M₁ := by
      have h1 := abs_integral_le_integral_abs (f := fun v ↦
        (deriv (prodLog m) v - Real.exp (v / (m : ℝ))) * p u v) (μ := volume.restrict (Ioi V₀))
      have h2 : ∫ v in Ioi V₀, |(deriv (prodLog m) v - Real.exp (v / (m : ℝ))) * p u v| ≤
          ∫ v in Ioi V₀, M₁ * p u v := by
        refine setIntegral_mono_on (hint_diff_p u).integrableOn.abs
          ((deriv2_prodLog_succ_eq_sub_exp hm u).1.integrableOn.const_mul M₁) measurableSet_Ioi
          fun v (hv : V₀ < v) ↦ ?_
        have hp_nn : 0 ≤ p u v := div_nonneg (mul_nonneg (prodPhi_pos hm v).le
          (Real.exp_pos _).le) (prodPhi_pos (by omega) u).le
        rw [abs_mul, abs_of_nonneg hp_nn]
        exact mul_le_mul_of_nonneg_right (hV0_d1 v hv.le) hp_nn
      have h3 : ∫ v in Ioi V₀, M₁ * p u v ≤ ∫ v, M₁ * p u v :=
        setIntegral_le_integral ((deriv2_prodLog_succ_eq_sub_exp hm u).1.const_mul M₁)
          (Eventually.of_forall fun v ↦ mul_nonneg hM₁.le (div_nonneg (mul_nonneg
            (prodPhi_pos hm v).le (Real.exp_pos _).le) (prodPhi_pos (by omega) u).le))
      have hp1 : ∫ v, p u v = 1 := (deriv2_prodLog_succ_eq_sub_exp hm u).2.1
      have hp_eq : ∫ v, M₁ * p u v = M₁ := by rw [integral_const_mul, hp1, mul_one]
      exact h1.trans (h2.trans (h3.trans_eq hp_eq))
    have hIic : |∫ v in Iic V₀, (deriv (prodLog m) v - Real.exp (v / (m : ℝ))) * p u v| ≤ 1 := by
      have h1 := abs_integral_le_integral_abs (f := fun v ↦
        (deriv (prodLog m) v - Real.exp (v / (m : ℝ))) * p u v) (μ := volume.restrict (Iic V₀))
      have h2 : ∫ v in Iic V₀, |(deriv (prodLog m) v - Real.exp (v / (m : ℝ))) * p u v| ≤
          (2 / L_const * (C₁ + Real.exp (V₀ / (m : ℝ)) * C₀)) * (scale u *
            ∫ v in Iic V₀, Real.exp (-v / 2) * Real.exp (u - v) ^ 0 *
              Real.exp (-Real.exp (u - v))) := by
        rw [← mul_assoc, ← integral_const_mul]
        refine setIntegral_mono_on (hint_diff_p u).integrableOn.abs
          ((integrable_exp_neg_half_mul_pow_ker u 0).integrableOn.const_mul _)
          measurableSet_Iic fun v (hv : v ≤ V₀) ↦ ?_
        have hZ := prodPhi_pos (by omega : 1 ≤ m + 1) u
        have heq : (deriv (prodLog m) v - Real.exp (v / (m : ℝ))) * p u v =
            (-deriv (prodPhi m) v - Real.exp (v / (m : ℝ)) * prodPhi m v) *
              Real.exp (-Real.exp (u - v)) * (prodPhi (m + 1) u)⁻¹ := by
          dsimp [p]; rw [deriv_prodPhi_eq_neg_mul hm v, div_eq_mul_inv]; ring
        rw [heq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr hZ)]
        have hv_le := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hv hm_pos.le)
        have h1' : |-deriv (prodPhi m) v - Real.exp (v / (m : ℝ)) * prodPhi m v| ≤
            (C₁ + Real.exp (V₀ / (m : ℝ)) * C₀) * Real.exp (-v / 2) := by
          calc |-deriv (prodPhi m) v - Real.exp (v / (m : ℝ)) * prodPhi m v|
              ≤ |deriv (prodPhi m) v| + Real.exp (v / (m : ℝ)) * |prodPhi m v| := by
                simpa [abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)] using
                  abs_sub (-deriv (prodPhi m) v) (Real.exp (v / (m : ℝ)) * prodPhi m v)
            _ ≤ C₁ * Real.exp (-v / 2) + Real.exp (V₀ / (m : ℝ)) * (C₀ * Real.exp (-v / 2)) :=
                add_le_add (hbd₁ v) (mul_le_mul hv_le (hbd₀ v) (abs_nonneg _) (Real.exp_pos _).le)
            _ = _ := by ring
        have hm1 := mul_le_mul h1' huZ (inv_pos.mpr hZ).le (by positivity)
        calc |-deriv (prodPhi m) v - Real.exp (v / (m : ℝ)) * prodPhi m v| *
              Real.exp (-Real.exp (u - v)) * (prodPhi (m + 1) u)⁻¹
            = |-deriv (prodPhi m) v - Real.exp (v / (m : ℝ)) * prodPhi m v| *
                (prodPhi (m + 1) u)⁻¹ * Real.exp (-Real.exp (u - v)) := by ring
          _ ≤ ((C₁ + Real.exp (V₀ / (m : ℝ)) * C₀) * Real.exp (-v / 2) *
                (2 / L_const * scale u)) * Real.exp (-Real.exp (u - v)) :=
              mul_le_mul_of_nonneg_right hm1 (Real.exp_pos _).le
          _ = _ := by simp only [pow_zero, mul_one]; ring
      exact h1.trans (h2.trans hut)
    exact (abs_add_le _ _).trans ((add_le_add hIic hIoi).trans_eq (add_comm 1 _))
  let K_sad : ℝ := (2 / L_const) * Real.exp (-prodLogAsympConst m + 1) * 2 * Real.exp (1 / 2)
  let C_sad : ℝ := K_sad * ∫ s : ℝ, Real.exp (-s ^ 2 / (8 * (m : ℝ)))
  have hterm2_bd : ∀ᶠ u in atTop,
      |∫ v, ((m : ℝ) * Real.exp (v / (m : ℝ)) + Real.exp (u - v) -
        ((m + 1 : ℕ) : ℝ) * R u) * p u v| ≤ C_sad + 1 := by
    have ht0 : Tendsto (fun u ↦ (2 / L_const * C₀) *
        ((m : ℝ) * Real.exp (V₀ / (m : ℝ)) * (scale u * ∫ v in Iic V₀,
          Real.exp (-v / 2) * Real.exp (u - v) ^ 0 * Real.exp (-Real.exp (u - v))) +
          ((m + 1 : ℕ) : ℝ) * (R u * scale u * ∫ v in Iic V₀, Real.exp (-v / 2) *
            Real.exp (u - v) ^ 0 * Real.exp (-Real.exp (u - v))) +
          scale u * ∫ v in Iic V₀, Real.exp (-v / 2) * Real.exp (u - v) ^ 1 *
            Real.exp (-Real.exp (u - v)))) atTop (𝓝 0) := by
      have t00 := (tendsto_Iic_tail_zero hm V₀ 0 0).const_mul ((m : ℝ) * Real.exp (V₀ / (m : ℝ)))
      have t10 := (tendsto_Iic_tail_zero hm V₀ 1 0).const_mul ((m + 1 : ℕ) : ℝ)
      have t01 := tendsto_Iic_tail_zero hm V₀ 0 1
      simpa [R, scale, one_mul, mul_assoc] using
        ((t00.add t10).add t01).const_mul (2 / L_const * C₀)
    filter_upwards [eventually_ge_atTop (0 : ℝ), hinv_Z,
      ht0.eventually (eventually_le_nhds zero_lt_one)] with u hu0 huZ hut
    rw [← integral_add_compl (s := Iic V₀) measurableSet_Iic (hint_sad_p u), compl_Iic]
    have hIic : |∫ v in Iic V₀, ((m : ℝ) * Real.exp (v / (m : ℝ)) + Real.exp (u - v) -
        ((m + 1 : ℕ) : ℝ) * R u) * p u v| ≤ 1 := by
      have h1 := abs_integral_le_integral_abs (f := fun v ↦
        ((m : ℝ) * Real.exp (v / (m : ℝ)) + Real.exp (u - v) -
          ((m + 1 : ℕ) : ℝ) * R u) * p u v) (μ := volume.restrict (Iic V₀))
      have hi0 := (integrable_exp_neg_half_mul_pow_ker u 0).integrableOn (s := Iic V₀)
      have hi1 := (integrable_exp_neg_half_mul_pow_ker u 1).integrableOn (s := Iic V₀)
      have hi01 : IntegrableOn (fun v ↦ (m : ℝ) * Real.exp (V₀ / (m : ℝ)) * (scale u *
          (Real.exp (-v / 2) * Real.exp (u - v) ^ 0 * Real.exp (-Real.exp (u - v)))))
          (Iic V₀) := (hi0.const_mul _).const_mul _
      have hi02 : IntegrableOn (fun v ↦ ((m + 1 : ℕ) : ℝ) * (R u * scale u *
          (Real.exp (-v / 2) * Real.exp (u - v) ^ 0 * Real.exp (-Real.exp (u - v)))))
          (Iic V₀) := (hi0.const_mul _).const_mul _
      have hi11 : IntegrableOn (fun v ↦ scale u *
          (Real.exp (-v / 2) * Real.exp (u - v) ^ 1 * Real.exp (-Real.exp (u - v))))
          (Iic V₀) := hi1.const_mul _
      have hi012 : IntegrableOn (fun v ↦
          (m : ℝ) * Real.exp (V₀ / (m : ℝ)) * (scale u *
            (Real.exp (-v / 2) * Real.exp (u - v) ^ 0 * Real.exp (-Real.exp (u - v)))) +
          ((m + 1 : ℕ) : ℝ) * (R u * scale u *
            (Real.exp (-v / 2) * Real.exp (u - v) ^ 0 * Real.exp (-Real.exp (u - v)))))
          (Iic V₀) := hi01.add hi02
      have h2 : ∫ v in Iic V₀, |((m : ℝ) * Real.exp (v / (m : ℝ)) + Real.exp (u - v) -
          ((m + 1 : ℕ) : ℝ) * R u) * p u v| ≤
          (2 / L_const * C₀) * ((m : ℝ) * Real.exp (V₀ / (m : ℝ)) * (scale u * ∫ v in Iic V₀,
            Real.exp (-v / 2) * Real.exp (u - v) ^ 0 * Real.exp (-Real.exp (u - v))) +
            ((m + 1 : ℕ) : ℝ) * (R u * scale u * ∫ v in Iic V₀, Real.exp (-v / 2) *
              Real.exp (u - v) ^ 0 * Real.exp (-Real.exp (u - v))) +
            scale u * ∫ v in Iic V₀, Real.exp (-v / 2) * Real.exp (u - v) ^ 1 *
              Real.exp (-Real.exp (u - v))) := by
        simp_rw [← integral_const_mul]
        rw [← integral_add hi01 hi02, ← integral_add hi012 hi11, ← integral_const_mul]
        refine setIntegral_mono_on (hint_sad_p u).integrableOn.abs
          ((hi012.add hi11).const_mul _) measurableSet_Iic fun v (hv : v ≤ V₀) ↦ ?_
        have hZ := prodPhi_pos (by omega : 1 ≤ m + 1) u
        have hv_le := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hv hm_pos.le)
        have hp_bd : |p u v| ≤ 2 / L_const * C₀ * scale u * Real.exp (-v / 2) *
            Real.exp (-Real.exp (u - v)) := by
          dsimp [p]; rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hZ,
            div_eq_mul_inv]
          have h1' := mul_le_mul
            (mul_le_mul_of_nonneg_right (hbd₀ v) (Real.exp_pos (-Real.exp (u - v))).le)
            huZ (inv_pos.mpr hZ).le (by positivity)
          exact h1'.trans_eq (by ring)
        have hco_bd : |(m : ℝ) * Real.exp (v / (m : ℝ)) + Real.exp (u - v) -
            ((m + 1 : ℕ) : ℝ) * R u| ≤ (m : ℝ) * Real.exp (V₀ / (m : ℝ)) +
            ((m + 1 : ℕ) : ℝ) * R u + Real.exp (u - v) := by
          have ha := (abs_sub ((m : ℝ) * Real.exp (v / (m : ℝ)) + Real.exp (u - v))
            (((m + 1 : ℕ) : ℝ) * R u)).trans (add_le_add (abs_add_le _ _) le_rfl)
          dsimp only [R] at ha
          rw [abs_mul, abs_of_pos hm_pos, abs_of_pos (Real.exp_pos _),
            abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hm1_pos,
            abs_of_pos (Real.exp_pos _)] at ha
          linarith [mul_le_mul_of_nonneg_left hv_le hm_pos.le]
        rw [abs_mul]
        refine (mul_le_mul hco_bd hp_bd (abs_nonneg _) (by positivity)).trans_eq ?_
        simp only [pow_zero, mul_one, pow_one]; ring
      exact h1.trans (h2.trans hut)
    have hIoi : |∫ v in Ioi V₀, ((m : ℝ) * Real.exp (v / (m : ℝ)) + Real.exp (u - v) -
        ((m + 1 : ℕ) : ℝ) * R u) * p u v| ≤ C_sad := by
      have hnn : ∀ v, 0 ≤ ((m : ℝ) * Real.exp (v / (m : ℝ)) + Real.exp (u - v) -
          ((m + 1 : ℕ) : ℝ) * R u) * p u v := fun v ↦ by
        rw [young_prodSaddle hm u v]
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (prodSaddleF_nonneg hm _))
          (div_nonneg (mul_nonneg (prodPhi_pos hm v).le (Real.exp_pos _).le)
            (prodPhi_pos (by omega) u).le)
      rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun v _ ↦ hnn v)]
      have hch : ∫ v in Ioi V₀, ((m : ℝ) * Real.exp (v / (m : ℝ)) + Real.exp (u - v) -
          ((m + 1 : ℕ) : ℝ) * R u) * p u v = ∫ s : ℝ, if V₀ < v₀ u + s / r u then
          (prodPhi (m + 1) u)⁻¹ * ((R u * prodSaddleF m (s / r u)) * ((r u)⁻¹ *
            (prodPhi m (v₀ u + s / r u) * Real.exp (-Real.exp (u - (v₀ u + s / r u))))))
          else 0 := by
        rw [integral_Ioi_change_var _ V₀ (v₀ u) (Real.exp_pos (u / (2 * ((m + 1 : ℕ) : ℝ))))]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only [r]
        by_cases hs : V₀ < v₀ u + s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))
        · simp only [hs, ↓reduceIte]
          rw [young_prodSaddle hm u _]
          have hsub : v₀ u + s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ))) -
              (m : ℝ) / ((m + 1 : ℕ) : ℝ) * u = s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ))) := by
            dsimp [v₀]; ring
          rw [hsub]; dsimp only [p, R, r]; rw [div_eq_mul_inv]; ring
        · simp only [hs, ↓reduceIte]
      rw [hch]
      have hg_sad_int : Integrable (fun s : ℝ ↦ K_sad * Real.exp (-s ^ 2 / (8 * (m : ℝ)))) :=
        ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (8 * (m : ℝ)))).const_mul
          K_sad).congr (Eventually.of_forall fun s ↦ by
            dsimp only; congr 1; congr 1; ring)
      refine (integral_mono_of_nonneg (Eventually.of_forall fun s ↦ ?_) hg_sad_int
        (Eventually.of_forall fun s ↦ ?_)).trans_eq (integral_const_mul _ _)
      · by_cases hs : V₀ < v₀ u + s / r u
        · simp only [hs, ↓reduceIte]
          exact mul_nonneg (inv_nonneg.mpr (prodPhi_pos (by omega) u).le)
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (prodSaddleF_nonneg hm _))
              (mul_nonneg (inv_nonneg.mpr (Real.exp_pos _).le)
                (mul_nonneg (prodPhi_pos hm _).le (Real.exp_pos _).le)))
        · simp only [hs, ↓reduceIte]; exact le_rfl
      · by_cases hs : V₀ < v₀ u + s / r u
        · simp only [hs, ↓reduceIte]
          have hsc := prodPhi_mul_scale_eq hm u s
          have h1 := mul_le_mul_of_nonneg_right huZ (mul_nonneg
            (mul_nonneg (Real.exp_pos (u / ((m + 1 : ℕ) : ℝ))).le
              (prodSaddleF_nonneg hm (s / r u)))
            (mul_nonneg (inv_nonneg.mpr (Real.exp_pos (u / (2 * ((m + 1 : ℕ) : ℝ)))).le)
              (mul_nonneg (prodPhi_pos hm (v₀ u + s / r u)).le
                (Real.exp_pos (-Real.exp (u - (v₀ u + s / r u)))).le)))
          have h2 : 2 / L_const * scale u * (R u * prodSaddleF m (s / r u) * ((r u)⁻¹ *
              (prodPhi m (v₀ u + s / r u) * Real.exp (-Real.exp (u - (v₀ u + s / r u)))))) =
              2 / L_const * Real.exp (-(prodLog m (v₀ u + s / r u) - (m : ℝ) * Real.exp
                ((v₀ u + s / r u) / (m : ℝ)) - ((m : ℝ) - 1) / (2 * (m : ℝ)) *
                (v₀ u + s / r u))) * (R u * prodSaddleF m (s / r u) *
                Real.exp (-(1 / 2) * R u * prodSaddleF m (s / r u))) *
                Real.exp (-(1 / 2) * R u * prodSaddleF m (s / r u) -
                  ((m : ℝ) - 1) / (2 * (m : ℝ)) * (s / r u)) := by
            calc 2 / L_const * scale u * (R u * prodSaddleF m (s / r u) * ((r u)⁻¹ *
                  (prodPhi m (v₀ u + s / r u) * Real.exp (-Real.exp (u - (v₀ u + s / r u))))))
                = 2 / L_const * (R u * prodSaddleF m (s / r u)) * (scale u * ((r u)⁻¹ *
                    (prodPhi m (v₀ u + s / r u) *
                      Real.exp (-Real.exp (u - (v₀ u + s / r u)))))) := by ring
              _ = _ := by
                rw [hsc, show -R u * prodSaddleF m (s / r u) -
                  ((m : ℝ) - 1) / (2 * (m : ℝ)) * (s / r u) =
                  -(1 / 2) * R u * prodSaddleF m (s / r u) + (-(1 / 2) * R u *
                    prodSaddleF m (s / r u) - ((m : ℝ) - 1) / (2 * (m : ℝ)) * (s / r u)) by ring,
                  Real.exp_add]; ring
          have herr := Real.exp_le_exp.mpr
            (show -(prodLog m (v₀ u + s / r u) - (m : ℝ) * Real.exp ((v₀ u + s / r u) /
              (m : ℝ)) - ((m : ℝ) - 1) / (2 * (m : ℝ)) * (v₀ u + s / r u)) ≤
              -prodLogAsympConst m + 1 by linarith [(abs_le.mp (hV0_err _ hs.le)).1])
          have hte : R u * prodSaddleF m (s / r u) *
              Real.exp (-(1 / 2) * R u * prodSaddleF m (s / r u)) ≤ 2 := by
            have ht0 : 0 ≤ R u * prodSaddleF m (s / r u) :=
              mul_nonneg (Real.exp_pos _).le (prodSaddleF_nonneg hm _)
            have he := Real.add_one_le_exp (R u * prodSaddleF m (s / r u) / 2)
            have hcan : Real.exp (R u * prodSaddleF m (s / r u) / 2) *
                Real.exp (-(1 / 2) * R u * prodSaddleF m (s / r u)) = 1 := by
              rw [← Real.exp_add, show R u * prodSaddleF m (s / r u) / 2 +
                -(1 / 2) * R u * prodSaddleF m (s / r u) = 0 by ring, Real.exp_zero]
            nlinarith [Real.exp_pos (-(1 / 2) * R u * prodSaddleF m (s / r u))]
          have hsad2 := (exp_neg_saddle_mul_le hm hu0 (s := s)).2
          refine h1.trans (h2.trans_le ?_)
          have hb1 : 2 / L_const * Real.exp (-(prodLog m (v₀ u + s / r u) -
                (m : ℝ) * Real.exp ((v₀ u + s / r u) / (m : ℝ)) -
                ((m : ℝ) - 1) / (2 * (m : ℝ)) * (v₀ u + s / r u))) *
              (R u * prodSaddleF m (s / r u) *
                Real.exp (-(1 / 2) * R u * prodSaddleF m (s / r u))) ≤
              2 / L_const * Real.exp (-prodLogAsympConst m + 1) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left herr (by positivity)) hte
              (mul_nonneg (mul_nonneg (Real.exp_pos _).le (prodSaddleF_nonneg hm _))
                (Real.exp_pos _).le) (by positivity)
          exact (mul_le_mul hb1 hsad2 (Real.exp_pos _).le (by positivity)).trans_eq (by
            dsimp only [K_sad]; ring)
        · simp only [hs, ↓reduceIte]; positivity
    exact (abs_add_le _ _).trans ((add_le_add hIic hIoi).trans_eq (add_comm 1 _))
  refine isBigO_iff.mpr ⟨(m : ℝ) / ((m + 1 : ℕ) : ℝ) * (M₁ + 1) +
    1 / ((m + 1 : ℕ) : ℝ) * (C_sad + 1), ?_⟩
  filter_upwards [hterm1_bd, hterm2_bd] with u hu1 hu2
  rw [hdecomp u, Real.norm_eq_abs, norm_one, mul_one]
  have h1 : |(m : ℝ) / ((m + 1 : ℕ) : ℝ) *
      ∫ v, (deriv (prodLog m) v - Real.exp (v / (m : ℝ))) * p u v| ≤
      (m : ℝ) / ((m + 1 : ℕ) : ℝ) * (M₁ + 1) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left hu1 (by positivity)
  have h2 : |1 / ((m + 1 : ℕ) : ℝ) *
      ∫ v, ((m : ℝ) * Real.exp (v / (m : ℝ)) + Real.exp (u - v) -
        ((m + 1 : ℕ) : ℝ) * R u) * p u v| ≤
      1 / ((m + 1 : ℕ) : ℝ) * (C_sad + 1) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left hu2 (by positivity)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end Papers.arxiv_2206_08815

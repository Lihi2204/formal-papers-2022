module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "On the convergence of the
   continuous version of the Moudafi's viscosity approximation method", arXiv:2211.06948,
   https://arxiv.org/abs/2211.06948. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polynomial Weight Kernel Integrals and Asymptotic Estimates

This module isolates the elementary calculus, integral formulas, and exponential-convolution
asymptotic bounds for polynomial viscosity weights `θ(t) = K / (1 + t)^ν` used in the proof of
Theorem 4.2 of Ramzi May, *On the convergence of the continuous version of the
Moudafi's viscosity approximation method* (`arXiv:2211.06948`, staged source `main.tex` dated
September 27, 2023), using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_06948.theta_rpow_continuousOn`: continuity of `t ↦ K / (1 + t)^ν` on
  `[0, ∞)`.
- `Papers.arxiv_2211_06948.theta_rpow_hasDerivAt`: derivative formula for `t ↦ K / (1 + t)^ν`
  for `t > -1`.
- `Papers.arxiv_2211_06948.integral_theta_one_eq`: closed-form antiderivative
  `∫ s in 0..t, K / (1 + s)^1 = K * log (1 + t)` (–).
- `Papers.arxiv_2211_06948.integral_theta_rpow_ne_one_eq`: closed-form antiderivative
  `∫ s in 0..t, K / (1 + s)^ν = (K / (1 - ν)) * ((1 + t)^(1 - ν) - 1)` for `ν ≠ 1`.
- `Papers.arxiv_2211_06948.case2_rate_estimates`: `O((1 + t)^(-ν))` decay bounds for the
  damping factor and convolution kernel in the sublinear regime `0 < ν < 1`
  (–).

## Source correspondence

Anchored to `main.tex` (`arXiv:2211.06948`, September 27, 2023):

- – (Section 4, Theorem 4.2, Case 1): `integral_theta_one_eq`.
- – (Section 4, Theorem 4.2, Case 2): `integral_theta_rpow_ne_one_eq`,
  `case2_rate_estimates`.
- Elementary regularity and derivative helpers for `θ(t) = K / (1 + t)^ν`:
  `theta_rpow_continuousOn`, `theta_rpow_hasDerivAt`.
-/

public section

namespace Papers.arxiv_2211_06948

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

/-! ### Polynomial weight regularity, integrals, and kernel decay estimates -/

/-- Continuity of the polynomial weight `t ↦ K / (1 + t)^ν` on `[0, ∞)`, supporting the
integral evaluations in `main.tex` (–). -/
theorem theta_rpow_continuousOn {K ν : ℝ} :
    ContinuousOn (fun t : ℝ ↦ K / (1 + t) ^ ν) (Ici 0) := by
  refine continuousOn_const.div ?_ (fun t ht ↦ ?_)
  · exact (continuousOn_const.add continuousOn_id).rpow_const
      fun t ht ↦ Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [show 0 ≤ t from ht])
  · exact (Real.rpow_pos_of_pos (by linarith [show 0 ≤ t from ht]) ν).ne'

/-- Derivative of the polynomial weight `t ↦ K / (1 + t)^ν` at any `t > -1`, used to evaluate
`|θ'(s)|` in the kernel integrals of `main.tex`
(–). -/
theorem theta_rpow_hasDerivAt {K ν t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun r : ℝ ↦ K / (1 + r) ^ ν) (-K * ν / (1 + t) ^ (ν + 1)) t := by
  have h1t : 0 < 1 + t := by linarith
  have hbase : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 t := (hasDerivAt_id t).const_add 1
  have hrpow : HasDerivAt (fun r : ℝ ↦ (1 + r) ^ ν) (ν * (1 + t) ^ (ν - 1)) t := by
    simpa using hbase.rpow_const (p := ν) (Or.inl h1t.ne')
  have hdiv := (hasDerivAt_const t K).div hrpow (Real.rpow_pos_of_pos h1t ν).ne'
  refine hdiv.congr_deriv ?_
  have hpow_add : (1 + t) ^ (ν + 1) = (1 + t) ^ ν * (1 + t) := Real.rpow_add_one h1t.ne' ν
  have hpow_sub : (1 + t) ^ (ν - 1) * (1 + t) = (1 + t) ^ ν := by
    rw [← Real.rpow_add_one h1t.ne' (ν - 1), sub_add_cancel]
  have hne1 : (1 + t) ^ ν ≠ 0 := (Real.rpow_pos_of_pos h1t ν).ne'
  calc (0 * (1 + t) ^ ν - K * (ν * (1 + t) ^ (ν - 1))) / ((1 + t) ^ ν) ^ 2
      = (-K * ν * ((1 + t) ^ (ν - 1) * (1 + t))) /
          ((1 + t) ^ ν * ((1 + t) ^ ν * (1 + t))) := by
        field_simp [hne1, h1t.ne']
        ring
    _ = -K * ν / (1 + t) ^ (ν + 1) := by
        rw [hpow_sub, hpow_add]
        field_simp [hne1, h1t.ne']

/-- Closed-form integral `Θ(t) = ∫ s in 0..t, K / (1 + s)^1 = K * log (1 + t)` for `t ≥ 0`,
underlying the damping exponent `exp (-γ Θ(t)) = (1 + t)^(-K γ)` in
`main.tex` (–). -/
theorem integral_theta_one_eq {K t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, K / (1 + s) ^ (1 : ℝ) = K * Real.log (1 + t) := by
  have hcongr : ∫ s in (0 : ℝ)..t, K / (1 + s) ^ (1 : ℝ) = ∫ s in (0 : ℝ)..t, K / (1 + s) :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [Real.rpow_one]
  rw [hcongr]
  let F : ℝ → ℝ := fun s ↦ K * Real.log (1 + s)
  have hF_cont : ContinuousOn F (Icc 0 t) :=
    continuousOn_const.mul ((continuousOn_const.add continuousOn_id).log
      fun s hs ↦ by simp only [Pi.add_apply, id_eq]; linarith [hs.1])
  have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt F (K / (1 + s)) s := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have hd := (((hasDerivAt_id s).const_add 1).log h1s.ne').const_mul K
    refine hd.congr_deriv ?_
    simp only [id_eq]
    ring
  have hf_int : IntervalIntegrable (fun s : ℝ ↦ K / (1 + s)) volume 0 t :=
    (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun s hs ↦ by simp only [Pi.add_apply, id_eq]; linarith [hs.1])).intervalIntegrable_of_Icc ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_deriv hf_int]
  simp [F]

/-- Closed-form integral `Θ(t) = ∫ s in 0..t, K / (1 + s)^ν = (K / (1 - ν)) * ((1 + t)^(1 - ν) - 1)`
for `ν ≠ 1` and `t ≥ 0`, underlying the sublinear exponent in
`main.tex`. -/
theorem integral_theta_rpow_ne_one_eq {K ν t : ℝ} (hν : ν ≠ 1) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, K / (1 + s) ^ ν = (K / (1 - ν)) * ((1 + t) ^ (1 - ν) - 1) := by
  have h1ν : 1 - ν ≠ 0 := sub_ne_zero.mpr hν.symm
  let F : ℝ → ℝ := fun s ↦ (K / (1 - ν)) * ((1 + s) ^ (1 - ν) - 1)
  have hF_cont : ContinuousOn F (Icc 0 t) :=
    continuousOn_const.mul
      (((continuousOn_const.add continuousOn_id).rpow_const
        fun s hs ↦ Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [hs.1])).sub
        continuousOn_const)
  have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt F (K / (1 + s) ^ ν) s := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have hd_rpow : HasDerivAt (fun r : ℝ ↦ (1 + r) ^ (1 - ν))
        ((1 - ν) * (1 + s) ^ ((1 - ν) - 1)) s := by
      simpa using ((hasDerivAt_id s).const_add 1).rpow_const (p := 1 - ν) (Or.inl h1s.ne')
    refine ((hd_rpow.sub_const 1).const_mul (K / (1 - ν))).congr_deriv ?_
    have hexp_eq : (1 - ν) - 1 = -ν := by ring
    rw [hexp_eq, Real.rpow_neg h1s.le]
    field_simp [h1ν]
  have hf_int : IntervalIntegrable (fun s : ℝ ↦ K / (1 + s) ^ ν) volume 0 t :=
    (theta_rpow_continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_deriv hf_int]
  simp [F]

/-- Asymptotic decay bounds for the polynomial weight `θ₀(r) = K / (1 + r)^ν` with `0 < ν < 1`,
`K > 0`, and `γ > 0`: both the damping factor `exp (-γ Θ₀(t))` and the convolution kernel
`exp (-γ Θ₀(t)) * ∫ s in 0..t, exp (γ Θ₀(s)) * |θ₀'(s)|` are bounded by `C₂ / (1 + t)^ν` for all
`t ≥ 0`, corresponding to `main.tex` (–).
-/
theorem case2_rate_estimates {K ν γ : ℝ} (hK : 0 < K) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hγ : 0 < γ) :
    ∃ C₂ > (0 : ℝ), ∀ t ≥ (0 : ℝ),
      let θ₀ : ℝ → ℝ := fun r ↦ K / (1 + r) ^ ν
      let Θ₀ : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, θ₀ τ
      Real.exp (-(γ * Θ₀ t)) ≤ C₂ / (1 + t) ^ ν ∧
        Real.exp (-(γ * Θ₀ t)) * ∫ s in (0 : ℝ)..t, Real.exp (γ * Θ₀ s) * |deriv θ₀ s| ≤
          C₂ / (1 + t) ^ ν := by
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν1
  let κ : ℝ := γ * K / (1 - ν)
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  let h : ℝ → ℝ := fun r ↦ κ * (1 + r) ^ (1 - ν)
  have hΘ_rel : ∀ r ≥ (0 : ℝ),
      γ * (∫ τ in (0 : ℝ)..r, K / (1 + τ) ^ ν) = h r - κ := by
    intro r hr
    rw [integral_theta_rpow_ne_one_eq hν1.ne hr]
    dsimp only [h, κ]
    field_simp [h1ν.ne']
  obtain ⟨m, hm⟩ := exists_nat_ge (ν / (1 - ν))
  have hm_nu : ν ≤ (m : ℝ) * (1 - ν) := (div_le_iff₀ h1ν).mp hm
  let B_exp : ℝ := (m.factorial : ℝ) / κ ^ m
  have hB_exp_pos : 0 < B_exp := by
    dsimp only [B_exp]
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    positivity
  have hexp_neg_h_le : ∀ t ≥ (0 : ℝ), Real.exp (-h t) ≤ B_exp / (1 + t) ^ ν := by
    intro t ht
    have h1t : 1 ≤ 1 + t := by linarith
    have h1t_pos : 0 < 1 + t := by linarith
    have hy_pos : 0 < h t := by dsimp only [h]; positivity
    have hpow_le : h t ^ m / (m.factorial : ℝ) ≤ Real.exp (h t) :=
      Real.pow_div_factorial_le_exp (h t) hy_pos.le m
    have hinv_le : Real.exp (-h t) ≤ (m.factorial : ℝ) / h t ^ m := by
      rw [Real.exp_neg, div_eq_mul_inv]
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have h1 : (Real.exp (h t))⁻¹ ≤ (h t ^ m / (m.factorial : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) hpow_le
      rw [inv_div, div_eq_mul_inv] at h1
      exact h1
    have hhm_eq : h t ^ m = κ ^ m * (1 + t) ^ ((m : ℝ) * (1 - ν)) := by
      dsimp only [h]
      rw [mul_pow, ← Real.rpow_natCast ((1 + t) ^ (1 - ν)) m, ← Real.rpow_mul h1t_pos.le,
        mul_comm (1 - ν) (m : ℝ)]
    have hrpow_mono : (1 + t) ^ ν ≤ (1 + t) ^ ((m : ℝ) * (1 - ν)) :=
      Real.rpow_le_rpow_of_exponent_le h1t hm_nu
    calc Real.exp (-h t)
        ≤ (m.factorial : ℝ) / (κ ^ m * (1 + t) ^ ((m : ℝ) * (1 - ν))) := by
          rwa [hhm_eq] at hinv_le
      _ = B_exp / (1 + t) ^ ((m : ℝ) * (1 - ν)) := by
          dsimp only [B_exp]; rw [div_div]
      _ ≤ B_exp / (1 + t) ^ ν :=
          div_le_div_of_nonneg_left hB_exp_pos.le (Real.rpow_pos_of_pos h1t_pos ν) hrpow_mono
  let c₀ : ℝ := κ * (1 - ν) / 2
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  let A : ℝ := max (c₀⁻¹ ^ (1 / (1 - ν))) 0
  have hA_nn : 0 ≤ A := le_max_right _ _
  have hA_bound : ∀ s ≥ A, 1 / (1 + s) ^ (1 - ν) ≤ c₀ := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith
    have hbase_nn : 0 ≤ c₀⁻¹ ^ (1 / (1 - ν)) := Real.rpow_nonneg (inv_nonneg.mpr hc₀.le) _
    have hle1 : c₀⁻¹ ^ (1 / (1 - ν)) ≤ 1 + s := by
      linarith [le_max_left (c₀⁻¹ ^ (1 / (1 - ν))) (0 : ℝ)]
    have hrpow1 : (c₀⁻¹ ^ (1 / (1 - ν))) ^ (1 - ν) ≤ (1 + s) ^ (1 - ν) :=
      Real.rpow_le_rpow hbase_nn hle1 h1ν.le
    have hcancel : (c₀⁻¹ ^ (1 / (1 - ν))) ^ (1 - ν) = c₀⁻¹ := by
      rw [← Real.rpow_mul (inv_nonneg.mpr hc₀.le), one_div_mul_cancel h1ν.ne', Real.rpow_one]
    rw [hcancel] at hrpow1
    have h2 : ((1 + s) ^ (1 - ν))⁻¹ ≤ c₀ := by
      simpa using inv_anti₀ (inv_pos.mpr hc₀) hrpow1
    simpa only [one_div] using h2
  let G : ℝ → ℝ := fun s ↦ Real.exp (h s) / (1 + s)
  let g_int : ℝ → ℝ := fun s ↦ Real.exp (h s) / (1 + s) ^ (ν + 1)
  have hG_cont : ∀ T₀ ≥ (0 : ℝ), ContinuousOn G (Icc 0 T₀) := fun T₀ _ ↦
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
        fun s hs ↦ Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [hs.1])))).div
      (continuousOn_const.add continuousOn_id)
      (fun s hs ↦ by linarith [hs.1])
  have hg_cont : ∀ T₀ ≥ (0 : ℝ), ContinuousOn g_int (Icc 0 T₀) := fun T₀ _ ↦
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
        fun s hs ↦ Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [hs.1])))).div
      ((continuousOn_const.add continuousOn_id).rpow_const
        fun s hs ↦ Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [hs.1]))
      (fun s hs ↦ (Real.rpow_pos_of_pos (by linarith [hs.1]) _).ne')
  have hG_deriv : ∀ s > (0 : ℝ),
      HasDerivAt G (g_int s * (κ * (1 - ν) - 1 / (1 + s) ^ (1 - ν))) s := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith
    have hrpow : HasDerivAt (fun r : ℝ ↦ (1 + r) ^ (1 - ν)) ((1 - ν) * (1 + s) ^ (-ν)) s := by
      have h1 := ((hasDerivAt_id s).const_add 1).rpow_const (p := 1 - ν) (Or.inl h1s.ne')
      refine h1.congr_deriv ?_
      have hexp : (1 - ν) - 1 = -ν := by ring
      rw [hexp]
      simp only [id_eq]
      ring
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (h r))
        (Real.exp (h s) * (κ * ((1 - ν) * (1 + s) ^ (-ν)))) s := by
      refine ((Real.hasDerivAt_exp (h s)).comp s (HasDerivAt.const_mul κ hrpow)).congr_deriv ?_
      ring
    have hdiv := hexp_d.div ((hasDerivAt_id s).const_add 1) h1s.ne'
    refine hdiv.congr_deriv ?_
    dsimp only [G, g_int]
    have hpow1 : (1 + s) ^ (-ν) * (1 + s) = (1 + s) ^ (1 - ν) := by
      rw [← Real.rpow_add_one h1s.ne' (-ν), neg_add_eq_sub]
    have hpow2 : (1 + s) ^ 2 = (1 + s) ^ (ν + 1) * (1 + s) ^ (1 - ν) := by
      rw [← Real.rpow_add h1s (ν + 1) (1 - ν)]
      have hexp2 : (ν + 1) + (1 - ν) = (2 : ℝ) := by ring
      rw [hexp2, Real.rpow_two]
    have hne1 : (1 + s) ^ (ν + 1) ≠ 0 := (Real.rpow_pos_of_pos h1s _).ne'
    have hne2 : (1 + s) ^ (1 - ν) ≠ 0 := (Real.rpow_pos_of_pos h1s _).ne'
    calc (Real.exp (h s) * (κ * ((1 - ν) * (1 + s) ^ (-ν))) * (1 + s) - Real.exp (h s) * 1) /
            (1 + s) ^ 2
        = (Real.exp (h s) * κ * (1 - ν) * ((1 + s) ^ (-ν) * (1 + s)) - Real.exp (h s)) /
            ((1 + s) ^ (ν + 1) * (1 + s) ^ (1 - ν)) := by
          rw [hpow2]; ring
      _ = (Real.exp (h s) * κ * (1 - ν) * (1 + s) ^ (1 - ν) - Real.exp (h s)) /
            ((1 + s) ^ (ν + 1) * (1 + s) ^ (1 - ν)) := by rw [hpow1]
      _ = Real.exp (h s) / (1 + s) ^ (ν + 1) * (κ * (1 - ν) - 1 / (1 + s) ^ (1 - ν)) := by
          field_simp [hne1, hne2]
  let I_A : ℝ := ∫ s in (0 : ℝ)..A, g_int s
  have hI_A_nn : 0 ≤ I_A :=
    intervalIntegral.integral_nonneg hA_nn fun s hs ↦ by
      dsimp only [g_int]
      have h1s : 0 < 1 + s := by linarith [hs.1]
      positivity
  let C₂ : ℝ := max (Real.exp κ * B_exp) (K * ν * I_A * B_exp + K * ν * c₀⁻¹) + 1
  refine ⟨C₂, by positivity, fun t ht ↦ ?_⟩
  intro θ₀ Θ₀
  have h1t : 1 ≤ 1 + t := by linarith
  have h1t_pos : 0 < 1 + t := by linarith
  have hC₂_1 : Real.exp κ * B_exp ≤ C₂ := by
    dsimp only [C₂]
    linarith [le_max_left (Real.exp κ * B_exp) (K * ν * I_A * B_exp + K * ν * c₀⁻¹)]
  have hC₂_2 : K * ν * I_A * B_exp + K * ν * c₀⁻¹ ≤ C₂ := by
    dsimp only [C₂]
    linarith [le_max_right (Real.exp κ * B_exp) (K * ν * I_A * B_exp + K * ν * c₀⁻¹)]
  have hbd1 : Real.exp (-(γ * Θ₀ t)) ≤ C₂ / (1 + t) ^ ν := by
    dsimp only [Θ₀, θ₀]
    have hrel := hΘ_rel t ht
    have hneg_eq : -(γ * ∫ τ in (0 : ℝ)..t, K / (1 + τ) ^ ν) = κ + -h t := by linarith
    rw [hneg_eq, Real.exp_add]
    calc Real.exp κ * Real.exp (-h t)
        ≤ Real.exp κ * (B_exp / (1 + t) ^ ν) :=
          mul_le_mul_of_nonneg_left (hexp_neg_h_le t ht) (Real.exp_nonneg _)
      _ = (Real.exp κ * B_exp) / (1 + t) ^ ν := by ring
      _ ≤ C₂ / (1 + t) ^ ν :=
          div_le_div_of_nonneg_right hC₂_1 (Real.rpow_nonneg h1t_pos.le _)
  have hint_g_le : ∫ s in (0 : ℝ)..t, g_int s ≤ I_A + c₀⁻¹ * G t := by
    rcases le_or_gt t A with htA | hAt
    · have hii_A : IntervalIntegrable g_int volume 0 A :=
        (hg_cont A hA_nn).intervalIntegrable_of_Icc hA_nn
      have hsplit0 := intervalIntegral.integral_add_adjacent_intervals
        (hii_A.mono_set (by
          rw [uIcc_of_le ht, uIcc_of_le hA_nn]
          exact Icc_subset_Icc_right htA))
        (hii_A.mono_set (by
          rw [uIcc_of_le htA, uIcc_of_le hA_nn]
          exact Icc_subset_Icc_left ht))
      have htail_nn : 0 ≤ ∫ s in t..A, g_int s :=
        intervalIntegral.integral_nonneg htA fun s hs ↦ by
          dsimp only [g_int]
          have h1s : 0 < 1 + s := by linarith [hs.1]
          positivity
      have hGt_nn : 0 ≤ c₀⁻¹ * G t := by
        dsimp only [G]
        positivity
      dsimp only [I_A]
      linarith
    · have hii_t : IntervalIntegrable g_int volume 0 t :=
        (hg_cont t ht).intervalIntegrable_of_Icc ht
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hii_t.mono_set (by
          rw [uIcc_of_le hA_nn, uIcc_of_le ht]
          exact Icc_subset_Icc_right hAt.le))
        (hii_t.mono_set (by
          rw [uIcc_of_le hAt.le, uIcc_of_le ht]
          exact Icc_subset_Icc_left hA_nn))
      have htail_le : ∫ s in A..t, g_int s ≤ c₀⁻¹ * (G t - G A) := by
        have hF_deriv_At : ∀ s ∈ Ioo A t,
            HasDerivAt (fun r ↦ c₀⁻¹ * G r)
              (c₀⁻¹ * (g_int s * (κ * (1 - ν) - 1 / (1 + s) ^ (1 - ν)))) s :=
          fun s hs ↦ (hG_deriv s (lt_of_le_of_lt hA_nn hs.1)).const_mul c₀⁻¹
        have hf_int_At : IntervalIntegrable
            (fun s ↦ c₀⁻¹ * (g_int s * (κ * (1 - ν) - 1 / (1 + s) ^ (1 - ν)))) volume A t := by
          have hcont : ContinuousOn
              (fun s ↦ c₀⁻¹ * (g_int s * (κ * (1 - ν) - 1 / (1 + s) ^ (1 - ν)))) (Icc A t) :=
            continuousOn_const.mul
              (((hg_cont t ht).mono (Icc_subset_Icc_left hA_nn)).mul
                (continuousOn_const.sub (continuousOn_const.div
                  ((continuousOn_const.add continuousOn_id).rpow_const
                    fun s hs ↦ Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [hs.1]))
                  (fun s hs ↦ (Real.rpow_pos_of_pos (by linarith [hs.1]) _).ne'))))
          exact hcont.intervalIntegrable_of_Icc hAt.le
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hAt.le
          (continuousOn_const.mul ((hG_cont t ht).mono (Icc_subset_Icc_left hA_nn)))
          hF_deriv_At hf_int_At
        have hmono_At : ∫ s in A..t, g_int s ≤
            ∫ s in A..t, c₀⁻¹ * (g_int s * (κ * (1 - ν) - 1 / (1 + s) ^ (1 - ν))) := by
          refine intervalIntegral.integral_mono_on hAt.le
            (hii_t.mono_set (by
              rw [uIcc_of_le hAt.le, uIcc_of_le ht]
              exact Icc_subset_Icc_left hA_nn))
            hf_int_At fun s hs ↦ ?_
          have h1s : 0 < 1 + s := by linarith [hs.1]
          have hg_nn : 0 ≤ g_int s := by dsimp only [g_int]; positivity
          have hdiff_ge : c₀ ≤ κ * (1 - ν) - 1 / (1 + s) ^ (1 - ν) := by
            have := hA_bound s hs.1
            dsimp only [c₀] at this ⊢
            linarith
          calc g_int s = c₀⁻¹ * (g_int s * c₀) := by field_simp [hc₀.ne']
            _ ≤ c₀⁻¹ * (g_int s * (κ * (1 - ν) - 1 / (1 + s) ^ (1 - ν))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_ge hg_nn)
                (inv_nonneg.mpr hc₀.le)
        dsimp only [Pi.mul_apply] at hftc
        linarith
      have hGA_nn : 0 ≤ c₀⁻¹ * G A := by
        dsimp only [G]
        positivity
      dsimp only [I_A]
      linarith
  have hint_eq : Real.exp (-(γ * Θ₀ t)) * ∫ s in (0 : ℝ)..t, Real.exp (γ * Θ₀ s) * |deriv θ₀ s| =
      K * ν * Real.exp (-h t) * ∫ s in (0 : ℝ)..t, g_int s := by
    have hrel_t : -(γ * Θ₀ t) = κ + -h t := by
      dsimp only [Θ₀, θ₀]
      linarith [hΘ_rel t ht]
    have hcongr_int : ∫ s in (0 : ℝ)..t, Real.exp (γ * Θ₀ s) * |deriv θ₀ s| =
        Real.exp (-κ) * (K * ν * ∫ s in (0 : ℝ)..t, g_int s) := by
      have hae : ∀ᵐ s ∂volume, s ∈ uIoc 0 t →
          Real.exp (γ * Θ₀ s) * |deriv θ₀ s| = Real.exp (-κ) * (K * ν * g_int s) := by
        filter_upwards with s hs
        rw [uIoc_of_le ht] at hs
        have h1s : 0 < 1 + s := by linarith [hs.1]
        have hd := (theta_rpow_hasDerivAt (K := K) (ν := ν) (by linarith [hs.1] : -1 < s)).deriv
        dsimp only [Θ₀, θ₀, g_int]
        have hrel_s : γ * ∫ τ in (0 : ℝ)..s, K / (1 + τ) ^ ν = -κ + h s := by
          linarith [hΘ_rel s hs.1.le]
        rw [hrel_s, Real.exp_add, hd, abs_div, abs_of_pos (Real.rpow_pos_of_pos h1s _),
          abs_mul (-K) ν, abs_neg, abs_of_pos hK, abs_of_pos hν0]
        ring
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [hrel_t, Real.exp_add, hcongr_int]
    have hexp_cancel : Real.exp κ * Real.exp (-κ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp κ * Real.exp (-h t) * (Real.exp (-κ) * (K * ν * ∫ s in (0 : ℝ)..t, g_int s))
        = (Real.exp κ * Real.exp (-κ)) *
            (K * ν * Real.exp (-h t) * ∫ s in (0 : ℝ)..t, g_int s) := by
          ring
      _ = K * ν * Real.exp (-h t) * ∫ s in (0 : ℝ)..t, g_int s := by rw [hexp_cancel, one_mul]
  refine ⟨hbd1, ?_⟩
  rw [hint_eq]
  have h1t_rpow_le : (1 + t) ^ ν ≤ (1 + t) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1t hν1.le
  rw [Real.rpow_one] at h1t_rpow_le
  have hinv_rpow : 1 / (1 + t) ≤ 1 / (1 + t) ^ ν :=
    div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos h1t_pos ν) h1t_rpow_le
  have hGt_prod : Real.exp (-h t) * G t = 1 / (1 + t) := by
    dsimp only [G]
    rw [div_eq_mul_inv, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      one_div]
  calc K * ν * Real.exp (-h t) * ∫ s in (0 : ℝ)..t, g_int s
      ≤ K * ν * Real.exp (-h t) * (I_A + c₀⁻¹ * G t) :=
        mul_le_mul_of_nonneg_left hint_g_le (by positivity)
    _ = K * ν * I_A * Real.exp (-h t) + K * ν * c₀⁻¹ * (Real.exp (-h t) * G t) := by ring
    _ ≤ K * ν * I_A * (B_exp / (1 + t) ^ ν) + K * ν * c₀⁻¹ * (1 / (1 + t) ^ ν) := by
        rw [hGt_prod]
        gcongr
        exact hexp_neg_h_le t ht
    _ = (K * ν * I_A * B_exp + K * ν * c₀⁻¹) / (1 + t) ^ ν := by ring
    _ ≤ C₂ / (1 + t) ^ ν :=
        div_le_div_of_nonneg_right hC₂_2 (Real.rpow_nonneg h1t_pos.le _)

end Papers.arxiv_2211_06948

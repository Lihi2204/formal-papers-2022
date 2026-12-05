module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Szilárd Csaba, "On the strong
   convergence of the trajectories of a Tikhonov regularized second order dynamical system with
   asymptotically vanishing damping", arXiv:2202.08980 (v1), https://arxiv.org/abs/2202.08980, DOI:
   https://doi.org/10.1016/j.jde.2023.03.014. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2202_08980.LyapunovEnergy
public import Papers.arxiv_2202_08980.WellPosedness

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Pointwise Convergence Rate Estimates for Objective Values and Velocity

This module establishes the scalar Gronwall-type differential inequality principles and the
pointwise asymptotic decay rates for the objective gap $g(x(t)) - \min g$ and velocity norm
$\|\dot{x}(t)\|$ along trajectories of the Tikhonov-regularized damped second-order dynamical
system studied in `arXiv:2202.08980v1`.

## Main declarations

* `Papers.arxiv_2202_08980.gronwall_rpow_lt_one_ac` and
  `Papers.arxiv_2202_08980.gronwall_rpow_lt_one_of_hasDerivAt`: scalar integrating-factor bounds
  for $E'(t) + \frac{K}{t^r} E(t) \le C t^m$ in the subcritical regime $r < 1$ (both for locally
  absolutely continuous energies and for pointwise differentiable energies).
* `Papers.arxiv_2202_08980.gronwall_inv_t_of_hasDerivAt`: scalar integrating-factor bound for
  $E'(t) + \frac{K}{t} E(t) \le C t^m$ in the critical $r = 1$ regime when $K + m + 1 > 0$.
* `Papers.arxiv_2202_08980.lyapunovEnergy_deriv_add_div_rpow_le_const_mul`: parameter tuning
  producing $0 < b < \alpha$, $K > 0$, and $t_1 > t_0$ so that
  $\dot{\mathcal{E}}(t) + \frac{K}{t^{\max(q, p-q)}} \mathcal{E}(t) \le
  \frac{a b}{2}\|x^*\|^2 t^{q-p}$ for $t \ge t_1$.
* `Papers.arxiv_2202_08980.isBigO_of_lt_half_p`, `Papers.arxiv_2202_08980.isBigO_of_half_p_le`,
  `Papers.arxiv_2202_08980.pointwise_isBigO_estimates`, and
  `Papers.arxiv_2202_08980.tikhonovTrajectory_pointwise_isBigO_estimates`: pointwise
  $O(1/t^{2q})$, $O(1/t^q)$, $O(1/t^p)$, and $O(1/t^{p/2})$ convergence rate estimates for
  $0 < q < 1$ and $0 < p \le 2$ (including the boundary case $p = 2, a = q(1 - q)$).
* `Papers.arxiv_2202_08980.isBigO_of_q_eq_one_le_two` and
  `Papers.arxiv_2202_08980.isBigO_of_q_eq_one_two_le`: critical damping $q = 1, \alpha > 3$
  pointwise decay rates for $0 < p \le 2$ and $p \ge 2$.

## Source correspondence

* Gronwall differential inequality steps `\eqref{engyderivforgronwal2}`, `\eqref{qlessrate}`,
  `\eqref{foru}`, `\eqref{foru1}`, and `\eqref{rno1rate}` (`arXiv:2202.08980v1`, Section 2,
  `strconv1.tex` L321–363): `lyapunovEnergy_deriv_add_div_rpow_le_const_mul`,
  `gronwall_inv_t_of_hasDerivAt`, `gronwall_rpow_lt_one_of_hasDerivAt`, `gronwall_rpow_lt_one_ac`.
* Theorem 1 (, `strconv1.tex` L242–371) and Remark 2 (`strconv1.tex`
  L372–373): `isBigO_of_lt_half_p`, `isBigO_of_half_p_le`, `pointwise_isBigO_estimates`,
  `tikhonovTrajectory_pointwise_isBigO_estimates`.
* Remark 3 (, `strconv1.tex` L375–381): `isBigO_of_q_eq_one_le_two`,
  `isBigO_of_q_eq_one_two_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_08980

open Asymptotics Filter InnerProductSpace MeasureTheory Set
open scoped Gradient Topology

/-! ### Scalar Gronwall Differential Inequality Helpers -/

section GronwallHelpers

private lemma rpow_le_one_of_nonpos {t s : ℝ} (ht : 1 ≤ t) (hs : s ≤ 0) : t ^ s ≤ 1 := by
  simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le ht hs

private lemma half_mul_sq_nonpos {c v : ℝ} (hc : c ≤ 0) : c / 2 * v ^ 2 ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hc zero_le_two) (sq_nonneg v)

private lemma rpow_add_split {t : ℝ} (ht : 0 < t) {u v w : ℝ} (h : u = v + w) :
    t ^ u = t ^ v * t ^ w := by rw [h, Real.rpow_add ht]

private lemma eventually_mul_rpow_neg_le {s : ℝ} (hs : s < 0) (c B : ℝ) (hB : 0 < B) :
    ∃ T : ℝ, ∀ t ≥ T, c * t ^ s ≤ B := by
  have h0 : Tendsto (fun t : ℝ ↦ t ^ s) atTop (𝓝 0) := by
    have heq : s = -(-s) := by ring
    rw [heq]
    exact tendsto_rpow_neg_atTop (neg_pos.mpr hs)
  have htend : Tendsto (fun t : ℝ ↦ c * t ^ s) atTop (𝓝 0) := by
    simpa only [mul_zero] using h0.const_mul c
  exact eventually_atTop.mp (htend.eventually (Iic_mem_nhds hB))

private lemma tendsto_exp_neg_rpow_mul_rpow_zero {c s β : ℝ} (hc : 0 < c) (hs : 0 < s) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t ^ s) * t ^ β) atTop (𝓝 0) := by
  have hlo := (isLittleO_exp_neg_mul_rpow_atTop hc (-(β / s))).tendsto_div_nhds_zero
  refine (hlo.comp (tendsto_rpow_atTop hs)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_def]
  have hts_pos : 0 < t ^ s := Real.rpow_pos_of_pos ht s
  rw [div_eq_mul_inv, ← Real.rpow_neg hts_pos.le, neg_neg, ← Real.rpow_mul ht.le,
    mul_div_cancel₀ β hs.ne']

private lemma hasDerivAt_exp_rpow_factor {r K t : ℝ} (hr : r < 1) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (K / (1 - r) * s ^ (1 - r)))
      ((K / t ^ r) * Real.exp (K / (1 - r) * t ^ (1 - r))) t := by
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr).ne'
  have hexp_arg : HasDerivAt (fun s : ℝ ↦ K / (1 - r) * s ^ (1 - r)) (K / t ^ r) t := by
    have hd := (Real.hasDerivAt_rpow_const (x := t) (p := 1 - r) (Or.inl ht.ne')).const_mul
      (K / (1 - r))
    refine hd.congr_deriv ?_
    have hsub : 1 - r - 1 = -r := by ring
    rw [hsub, Real.rpow_neg ht.le]
    field_simp [h1r]
  simpa only [mul_comm (Real.exp _)] using hexp_arg.exp

private lemma hasDerivAt_rpow_mul_exp_rpow {r K m t : ℝ} (hr : r < 1) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s ^ (m + r) * Real.exp (K / (1 - r) * s ^ (1 - r)))
      (t ^ m * (K + (m + r) * t ^ (r - 1)) * Real.exp (K / (1 - r) * t ^ (1 - r))) t := by
  have hd1 := Real.hasDerivAt_rpow_const (x := t) (p := m + r) (Or.inl ht.ne')
  have hd2 := hasDerivAt_exp_rpow_factor (K := K) hr ht
  refine (hd1.mul hd2).congr_deriv ?_
  have he1 : t ^ (m + r - 1) = t ^ m * t ^ (r - 1) := by rw [← Real.rpow_add ht]; congr 1; ring
  have he2 : t ^ (m + r) * (K / t ^ r) = K * t ^ m := by
    rw [mul_div_assoc', mul_comm (t ^ (m + r)) K, mul_div_assoc, ← Real.rpow_sub ht]
    congr 2; ring
  calc
    (m + r) * t ^ (m + r - 1) * Real.exp (K / (1 - r) * t ^ (1 - r)) +
        t ^ (m + r) * (K / t ^ r * Real.exp (K / (1 - r) * t ^ (1 - r))) =
      ((m + r) * t ^ (m + r - 1) + t ^ (m + r) * (K / t ^ r)) *
        Real.exp (K / (1 - r) * t ^ (1 - r)) := by ring
    _ = (t ^ m * (K + (m + r) * t ^ (r - 1))) * Real.exp (K / (1 - r) * t ^ (1 - r)) := by
      rw [he1, he2]; ring

private lemma gronwall_integrating_step {r K C m t Et E't : ℝ} (φt : ℝ)
    (hK : 0 < K) (hC : 0 ≤ C) (ht : 0 < t) (hφ : 0 < φt)
    (hk_le : K / 2 ≤ K + (m + r) * t ^ (r - 1))
    (hineq : E't + (K / t ^ r) * Et ≤ C * t ^ m) :
    (K / t ^ r) * φt * Et + φt * E't ≤
      (2 * C / K) * (t ^ m * (K + (m + r) * t ^ (r - 1)) * φt) := by
  have h1 : (K / t ^ r) * φt * Et + φt * E't ≤ φt * (C * t ^ m) := by
    calc
      (K / t ^ r) * φt * Et + φt * E't = φt * (E't + (K / t ^ r) * Et) := by ring
      _ ≤ φt * (C * t ^ m) := mul_le_mul_of_nonneg_left hineq hφ.le
  have hmul_k := mul_le_mul_of_nonneg_left hk_le
    (show 0 ≤ (2 * C / K) * (t ^ m) * φt from
      mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC) hK.le)
        (Real.rpow_pos_of_pos ht m).le) hφ.le)
  have heq_l : (2 * C / K) * t ^ m * φt * (K / 2) = φt * (C * t ^ m) := by
    field_simp [hK.ne']
  have heq_r : (2 * C / K) * t ^ m * φt * (K + (m + r) * t ^ (r - 1)) =
      (2 * C / K) * (t ^ m * (K + (m + r) * t ^ (r - 1)) * φt) := by ring
  linarith

private lemma finish_gronwall_rpow_lt_one {E : ℝ → ℝ} {r K C m t₁ t_a : ℝ} (M : ℝ)
    (hr : r < 1) (hK : 0 < K) (hC : 0 ≤ C) (ht₁ : 0 < t₁) (hta : t₁ ≤ t_a)
    (hbound : ∀ T ≥ t_a,
      Real.exp (K / (1 - r) * T ^ (1 - r)) * E T ≤
        (2 * C / K) * (T ^ (m + r) * Real.exp (K / (1 - r) * T ^ (1 - r))) + M) :
    ∃ C₃ > 0, ∃ t₂ ≥ t₁, ∀ t ≥ t₂, E t ≤ C₃ * t ^ (m + r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have hc_pos : 0 < K / (1 - r) := div_pos hK h1r
  have htend :
      Tendsto (fun T : ℝ ↦ M * (Real.exp (-(K / (1 - r)) * T ^ (1 - r)) * T ^ (-(m + r))))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_exp_neg_rpow_mul_rpow_zero hc_pos h1r (β := -(m + r))).const_mul M
  obtain ⟨t_b, htb⟩ := eventually_atTop.mp (htend.eventually (Iic_mem_nhds zero_lt_one))
  refine ⟨2 * C / K + 1, add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg zero_le_two hC) hK.le)
     zero_lt_one, max t_a t_b, hta.trans (le_max_left _ _), fun T hT ↦ ?_⟩
  have hTa : t_a ≤ T := (le_max_left _ _).trans hT
  have hTb : t_b ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := (ht₁.trans_le hta).trans_le hTa
  set φT := Real.exp (K / (1 - r) * T ^ (1 - r))
  have hφ_pos : 0 < φT := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left (hbound T hTa) (inv_nonneg.mpr hφ_pos.le)
  have hE_le : E T ≤ (2 * C / K) * T ^ (m + r) + M * φT⁻¹ := by
    have hc1 : φT⁻¹ * (φT * E T) = E T := inv_mul_cancel_left₀ hφ_pos.ne' (E T)
    have hc2 : φT⁻¹ * ((2 * C / K) * (T ^ (m + r) * φT) + M) =
        (2 * C / K) * T ^ (m + r) + M * φT⁻¹ := by
      have hne : φT ≠ 0 := hφ_pos.ne'
      field_simp [hne]
    linarith
  have hφ_inv : φT⁻¹ = Real.exp (-(K / (1 - r)) * T ^ (1 - r)) := by
    dsimp only [φT]
    rw [← Real.exp_neg]
    congr 1
    ring
  have htail_small : M * φT⁻¹ ≤ T ^ (m + r) := by
    have h1 : M * (Real.exp (-(K / (1 - r)) * T ^ (1 - r)) * T ^ (-(m + r))) ≤ 1 := htb T hTb
    rw [← hφ_inv] at h1
    have hmul2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hT_pos (m + r)).le
    have hpow_cancel : T ^ (-(m + r)) * T ^ (m + r) = 1 := by
      rw [← Real.rpow_add hT_pos, neg_add_cancel, Real.rpow_zero]
    calc
      M * φT⁻¹ = M * (φT⁻¹ * (T ^ (-(m + r)) * T ^ (m + r))) := by rw [hpow_cancel, mul_one]
      _ = M * (φT⁻¹ * T ^ (-(m + r))) * T ^ (m + r) := by ring
      _ ≤ 1 * T ^ (m + r) := hmul2
      _ = T ^ (m + r) := one_mul _
  linarith

/-- **Subcritical scalar Gronwall bound for locally absolutely continuous functions**: if `r < 1`,
`K > 0`, `C ≥ 0`, `t₁ > 0`, `E` is locally absolutely continuous on `[t₁, ∞)`, and
`deriv E t + (K / t ^ r) * E t ≤ C * t ^ m` almost everywhere on `[t₁, ∞)`, then
`E t ≤ C₃ * t ^ (m + r)` eventually for some `C₃ > 0`. -/
theorem gronwall_rpow_lt_one_ac {E : ℝ → ℝ} {r K C m t₁ : ℝ}
    (hr : r < 1) (hK : 0 < K) (hC : 0 ≤ C) (ht₁ : 0 < t₁)
    (hE_ac : ∀ a b, t₁ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval E a b)
    (hineq : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₁),
      deriv E t + (K / t ^ r) * E t ≤ C * t ^ m) :
    ∃ C₃ > 0, ∃ t₂ ≥ t₁, ∀ t ≥ t₂, E t ≤ C₃ * t ^ (m + r) := by
  obtain ⟨t_k, htk⟩ := eventually_mul_rpow_neg_le (sub_neg.mpr hr) (-(m + r)) (K / 2)
    (half_pos hK)
  set t_a := max t₁ t_k
  have hta : t₁ ≤ t_a := le_max_left _ _
  have hta_pos : 0 < t_a := ht₁.trans_le hta
  let φ : ℝ → ℝ := fun t ↦ Real.exp (K / (1 - r) * t ^ (1 - r))
  let G : ℝ → ℝ := fun t ↦ t ^ (m + r) * φ t
  refine finish_gronwall_rpow_lt_one (φ t_a * E t_a - (2 * C / K) * G t_a) hr hK hC ht₁ hta
    fun T hT ↦ ?_
  let H : ℝ → ℝ := fun t ↦ (2 * C / K) * G t - φ t * E t
  have hpos_uIcc : ∀ t ∈ uIcc t_a T, (t : ℝ) ≠ 0 := by
    intro t ht; rw [uIcc_of_le hT] at ht; exact (hta_pos.trans_le ht.1).ne'
  have hφ_cd : ContDiffOn ℝ 1 φ (uIcc t_a T) := fun t ht ↦
    ((contDiffAt_const.mul
      (Real.contDiffAt_rpow_const (Or.inl (hpos_uIcc t ht)))).exp).contDiffWithinAt
  have hG_cd : ContDiffOn ℝ 1 G (uIcc t_a T) := fun t ht ↦
    ((Real.contDiffAt_rpow_const (Or.inl (hpos_uIcc t ht))).contDiffWithinAt).mul (hφ_cd t ht)
  have hET_ac : AbsolutelyContinuousOnInterval E t_a T := hE_ac t_a T hta hT
  have hH_ac : AbsolutelyContinuousOnInterval H t_a T :=
    (hG_cd.absolutelyContinuousOnInterval.const_mul (2 * C / K)).sub
      (hφ_cd.absolutelyContinuousOnInterval.mul hET_ac)
  have hae_nonneg : ∀ᵐ t ∂volume.restrict (Ioc t_a T), 0 ≤ deriv H t := by
    have hineq_Ioc : ∀ᵐ t ∂volume.restrict (Ioc t_a T),
        deriv E t + (K / t ^ r) * E t ≤ C * t ^ m :=
      ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hta.trans hs.1.le) hineq
    have hE_diff : ∀ᵐ t ∂volume.restrict (Ioc t_a T), DifferentiableAt ℝ E t := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hET_ac.ae_differentiableAt] with t ht ht_mem
      exact ht (uIcc_of_le hT ▸ Ioc_subset_Icc_self ht_mem)
    filter_upwards [hineq_Ioc, hE_diff, ae_restrict_mem measurableSet_Ioc]
      with t hle hEd ht_mem
    have ht_pos : 0 < t := hta_pos.trans ht_mem.1
    have hdH : HasDerivAt H
        ((2 * C / K) * (t ^ m * (K + (m + r) * t ^ (r - 1)) * φ t) -
          ((K / t ^ r) * φ t * E t + φ t * deriv E t)) t :=
      ((hasDerivAt_rpow_mul_exp_rpow (K := K) (m := m) hr ht_pos).const_mul (2 * C / K)).sub
        ((hasDerivAt_exp_rpow_factor (K := K) hr ht_pos).mul hEd.hasDerivAt)
    rw [hdH.deriv]
    have hk := htk t ((le_max_right t₁ t_k).trans ht_mem.1.le)
    have hstep := gronwall_integrating_step (φ t) hK hC ht_pos (Real.exp_pos _) (by linarith) hle
    linarith
  have hint_nn : 0 ≤ ∫ t in t_a..T, deriv H t := by
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_nonneg_of_ae_restrict hae_nonneg
  rw [hH_ac.integral_deriv_eq_sub] at hint_nn
  dsimp only [H, G, φ] at hint_nn ⊢
  linarith

/-- **Subcritical scalar Gronwall bound for pointwise differentiable functions**: if `r < 1`,
`K > 0`, `C ≥ 0`, `t₁ > 0`, `HasDerivAt E (E' t) t` holds on `[t₁, ∞)`, and
`E' t + (K / t ^ r) * E t ≤ C * t ^ m` for all `t ≥ t₁`, then `E t ≤ C₃ * t ^ (m + r)` eventually
for some `C₃ > 0`. -/
theorem gronwall_rpow_lt_one_of_hasDerivAt {E E' : ℝ → ℝ} {r K C m t₁ : ℝ}
    (hr : r < 1) (hK : 0 < K) (hC : 0 ≤ C) (ht₁ : 0 < t₁)
    (hderiv : ∀ t ≥ t₁, HasDerivAt E (E' t) t)
    (hineq : ∀ t ≥ t₁, E' t + (K / t ^ r) * E t ≤ C * t ^ m) :
    ∃ C₃ > 0, ∃ t₂ ≥ t₁, ∀ t ≥ t₂, E t ≤ C₃ * t ^ (m + r) := by
  obtain ⟨t_k, htk⟩ := eventually_mul_rpow_neg_le (sub_neg.mpr hr) (-(m + r)) (K / 2)
    (half_pos hK)
  set t_a := max t₁ t_k
  have hta : t₁ ≤ t_a := le_max_left _ _
  have hta_pos : 0 < t_a := ht₁.trans_le hta
  let φ : ℝ → ℝ := fun t ↦ Real.exp (K / (1 - r) * t ^ (1 - r))
  let G : ℝ → ℝ := fun t ↦ t ^ (m + r) * φ t
  let F : ℝ → ℝ := fun t ↦ φ t * E t - (2 * C / K) * G t
  let F' : ℝ → ℝ := fun t ↦
    ((K / t ^ r) * φ t * E t + φ t * E' t) -
      (2 * C / K) * (t ^ m * (K + (m + r) * t ^ (r - 1)) * φ t)
  have hF_deriv : ∀ t ≥ t_a, HasDerivAt F (F' t) t := by
    intro t ht
    have ht_pos : 0 < t := hta_pos.trans_le ht
    exact ((hasDerivAt_exp_rpow_factor (K := K) hr ht_pos).mul (hderiv t (hta.trans ht))).sub
      ((hasDerivAt_rpow_mul_exp_rpow (K := K) (m := m) hr ht_pos).const_mul (2 * C / K))
  have hF_anti : AntitoneOn F (Ici t_a) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := F') (convex_Ici t_a)
      (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact (hF_deriv t ht.le).hasDerivWithinAt
    · rw [interior_Ici] at ht
      have hk := htk t ((le_max_right t₁ t_k).trans ht.le)
      have hstep := gronwall_integrating_step (φ t) hK hC (hta_pos.trans ht)
        (Real.exp_pos _) (by linarith) (hineq t (hta.trans ht.le))
      dsimp only [F']
      linarith
  refine finish_gronwall_rpow_lt_one (F t_a) hr hK hC ht₁ hta fun T hT ↦ ?_
  have hle := hF_anti self_mem_Ici hT hT
  dsimp only [F, G, φ] at hle ⊢
  linarith

/-- **Critical `1 / t` scalar Gronwall bound**: if `C ≥ 0`, `t₁ > 0`, `0 < K + m + 1`,
`HasDerivAt E (E' t) t` holds on `[t₁, ∞)`, and `E' t + (K / t) * E t ≤ C * t ^ m` for all
`t ≥ t₁`, then `E t ≤ C₃ * t ^ (m + 1)` eventually for some `C₃ > 0`. -/
theorem gronwall_inv_t_of_hasDerivAt {E E' : ℝ → ℝ} {K C m t₁ : ℝ}
    (hC : 0 ≤ C) (ht₁ : 0 < t₁) (hKm : 0 < K + m + 1)
    (hderiv : ∀ t ≥ t₁, HasDerivAt E (E' t) t)
    (hineq : ∀ t ≥ t₁, E' t + (K / t) * E t ≤ C * t ^ m) :
    ∃ C₃ > 0, ∃ t₂ ≥ t₁, ∀ t ≥ t₂, E t ≤ C₃ * t ^ (m + 1) := by
  let F : ℝ → ℝ := fun s ↦ s ^ K * E s - C / (K + m + 1) * s ^ (K + m + 1)
  let F' : ℝ → ℝ := fun s ↦ (K * s ^ (K - 1) * E s + s ^ K * E' s) - C * s ^ (K + m)
  have hF_deriv : ∀ t ≥ t₁, HasDerivAt F (F' t) t := by
    intro t ht
    have ht_pos : 0 < t := ht₁.trans_le ht
    have hd1 := (Real.hasDerivAt_rpow_const (x := t) (p := K) (Or.inl ht_pos.ne')).mul (hderiv t ht)
    have hd2 : HasDerivAt (fun s : ℝ ↦ C / (K + m + 1) * s ^ (K + m + 1)) (C * t ^ (K + m)) t := by
      have hr := (Real.hasDerivAt_rpow_const (x := t) (p := K + m + 1)
        (Or.inl ht_pos.ne')).const_mul (C / (K + m + 1))
      refine hr.congr_deriv ?_
      have hexp : K + m + 1 - 1 = K + m := by ring
      rw [hexp]
      field_simp [hKm.ne']
    exact hd1.sub hd2
  have hF_anti : AntitoneOn F (Ici t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := F') (convex_Ici t₁)
      (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact (hF_deriv t ht.le).hasDerivWithinAt
    · rw [interior_Ici] at ht
      have ht_pos : 0 < t := ht₁.trans ht
      have he1 : K * t ^ (K - 1) * E t + t ^ K * E' t = t ^ K * (E' t + (K / t) * E t) := by
        rw [Real.rpow_sub ht_pos K 1, Real.rpow_one]; ring
      have he2 : t ^ K * (C * t ^ m) = C * t ^ (K + m) := by
        rw [← mul_left_comm C, ← Real.rpow_add ht_pos K m]
      have hmul := mul_le_mul_of_nonneg_left (hineq t ht.le) (Real.rpow_pos_of_pos ht_pos K).le
      dsimp only [F']
      linarith
  set M := max (F t₁) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  refine ⟨C / (K + m + 1) + M + 1, by positivity, max t₁ 1, le_max_left _ _, fun t ht ↦ ?_⟩
  have ht_ge : t₁ ≤ t := (le_max_left _ _).trans ht
  have ht_one : 1 ≤ t := (le_max_right _ _).trans ht
  have ht_pos : 0 < t := ht₁.trans_le ht_ge
  have hFt : F t ≤ M := (hF_anti self_mem_Ici ht_ge ht_ge).trans (le_max_left _ _)
  have htk_le : t ^ K * E t ≤ C / (K + m + 1) * t ^ (K + m + 1) + M := by
    dsimp only [F] at hFt; linarith
  have hmul := mul_le_mul_of_nonneg_left htk_le (Real.rpow_pos_of_pos ht_pos (-K)).le
  have hc1 : t ^ (-K) * (t ^ K * E t) = E t := by
    rw [← mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  have hc2 : t ^ (-K) * (C / (K + m + 1) * t ^ (K + m + 1) + M) =
      C / (K + m + 1) * t ^ (m + 1) + M * t ^ (-K) := by
    have hpow : t ^ (-K) * t ^ (K + m + 1) = t ^ (m + 1) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    calc
      t ^ (-K) * (C / (K + m + 1) * t ^ (K + m + 1) + M) =
          C / (K + m + 1) * (t ^ (-K) * t ^ (K + m + 1)) + M * t ^ (-K) := by ring
      _ = C / (K + m + 1) * t ^ (m + 1) + M * t ^ (-K) := by rw [hpow]
  have hpow_le : M * t ^ (-K) ≤ M * t ^ (m + 1) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht_one (show -K ≤ m + 1 by linarith)) hM_nn
  have htm1_pos : 0 < t ^ (m + 1) := Real.rpow_pos_of_pos ht_pos (m + 1)
  linarith

private lemma exists_bound_of_hasDerivAt_le_rpow {E E' : ℝ → ℝ} {C m t₁ : ℝ}
    (hC : 0 ≤ C) (hm : m < -1) (ht₁ : 0 < t₁)
    (hderiv : ∀ t ≥ t₁, HasDerivAt E (E' t) t)
    (hineq : ∀ t ≥ t₁, E' t ≤ C * t ^ m) :
    ∃ C₃ > 0, ∀ t ≥ t₁, E t ≤ C₃ := by
  have hm1 : m + 1 < 0 := by linarith
  let F : ℝ → ℝ := fun s ↦ E s - C / (m + 1) * s ^ (m + 1)
  let F' : ℝ → ℝ := fun s ↦ E' s - C * s ^ m
  have hF_deriv : ∀ t ≥ t₁, HasDerivAt F (F' t) t := by
    intro t ht
    have ht_pos : 0 < t := ht₁.trans_le ht
    have hd2 : HasDerivAt (fun s : ℝ ↦ C / (m + 1) * s ^ (m + 1)) (C * t ^ m) t := by
      have hr := (Real.hasDerivAt_rpow_const (x := t) (p := m + 1)
        (Or.inl ht_pos.ne')).const_mul (C / (m + 1))
      refine hr.congr_deriv ?_
      rw [add_sub_cancel_right]
      field_simp [hm1.ne]
    exact (hderiv t ht).sub hd2
  have hF_anti : AntitoneOn F (Ici t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := F') (convex_Ici t₁)
      (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact (hF_deriv t ht.le).hasDerivWithinAt
    · rw [interior_Ici] at ht
      dsimp only [F']
      linarith [hineq t ht.le]
  refine ⟨max (F t₁) 1, lt_max_of_lt_right zero_lt_one, fun t ht ↦ ?_⟩
  have hFt : F t ≤ max (F t₁) 1 := (hF_anti self_mem_Ici ht ht).trans (le_max_left _ _)
  have hterm_nonpos : C / (m + 1) * t ^ (m + 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hC hm1.le)
      (Real.rpow_pos_of_pos (ht₁.trans_le ht) (m + 1)).le
  dsimp only [F] at hFt
  linarith

end GronwallHelpers

/-! ### Coercivity-to-Asymptotics Extraction and Parameter Tuning -/

section PointwiseEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isBigO_of_lyapunovEnergy_le_rpow {g : H → ℝ} {α q a p b δ C₃ t₂ : ℝ}
    {x_star : H} {x : ℝ → H} (β γ : ℝ)
    (hx_star : x_star ∈ argminSet g) (ha : 0 ≤ a) (hb : 0 < b) (hδ : 0 < δ)
    (hC₃ : 0 < C₃) (ht₂ : 0 < t₂)
    (hcoef : ∀ t ≥ t₂, δ ≤ α - b - q * t ^ (q - 1))
    (hE : ∀ t ≥ t₂, lyapunovEnergy g α q a p b x_star x t ≤ C₃ * t ^ β)
    (hγ : γ = 2 * q - β) :
    ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ γ) ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ (γ / 2)) := by
  have hmin : minVal g = g x_star := minVal_eq_of_mem_argminSet hx_star
  constructor
  · refine IsBigO.of_bound C₃ (eventually_atTop.mpr ⟨t₂, fun t ht ↦ ?_⟩)
    have ht_pos : 0 < t := ht₂.trans_le ht
    have hg_nn : 0 ≤ g (x t) - minVal g := by
      rw [hmin]
      exact sub_nonneg.mpr (mem_argminSet_iff.mp hx_star (x t))
    have hsub : t ^ (2 * q) * (g (x t) - minVal g) ≤ C₃ * t ^ β := by
      rw [hmin]
      exact (sub_le_of_lyapunovEnergy x_star x ha hb.le ht_pos (hδ.le.trans (hcoef t ht))).trans
        (hE t ht)
    have hmul := mul_le_mul_of_nonneg_left hsub (Real.rpow_pos_of_pos ht_pos (-(2 * q))).le
    have hc1 : t ^ (-(2 * q)) * (t ^ (2 * q) * (g (x t) - minVal g)) = g (x t) - minVal g := by
      rw [← mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have hc2 : t ^ (-(2 * q)) * (C₃ * t ^ β) = C₃ * (1 / t ^ γ) := by
      rw [← mul_left_comm C₃, ← Real.rpow_add ht_pos, one_div, ← Real.rpow_neg ht_pos.le]
      congr 2
      linarith
    rw [Real.norm_of_nonneg hg_nn,
      Real.norm_of_nonneg (one_div_nonneg.mpr (Real.rpow_pos_of_pos ht_pos γ).le)]
    linarith
  · set Cv := Real.sqrt ((4 + 4 * b / δ) * C₃)
    refine IsBigO.of_bound Cv (eventually_atTop.mpr ⟨t₂, fun t ht ↦ ?_⟩)
    have ht_pos : 0 < t := ht₂.trans_le ht
    have hv_sq : t ^ (2 * q) * ‖deriv x t‖ ^ 2 ≤ ((4 + 4 * b / δ) * C₃) * t ^ β := by
      calc
        t ^ (2 * q) * ‖deriv x t‖ ^ 2 ≤
            (4 + 4 * b / δ) * lyapunovEnergy g α q a p b x_star x t :=
          norm_deriv_sq_le_of_lyapunovEnergy hx_star ha hb hδ ht_pos (hcoef t ht)
        _ ≤ (4 + 4 * b / δ) * (C₃ * t ^ β) :=
          mul_le_mul_of_nonneg_left (hE t ht) (by positivity)
        _ = ((4 + 4 * b / δ) * C₃) * t ^ β := by ring
    have hmul := mul_le_mul_of_nonneg_left hv_sq (Real.rpow_pos_of_pos ht_pos (-(2 * q))).le
    have hc1 : t ^ (-(2 * q)) * (t ^ (2 * q) * ‖deriv x t‖ ^ 2) = ‖deriv x t‖ ^ 2 := by
      rw [← mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have hrhs_nn : 0 ≤ Cv * (1 / t ^ (γ / 2)) :=
      mul_nonneg (Real.sqrt_nonneg _) (one_div_nonneg.mpr (Real.rpow_pos_of_pos ht_pos _).le)
    have hc2 : t ^ (-(2 * q)) * (((4 + 4 * b / δ) * C₃) * t ^ β) =
        (Cv * (1 / t ^ (γ / 2))) ^ 2 := by
      have hsq_cv : Cv ^ 2 = (4 + 4 * b / δ) * C₃ := Real.sq_sqrt (by positivity)
      have hsq_t : (1 / t ^ (γ / 2)) ^ 2 = t ^ (-(2 * q) + β) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast (t ^ (γ / 2)) 2, ← Real.rpow_mul ht_pos.le,
          ← Real.rpow_neg ht_pos.le]
        congr 1; push_cast; linarith
      rw [mul_pow, hsq_cv, hsq_t, ← mul_left_comm ((4 + 4 * b / δ) * C₃), ← Real.rpow_add ht_pos]
    rw [hc1, hc2] at hmul
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (one_div_nonneg.mpr (Real.rpow_pos_of_pos ht_pos _).le)]
    exact le_of_sq_le_sq hmul hrhs_nn

private lemma isBigO_of_lyapunovEnergy_le_const {g : H → ℝ} {α q a p b δ C₃ t₂ : ℝ}
    {x_star : H} {x : ℝ → H}
    (hx_star : x_star ∈ argminSet g) (ha : 0 ≤ a) (hb : 0 < b) (hδ : 0 < δ)
    (hC₃ : 0 < C₃) (ht₂ : 0 < t₂)
    (hcoef : ∀ t ≥ t₂, δ ≤ α - b - q * t ^ (q - 1))
    (hE : ∀ t ≥ t₂, lyapunovEnergy g α q a p b x_star x t ≤ C₃) :
    ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ (2 * q)) ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ q) := by
  have h := isBigO_of_lyapunovEnergy_le_rpow 0 (2 * q) hx_star ha hb hδ hC₃ ht₂ hcoef
    (fun t ht ↦ by simpa only [Real.rpow_zero, mul_one] using hE t ht) (by ring)
  exact ⟨h.1, by simpa only [mul_div_cancel_left₀ q two_ne_zero] using h.2⟩

variable [CompleteSpace H]

/-- **Asymptotic Gronwall differential inequality for `lyapunovEnergy`**: when `0 < q < 1`,
`0 < α`, `p ≤ 2`, `0 < a`, and `p < 2 ∨ q * (1 - q) < a`, there exist parameters `0 < b < α`,
`K > 0`, and a threshold `t₁ > t₀` such that for all `t ≥ t₁`,
`deriv E t + (K / t ^ max q (p - q)) * E t ≤ a * b * t ^ (q - p) / 2 * ‖x_star‖ ^ 2`. -/
theorem lyapunovEnergy_deriv_add_div_rpow_le_const_mul {g : H → ℝ} {α q a p t₀ : ℝ}
    {u₀ v₀ x_star : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hx_star : x_star ∈ argminSet g) (ht₀ : 0 < t₀) (hα : 0 < α)
    (hq0 : 0 < q) (hq1 : q < 1) (hp2 : p ≤ 2) (ha : 0 < a)
    (hap : p < 2 ∨ q * (1 - q) < a)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    ∃ b > 0, b < α ∧ ∃ K > 0, ∃ t₁ > t₀, ∀ t ≥ t₁,
      deriv (lyapunovEnergy g α q a p b x_star x) t +
        (K / t ^ max q (p - q)) * lyapunovEnergy g α q a p b x_star x t ≤
        a * b * t ^ (q - p) / 2 * ‖x_star‖ ^ 2 := by
  set b := α / 2
  have hb_pos : 0 < b := half_pos hα
  have hb_lt : b < α := half_lt_self hα
  have hαb_sub : 0 < α - b := sub_pos.mpr hb_lt
  have hαb_add : 0 < α + b := add_pos hα hb_pos
  set r := max q (p - q)
  have hqr : q ≤ r := le_max_left q (p - q)
  have hpqr : p - q ≤ r := le_max_right q (p - q)
  obtain ⟨K, hK_pos, hKb, hKα, t_4, ht4⟩ :
      ∃ K > 0, K < b ∧ K < α - b ∧ ∃ t_4 : ℝ, ∀ t ≥ max t_4 1,
        q * (1 - q) * t ^ (p - 2) - a + K * (α + b) ≤ 0 := by
    rcases hap with hp_lt2 | ha_gt
    · set K := min b (min (α - b) (a / (α + b))) / 2
      have hmin_pos : 0 < min b (min (α - b) (a / (α + b))) :=
        lt_min hb_pos (lt_min hαb_sub (div_pos ha hαb_add))
      have hK_lt_min : K < min b (min (α - b) (a / (α + b))) := half_lt_self hmin_pos
      have hK_a : K * (α + b) < a :=
        (lt_div_iff₀ hαb_add).mp ((lt_min_iff.mp (lt_min_iff.mp hK_lt_min).2).2)
      obtain ⟨t_4, ht4⟩ := eventually_mul_rpow_neg_le (sub_neg.mpr hp_lt2) (q * (1 - q))
        (a - K * (α + b)) (sub_pos.mpr hK_a)
      refine ⟨K, half_pos hmin_pos, (lt_min_iff.mp hK_lt_min).1,
        (lt_min_iff.mp (lt_min_iff.mp hK_lt_min).2).1, t_4, fun t ht ↦ ?_⟩
      linarith [ht4 t ((le_max_left _ _).trans ht)]
    · set K := min b (min (α - b) ((a - q * (1 - q)) / (α + b))) / 2
      have hmin_pos : 0 < min b (min (α - b) ((a - q * (1 - q)) / (α + b))) :=
        lt_min hb_pos (lt_min hαb_sub (div_pos (sub_pos.mpr ha_gt) hαb_add))
      have hK_lt_min : K < min b (min (α - b) ((a - q * (1 - q)) / (α + b))) :=
        half_lt_self hmin_pos
      have hK_a : K * (α + b) < a - q * (1 - q) :=
        (lt_div_iff₀ hαb_add).mp ((lt_min_iff.mp (lt_min_iff.mp hK_lt_min).2).2)
      refine ⟨K, half_pos hmin_pos, (lt_min_iff.mp hK_lt_min).1,
        (lt_min_iff.mp (lt_min_iff.mp hK_lt_min).2).1, 1, fun t ht ↦ ?_⟩
      have hpow : t ^ (p - 2) ≤ 1 :=
        rpow_le_one_of_nonpos ((le_max_right _ _).trans ht) (by linarith)
      have hmul_q : q * (1 - q) * t ^ (p - 2) ≤ q * (1 - q) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hq0.le (sub_pos.mpr hq1).le)
      linarith
  have hq1_neg : q - 1 < 0 := sub_neg.mpr hq1
  obtain ⟨t_1, ht1_lim⟩ := eventually_mul_rpow_neg_le hq1_neg (2 * q) (b - K) (sub_pos.mpr hKb)
  obtain ⟨t_2, ht2_lim⟩ := eventually_mul_rpow_neg_le hq1_neg q (α - b - K) (sub_pos.mpr hKα)
  obtain ⟨t_3, ht3_lim⟩ :=
    eventually_mul_rpow_neg_le hq1_neg (2 * q - p) (b - K) (sub_pos.mpr hKb)
  set t₁ := max (t₀ + 1) (max (max t_1 t_2) (max t_3 (max t_4 1)))
  refine ⟨b, hb_pos, hb_lt, K, hK_pos, t₁,
    (lt_add_one t₀).trans_le (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht_gt : t₀ < t := ((lt_add_one t₀).trans_le (le_max_left _ _)).trans_le ht
  have ht_pos : 0 < t := ht₀.trans ht_gt
  have ht_tail : max (max t_1 t_2) (max t_3 (max t_4 1)) ≤ t := (le_max_right _ _).trans ht
  have ht_one : 1 ≤ t :=
    (le_max_right t_4 1).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht_tail))
  have hbase := lyapunovEnergy_deriv_add_div_rpow_le (b := b) (K := K) r x_star
    hg_conv hg_diff ht₀ hb_pos.le hK_pos.le hx ht_gt
  have hKqr_le : K * t ^ (q - r) ≤ K := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (rpow_le_one_of_nonpos ht_one (by linarith)) hK_pos.le
  have hterm1 :
      (2 * q * t ^ (2 * q - 1) - b * t ^ q + K * t ^ (2 * q - r)) * (g (x t) - g x_star) ≤ 0 := by
    have hc_le := ht1_lim t ((le_max_left t_1 t_2).trans ((le_max_left _ _).trans ht_tail))
    rw [rpow_add_split ht_pos (show 2 * q - 1 = q + (q - 1) by ring),
      rpow_add_split ht_pos (show 2 * q - r = q + (q - r) by ring),
      show 2 * q * (t ^ q * t ^ (q - 1)) - b * t ^ q + K * (t ^ q * t ^ (q - r)) =
        t ^ q * (2 * q * t ^ (q - 1) - b + K * t ^ (q - r)) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos ht_pos q).le (by linarith))
      (sub_nonneg.mpr (mem_argminSet_iff.mp hx_star (x t)))
  have hterm2 :
      (b + q * t ^ (q - 1) - α + K * t ^ (q - r)) * t ^ q * ‖deriv x t‖ ^ 2 ≤ 0 := by
    have hc_le := ht2_lim t ((le_max_right t_1 t_2).trans ((le_max_left _ _).trans ht_tail))
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_pos_of_pos ht_pos q).le)
      (sq_nonneg _)
  have hterm3 :
      (a * (2 * q - p) * t ^ (2 * q - p - 1) - a * b * t ^ (q - p) +
        a * K * t ^ (2 * q - p - r)) / 2 * ‖x t‖ ^ 2 ≤ 0 := by
    have hc_le := ht3_lim t ((le_max_left t_3 _).trans ((le_max_right _ _).trans ht_tail))
    rw [rpow_add_split ht_pos (show 2 * q - p - 1 = (q - p) + (q - 1) by ring),
      rpow_add_split ht_pos (show 2 * q - p - r = (q - p) + (q - r) by ring),
      show a * (2 * q - p) * (t ^ (q - p) * t ^ (q - 1)) - a * b * t ^ (q - p) +
          a * K * (t ^ (q - p) * t ^ (q - r)) =
        a * t ^ (q - p) * ((2 * q - p) * t ^ (q - 1) - b + K * t ^ (q - r)) by ring]
    exact half_mul_sq_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg ha.le (Real.rpow_pos_of_pos ht_pos (q - p)).le) (by linarith))
  have hterm4 :
      (b * q * (1 - q) * t ^ (q - 2) - a * b * t ^ (q - p) +
        K * b * (α + b - q * t ^ (q - 1)) * t ^ (-r)) / 2 * ‖x t - x_star‖ ^ 2 ≤ 0 := by
    have hpqr_le : t ^ (p - q - r) ≤ 1 := rpow_le_one_of_nonpos ht_one (by linarith)
    have hK_pqr : K * (α + b - q * t ^ (q - 1)) * t ^ (p - q - r) ≤ K * (α + b) := by
      have hsub_le : α + b - q * t ^ (q - 1) ≤ α + b :=
        sub_le_self _ (mul_nonneg hq0.le (Real.rpow_pos_of_pos ht_pos _).le)
      calc
        K * (α + b - q * t ^ (q - 1)) * t ^ (p - q - r) ≤ K * (α + b) * t ^ (p - q - r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le hK_pos.le)
            (Real.rpow_pos_of_pos ht_pos _).le
        _ ≤ K * (α + b) * 1 :=
          mul_le_mul_of_nonneg_left hpqr_le (mul_nonneg hK_pos.le hαb_add.le)
        _ = K * (α + b) := mul_one _
    have hc4 := ht4 t ((le_max_right t_3 _).trans ((le_max_right _ _).trans ht_tail))
    rw [rpow_add_split ht_pos (show q - 2 = (q - p) + (p - 2) by ring),
      rpow_add_split ht_pos (show -r = (q - p) + (p - q - r) by ring),
      show b * q * (1 - q) * (t ^ (q - p) * t ^ (p - 2)) - a * b * t ^ (q - p) +
          K * b * (α + b - q * t ^ (q - 1)) * (t ^ (q - p) * t ^ (p - q - r)) =
        b * t ^ (q - p) *
          (q * (1 - q) * t ^ (p - 2) - a + K * (α + b - q * t ^ (q - 1)) * t ^ (p - q - r)) by
        ring]
    exact half_mul_sq_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hb_pos.le (Real.rpow_pos_of_pos ht_pos (q - p)).le) (by linarith))
  linarith

private lemma eventually_lyapunov_coercive_threshold {α b q : ℝ} (hb : b < α) (hq1 : q < 1) :
    ∃ t_c : ℝ, ∀ t ≥ t_c, (α - b) / 2 ≤ α - b - q * t ^ (q - 1) := by
  obtain ⟨t_c, htc⟩ :=
    eventually_mul_rpow_neg_le (sub_neg.mpr hq1) q ((α - b) / 2) (half_pos (sub_pos.mpr hb))
  exact ⟨t_c, fun t ht ↦ by linarith [htc t ht]⟩

/-- **Pointwise convergence rates in the fast-damping regime `0 < q < p / 2 ≤ 1`**: along any
classical solution on `[t₀, ∞)`, `g (x t) - minVal g = O(1 / t ^ (2 * q))` and
`‖deriv x t‖ = O(1 / t ^ q)` as `t → ∞` (including the boundary case `p = 2, a = q * (1 - q)`). -/
theorem isBigO_of_lt_half_p {g : H → ℝ} {α q a p t₀ : ℝ} {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty) (ht₀ : 0 < t₀) (hα : 0 < α)
    (hq0 : 0 < q) (hqp : q < p / 2) (hp2 : p ≤ 2) (ha : 0 < a)
    (hap : p = 2 → q * (1 - q) ≤ a)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ (2 * q)) ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ q) := by
  obtain ⟨x_star, hx_star⟩ := hg_argmin
  have hq1 : q < 1 := by linarith
  by_cases hp_crit : p ≤ q + 1
  · have hp_lt2 : p < 2 := by linarith
    obtain ⟨b, hb_pos, hb_lt, K, hK_pos, t₁, ht₁_gt, hineq⟩ :=
      lyapunovEnergy_deriv_add_div_rpow_le_const_mul hg_conv hg_diff hx_star ht₀ hα hq0 hq1 hp2 ha
        (Or.inl hp_lt2) hx
    have hr_eq : max q (p - q) = p - q := max_eq_right (by linarith)
    set E := lyapunovEnergy g α q a p b x_star x
    have hE_deriv : ∀ t ≥ t₁, HasDerivAt E (deriv E t) t := fun t ht ↦
      (hasDerivAt_lyapunovEnergy b x_star hg_diff ht₀ hx
        (ht₁_gt.trans_le ht)).differentiableAt.hasDerivAt
    have ht₁_pos : 0 < t₁ := ht₀.trans ht₁_gt
    set C := a * b / 2 * ‖x_star‖ ^ 2
    have hC_nn : 0 ≤ C := by positivity
    obtain ⟨C₃, hC₃_pos, t₂, ht₂_ge, hE_le⟩ : ∃ C₃ > 0, ∃ t₂ ≥ t₁, ∀ t ≥ t₂, E t ≤ C₃ := by
      rcases lt_or_eq_of_le hp_crit with hp_lt | hp_eq
      · have hr_lt : p - q < 1 := by linarith
        obtain ⟨C₃, hC₃_pos, t₂, ht₂_ge, hbound⟩ :=
          gronwall_rpow_lt_one_of_hasDerivAt (m := q - p) hr_lt hK_pos hC_nn ht₁_pos hE_deriv
            fun t ht ↦ by
              have h := hineq t ht
              have hrhs : a * b * t ^ (q - p) / 2 * ‖x_star‖ ^ 2 = C * t ^ (q - p) := by
                dsimp only [C]; ring
              rw [hr_eq, hrhs] at h
              exact h
        refine ⟨C₃, hC₃_pos, t₂, ht₂_ge, fun t ht ↦ ?_⟩
        simpa only [sub_add_sub_cancel', sub_self, Real.rpow_zero, mul_one] using hbound t ht
      · obtain ⟨C₃, hC₃_pos, t₂, ht₂_ge, hbound⟩ :=
          gronwall_inv_t_of_hasDerivAt (K := K) (m := -1) hC_nn ht₁_pos (by linarith) hE_deriv
            fun t ht ↦ by
              have h := hineq t ht
              have hr1 : max q (p - q) = 1 := by rw [hr_eq]; linarith
              have hqp1 : q - p = -1 := by linarith
              rw [hr1, Real.rpow_one, hqp1] at h
              have hrhs : a * b * t ^ (-1 : ℝ) / 2 * ‖x_star‖ ^ 2 = C * t ^ (-1 : ℝ) := by
                dsimp only [C]; ring
              rw [hrhs] at h
              exact h
        refine ⟨C₃, hC₃_pos, t₂, ht₂_ge, fun t ht ↦ ?_⟩
        simpa only [neg_add_cancel, Real.rpow_zero, mul_one] using hbound t ht
    obtain ⟨t_c, htc⟩ := eventually_lyapunov_coercive_threshold hb_lt hq1
    exact isBigO_of_lyapunovEnergy_le_const hx_star ha.le hb_pos (half_pos (sub_pos.mpr hb_lt))
      hC₃_pos (ht₁_pos.trans_le (ht₂_ge.trans (le_max_left t₂ t_c)))
      (fun t ht ↦ htc t ((le_max_right t₂ t_c).trans ht))
      (fun t ht ↦ hE_le t ((le_max_left t₂ t_c).trans ht))
  · push Not at hp_crit
    set b := α / 2
    have hb_pos : 0 < b := half_pos hα
    have hb_lt : b < α := half_lt_self hα
    have hαb_sub : 0 < α - b := sub_pos.mpr hb_lt
    have hq1_neg : q - 1 < 0 := sub_neg.mpr hq1
    obtain ⟨t_1, ht1_lim⟩ := eventually_mul_rpow_neg_le hq1_neg (2 * q) b hb_pos
    obtain ⟨t_2, ht2_lim⟩ := eventually_mul_rpow_neg_le hq1_neg q (α - b) hαb_sub
    obtain ⟨t_4, ht4_lim⟩ : ∃ t_4 : ℝ, ∀ t ≥ t_4, q * (1 - q) * t ^ (p - 2) - a ≤ 0 := by
      rcases lt_or_eq_of_le hp2 with hp_lt2 | rfl
      · obtain ⟨t_4, ht4⟩ :=
          eventually_mul_rpow_neg_le (sub_neg.mpr hp_lt2) (q * (1 - q)) a ha
        exact ⟨t_4, fun t ht ↦ by linarith [ht4 t ht]⟩
      · refine ⟨1, fun _ _ ↦ ?_⟩
        rw [sub_self, Real.rpow_zero, mul_one]
        linarith [hap rfl]
    set t₁ := max (t₀ + 1) (max t_1 (max t_2 t_4))
    have ht₁_gt : t₀ < t₁ := (lt_add_one t₀).trans_le (le_max_left _ _)
    have ht₁_pos : 0 < t₁ := ht₀.trans ht₁_gt
    set E := lyapunovEnergy g α q a p b x_star x
    have hE_deriv : ∀ t ≥ t₁, HasDerivAt E (deriv E t) t := fun t ht ↦
      (hasDerivAt_lyapunovEnergy b x_star hg_diff ht₀ hx
        (ht₁_gt.trans_le ht)).differentiableAt.hasDerivAt
    set C := a * b / 2 * ‖x_star‖ ^ 2
    have hineq_t : ∀ t ≥ t₁, deriv E t ≤ C * t ^ (q - p) := by
      intro t ht
      have ht_gt : t₀ < t := ht₁_gt.trans_le ht
      have ht_pos : 0 < t := ht₀.trans ht_gt
      have hbase := lyapunovEnergy_deriv_le (b := b) x_star hg_conv hg_diff ht₀ hb_pos.le hx ht_gt
      have hterm1 : (2 * q * t ^ (2 * q - 1) - b * t ^ q) * (g (x t) - g x_star) ≤ 0 := by
        have hc := ht1_lim t ((le_max_left t_1 _).trans ((le_max_right (t₀ + 1) _).trans ht))
        rw [rpow_add_split ht_pos (show 2 * q - 1 = q + (q - 1) by ring),
          show 2 * q * (t ^ q * t ^ (q - 1)) - b * t ^ q = t ^ q * (2 * q * t ^ (q - 1) - b) by
            ring]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos ht_pos q).le (by linarith))
          (sub_nonneg.mpr (mem_argminSet_iff.mp hx_star (x t)))
      have hterm2 : (b + q * t ^ (q - 1) - α) * t ^ q * ‖deriv x t‖ ^ 2 ≤ 0 := by
        have hc := ht2_lim t ((le_max_left t_2 _).trans ((le_max_right t_1 _).trans
          ((le_max_right (t₀ + 1) _).trans ht)))
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_pos_of_pos ht_pos q).le)
          (sq_nonneg _)
      have hterm3 :
          (a * (2 * q - p) * t ^ (2 * q - p - 1) - a * b * t ^ (q - p)) / 2 * ‖x t‖ ^ 2 ≤ 0 := by
        have h1 : a * (2 * q - p) * t ^ (2 * q - p - 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith))
            (Real.rpow_pos_of_pos ht_pos _).le
        have h2 : 0 ≤ a * b * t ^ (q - p) :=
          mul_nonneg (mul_nonneg ha.le hb_pos.le) (Real.rpow_pos_of_pos ht_pos _).le
        exact half_mul_sq_nonpos (by linarith)
      have hterm4 :
          (b * q * (1 - q) * t ^ (q - 2) - a * b * t ^ (q - p)) / 2 * ‖x t - x_star‖ ^ 2 ≤ 0 := by
        have hc := ht4_lim t ((le_max_right t_2 _).trans ((le_max_right t_1 _).trans
          ((le_max_right (t₀ + 1) _).trans ht)))
        rw [rpow_add_split ht_pos (show q - 2 = (q - p) + (p - 2) by ring),
          show b * q * (1 - q) * (t ^ (q - p) * t ^ (p - 2)) - a * b * t ^ (q - p) =
            b * t ^ (q - p) * (q * (1 - q) * t ^ (p - 2) - a) by ring]
        exact half_mul_sq_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hb_pos.le (Real.rpow_pos_of_pos ht_pos _).le) hc)
      have hrhs : a * b * t ^ (q - p) / 2 * ‖x_star‖ ^ 2 = C * t ^ (q - p) := by
        dsimp only [C]; ring
      dsimp only [E] at hbase ⊢
      linarith
    obtain ⟨C₃, hC₃_pos, hE_le⟩ :=
      exists_bound_of_hasDerivAt_le_rpow (C := C) (m := q - p) (by positivity) (by linarith)
        ht₁_pos hE_deriv hineq_t
    obtain ⟨t_c, htc⟩ := eventually_lyapunov_coercive_threshold hb_lt hq1
    exact isBigO_of_lyapunovEnergy_le_const hx_star ha.le hb_pos (half_pos hαb_sub) hC₃_pos
      (ht₁_pos.trans_le (le_max_left t₁ t_c))
      (fun t ht ↦ htc t ((le_max_right t₁ t_c).trans ht))
      (fun t ht ↦ hE_le t ((le_max_left t₁ t_c).trans ht))

/-- **Pointwise convergence rates in the slow-regularization regime `0 < p / 2 ≤ q < 1`**: along
any classical solution on `[t₀, ∞)`, `g (x t) - minVal g = O(1 / t ^ p)` and
`‖deriv x t‖ = O(1 / t ^ (p / 2))` as `t → ∞`. -/
theorem isBigO_of_half_p_le {g : H → ℝ} {α q a p t₀ : ℝ} {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty) (ht₀ : 0 < t₀) (hα : 0 < α)
    (hp0 : 0 < p) (hpq : p / 2 ≤ q) (hq1 : q < 1) (ha : 0 < a)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ p) ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ (p / 2)) := by
  obtain ⟨x_star, hx_star⟩ := hg_argmin
  have hq0 : 0 < q := by linarith
  have hp_lt2 : p < 2 := by linarith
  obtain ⟨b, hb_pos, hb_lt, K, hK_pos, t₁, ht₁_gt, hineq⟩ :=
    lyapunovEnergy_deriv_add_div_rpow_le_const_mul hg_conv hg_diff hx_star ht₀ hα hq0 hq1 hp_lt2.le
      ha (Or.inl hp_lt2) hx
  have hr_eq : max q (p - q) = q := max_eq_left (by linarith)
  set E := lyapunovEnergy g α q a p b x_star x
  have hE_deriv : ∀ t ≥ t₁, HasDerivAt E (deriv E t) t := fun t ht ↦
    (hasDerivAt_lyapunovEnergy b x_star hg_diff ht₀ hx
      (ht₁_gt.trans_le ht)).differentiableAt.hasDerivAt
  have ht₁_pos : 0 < t₁ := ht₀.trans ht₁_gt
  set C := a * b / 2 * ‖x_star‖ ^ 2
  obtain ⟨C₃, hC₃_pos, t₂, ht₂_ge, hE_le⟩ :=
    gronwall_rpow_lt_one_of_hasDerivAt (C := C) (m := q - p)
      hq1 hK_pos (by positivity) ht₁_pos hE_deriv fun t ht ↦ by
        have h := hineq t ht
        have hrhs : a * b * t ^ (q - p) / 2 * ‖x_star‖ ^ 2 = C * t ^ (q - p) := by
          dsimp only [C]; ring
        rw [hr_eq, hrhs] at h
        exact h
  obtain ⟨t_c, htc⟩ := eventually_lyapunov_coercive_threshold hb_lt hq1
  exact isBigO_of_lyapunovEnergy_le_rpow (q - p + q) p hx_star ha.le hb_pos
    (half_pos (sub_pos.mpr hb_lt)) hC₃_pos (ht₁_pos.trans_le (ht₂_ge.trans (le_max_left t₂ t_c)))
    (fun t ht ↦ htc t ((le_max_right t₂ t_c).trans ht))
    (fun t ht ↦ hE_le t ((le_max_left t₂ t_c).trans ht)) (by ring)

/-- **Combined pointwise asymptotic convergence rates for `0 < q < 1` and `0 < p ≤ 2`**: along any
classical solution on `[t₀, ∞)`, if `q < p / 2` then `g (x t) - minVal g = O(1 / t ^ (2 * q))` and
`‖deriv x t‖ = O(1 / t ^ q)`, while if `p / 2 ≤ q` then `g (x t) - minVal g = O(1 / t ^ p)` and
`‖deriv x t‖ = O(1 / t ^ (p / 2))`. -/
theorem pointwise_isBigO_estimates {g : H → ℝ} {α q a p t₀ : ℝ} {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty) (ht₀ : 0 < t₀) (hα : 0 < α)
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp2 : p ≤ 2) (ha : 0 < a)
    (hap : p = 2 → q * (1 - q) ≤ a)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    (q < p / 2 →
      ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ (2 * q)) ∧
        ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ q)) ∧
      (p / 2 ≤ q →
        ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ p) ∧
          ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ (p / 2))) :=
  ⟨fun hqp ↦ isBigO_of_lt_half_p hg_conv hg_diff hg_argmin ht₀ hα hq0 hqp hp2 ha hap hx,
    fun hpq ↦ isBigO_of_half_p_le hg_conv hg_diff hg_argmin ht₀ hα hp0 hpq hq1 ha hx⟩

/-- **Pointwise asymptotic convergence rates for the canonical global trajectory
`tikhonovTrajectory`** under the standing smoothness and local gradient-Lipschitz assumptions. -/
theorem tikhonovTrajectory_pointwise_isBigO_estimates {g : H → ℝ} {α q a p t₀ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (hg_lip : ∀ B : Set H, Bornology.IsBounded B → ∃ K : NNReal, LipschitzOnWith K (gradient g) B)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp2 : p ≤ 2)
    (ha : 0 < a) (hap : p = 2 → q * (1 - q) ≤ a) (u₀ v₀ : H) :
    (q < p / 2 →
      ((fun t ↦ g (tikhonovTrajectory g α q a p t₀ u₀ v₀ t) - minVal g) =O[atTop]
        fun t ↦ 1 / t ^ (2 * q)) ∧
      ((fun t ↦ ‖deriv (tikhonovTrajectory g α q a p t₀ u₀ v₀) t‖) =O[atTop]
        fun t ↦ 1 / t ^ q)) ∧
    (p / 2 ≤ q →
      ((fun t ↦ g (tikhonovTrajectory g α q a p t₀ u₀ v₀ t) - minVal g) =O[atTop]
        fun t ↦ 1 / t ^ p) ∧
      ((fun t ↦ ‖deriv (tikhonovTrajectory g α q a p t₀ u₀ v₀) t‖) =O[atTop]
        fun t ↦ 1 / t ^ (p / 2))) :=
  pointwise_isBigO_estimates hg_conv (hg_smooth.differentiable one_ne_zero) hg_argmin
    ht₀ hα hq0 hq1 hp0 hp2 ha hap
    (isTikhonovDynSysSolution_tikhonovTrajectory
      hg_conv hg_smooth hg_argmin hg_lip ht₀ hα hq0 ha hp0 u₀ v₀)

/-! ### Critical Damping `q = 1` with `α > 3` -/

/-- **Critical damping `q = 1, α > 3` pointwise rates for `0 < p ≤ 2`**: along any classical
solution on `[t₀, ∞)`, `g (x t) - minVal g = O(1 / t ^ p)` and
`‖deriv x t‖ = O(1 / t ^ (p / 2))` as `t → ∞`. -/
theorem isBigO_of_q_eq_one_le_two {g : H → ℝ} {α a p t₀ : ℝ} {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty) (ht₀ : 0 < t₀) (hα : 3 < α)
    (hp0 : 0 < p) (hp2 : p ≤ 2) (ha : 0 < a)
    (hx : IsTikhonovDynSysSolution g α 1 a p t₀ u₀ v₀ x) :
    ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ p) ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ (p / 2)) := by
  obtain ⟨x_star, hx_star⟩ := hg_argmin
  set b := (α + 1) / 2
  have hb_gt2 : 2 < b := by dsimp only [b]; linarith
  have hb_pos : 0 < b := by linarith
  have hb_lt : b < α - 1 := by dsimp only [b]; linarith
  have hαb1 : 0 < α + b - 1 := by linarith
  set K := min (b - 2) (min (α - 1 - b) (a / (α + b - 1))) / 2
  have hmin_pos : 0 < min (b - 2) (min (α - 1 - b) (a / (α + b - 1))) :=
    lt_min (sub_pos.mpr hb_gt2) (lt_min (sub_pos.mpr hb_lt) (div_pos ha hαb1))
  have hK_pos : 0 < K := half_pos hmin_pos
  have hK_lt_min : K < min (b - 2) (min (α - 1 - b) (a / (α + b - 1))) := half_lt_self hmin_pos
  have hKb2 : K < b - 2 := (lt_min_iff.mp hK_lt_min).1
  have hKα : K < α - 1 - b := (lt_min_iff.mp (lt_min_iff.mp hK_lt_min).2).1
  have hKa : K * (α + b - 1) < a :=
    (lt_div_iff₀ hαb1).mp ((lt_min_iff.mp (lt_min_iff.mp hK_lt_min).2).2)
  set t₁ := max (t₀ + 1) 1
  have ht₁_gt : t₀ < t₁ := (lt_add_one t₀).trans_le (le_max_left _ _)
  have ht₁_pos : 0 < t₁ := ht₀.trans ht₁_gt
  set E := lyapunovEnergy g α 1 a p b x_star x
  have hE_deriv : ∀ t ≥ t₁, HasDerivAt E (deriv E t) t := fun t ht ↦
    (hasDerivAt_lyapunovEnergy b x_star hg_diff ht₀ hx
      (ht₁_gt.trans_le ht)).differentiableAt.hasDerivAt
  set C := a * b / 2 * ‖x_star‖ ^ 2
  have hineq_t : ∀ t ≥ t₁, deriv E t + (K / t) * E t ≤ C * t ^ (1 - p) := by
    intro t ht
    have ht_gt : t₀ < t := ht₁_gt.trans_le ht
    have ht_pos : 0 < t := ht₀.trans ht_gt
    have ht_one : 1 ≤ t := (le_max_right _ _).trans ht
    have hbase := lyapunovEnergy_deriv_add_div_rpow_le (b := b) (K := K) 1 x_star
      hg_conv hg_diff ht₀ hb_pos.le hK_pos.le hx ht_gt
    rw [Real.rpow_one] at hbase
    refine hbase.trans ?_
    norm_num
    have hterm1 : (2 * t - b * t + K * t) * (g (x t) - g x_star) ≤ 0 := by
      rw [show 2 * t - b * t + K * t = (2 - b + K) * t by ring]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le)
        (sub_nonneg.mpr (mem_argminSet_iff.mp hx_star (x t)))
    have hterm2 : (b + 1 - α + K) * t * ‖deriv x t‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le) (sq_nonneg _)
    have hterm3 :
        (a * (2 - p) * t ^ (2 - p - 1) - a * b * t ^ (1 - p) +
          a * K * t ^ (2 - p - 1)) / 2 * ‖x t‖ ^ 2 ≤ 0 := by
      rw [show (2 - p - 1 : ℝ) = 1 - p by ring,
        show a * (2 - p) * t ^ (1 - p) - a * b * t ^ (1 - p) + a * K * t ^ (1 - p) =
          a * t ^ (1 - p) * (2 - p - b + K) by ring]
      exact half_mul_sq_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg ha.le (Real.rpow_pos_of_pos ht_pos _).le) (by linarith))
    have hterm4 :
        (-(a * b * t ^ (1 - p)) + K * b * (α + b - 1) * t ^ (-1 : ℝ)) / 2 *
          ‖x t - x_star‖ ^ 2 ≤ 0 := by
      have hK_le : K * (α + b - 1) * t ^ (p - 2) ≤ K * (α + b - 1) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (rpow_le_one_of_nonpos ht_one (by linarith)) (mul_nonneg hK_pos.le hαb1.le)
      rw [rpow_add_split ht_pos (show (-1 : ℝ) = (1 - p) + (p - 2) by ring),
        show -(a * b * t ^ (1 - p)) + K * b * (α + b - 1) * (t ^ (1 - p) * t ^ (p - 2)) =
          b * t ^ (1 - p) * (K * (α + b - 1) * t ^ (p - 2) - a) by ring]
      exact half_mul_sq_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hb_pos.le (Real.rpow_pos_of_pos ht_pos _).le) (by linarith))
    have hrhs : a * b * t ^ (1 - p) / 2 * ‖x_star‖ ^ 2 = C * t ^ (1 - p) := by
      dsimp only [C]; ring
    linarith
  obtain ⟨C₃, hC₃_pos, t₂, ht₂_ge, hE_le⟩ :=
    gronwall_inv_t_of_hasDerivAt (C := C) (m := 1 - p)
      (by positivity) ht₁_pos (by linarith) hE_deriv hineq_t
  refine isBigO_of_lyapunovEnergy_le_rpow (α := α) (q := 1) (p := p) (1 - p + 1) p
    (δ := α - 1 - b) hx_star ha.le hb_pos (sub_pos.mpr hb_lt) hC₃_pos (ht₁_pos.trans_le ht₂_ge)
    (fun t _ ↦ ?_) hE_le (by ring)
  rw [show (1 - 1 : ℝ) = 0 by ring, Real.rpow_zero, mul_one]; linarith

/-- **Critical damping `q = 1, α > 3` pointwise rates for `p ≥ 2`**: along any classical solution
on `[t₀, ∞)`, `g (x t) - minVal g = O(1 / t ^ 2)` and `‖deriv x t‖ = O(1 / t)` as `t → ∞`. -/
theorem isBigO_of_q_eq_one_two_le {g : H → ℝ} {α a p t₀ : ℝ} {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty) (ht₀ : 0 < t₀) (hα : 3 < α)
    (hp2 : 2 ≤ p) (ha : 0 < a)
    (hx : IsTikhonovDynSysSolution g α 1 a p t₀ u₀ v₀ x) :
    ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ 2) ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t) := by
  suffices h :
      ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ (2 : ℝ)) ∧
        ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ ((2 : ℝ) / 2)) by
    refine ⟨h.1.congr' EventuallyEq.rfl ?_, h.2.congr' EventuallyEq.rfl ?_⟩
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _ using by rw [Real.rpow_two]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      rw [show (2 : ℝ) / 2 = 1 by ring, Real.rpow_one]
  rcases eq_or_lt_of_le hp2 with rfl | hp_gt2
  · exact isBigO_of_q_eq_one_le_two hg_conv hg_diff hg_argmin ht₀ hα two_pos le_rfl ha hx
  · obtain ⟨x_star, hx_star⟩ := hg_argmin
    set b := (α + 1) / 2
    have hb_gt2 : 2 < b := by dsimp only [b]; linarith
    have hb_pos : 0 < b := by linarith
    have hb_lt : b < α - 1 := by dsimp only [b]; linarith
    set t₁ := t₀ + 1
    have ht₁_gt : t₀ < t₁ := lt_add_one t₀
    have ht₁_pos : 0 < t₁ := ht₀.trans ht₁_gt
    set E := lyapunovEnergy g α 1 a p b x_star x
    have hE_deriv : ∀ t ≥ t₁, HasDerivAt E (deriv E t) t := fun t ht ↦
      (hasDerivAt_lyapunovEnergy b x_star hg_diff ht₀ hx
        (ht₁_gt.trans_le ht)).differentiableAt.hasDerivAt
    set C := a * b / 2 * ‖x_star‖ ^ 2
    have hineq_t : ∀ t ≥ t₁, deriv E t ≤ C * t ^ (1 - p) := by
      intro t ht
      have ht_gt : t₀ < t := ht₁_gt.trans_le ht
      have ht_pos : 0 < t := ht₀.trans ht_gt
      refine (lyapunovEnergy_deriv_le (b := b) x_star hg_conv hg_diff ht₀ hb_pos.le hx ht_gt).trans
        ?_
      norm_num
      have hterm1 : (2 * t - b * t) * (g (x t) - g x_star) ≤ 0 := by
        rw [show 2 * t - b * t = (2 - b) * t by ring]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le)
          (sub_nonneg.mpr (mem_argminSet_iff.mp hx_star (x t)))
      have hterm2 : (b + 1 - α) * t * ‖deriv x t‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le) (sq_nonneg _)
      have h2 : 0 ≤ a * b * t ^ (1 - p) :=
        mul_nonneg (mul_nonneg ha.le hb_pos.le) (Real.rpow_pos_of_pos ht_pos _).le
      have hterm3 :
          (a * (2 - p) * t ^ (2 - p - 1) - a * b * t ^ (1 - p)) / 2 * ‖x t‖ ^ 2 ≤ 0 := by
        have h1 : a * (2 - p) * t ^ (2 - p - 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith))
            (Real.rpow_pos_of_pos ht_pos _).le
        exact half_mul_sq_nonpos (by linarith)
      have hterm4 : -(a * b * t ^ (1 - p)) / 2 * ‖x t - x_star‖ ^ 2 ≤ 0 :=
        half_mul_sq_nonpos (by linarith)
      have hrhs : a * b * t ^ (1 - p) / 2 * ‖x_star‖ ^ 2 = C * t ^ (1 - p) := by
        dsimp only [C]; ring
      linarith
    obtain ⟨C₃, hC₃_pos, hE_le⟩ :=
      exists_bound_of_hasDerivAt_le_rpow (C := C) (m := 1 - p)
        (by positivity) (by linarith) ht₁_pos hE_deriv hineq_t
    have h := isBigO_of_lyapunovEnergy_le_const (α := α) (q := 1) (p := p) (δ := α - 1 - b)
      hx_star ha.le hb_pos (sub_pos.mpr hb_lt) hC₃_pos ht₁_pos
      (fun t _ ↦ by rw [show (1 - 1 : ℝ) = 0 by ring, Real.rpow_zero, mul_one]; linarith) hE_le
    simpa only [mul_one, div_self (two_ne_zero' ℝ)] using h

end PointwiseEstimates

end Papers.arxiv_2202_08980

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
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2202_08980.LyapunovEnergy
public import Papers.arxiv_2202_08980.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2 Integral and Pointwise Estimates in the Weak-Convergence Regime (`p > q + 1`)

This module formalizes Theorem 4 and Remark 5 of
`arXiv:2202.08980v1`, establishing trajectory boundedness, $L^1([t_0, \infty))$ integral
dissipation bounds, and pointwise asymptotic rates in the regime $q + 1 < p \le 2$ as well as the
classical $q = 1$, $p > 2$ cases with $\alpha > 3$ and critical $\alpha = 3$.

## Main declarations

* `Papers.arxiv_2202_08980.lyapunovEnergy_deriv_add_dissipation_le`: the asymptotic Lyapunov
  dissipation differential inequality `\eqref{e1}` for any $0 < b < \alpha$ under
  $0 < q \le 1$ and $q + 1 < p \le 2$ (with $a \ge q(1 - q)$ when $p = 2$).
* `Papers.arxiv_2202_08980.integral_and_pointwise_estimates` and
  `tikhonovTrajectory_integral_and_pointwise_estimates`: Theorem 4, proving boundedness of $x$
  on $[t_0, \infty)$,
  $t^q \|\dot{x}(t)\|^2 \in L^1([t_0, \infty))$,
  $t^q (g(x(t)) - \min g) \in L^1([t_0, \infty))$,
  $\|\dot{x}(t)\| = O(1 / t^q)$, and $g(x(t)) - \min g = O(1 / t^{2q})$.
* `Papers.arxiv_2202_08980.integral_and_pointwise_estimates_of_q_eq_one` and
  `Papers.arxiv_2202_08980.tikhonovTrajectory_integral_and_pointwise_estimates_of_q_eq_one`:
  first part of Remark 5 ($q = 1$, $p > 2$, $\alpha > 3$), establishing all five conclusions via
  $b = (\alpha + 1) / 2 \in (2, \alpha - 1)$.
* `Papers.arxiv_2202_08980.pointwise_estimates_of_q_eq_one_alpha_eq_three` and
  `Papers.arxiv_2202_08980.tikhonovTrajectory_pointwise_estimates_of_q_eq_one_alpha_eq_three`:
  second part of Remark 5 ($q = 1$, $p > 2$, $\alpha = 3$), establishing boundedness of $x$ on
  $[t_0, \infty)$, $\|\dot{x}(t)\| = O(1 / t)$, and $g(x(t)) - \min g = O(1 / t^2)$ via $b = 2$.

## Source correspondence

* Differential inequality `\eqref{e1}`, integrated bound `\eqref{e2}`, $L^1$ estimate
  `\eqref{L1est}`, and Theorem 4 (, `arXiv:2202.08980v1`, Section 2,
  `strconv1.tex` L385–487): `lyapunovEnergy_deriv_add_dissipation_le`,
  `integral_and_pointwise_estimates`, `tikhonovTrajectory_integral_and_pointwise_estimates`.
* Remark 5 (`strconv1.tex` L489–492): `integral_and_pointwise_estimates_of_q_eq_one`,
  `tikhonovTrajectory_integral_and_pointwise_estimates_of_q_eq_one`,
  `pointwise_estimates_of_q_eq_one_alpha_eq_three`,
  `tikhonovTrajectory_pointwise_estimates_of_q_eq_one_alpha_eq_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_08980

open Asymptotics Filter InnerProductSpace MeasureTheory Set
open scoped Gradient NNReal Topology

section DissipationIntegration

private lemma intervalIntegral_inv_rpow_le {r t₁ T : ℝ} (hr : 1 < r) (ht₁ : 0 < t₁)
    (hT : t₁ ≤ T) :
    (∫ s in t₁..T, 1 / s ^ r) ≤ t₁ ^ (-(r - 1)) / (r - 1) := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hT_pos : 0 < T := ht₁.trans_le hT
  let G : ℝ → ℝ := fun s ↦ -(s ^ (-(r - 1)) / (r - 1))
  have hderiv : ∀ s ∈ Set.uIcc t₁ T, HasDerivAt G (1 / s ^ r) s := by
    intro s hs
    rw [uIcc_of_le hT] at hs
    have hs_pos : 0 < s := ht₁.trans_le hs.1
    have hd := ((Real.hasDerivAt_rpow_const (x := s) (p := -(r - 1))
      (Or.inl hs_pos.ne')).div_const (r - 1)).neg
    refine hd.congr_deriv ?_
    have hexp : -(r - 1) - 1 = -r := by ring
    rw [hexp, Real.rpow_neg hs_pos.le r]
    have hne : r - 1 ≠ 0 := hr1.ne'
    field_simp
  have hcont : ContinuousOn (fun s : ℝ ↦ 1 / s ^ r) (Set.uIcc t₁ T) := by
    rw [uIcc_of_le hT]
    refine continuousOn_const.div ?_ fun s hs ↦ (Real.rpow_pos_of_pos (ht₁.trans_le hs.1) r).ne'
    exact continuousOn_id.rpow_const fun s hs ↦ Or.inl (ht₁.trans_le hs.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hnonneg : 0 ≤ T ^ (-(r - 1)) / (r - 1) :=
    div_nonneg (Real.rpow_pos_of_pos hT_pos _).le hr1.le
  simp only [G]
  linarith

private lemma hasDerivAt_intervalIntegral_of_continuousOn_Ioi {f : ℝ → ℝ} {t₀ t₁ u : ℝ}
    (hf : ContinuousOn f (Set.Ioi t₀)) (ht₁ : t₀ < t₁) (hu : t₁ ≤ u) :
    HasDerivAt (fun T ↦ ∫ s in t₁..T, f s) (f u) u := by
  have hu_gt : t₀ < u := ht₁.trans_le hu
  have hsub : Set.uIcc t₁ u ⊆ Set.Ioi t₀ := by
    rw [uIcc_of_le hu]
    exact fun s hs ↦ ht₁.trans_le hs.1
  have hint : IntervalIntegrable f volume t₁ u := (hf.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter f (𝓝 u) volume :=
    hf.stronglyMeasurableAtFilter isOpen_Ioi u hu_gt
  have hcont : ContinuousAt f u := (hf u hu_gt).continuousAt (Ioi_mem_nhds hu_gt)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

private lemma integrableOn_Ici_of_continuousOn_Ioi_and_intervalIntegral_le {f : ℝ → ℝ}
    {t₀ t₁ B : ℝ} (hf_Icc : IntegrableOn f (Set.Icc t₀ t₁) volume)
    (hf_cont : ContinuousOn f (Set.Ioi t₀)) (ht₁ : t₀ < t₁)
    (hf_nn : ∀ s ≥ t₁, 0 ≤ f s)
    (hbound : ∀ T ≥ t₁, (∫ s in t₁..T, f s) ≤ B) :
    IntegrableOn f (Set.Ici t₀) volume := by
  have hf_Ioi : IntegrableOn f (Set.Ioi t₁) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded B t₁ (b := fun T : ℝ ↦ T)
      (l := atTop) ?_ tendsto_id ?_
    · intro T
      rcases le_or_gt T t₁ with hle | hgt
      · rw [Ioc_eq_empty hle.not_gt]
        exact integrableOn_empty
      · have hsub : Set.Icc t₁ T ⊆ Set.Ioi t₀ := fun s hs ↦ ht₁.trans_le hs.1
        exact (hf_cont.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · refine eventually_atTop.mpr ⟨t₁, fun T hT ↦ ?_⟩
      have heq : Set.EqOn (fun s ↦ ‖f s‖) f (Set.uIcc t₁ T) := by
        rw [uIcc_of_le hT]
        exact fun s hs ↦ Real.norm_of_nonneg (hf_nn s hs.1)
      rw [intervalIntegral.integral_congr heq]
      exact hbound T hT
  rw [← Icc_union_Ici_eq_Ici ht₁.le]
  refine hf_Icc.union ?_
  rwa [integrableOn_Ici_iff_integrableOn_Ioi]

private lemma isBounded_Ici_of_sub_norm_le {H : Type*} [NormedAddCommGroup H]
    {x : ℝ → H} {t₀ t₁ R : ℝ} {x_star : H}
    (hx_cont : ContinuousOn x (Set.Ici t₀)) (ht₁ : t₀ ≤ t₁)
    (hbound : ∀ t ≥ t₁, ‖x t - x_star‖ ≤ R) :
    Bornology.IsBounded (x '' Set.Ici t₀) := by
  rw [← Icc_union_Ici_eq_Ici ht₁, Set.image_union]
  have hbdd_left : Bornology.IsBounded (x '' Set.Icc t₀ t₁) :=
    (isCompact_Icc.image_of_continuousOn (hx_cont.mono Icc_subset_Ici_self)).isBounded
  have hbdd_right : Bornology.IsBounded (x '' Set.Ici t₁) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : H)]
    refine ⟨‖x_star‖ + R, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖x t‖ ≤ ‖x_star‖ + ‖x t - x_star‖ := by
      simpa only [add_comm ‖x_star‖] using norm_le_insert' (x t) x_star
    linarith [hbound t ht]
  exact hbdd_left.union hbdd_right

private lemma estimates_of_dissipation_ineq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {α q a p b δ C₁ C₂ t₀ t₁ : ℝ}
    {u₀ v₀ x_star : H} {x : ℝ → H}
    (hg_diff : Differentiable ℝ g) (hx_star : x_star ∈ argminSet g)
    (ht₀ : 0 < t₀) (ht₁ : t₀ < t₁) (hpq : q + 1 < p)
    (ha : 0 ≤ a) (hb0 : 0 < b) (hδ : 0 < δ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
    (hcoef : ∀ t ≥ t₁, δ ≤ α - b - q * t ^ (q - 1))
    (hdissip : ∀ t ≥ t₁,
      deriv (lyapunovEnergy g α q a p b x_star x) t +
        C₁ * t ^ q * (g (x t) - g x_star) +
        C₂ * t ^ q * ‖deriv x t‖ ^ 2 ≤
        a * b * ‖x_star‖ ^ 2 / 2 * (1 / t ^ (p - q))) :
    Bornology.IsBounded (x '' Set.Ici t₀) ∧
      IntegrableOn (fun t ↦ t ^ q * ‖deriv x t‖ ^ 2) (Set.Ici t₀) MeasureTheory.volume ∧
      IntegrableOn (fun t ↦ t ^ q * (g (x t) - minVal g)) (Set.Ici t₀) MeasureTheory.volume ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ q) ∧
      ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ (2 * q)) := by
  have ht₁_pos : 0 < t₁ := ht₀.trans ht₁
  have hpq1 : 1 < p - q := by linarith
  have hmin_eq : minVal g = g x_star := minVal_eq_of_mem_argminSet hx_star
  have hg_cont : Continuous g := hg_diff.continuous
  have hg_nn : ∀ y : H, 0 ≤ g y - g x_star :=
    fun y ↦ sub_nonneg.mpr (mem_argminSet_iff.mp hx_star y)
  let E : ℝ → ℝ := lyapunovEnergy g α q a p b x_star x
  let f₁ : ℝ → ℝ := fun s ↦ s ^ q * (g (x s) - g x_star)
  let f₂ : ℝ → ℝ := fun s ↦ s ^ q * ‖deriv x s‖ ^ 2
  let f₃ : ℝ → ℝ := fun s ↦ 1 / s ^ (p - q)
  let K₃ : ℝ := a * b * ‖x_star‖ ^ 2 / 2
  let F : ℝ → ℝ := fun T ↦
    E T + C₁ * (∫ s in t₁..T, f₁ s) + C₂ * (∫ s in t₁..T, f₂ s) - K₃ * (∫ s in t₁..T, f₃ s)
  have hrpow_Ioi (r : ℝ) : ContinuousOn (fun s : ℝ ↦ s ^ r) (Set.Ioi t₀) :=
    continuousOn_id.rpow_const fun s hs ↦ Or.inl (ht₀.trans hs).ne'
  have hx_Ioi : ContinuousOn x (Set.Ioi t₀) := hx.continuousOn.mono Ioi_subset_Ici_self
  have hf₁_cont : ContinuousOn f₁ (Set.Ioi t₀) :=
    (hrpow_Ioi q).mul ((hg_cont.comp_continuousOn hx_Ioi).sub continuousOn_const)
  have hf₂_cont : ContinuousOn f₂ (Set.Ioi t₀) :=
    (hrpow_Ioi q).mul (hx.continuous_deriv_on_Ioi.norm.pow 2)
  have hf₃_cont : ContinuousOn f₃ (Set.Ioi t₀) :=
    continuousOn_const.div (hrpow_Ioi (p - q)) fun s hs ↦
      (Real.rpow_pos_of_pos (ht₀.trans hs) _).ne'
  have hF_deriv : ∀ u ∈ Set.Ici t₁,
      HasDerivAt F (deriv E u + C₁ * f₁ u + C₂ * f₂ u - K₃ * f₃ u) u := by
    intro u hu
    have hE_d : HasDerivAt E (deriv E u) u :=
      (hasDerivAt_lyapunovEnergy b x_star hg_diff ht₀ hx
        (ht₁.trans_le hu)).differentiableAt.hasDerivAt
    have hd₁ := (hasDerivAt_intervalIntegral_of_continuousOn_Ioi hf₁_cont ht₁ hu).const_mul C₁
    have hd₂ := (hasDerivAt_intervalIntegral_of_continuousOn_Ioi hf₂_cont ht₁ hu).const_mul C₂
    have hd₃ := (hasDerivAt_intervalIntegral_of_continuousOn_Ioi hf₃_cont ht₁ hu).const_mul K₃
    exact (((hE_d.add hd₁).add hd₂).sub hd₃).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hF_antitone : AntitoneOn F (Set.Ici t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t₁)
      (fun u hu ↦ (hF_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hF_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    have hu_mem : u ∈ Set.Ici t₁ := interior_subset hu
    rw [(hF_deriv u hu_mem).deriv]
    have hd := hdissip u hu_mem
    simp only [E, f₁, f₂, f₃, K₃] at hd ⊢
    linarith
  let M : ℝ := E t₁ + K₃ * (t₁ ^ (-(p - q - 1)) / (p - q - 1))
  have hf₁_nn : ∀ s ≥ t₁, 0 ≤ f₁ s := fun s hs ↦
    mul_nonneg (Real.rpow_pos_of_pos (ht₁_pos.trans_le hs) q).le (hg_nn (x s))
  have hf₂_nn : ∀ s ≥ t₁, 0 ≤ f₂ s := fun s hs ↦
    mul_nonneg (Real.rpow_pos_of_pos (ht₁_pos.trans_le hs) q).le (sq_nonneg _)
  have hE_nn : ∀ T ≥ t₁, 0 ≤ E T := fun T hT ↦
    lyapunovEnergy_nonneg hx_star ha hb0.le (ht₁_pos.trans_le hT) (hδ.le.trans (hcoef T hT))
  have hsum_le : ∀ T ≥ t₁,
      E T + C₁ * (∫ s in t₁..T, f₁ s) + C₂ * (∫ s in t₁..T, f₂ s) ≤ M := by
    intro T hT
    have hFT : F T ≤ F t₁ := hF_antitone self_mem_Ici hT hT
    have hFt₁ : F t₁ = E t₁ := by simp [F]
    have hK₃_nn : 0 ≤ K₃ := by
      have hb_nn : 0 ≤ b := hb0.le
      positivity
    have hf₃_le : K₃ * (∫ s in t₁..T, f₃ s) ≤ K₃ * (t₁ ^ (-(p - q - 1)) / (p - q - 1)) :=
      mul_le_mul_of_nonneg_left (intervalIntegral_inv_rpow_le hpq1 ht₁_pos hT) hK₃_nn
    simp only [F, M] at hFT hFt₁ ⊢
    linarith
  have hE_le : ∀ T ≥ t₁, E T ≤ M := by
    intro T hT
    have hi₁ : 0 ≤ ∫ s in t₁..T, f₁ s :=
      intervalIntegral.integral_nonneg hT fun s hs ↦ hf₁_nn s hs.1
    have hi₂ : 0 ≤ ∫ s in t₁..T, f₂ s :=
      intervalIntegral.integral_nonneg hT fun s hs ↦ hf₂_nn s hs.1
    have hc₁ : 0 ≤ C₁ * (∫ s in t₁..T, f₁ s) := mul_nonneg hC₁.le hi₁
    have hc₂ : 0 ≤ C₂ * (∫ s in t₁..T, f₂ s) := mul_nonneg hC₂.le hi₂
    linarith [hsum_le T hT]
  have hM_nn : 0 ≤ M := (hE_nn t₁ le_rfl).trans (hE_le t₁ le_rfl)
  have hf₁_int_le : ∀ T ≥ t₁, (∫ s in t₁..T, f₁ s) ≤ M / C₁ := by
    intro T hT
    rw [le_div_iff₀' hC₁]
    have hi₂ : 0 ≤ C₂ * (∫ s in t₁..T, f₂ s) :=
      mul_nonneg hC₂.le (intervalIntegral.integral_nonneg hT fun s hs ↦ hf₂_nn s hs.1)
    linarith [hsum_le T hT, hE_nn T hT]
  have hf₂_int_le : ∀ T ≥ t₁, (∫ s in t₁..T, f₂ s) ≤ M / C₂ := by
    intro T hT
    rw [le_div_iff₀' hC₂]
    have hi₁ : 0 ≤ C₁ * (∫ s in t₁..T, f₁ s) :=
      mul_nonneg hC₁.le (intervalIntegral.integral_nonneg hT fun s hs ↦ hf₁_nn s hs.1)
    linarith [hsum_le T hT, hE_nn T hT]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine isBounded_Ici_of_sub_norm_le (x_star := x_star) hx.continuousOn ht₁.le
      (R := Real.sqrt (2 * M / (b * δ))) fun t ht ↦ ?_
    have ht_pos : 0 < t := ht₁_pos.trans_le ht
    have h1 : 0 ≤ t ^ (2 * q) * (g (x t) - g x_star) :=
      mul_nonneg (Real.rpow_pos_of_pos ht_pos (2 * q)).le (hg_nn (x t))
    have h2 : 0 ≤ a / (2 * t ^ (p - 2 * q)) * ‖x t‖ ^ 2 :=
      mul_nonneg (div_nonneg ha (mul_nonneg zero_le_two (Real.rpow_pos_of_pos ht_pos _).le))
        (sq_nonneg _)
    have h3 : 0 ≤ (1 / 2 : ℝ) * ‖b • (x t - x_star) + t ^ q • deriv x t‖ ^ 2 := by positivity
    have h4 : b * δ / 2 * ‖x t - x_star‖ ^ 2 ≤
        b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - x_star‖ ^ 2 := by
      have hcoef_t := hcoef t ht
      gcongr
    have hEt : E t ≤ M := hE_le t ht
    simp only [E, lyapunovEnergy_apply] at hEt
    have hbd_pos : 0 < b * δ := mul_pos hb0 hδ
    have hsq : ‖x t - x_star‖ ^ 2 ≤ 2 * M / (b * δ) := by
      rw [le_div_iff₀ hbd_pos]
      linarith
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  · have hrpow_Icc : ContinuousOn (fun s : ℝ ↦ s ^ q) (Set.Icc t₀ t₁) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (ht₀.trans_le hs.1).ne'
    have hf₂_within_cont :
        ContinuousOn (fun s ↦ s ^ q * ‖derivWithin x (Set.Ici t₀) s‖ ^ 2) (Set.Icc t₀ t₁) :=
      hrpow_Icc.mul ((hx.continuousOn_derivWithin.mono Icc_subset_Ici_self).norm.pow 2)
    have hf₂_Ioo : IntegrableOn f₂ (Set.Ioo t₀ t₁) volume := by
      refine (hf₂_within_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_
        measurableSet_Ioo
      intro s hs
      simp only [f₂, hx.derivWithin_eq_deriv_of_gt hs.1]
    have hf₂_Icc : IntegrableOn f₂ (Set.Icc t₀ t₁) volume := by
      rwa [integrableOn_Icc_iff_integrableOn_Ioo]
    exact integrableOn_Ici_of_continuousOn_Ioi_and_intervalIntegral_le
      hf₂_Icc hf₂_cont ht₁ hf₂_nn hf₂_int_le
  · simp_rw [hmin_eq]
    have hrpow_Icc : ContinuousOn (fun s : ℝ ↦ s ^ q) (Set.Icc t₀ t₁) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (ht₀.trans_le hs.1).ne'
    have hf₁_Icc_cont : ContinuousOn f₁ (Set.Icc t₀ t₁) :=
      hrpow_Icc.mul
        (((hg_cont.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self)).sub
          continuousOn_const))
    exact integrableOn_Ici_of_continuousOn_Ioi_and_intervalIntegral_le
      hf₁_Icc_cont.integrableOn_Icc hf₁_cont ht₁ hf₁_nn hf₁_int_le
  · refine IsBigO.of_bound (Real.sqrt ((4 + 4 * b / δ) * M)) ?_
    refine eventually_atTop.mpr ⟨t₁, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := ht₁_pos.trans_le ht
    have htq_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht_pos q
    have hsq_le : (t ^ q * ‖deriv x t‖) ^ 2 ≤ (4 + 4 * b / δ) * M := by
      have h2q : (t ^ q * ‖deriv x t‖) ^ 2 = t ^ (2 * q) * ‖deriv x t‖ ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (t ^ q) 2, ← Real.rpow_mul ht_pos.le, Nat.cast_ofNat,
          mul_comm q 2]
      rw [h2q]
      have hv := norm_deriv_sq_le_of_lyapunovEnergy (p := p) (x := x)
        hx_star ha hb0 hδ ht_pos (hcoef t ht)
      exact hv.trans (mul_le_mul_of_nonneg_left (hE_le t ht) (by positivity))
    have hprod_le : t ^ q * ‖deriv x t‖ ≤ Real.sqrt ((4 + 4 * b / δ) * M) := by
      rw [← Real.sqrt_sq (mul_nonneg htq_pos.le (norm_nonneg _))]
      exact Real.sqrt_le_sqrt hsq_le
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (one_div_nonneg.mpr htq_pos.le),
      mul_one_div, le_div_iff₀' htq_pos]
    exact hprod_le
  · simp_rw [hmin_eq]
    refine IsBigO.of_bound M ?_
    refine eventually_atTop.mpr ⟨t₁, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := ht₁_pos.trans_le ht
    have ht2q_pos : 0 < t ^ (2 * q) := Real.rpow_pos_of_pos ht_pos (2 * q)
    have hgap := (sub_le_of_lyapunovEnergy x_star x ha hb0.le ht_pos
      (hδ.le.trans (hcoef t ht))).trans (hE_le t ht)
    rw [Real.norm_of_nonneg (hg_nn (x t)), Real.norm_of_nonneg (one_div_nonneg.mpr ht2q_pos.le),
      mul_one_div, le_div_iff₀' ht2q_pos]
    exact hgap

end DissipationIntegration

/-! ### Asymptotic Differential Inequality `\eqref{e1}` and Integral-Pointwise Estimates -/

section IntegralOEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Lyapunov dissipation differential inequality** (`\eqref{e1}`): when $0 < b < \alpha$,
$0 < q \le 1$, $q + 1 < p \le 2$, and $q(1 - q) \le a$ for $p = 2$, there exist $C_1 > 0$,
$C_2 > 0$, and $t_1 > t_0$ such that for all $t \ge t_1$, $\mathcal{E}(t) \ge 0$,
$\alpha - b - q t^{q-1} \ge (\alpha - b) / 2$, and
$$\dot{\mathcal{E}}(t) + C_1 t^q (g(x(t)) - g(x^*)) + C_2 t^q \|\dot{x}(t)\|^2
  \le \frac{a b \|x^*\|^2}{2} \frac{1}{t^{p-q}}.$$ -/
theorem lyapunovEnergy_deriv_add_dissipation_le {g : H → ℝ} {α q a p b t₀ : ℝ}
    {u₀ v₀ x_star : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hx_star : x_star ∈ argminSet g) (ht₀ : 0 < t₀)
    (hb0 : 0 < b) (hbα : b < α)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hpq : q + 1 < p) (hp2 : p ≤ 2)
    (ha : 0 < a) (hap : p = 2 → q * (1 - q) ≤ a)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ t₁ > t₀, ∀ t ≥ t₁,
      0 ≤ lyapunovEnergy g α q a p b x_star x t ∧
        (α - b) / 2 ≤ α - b - q * t ^ (q - 1) ∧
        deriv (lyapunovEnergy g α q a p b x_star x) t +
          C₁ * t ^ q * (g (x t) - g x_star) +
          C₂ * t ^ q * ‖deriv x t‖ ^ 2 ≤
          a * b * ‖x_star‖ ^ 2 / 2 * (1 / t ^ (p - q)) := by
  let C₁ : ℝ := b / 2
  let C₂ : ℝ := (α - b) / 2
  have hC₁ : 0 < C₁ := half_pos hb0
  have hC₂ : 0 < C₂ := half_pos (sub_pos.mpr hbα)
  have hq_lt_one : q < 1 := by linarith [hpq, hp2]
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
  have h2qp : 2 * q < p :=
    calc
      2 * q = q + q := two_mul q
      _ ≤ q + 1 := add_le_add_right hq1 q
      _ < p := hpq
  have hrpow_q1 : Tendsto (fun t : ℝ ↦ t ^ (q - 1)) atTop (𝓝 0) := by
    have hexp : q - 1 = -(1 - q) := by ring
    rw [hexp]
    exact tendsto_rpow_neg_atTop h1mq_pos
  have hev12 : ∀ᶠ t : ℝ in atTop, q * t ^ (q - 1) ≤ C₂ ∧ 2 * q * t ^ (q - 1) ≤ C₁ := by
    have h2q_pos : 0 < 2 * q := mul_pos zero_lt_two hq0
    have hmin_pos : 0 < min (C₂ / q) (C₁ / (2 * q)) :=
      lt_min (div_pos hC₂ hq0) (div_pos hC₁ h2q_pos)
    refine (hrpow_q1.eventually (gt_mem_nhds hmin_pos)).mono fun t ht ↦ ?_
    exact ⟨(le_div_iff₀' hq0).mp (ht.le.trans (min_le_left _ _)),
      (le_div_iff₀' h2q_pos).mp (ht.le.trans (min_le_right _ _))⟩
  have hev4 : ∀ᶠ t : ℝ in atTop, 0 < t →
      b * q * (1 - q) * t ^ (q - 2) - a * b * t ^ (q - p) ≤ 0 := by
    rcases lt_or_eq_of_le hp2 with hp_lt | hp_eq
    · have h2mp_pos : 0 < 2 - p := sub_pos.mpr hp_lt
      have hrpow_p2 : Tendsto (fun t : ℝ ↦ t ^ (p - 2)) atTop (𝓝 0) := by
        have hexp : p - 2 = -(2 - p) := by ring
        rw [hexp]
        exact tendsto_rpow_neg_atTop h2mp_pos
      have hlim : Tendsto (fun t : ℝ ↦ q * (1 - q) * t ^ (p - 2)) atTop (𝓝 (q * (1 - q) * 0)) :=
        hrpow_p2.const_mul (q * (1 - q))
      rw [mul_zero] at hlim
      refine (hlim.eventually (gt_mem_nhds ha)).mono fun t hlt ht_pos ↦ ?_
      have hrpow_split : t ^ (q - 2) = t ^ (p - 2) * t ^ (q - p) := by
        rw [← Real.rpow_add ht_pos (p - 2) (q - p)]
        ring_nf
      have hfac : b * q * (1 - q) * t ^ (q - 2) - a * b * t ^ (q - p) =
          b * t ^ (q - p) * (q * (1 - q) * t ^ (p - 2) - a) := by
        rw [hrpow_split]
        ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hb0.le (Real.rpow_pos_of_pos ht_pos _).le)
        (sub_nonpos.mpr hlt.le)
    · refine Eventually.of_forall fun t ht_pos ↦ ?_
      have haq : q * (1 - q) ≤ a := hap hp_eq
      rw [hp_eq]
      have hfac : b * q * (1 - q) * t ^ (q - 2) - a * b * t ^ (q - 2) =
          b * (q * (1 - q) - a) * t ^ (q - 2) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hb0.le (sub_nonpos.mpr haq))
        (Real.rpow_pos_of_pos ht_pos _).le
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hev12.and hev4)
  let t₁ : ℝ := max (t₀ + 1) T
  have ht₁_gt : t₀ < t₁ := by linarith [le_max_left (t₀ + 1) T]
  refine ⟨C₁, hC₁, C₂, hC₂, t₁, ht₁_gt, fun t ht ↦ ?_⟩
  have ht_gt : t₀ < t := ht₁_gt.trans_le ht
  have ht_pos : 0 < t := ht₀.trans ht_gt
  obtain ⟨⟨h1, h2⟩, h4_imp⟩ := hT t ((le_max_right (t₀ + 1) T).trans ht)
  have hcoef : C₂ ≤ α - b - q * t ^ (q - 1) := by
    simp only [C₂] at h1 ⊢
    linarith
  have hE_nn : 0 ≤ lyapunovEnergy g α q a p b x_star x t :=
    lyapunovEnergy_nonneg hx_star ha.le hb0.le ht_pos (hC₂.le.trans hcoef)
  refine ⟨hE_nn, hcoef, ?_⟩
  have hderiv_le := lyapunovEnergy_deriv_le (b := b) x_star hg_conv hg_diff ht₀ hb0.le hx ht_gt
  have hg_nn : 0 ≤ g (x t) - g x_star := sub_nonneg.mpr (mem_argminSet_iff.mp hx_star (x t))
  have htq_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht_pos q
  have hterm1 : (2 * q * t ^ (2 * q - 1) - b * t ^ q) * (g (x t) - g x_star) ≤
      -C₁ * t ^ q * (g (x t) - g x_star) := by
    have hsplit : t ^ (2 * q - 1) = t ^ (q - 1) * t ^ q := by
      rw [← Real.rpow_add ht_pos (q - 1) q]
      ring_nf
    have hcoef1 : 2 * q * t ^ (2 * q - 1) - b * t ^ q ≤ -C₁ * t ^ q := by
      rw [hsplit]
      have hsub : 2 * q * t ^ (q - 1) - b ≤ -C₁ := by
        simp only [C₁] at h2 ⊢
        linarith
      have hmul := mul_le_mul_of_nonneg_right hsub htq_pos.le
      linarith
    exact mul_le_mul_of_nonneg_right hcoef1 hg_nn
  have hterm2 : (b + q * t ^ (q - 1) - α) * t ^ q * ‖deriv x t‖ ^ 2 ≤
      -C₂ * t ^ q * ‖deriv x t‖ ^ 2 := by
    have hsub : b + q * t ^ (q - 1) - α ≤ -C₂ := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsub htq_pos.le) (sq_nonneg _)
  have hterm3 : (a * (2 * q - p) * t ^ (2 * q - p - 1) - a * b * t ^ (q - p)) / 2 *
      ‖x t‖ ^ 2 ≤ 0 := by
    have hneg1 : a * (2 * q - p) * t ^ (2 * q - p - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr h2qp.le))
        (Real.rpow_pos_of_pos ht_pos _).le
    have hpos2 : 0 ≤ a * b * t ^ (q - p) :=
      mul_nonneg (mul_nonneg ha.le hb0.le) (Real.rpow_pos_of_pos ht_pos _).le
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hterm4 : (b * q * (1 - q) * t ^ (q - 2) - a * b * t ^ (q - p)) / 2 *
      ‖x t - x_star‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [h4_imp ht_pos]) (sq_nonneg _)
  have hterm5 : a * b * t ^ (q - p) / 2 * ‖x_star‖ ^ 2 =
      a * b * ‖x_star‖ ^ 2 / 2 * (1 / t ^ (p - q)) := by
    have hneg : q - p = -(p - q) := by ring
    rw [hneg, Real.rpow_neg ht_pos.le]
    ring
  linarith

/-- **Integral and pointwise estimates in the weak-convergence regime**: when $0 < q \le 1$, $q
+ 1 < p \le 2$, and $q(1 - q) \le a$ for
$p = 2$, every global classical solution $x$ on $[t_0, \infty)$ is bounded and satisfies
$$t^q \|\dot{x}(t)\|^2 \in L^1([t_0, \infty)), \qquad
  t^q (g(x(t)) - \min g) \in L^1([t_0, \infty)),$$
$$\|\dot{x}(t)\| = O(1 / t^q), \qquad g(x(t)) - \min g = O(1 / t^{2q}) \quad (t \to +\infty).$$ -/
theorem integral_and_pointwise_estimates {g : H → ℝ} {α q a p t₀ : ℝ} {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q ≤ 1) (hpq : q + 1 < p) (hp2 : p ≤ 2)
    (ha : 0 < a) (hap : p = 2 → q * (1 - q) ≤ a)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    Bornology.IsBounded (x '' Set.Ici t₀) ∧
      IntegrableOn (fun t ↦ t ^ q * ‖deriv x t‖ ^ 2) (Set.Ici t₀) MeasureTheory.volume ∧
      IntegrableOn (fun t ↦ t ^ q * (g (x t) - minVal g)) (Set.Ici t₀) MeasureTheory.volume ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ q) ∧
      ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ (2 * q)) := by
  obtain ⟨x_star, hx_star⟩ := hg_argmin
  have hb0 : 0 < α / 2 := half_pos hα
  have hbα : α / 2 < α := half_lt_self hα
  obtain ⟨C₁, hC₁, C₂, hC₂, t₁, ht₁, hd⟩ :=
    lyapunovEnergy_deriv_add_dissipation_le hg_conv hg_diff hx_star ht₀ hb0 hbα
      hq0 hq1 hpq hp2 ha hap hx
  exact estimates_of_dissipation_ineq hg_diff hx_star ht₀ ht₁ hpq ha.le hb0
    (half_pos (sub_pos.mpr hbα)) hC₁ hC₂ hx
    (fun t ht ↦ (hd t ht).2.1) (fun t ht ↦ (hd t ht).2.2)

/-- Specialization of `integral_and_pointwise_estimates` to the
canonical trajectory `tikhonovTrajectory` under the paper's standing hypotheses. -/
theorem tikhonovTrajectory_integral_and_pointwise_estimates {g : H → ℝ} {α q a p t₀ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (hg_lip : ∀ B : Set H, Bornology.IsBounded B → ∃ K : NNReal, LipschitzOnWith K (gradient g) B)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q ≤ 1) (hpq : q + 1 < p) (hp2 : p ≤ 2)
    (ha : 0 < a) (hap : p = 2 → q * (1 - q) ≤ a) (u₀ v₀ : H) :
    let x := tikhonovTrajectory g α q a p t₀ u₀ v₀
    Bornology.IsBounded (x '' Set.Ici t₀) ∧
      IntegrableOn (fun t ↦ t ^ q * ‖deriv x t‖ ^ 2) (Set.Ici t₀) MeasureTheory.volume ∧
      IntegrableOn (fun t ↦ t ^ q * (g (x t) - minVal g)) (Set.Ici t₀) MeasureTheory.volume ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t ^ q) ∧
      ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ (2 * q)) := by
  have hp_pos : 0 < p := by linarith
  exact integral_and_pointwise_estimates hg_conv (hg_smooth.differentiable one_ne_zero) hg_argmin
    ht₀ hα hq0 hq1 hpq hp2 ha hap
    (isTikhonovDynSysSolution_tikhonovTrajectory
      hg_conv hg_smooth hg_argmin hg_lip ht₀ hα hq0 ha hp_pos u₀ v₀)

end IntegralOEstimates

/-! ### Classical `1 / t` Damping Regime (`q = 1`, `p > 2`, `α > 3` and `α = 3`) -/

section ClassicalDampingCase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Integral and pointwise estimates for `q = 1`, `p > 2`, `α > 3`**: choosing
$b = (\alpha + 1) / 2 \in (2, \alpha - 1)$ in the Lyapunov analysis yields trajectory boundedness,
$L^1([t_0, \infty))$ integrability of $t \|\dot{x}(t)\|^2$ and $t (g(x(t)) - \min g)$, and the
pointwise rates $\|\dot{x}(t)\| = O(1 / t)$ and $g(x(t)) - \min g = O(1 / t^2)$. -/
theorem integral_and_pointwise_estimates_of_q_eq_one {g : H → ℝ} {α a p t₀ : ℝ} {u₀ v₀ : H}
    {x : ℝ → H} (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 3 < α) (hp : 2 < p) (ha : 0 < a)
    (hx : IsTikhonovDynSysSolution g α 1 a p t₀ u₀ v₀ x) :
    Bornology.IsBounded (x '' Set.Ici t₀) ∧
      IntegrableOn (fun t ↦ t * ‖deriv x t‖ ^ 2) (Set.Ici t₀) MeasureTheory.volume ∧
      IntegrableOn (fun t ↦ t * (g (x t) - minVal g)) (Set.Ici t₀) MeasureTheory.volume ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t) ∧
      ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ 2) := by
  obtain ⟨x_star, hx_star⟩ := hg_argmin
  let b : ℝ := (α + 1) / 2
  let δ : ℝ := (α - 3) / 2
  let t₁ : ℝ := t₀ + 1
  have hb0 : 0 < b := by
    simp only [b]
    linarith
  have hδ : 0 < δ := by
    simp only [δ]
    linarith
  have ht₁ : t₀ < t₁ := by
    simp only [t₁]
    linarith
  have hpq : (1 : ℝ) + 1 < p := by linarith
  have hcoef : ∀ t ≥ t₁, δ ≤ α - b - (1 : ℝ) * t ^ ((1 : ℝ) - 1) := by
    intro t _
    simp only [sub_self, Real.rpow_zero, mul_one, b, δ]
    linarith
  have hdissip : ∀ t ≥ t₁,
      deriv (lyapunovEnergy g α 1 a p b x_star x) t +
        δ * t ^ (1 : ℝ) * (g (x t) - g x_star) +
        δ * t ^ (1 : ℝ) * ‖deriv x t‖ ^ 2 ≤
        a * b * ‖x_star‖ ^ 2 / 2 * (1 / t ^ (p - 1)) := by
    intro t ht
    have ht_gt : t₀ < t := ht₁.trans_le ht
    have ht_pos : 0 < t := ht₀.trans ht_gt
    have hd := lyapunovEnergy_deriv_le (b := b) x_star hg_conv hg_diff ht₀ hb0.le hx ht_gt
    have h1 : (2 * (1 : ℝ) * t ^ (2 * (1 : ℝ) - 1) - b * t ^ (1 : ℝ)) = -δ * t ^ (1 : ℝ) := by
      have hexp : 2 * (1 : ℝ) - 1 = 1 := by ring
      rw [hexp]
      simp only [b, δ]
      ring
    have h2 : (b + (1 : ℝ) * t ^ ((1 : ℝ) - 1) - α) * t ^ (1 : ℝ) = -δ * t ^ (1 : ℝ) := by
      simp only [sub_self, Real.rpow_zero, mul_one, b, δ]
      ring
    have h3 : (a * (2 * (1 : ℝ) - p) * t ^ (2 * (1 : ℝ) - p - 1) - a * b * t ^ (1 - p)) / 2 *
        ‖x t‖ ^ 2 ≤ 0 := by
      have hneg1 : a * (2 * (1 : ℝ) - p) * t ^ (2 * (1 : ℝ) - p - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith))
          (Real.rpow_pos_of_pos ht_pos _).le
      have hpos2 : 0 ≤ a * b * t ^ (1 - p) :=
        mul_nonneg (mul_nonneg ha.le hb0.le) (Real.rpow_pos_of_pos ht_pos _).le
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hneg1.trans hpos2)) zero_le_two)
        (sq_nonneg _)
    have h4 : (b * 1 * (1 - 1) * t ^ ((1 : ℝ) - 2) - a * b * t ^ (1 - p)) / 2 *
        ‖x t - x_star‖ ^ 2 ≤ 0 := by
      have hpos : 0 ≤ a * b * t ^ (1 - p) :=
        mul_nonneg (mul_nonneg ha.le hb0.le) (Real.rpow_pos_of_pos ht_pos _).le
      have hnum : b * 1 * (1 - 1) * t ^ ((1 : ℝ) - 2) - a * b * t ^ (1 - p) ≤ 0 := by
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hnum zero_le_two) (sq_nonneg _)
    have h5 : a * b * t ^ (1 - p) / 2 * ‖x_star‖ ^ 2 =
        a * b * ‖x_star‖ ^ 2 / 2 * (1 / t ^ (p - 1)) := by
      have hneg : (1 : ℝ) - p = -(p - 1) := by ring
      rw [hneg, Real.rpow_neg ht_pos.le]
      ring
    rw [h1, h2, h5] at hd
    linarith
  obtain ⟨hbdd, hint_v, hint_g, hO_v, hO_g⟩ :=
    estimates_of_dissipation_ineq hg_diff hx_star ht₀ ht₁ hpq ha.le hb0 hδ hδ hδ hx hcoef hdissip
  simp only [Real.rpow_one] at hint_v hint_g hO_v
  have hO_g' : ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ 2) := by
    refine hO_g.congr' EventuallyEq.rfl ?_
    refine (eventually_ge_atTop (0 : ℝ)).mono fun t _ ↦ ?_
    dsimp only
    rw [mul_one, Real.rpow_two]
  exact ⟨hbdd, hint_v, hint_g, hO_v, hO_g'⟩

/-- Specialization of `integral_and_pointwise_estimates_of_q_eq_one` to `tikhonovTrajectory` under
the paper's standing hypotheses. -/
theorem tikhonovTrajectory_integral_and_pointwise_estimates_of_q_eq_one {g : H → ℝ}
    {α a p t₀ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (hg_lip : ∀ B : Set H, Bornology.IsBounded B → ∃ K : NNReal, LipschitzOnWith K (gradient g) B)
    (ht₀ : 0 < t₀) (hα : 3 < α) (hp : 2 < p) (ha : 0 < a) (u₀ v₀ : H) :
    let x := tikhonovTrajectory g α 1 a p t₀ u₀ v₀
    Bornology.IsBounded (x '' Set.Ici t₀) ∧
      IntegrableOn (fun t ↦ t * ‖deriv x t‖ ^ 2) (Set.Ici t₀) MeasureTheory.volume ∧
      IntegrableOn (fun t ↦ t * (g (x t) - minVal g)) (Set.Ici t₀) MeasureTheory.volume ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t) ∧
      ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ 2) := by
  have hα_pos : 0 < α := by linarith
  have hp_pos : 0 < p := by linarith
  exact integral_and_pointwise_estimates_of_q_eq_one hg_conv
    (hg_smooth.differentiable one_ne_zero) hg_argmin ht₀ hα hp ha
    (isTikhonovDynSysSolution_tikhonovTrajectory
      hg_conv hg_smooth hg_argmin hg_lip ht₀ hα_pos zero_lt_one ha hp_pos u₀ v₀)

/-- **Pointwise estimates for critical Nesterov damping (`q = 1`, `p > 2`, `α = 3`)**: choosing
$b = 2$ yields boundedness of the trajectory $x$ on $[t_0, \infty)$ together with the pointwise
rates $\|\dot{x}(t)\| = O(1 / t)$ and $g(x(t)) - \min g = O(1 / t^2)$. -/
theorem pointwise_estimates_of_q_eq_one_alpha_eq_three {g : H → ℝ} {a p t₀ : ℝ} {u₀ v₀ : H}
    {x : ℝ → H} (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hp : 2 < p) (ha : 0 < a)
    (hx : IsTikhonovDynSysSolution g 3 1 a p t₀ u₀ v₀ x) :
    Bornology.IsBounded (x '' Set.Ici t₀) ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t) ∧
      ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ 2) := by
  obtain ⟨x_star, hx_star⟩ := hg_argmin
  have hmin_eq : minVal g = g x_star := minVal_eq_of_mem_argminSet hx_star
  have hg_nn : ∀ y : H, 0 ≤ g y - g x_star :=
    fun y ↦ sub_nonneg.mpr (mem_argminSet_iff.mp hx_star y)
  let E : ℝ → ℝ := lyapunovEnergy g 3 1 a p 2 x_star x
  let t₁ : ℝ := t₀ + 1
  have ht₁ : t₀ < t₁ := by
    simp only [t₁]
    linarith
  have ht₁_pos : 0 < t₁ := ht₀.trans ht₁
  have hp1 : 1 < p - 1 := by linarith
  let f₃ : ℝ → ℝ := fun s ↦ 1 / s ^ (p - 1)
  let K₃ : ℝ := a * ‖x_star‖ ^ 2
  let F : ℝ → ℝ := fun T ↦ E T - K₃ * (∫ s in t₁..T, f₃ s)
  have hf₃_cont : ContinuousOn f₃ (Set.Ioi t₀) :=
    continuousOn_const.div
      (continuousOn_id.rpow_const fun s hs ↦ Or.inl (ht₀.trans hs).ne')
      fun s hs ↦ (Real.rpow_pos_of_pos (ht₀.trans hs) _).ne'
  have hF_deriv : ∀ u ∈ Set.Ici t₁, HasDerivAt F (deriv E u - K₃ * f₃ u) u := by
    intro u hu
    have hE_d : HasDerivAt E (deriv E u) u :=
      (hasDerivAt_lyapunovEnergy 2 x_star hg_diff ht₀ hx
        (ht₁.trans_le hu)).differentiableAt.hasDerivAt
    have hd₃ := (hasDerivAt_intervalIntegral_of_continuousOn_Ioi hf₃_cont ht₁ hu).const_mul K₃
    exact (hE_d.sub hd₃).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hderiv_le : ∀ u ≥ t₁, deriv E u ≤ K₃ * f₃ u := by
    intro u hu
    have hu_gt : t₀ < u := ht₁.trans_le hu
    have hu_pos : 0 < u := ht₀.trans hu_gt
    have hd := lyapunovEnergy_deriv_le (b := 2) x_star hg_conv hg_diff ht₀ zero_le_two hx hu_gt
    have h1 : (2 * (1 : ℝ) * u ^ (2 * (1 : ℝ) - 1) - 2 * u ^ (1 : ℝ)) = 0 := by
      have hexp : 2 * (1 : ℝ) - 1 = 1 := by ring
      rw [hexp]
      ring
    have h2 : ((2 : ℝ) + 1 * u ^ ((1 : ℝ) - 1) - 3) * u ^ (1 : ℝ) = 0 := by
      simp only [sub_self, Real.rpow_zero, mul_one]
      ring
    have h3 : (a * (2 * (1 : ℝ) - p) * u ^ (2 * (1 : ℝ) - p - 1) - a * 2 * u ^ (1 - p)) / 2 *
        ‖x u‖ ^ 2 ≤ 0 := by
      have hneg1 : a * (2 * (1 : ℝ) - p) * u ^ (2 * (1 : ℝ) - p - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith))
          (Real.rpow_pos_of_pos hu_pos _).le
      have hpos2 : 0 ≤ a * 2 * u ^ (1 - p) :=
        mul_nonneg (mul_nonneg ha.le zero_le_two) (Real.rpow_pos_of_pos hu_pos _).le
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hneg1.trans hpos2)) zero_le_two)
        (sq_nonneg _)
    have h4 : ((2 : ℝ) * 1 * (1 - 1) * u ^ ((1 : ℝ) - 2) - a * 2 * u ^ (1 - p)) / 2 *
        ‖x u - x_star‖ ^ 2 ≤ 0 := by
      have hpos : 0 ≤ a * 2 * u ^ (1 - p) :=
        mul_nonneg (mul_nonneg ha.le zero_le_two) (Real.rpow_pos_of_pos hu_pos _).le
      have hnum : (2 : ℝ) * 1 * (1 - 1) * u ^ ((1 : ℝ) - 2) - a * 2 * u ^ (1 - p) ≤ 0 := by
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hnum zero_le_two) (sq_nonneg _)
    have h5 : a * 2 * u ^ (1 - p) / 2 * ‖x_star‖ ^ 2 = K₃ * f₃ u := by
      simp only [K₃, f₃]
      have hneg : (1 : ℝ) - p = -(p - 1) := by ring
      rw [hneg, Real.rpow_neg hu_pos.le]
      ring
    rw [h1, zero_mul, h2, zero_mul, h5] at hd
    linarith
  have hF_antitone : AntitoneOn F (Set.Ici t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t₁)
      (fun u hu ↦ (hF_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hF_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    have hu_mem : u ∈ Set.Ici t₁ := interior_subset hu
    rw [(hF_deriv u hu_mem).deriv]
    linarith [hderiv_le u hu_mem]
  let M : ℝ := E t₁ + K₃ * (t₁ ^ (-(p - 1 - 1)) / (p - 1 - 1))
  have hE_le : ∀ T ≥ t₁, E T ≤ M := by
    intro T hT
    have hFT : F T ≤ F t₁ := hF_antitone self_mem_Ici hT hT
    have hFt₁ : F t₁ = E t₁ := by simp [F]
    have hK₃_nn : 0 ≤ K₃ := by positivity
    have hf₃_le : K₃ * (∫ s in t₁..T, f₃ s) ≤ K₃ * (t₁ ^ (-(p - 1 - 1)) / (p - 1 - 1)) :=
      mul_le_mul_of_nonneg_left (intervalIntegral_inv_rpow_le hp1 ht₁_pos hT) hK₃_nn
    simp only [F, M] at hFT hFt₁ ⊢
    linarith
  let K₀ : ℝ := Real.sqrt (2 * M)
  have hK₀_nn : 0 ≤ K₀ := Real.sqrt_nonneg _
  have hcomb_le : ∀ s ≥ t₁, ‖(2 : ℝ) • (x s - x_star) + s • deriv x s‖ ≤ K₀ := by
    intro s hs
    have hs_pos : 0 < s := ht₁_pos.trans_le hs
    have h1 : 0 ≤ s ^ (2 * (1 : ℝ)) * (g (x s) - g x_star) :=
      mul_nonneg (Real.rpow_pos_of_pos hs_pos _).le (hg_nn (x s))
    have h2 : 0 ≤ a / (2 * s ^ (p - 2 * (1 : ℝ))) * ‖x s‖ ^ 2 :=
      mul_nonneg (div_nonneg ha.le (mul_nonneg zero_le_two (Real.rpow_pos_of_pos hs_pos _).le))
        (sq_nonneg _)
    have h4 : (2 : ℝ) * (3 - 2 - 1 * s ^ ((1 : ℝ) - 1)) / 2 * ‖x s - x_star‖ ^ 2 = 0 := by
      simp only [sub_self, Real.rpow_zero, mul_one]
      ring
    have hEs : E s ≤ M := hE_le s hs
    simp only [E, lyapunovEnergy_apply] at hEs
    rw [Real.rpow_one, h4, add_zero] at hEs
    have hhalf : (1 / 2 : ℝ) * ‖(2 : ℝ) • (x s - x_star) + s • deriv x s‖ ^ 2 ≤ M :=
      (le_add_of_nonneg_left (add_nonneg h1 h2)).trans hEs
    have hsq : ‖(2 : ℝ) • (x s - x_star) + s • deriv x s‖ ^ 2 ≤ 2 * M := by linarith
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have hsub_le : ∀ t ≥ t₁, ‖x t - x_star‖ ≤ ‖x t₁ - x_star‖ + K₀ := by
    intro t ht
    have ht_pos : 0 < t := ht₁_pos.trans_le ht
    let h_curve : ℝ → H := fun s ↦ (s ^ 2) • (x s - x_star)
    let h_deriv : ℝ → H := fun s ↦ s • ((2 : ℝ) • (x s - x_star) + s • deriv x s)
    have hh_d : ∀ s ∈ Set.Icc t₁ t, HasDerivWithinAt h_curve (h_deriv s) (Set.Icc t₁ t) s := by
      intro s hs
      have hs_gt : t₀ < s := ht₁.trans_le hs.1
      have hs_sq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have hx_d : HasDerivAt (fun u ↦ x u - x_star) (deriv x s) s :=
        (hx.hasDerivAt_of_gt hs_gt).sub_const x_star
      have heq_d : (s ^ 2) • deriv x s + (2 * s) • (x s - x_star) = h_deriv s := by
        dsimp only [h_deriv]
        module
      exact ((hs_sq.smul hx_d).congr_deriv heq_d).hasDerivWithinAt
    have hh_norm : ∀ s ∈ Set.Icc t₁ t, ‖h_deriv s‖ ≤ K₀ * t := by
      intro s hs
      have hs_pos : 0 < s := ht₁_pos.trans_le hs.1
      simp only [h_deriv, norm_smul, Real.norm_of_nonneg hs_pos.le]
      calc
        s * ‖(2 : ℝ) • (x s - x_star) + s • deriv x s‖ ≤ s * K₀ :=
          mul_le_mul_of_nonneg_left (hcomb_le s hs.1) hs_pos.le
        _ ≤ K₀ * t := by
          rw [mul_comm s K₀]
          exact mul_le_mul_of_nonneg_left hs.2 hK₀_nn
    have hmvt := (convex_Icc t₁ t).norm_image_sub_le_of_norm_hasDerivWithin_le hh_d hh_norm
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
    rw [Real.norm_of_nonneg (sub_nonneg.mpr ht)] at hmvt
    have hmvt' : ‖h_curve t - h_curve t₁‖ ≤ K₀ * t ^ 2 := by
      have hsub_t : t - t₁ ≤ t := by linarith
      calc
        ‖h_curve t - h_curve t₁‖ ≤ K₀ * t * (t - t₁) := hmvt
        _ ≤ K₀ * t * t := mul_le_mul_of_nonneg_left hsub_t (mul_nonneg hK₀_nn ht_pos.le)
        _ = K₀ * t ^ 2 := by ring
    have htri : ‖h_curve t‖ ≤ ‖h_curve t₁‖ + ‖h_curve t - h_curve t₁‖ := by
      simpa only [add_comm ‖h_curve t₁‖] using norm_le_insert' (h_curve t) (h_curve t₁)
    have hht : ‖h_curve t‖ = t ^ 2 * ‖x t - x_star‖ := by
      simp only [h_curve, norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
    have hht₁ : ‖h_curve t₁‖ ≤ t ^ 2 * ‖x t₁ - x_star‖ := by
      simp only [h_curve, norm_smul, Real.norm_of_nonneg (sq_nonneg t₁)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht₁_pos.le ht 2) (norm_nonneg _)
    have hmul_le : t ^ 2 * ‖x t - x_star‖ ≤ t ^ 2 * (‖x t₁ - x_star‖ + K₀) := by
      linarith
    exact le_of_mul_le_mul_left hmul_le (sq_pos_of_pos ht_pos)
  refine ⟨isBounded_Ici_of_sub_norm_le hx.continuousOn ht₁.le hsub_le, ?_, ?_⟩
  · refine IsBigO.of_bound (3 * K₀ + 2 * ‖x t₁ - x_star‖) ?_
    refine eventually_atTop.mpr ⟨t₁, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := ht₁_pos.trans_le ht
    have htv_norm : t * ‖deriv x t‖ ≤ 3 * K₀ + 2 * ‖x t₁ - x_star‖ := by
      have hrewrite : t • deriv x t =
          ((2 : ℝ) • (x t - x_star) + t • deriv x t) - (2 : ℝ) • (x t - x_star) := by abel
      have h1 : ‖t • deriv x t‖ = t * ‖deriv x t‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      have h2 : ‖t • deriv x t‖ ≤
          ‖(2 : ℝ) • (x t - x_star) + t • deriv x t‖ + ‖(2 : ℝ) • (x t - x_star)‖ :=
        (congrArg norm hrewrite).le.trans (norm_sub_le _ _)
      have h3 : ‖(2 : ℝ) • (x t - x_star)‖ = 2 * ‖x t - x_star‖ := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith [hcomb_le t ht, hsub_le t ht]
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (one_div_nonneg.mpr ht_pos.le),
      mul_one_div, le_div_iff₀' ht_pos]
    exact htv_norm
  · simp_rw [hmin_eq]
    refine IsBigO.of_bound M ?_
    refine eventually_atTop.mpr ⟨t₁, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := ht₁_pos.trans_le ht
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have hcoef0 : 0 ≤ (3 : ℝ) - 2 - 1 * t ^ ((1 : ℝ) - 1) := by
      simp only [sub_self, Real.rpow_zero, mul_one]
      norm_num
    have hgap := (sub_le_of_lyapunovEnergy x_star x ha.le zero_le_two ht_pos hcoef0).trans
      (hE_le t ht)
    rw [mul_one, Real.rpow_two] at hgap
    rw [Real.norm_of_nonneg (hg_nn (x t)), Real.norm_of_nonneg (one_div_nonneg.mpr ht2_pos.le),
      mul_one_div, le_div_iff₀' ht2_pos]
    exact hgap

/-- Specialization of `pointwise_estimates_of_q_eq_one_alpha_eq_three` to `tikhonovTrajectory`
under the paper's standing hypotheses. -/
theorem tikhonovTrajectory_pointwise_estimates_of_q_eq_one_alpha_eq_three {g : H → ℝ}
    {a p t₀ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (hg_lip : ∀ B : Set H, Bornology.IsBounded B → ∃ K : NNReal, LipschitzOnWith K (gradient g) B)
    (ht₀ : 0 < t₀) (hp : 2 < p) (ha : 0 < a) (u₀ v₀ : H) :
    let x := tikhonovTrajectory g 3 1 a p t₀ u₀ v₀
    Bornology.IsBounded (x '' Set.Ici t₀) ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] fun t ↦ 1 / t) ∧
      ((fun t ↦ g (x t) - minVal g) =O[atTop] fun t ↦ 1 / t ^ 2) := by
  have hp_pos : 0 < p := by linarith
  exact pointwise_estimates_of_q_eq_one_alpha_eq_three hg_conv
    (hg_smooth.differentiable one_ne_zero) hg_argmin ht₀ hp ha
    (isTikhonovDynSysSolution_tikhonovTrajectory
      hg_conv hg_smooth hg_argmin hg_lip ht₀ (by norm_num) zero_lt_one ha hp_pos u₀ v₀)

end ClassicalDampingCase

end Papers.arxiv_2202_08980

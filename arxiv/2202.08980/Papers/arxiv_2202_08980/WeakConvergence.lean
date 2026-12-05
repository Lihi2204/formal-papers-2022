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

public import Papers.arxiv_2202_08980.IntegralEstimates

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Weak Convergence of Trajectories and `o`-Rate Estimates (`p > q + 1`)

This module formalizes Lemma 6, Theorem 7, and the
Section 1 Item 2 weak-convergence regime summary of `arXiv:2202.08980v1`. Under $q + 1 < p \le 2$
(with $a \ge q(1 - q)$ when $p = 2$), every global classical trajectory $x(t)$ has a finite limit
$\lim_{t \to +\infty} \|x(t) - x^*\|$ for every minimizer $x^* \in \mathrm{argmin}\, g$, satisfies
the refined $o$-rates $\|\dot{x}(t)\| = o(1 / t^q)$ and $g(x(t)) - \min g = o(1 / t^{2q})$, and
converges weakly as $t \to +\infty$ to a unique element of $\mathrm{argmin}\, g$.

## Main declarations

* `Papers.arxiv_2202_08980.anchor_sq_damped_deriv_le`: damped second-order differential
  inequality `\eqref{foruse}` for $w(t) = \frac{1}{2}\|x(t) - x^*\|^2$ around any
  $x^* \in \mathrm{argmin}\, g$.
* `Papers.arxiv_2202_08980.exists_tendsto_norm_sub_of_mem_argminSet` and
  `Papers.arxiv_2202_08980.tikhonovTrajectory_exists_tendsto_norm_sub_of_mem_argminSet`:
  Lemma 6, establishing convergence of $\|x(t) - x^*\|$ as $t \to +\infty$ for
  every $x^* \in \mathrm{argmin}\, g$.
* `Papers.arxiv_2202_08980.existsUnique_weakLimit_and_isLittleO_estimates`,
  `Papers.arxiv_2202_08980.weak_convergence_and_isLittleO_estimates`, and
  `Papers.arxiv_2202_08980.tikhonovTrajectory_weak_convergence_and_isLittleO_estimates`:
  Theorem 7, proving weak convergence of $x(t)$ to a minimizer in
  $\mathrm{argmin}\, g$ together with $\|\dot{x}(t)\| = o(1 / t^q)$ and
  $g(x(t)) - \min g = o(1 / t^{2q})$.
* `Papers.arxiv_2202_08980.weak_convergence_regime_summary`: combined Section 1 Item 2 summary
  covering boundedness, $L^1([t_0, \infty))$ dissipation integrals, $o$-rates, anchor-distance
  limits, and weak convergence for $0 < q < 1$ and $(q + 1 < p \wedge p < 2) \vee
  (p = 2 \wedge q(1 - q) \le a)$.

## Source correspondence

* Anchor-distance limit Lemma 6 and intermediate estimates `\eqref{foruse}`,
  `\eqref{forexist1}`, `\eqref{firstcond}`, `\eqref{secondcond1}`, and `\eqref{secondcond}`
  (`arXiv:2202.08980v1`, Section 2, `strconv1.tex` L498–554): `anchor_sq_damped_deriv_le`,
  `exists_tendsto_norm_sub_of_mem_argminSet`,
  `tikhonovTrajectory_exists_tendsto_norm_sub_of_mem_argminSet`.
* Weak convergence and $o$-estimates Theorem 7 and intermediate steps
  `\eqref{forwlimit1}`–`\eqref{forwlimit6}` (`strconv1.tex` L558–621):
  `existsUnique_weakLimit_and_isLittleO_estimates`, `weak_convergence_and_isLittleO_estimates`,
  `tikhonovTrajectory_weak_convergence_and_isLittleO_estimates`.
* Section 1 Item 2 weak-convergence regime summary (`strconv1.tex` L212–219):
  `weak_convergence_regime_summary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_08980

open Asymptotics Filter InnerProductSpace MeasureTheory Set
open scoped Gradient NNReal Topology

/-! ### Anchor-Distance Convergence -/

section AnchorLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma intervalIntegral_damping_eq {α q t₀ t : ℝ} (ht₀ : 0 < t₀) (hq1 : q < 1)
    (ht : t₀ ≤ t) :
    (∫ s in t₀..t, (α / s ^ q) / (1 : ℝ)) =
      (α / (1 - q)) * t ^ (1 - q) - (α / (1 - q)) * t₀ ^ (1 - q) := by
  have h1mq_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  let F : ℝ → ℝ := fun s ↦ (α / (1 - q)) * s ^ (1 - q)
  have hderiv : ∀ s ∈ Set.uIcc t₀ t, HasDerivAt F ((α / s ^ q) / (1 : ℝ)) s := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have hs_pos : 0 < s := ht₀.trans_le hs.1
    have hd := (Real.hasDerivAt_rpow_const (x := s) (p := 1 - q)
      (Or.inl hs_pos.ne')).const_mul (α / (1 - q))
    refine hd.congr_deriv ?_
    have hexp : 1 - q - 1 = -q := by ring
    rw [hexp, Real.rpow_neg hs_pos.le q]
    have hsq_ne : s ^ q ≠ 0 := (Real.rpow_pos_of_pos hs_pos q).ne'
    field_simp
  have hcont : ContinuousOn (fun s : ℝ ↦ (α / s ^ q) / (1 : ℝ)) (Set.uIcc t₀ t) := by
    rw [uIcc_of_le ht]
    have hrpow : ContinuousOn (fun s : ℝ ↦ s ^ q) (Set.Icc t₀ t) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (ht₀.trans_le hs.1).ne'
    exact (continuousOn_const.div hrpow fun s hs ↦
      (Real.rpow_pos_of_pos (ht₀.trans_le hs.1) q).ne').div_const 1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

private lemma subexponential_tail_integrable_and_bound {α q t₀ : ℝ}
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) :
    let C₂ : ℝ := α / (1 - q)
    IntegrableOn (fun T ↦ Real.exp (-C₂ * T ^ (1 - q))) (Set.Ici t₀) volume ∧
      ∃ C₄ > 0, ∀ t ≥ t₀,
        (∫ T in Set.Ioi t, Real.exp (-C₂ * T ^ (1 - q))) * Real.exp (C₂ * t ^ (1 - q)) ≤
          C₄ * t ^ q := by
  intro C₂
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have h1mq_ne : 1 - q ≠ 0 := h1mq.ne'
  let f : ℝ → ℝ := fun T ↦ Real.exp (-C₂ * T ^ (1 - q))
  let Ψ : ℝ → ℝ := fun T ↦ -T ^ q * Real.exp (-C₂ * T ^ (1 - q))
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr h1mq.le))
  have hΨ_deriv : ∀ T > 0,
      HasDerivAt Ψ ((α - q * T ^ (q - 1)) * f T) T := by
    intro T hT
    have hd1 : HasDerivAt (fun s : ℝ ↦ -s ^ q) (-(q * T ^ (q - 1))) T :=
      (Real.hasDerivAt_rpow_const (x := T) (p := q) (Or.inl hT.ne')).neg
    have hd_arg : HasDerivAt (fun s : ℝ ↦ -C₂ * s ^ (1 - q))
        (-C₂ * ((1 - q) * T ^ (1 - q - 1))) T :=
      (Real.hasDerivAt_rpow_const (x := T) (p := 1 - q) (Or.inl hT.ne')).const_mul (-C₂)
    have hd2 : HasDerivAt f (f T * (-C₂ * ((1 - q) * T ^ (1 - q - 1)))) T := by
      simpa only [f, Function.comp_def] using hd_arg.exp
    refine (hd1.mul hd2).congr_deriv ?_
    have hexp : 1 - q - 1 = -q := by ring
    have hC₂_mul : -C₂ * (1 - q) = -α := by
      simp only [C₂]
      field_simp
    have hrpow_cancel : T ^ q * T ^ (-q) = 1 := by
      rw [← Real.rpow_add hT, add_neg_cancel, Real.rpow_zero]
    rw [hexp]
    calc
      -(q * T ^ (q - 1)) * f T + -T ^ q * (f T * (-C₂ * ((1 - q) * T ^ (-q)))) =
          -(q * T ^ (q - 1)) * f T - (-C₂ * (1 - q)) * (T ^ q * T ^ (-q)) * f T := by ring
      _ = (α - q * T ^ (q - 1)) * f T := by
          rw [hC₂_mul, hrpow_cancel]
          ring
  have hrpow_tendsto : Tendsto (fun T : ℝ ↦ q * T ^ (q - 1)) atTop (𝓝 0) := by
    have hexp : q - 1 = -(1 - q) := by ring
    simpa only [hexp, mul_zero] using (tendsto_rpow_neg_atTop h1mq).const_mul q
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hrpow_tendsto.eventually (gt_mem_nhds (half_pos hα)))
  let t₁ : ℝ := max t₀ T₀
  have ht₁_ge : t₀ ≤ t₁ := le_max_left t₀ T₀
  have ht₁_pos : 0 < t₁ := ht₀.trans_le ht₁_ge
  have hinterval_bound : ∀ t ≥ t₁, ∀ B ≥ t,
      (∫ T in t..B, f T) ≤ (2 / α) * t ^ q * f t := by
    intro t ht B hB
    let g_up : ℝ → ℝ := fun T ↦ (2 / α) * ((α - q * T ^ (q - 1)) * f T)
    have hg_deriv : ∀ T ∈ Set.uIcc t B, HasDerivAt (fun s ↦ (2 / α) * Ψ s) (g_up T) T := by
      intro T hT
      rw [uIcc_of_le hB] at hT
      exact (hΨ_deriv T (ht₁_pos.trans_le (ht.trans hT.1))).const_mul (2 / α)
    have hg_cont : ContinuousOn g_up (Set.uIcc t B) := by
      rw [uIcc_of_le hB]
      refine continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.mul ?_)).mul
        hf_cont.continuousOn)
      exact continuousOn_id.rpow_const fun T hT ↦ Or.inl (ht₁_pos.trans_le (ht.trans hT.1)).ne'
    have hmono : (∫ T in t..B, f T) ≤ ∫ T in t..B, g_up T := by
      refine intervalIntegral.integral_mono_on hB (hf_cont.intervalIntegrable t B)
        hg_cont.intervalIntegrable fun T hT ↦ ?_
      have hT_T₀ : T₀ ≤ T := (le_max_right t₀ T₀).trans (ht.trans hT.1)
      have hq_le : q * T ^ (q - 1) ≤ α / 2 := (hT₀ T hT_T₀).le
      have hf_pos : 0 < f T := Real.exp_pos _
      have h1 : (α / 2) * f T ≤ (α - q * T ^ (q - 1)) * f T :=
        mul_le_mul_of_nonneg_right (by linarith) hf_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / α by positivity)
      have hcancel : (2 / α) * ((α / 2) * f T) = f T := by
        field_simp
      simpa only [g_up, hcancel] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg_cont.intervalIntegrable]
      at hmono
    have hB_pos : 0 < B := ht₁_pos.trans_le (ht.trans hB)
    have hΨB_nonpos : (2 / α) * Ψ B ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Real.rpow_pos_of_pos hB_pos q).le) (Real.exp_pos _).le)
    have hΨt_eq : -((2 / α) * Ψ t) = (2 / α) * t ^ q * f t := by
      simp only [Ψ, f]
      ring
    linarith
  have hf_Ioi_t₁ : IntegrableOn f (Set.Ioi t₁) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      ((2 / α) * t₁ ^ q * f t₁) t₁ (b := fun B : ℝ ↦ B) (l := atTop) ?_ tendsto_id ?_
    · intro B
      exact hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · refine eventually_atTop.mpr ⟨t₁, fun B hB ↦ ?_⟩
      have heq : Set.EqOn (fun T ↦ ‖f T‖) f (Set.uIcc t₁ B) :=
        fun T _ ↦ Real.norm_of_nonneg (Real.exp_pos _).le
      rw [intervalIntegral.integral_congr heq]
      exact hinterval_bound t₁ le_rfl B hB
  have hf_Ici : IntegrableOn f (Set.Ici t₀) volume := by
    rw [← Icc_union_Ici_eq_Ici ht₁_ge]
    refine hf_cont.integrableOn_Icc.union ?_
    rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨hf_Ici, ?_⟩
  have htail_ge : ∀ t ≥ t₁,
      (∫ T in Set.Ioi t, f T) * Real.exp (C₂ * t ^ (1 - q)) ≤ (2 / α) * t ^ q := by
    intro t ht
    have hf_Ioi_t : IntegrableOn f (Set.Ioi t) volume :=
      hf_Ioi_t₁.mono_set (Ioi_subset_Ioi ht)
    have htend := intervalIntegral_tendsto_integral_Ioi t hf_Ioi_t tendsto_id
    have hint_le : (∫ T in Set.Ioi t, f T) ≤ (2 / α) * t ^ q * f t :=
      le_of_tendsto htend (eventually_atTop.mpr ⟨t, fun B hB ↦ hinterval_bound t ht B hB⟩)
    have hmul := mul_le_mul_of_nonneg_right hint_le (Real.exp_pos (C₂ * t ^ (1 - q))).le
    have hexp_cancel : f t * Real.exp (C₂ * t ^ (1 - q)) = 1 := by
      simp only [f, ← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    calc
      (∫ T in Set.Ioi t, f T) * Real.exp (C₂ * t ^ (1 - q)) ≤
          ((2 / α) * t ^ q * f t) * Real.exp (C₂ * t ^ (1 - q)) := hmul
      _ = (2 / α) * t ^ q * (f t * Real.exp (C₂ * t ^ (1 - q))) := by ring
      _ = (2 / α) * t ^ q := by rw [hexp_cancel, mul_one]
  let M₀ : ℝ := max 0 ((∫ T in Set.Ioi t₀, f T) * Real.exp (C₂ * t₁ ^ (1 - q)) / t₀ ^ q)
  let C₄ : ℝ := max (2 / α) M₀ + 1
  have hC₄_pos : 0 < C₄ := by
    have : 0 < 2 / α := by positivity
    have : 2 / α ≤ max (2 / α) M₀ := le_max_left _ _
    linarith
  refine ⟨C₄, hC₄_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht₀.trans_le ht
  have htq_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht_pos q
  rcases le_or_gt t₁ t with ht_ge | ht_lt
  · have hle : 2 / α ≤ C₄ := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    exact (htail_ge t ht_ge).trans (mul_le_mul_of_nonneg_right hle htq_pos.le)
  · have hIoi_mono : (∫ T in Set.Ioi t, f T) ≤ ∫ T in Set.Ioi t₀, f T :=
      setIntegral_mono_set (hf_Ici.mono_set Ioi_subset_Ici_self)
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Eventually.of_forall (Ioi_subset_Ioi ht))
    have hexp_mono : Real.exp (C₂ * t ^ (1 - q)) ≤ Real.exp (C₂ * t₁ ^ (1 - q)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht_pos.le ht_lt.le h1mq.le) (div_pos hα h1mq).le
    have hIoi_nn : 0 ≤ ∫ T in Set.Ioi t, f T :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le
    have hprod_le : (∫ T in Set.Ioi t, f T) * Real.exp (C₂ * t ^ (1 - q)) ≤
        (∫ T in Set.Ioi t₀, f T) * Real.exp (C₂ * t₁ ^ (1 - q)) :=
      mul_le_mul hIoi_mono hexp_mono (Real.exp_pos _).le
        (hIoi_nn.trans hIoi_mono)
    have ht₀q_pos : 0 < t₀ ^ q := Real.rpow_pos_of_pos ht₀ q
    have ht₀q_le : t₀ ^ q ≤ t ^ q := Real.rpow_le_rpow ht₀.le ht hq0.le
    have hM₀_nn : 0 ≤ M₀ := le_max_left _ _
    have hquot_le : (∫ T in Set.Ioi t₀, f T) * Real.exp (C₂ * t₁ ^ (1 - q)) ≤ M₀ * t ^ q := by
      have h1 : (∫ T in Set.Ioi t₀, f T) * Real.exp (C₂ * t₁ ^ (1 - q)) / t₀ ^ q ≤ M₀ :=
        le_max_right _ _
      have h2 : (∫ T in Set.Ioi t₀, f T) * Real.exp (C₂ * t₁ ^ (1 - q)) ≤ M₀ * t₀ ^ q :=
        (div_le_iff₀ ht₀q_pos).mp h1
      exact h2.trans (mul_le_mul_of_nonneg_left ht₀q_le hM₀_nn)
    have hM₀_C₄ : M₀ ≤ C₄ := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    exact (hprod_le.trans hquot_le).trans (mul_le_mul_of_nonneg_right hM₀_C₄ htq_pos.le)

/-- **Damped second-order differential inequality for the squared anchor distance**
(`\eqref{foruse}`): for $w(s) = \frac{1}{2}\|x(s) - x^*\|^2$ around any
$x^* \in \mathrm{argmin}\, g$, along any classical solution $x$ on $(t_0, \infty)$ with $t_0 > 0$
and $a \ge 0$,
$$\ddot{w}(t) + \frac{\alpha}{t^q}\dot{w}(t) \le \frac{a}{2 t^p}\|x^*\|^2 + \|\dot{x}(t)\|^2.$$ -/
theorem anchor_sq_damped_deriv_le {g : H → ℝ} {α q a p t₀ t : ℝ} {u₀ v₀ x_star : H}
    {x : ℝ → H} (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ht₀ : 0 < t₀) (ha : 0 ≤ a)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
    (hx_star : x_star ∈ argminSet g) (ht : t₀ < t) :
    let w : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖x s - x_star‖ ^ 2
    deriv (deriv w) t + (α / t ^ q) * deriv w t ≤
      a / (2 * t ^ p) * ‖x_star‖ ^ 2 + ‖deriv x t‖ ^ 2 := by
  intro w
  have ht_pos : 0 < t := ht₀.trans ht
  have hw_deriv_on : ∀ s > t₀, HasDerivAt w ⟪x s - x_star, deriv x s⟫_ℝ s := by
    intro s hs
    have hd := ((hx.hasDerivAt_of_gt hs).sub_const x_star).norm_sq.const_mul (1 / 2 : ℝ)
    refine hd.congr_deriv ?_
    ring
  have hw_deriv_eq : deriv w t = ⟪x t - x_star, deriv x t⟫_ℝ := (hw_deriv_on t ht).deriv
  have hw_deriv2 : HasDerivAt (deriv w)
      (⟪x t - x_star, deriv (deriv x) t⟫_ℝ + ⟪deriv x t, deriv x t⟫_ℝ) t := by
    have hev : deriv w =ᶠ[𝓝 t] fun s ↦ ⟪x s - x_star, deriv x s⟫_ℝ :=
      eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ (hw_deriv_on s hs).deriv
    exact (((hx.hasDerivAt_of_gt ht).sub_const x_star).inner ℝ
      (hx.hasDerivAt_deriv_of_gt ht)).congr_of_eventuallyEq hev
  rw [hw_deriv2.deriv, hw_deriv_eq, real_inner_self_eq_norm_sq]
  have hcomb : ⟪x t - x_star, deriv (deriv x) t⟫_ℝ + (α / t ^ q) * ⟪x t - x_star, deriv x t⟫_ℝ =
      ⟪deriv (deriv x) t + (α / t ^ q) • deriv x t, x t - x_star⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_comm (x t - x_star),
      real_inner_comm (x t - x_star)]
  have hode_inner :
      ⟪deriv (deriv x) t + (α / t ^ q) • deriv x t, x t - x_star⟫_ℝ =
        -⟪gradient g (x t), x t - x_star⟫_ℝ - (a / t ^ p) * ⟪x t, x t - x_star⟫_ℝ := by
    have hode : deriv (deriv x) t + (α / t ^ q) • deriv x t =
        -gradient g (x t) - (a / t ^ p) • x t := by
      rw [hx.deriv_deriv_eq_of_gt ht, neg_smul]
      abel
    rw [hode, inner_sub_left, inner_neg_left, real_inner_smul_left]
  have hgrad_nonneg : 0 ≤ ⟪gradient g (x t), x t - x_star⟫_ℝ := by
    have h0 := gradient_eq_zero_of_mem_argminSet (hg_diff x_star) hx_star
    have hmon := inner_gradient_sub_nonneg hg_conv hg_diff (x t) x_star
    rwa [h0, sub_zero] at hmon
  have hreg_le : -(a / t ^ p) * ⟪x t, x t - x_star⟫_ℝ ≤ a / (2 * t ^ p) * ‖x_star‖ ^ 2 := by
    have hpol := norm_sub_sq_real (x t) (x t - x_star)
    have hsub_eq : x t - (x t - x_star) = x_star := sub_sub_cancel (x t) x_star
    rw [hsub_eq] at hpol
    have h2inner : -2 * ⟪x t, x t - x_star⟫_ℝ ≤ ‖x_star‖ ^ 2 := by
      linarith [sq_nonneg ‖x t‖, sq_nonneg ‖x t - x_star‖]
    have hcoeff_nn : 0 ≤ a / (2 * t ^ p) :=
      div_nonneg ha (mul_nonneg zero_le_two (Real.rpow_pos_of_pos ht_pos p).le)
    have hmul := mul_le_mul_of_nonneg_left h2inner hcoeff_nn
    have hrew : a / (2 * t ^ p) * (-2 * ⟪x t, x t - x_star⟫_ℝ) =
        -(a / t ^ p) * ⟪x t, x t - x_star⟫_ℝ := by
      have htp_ne : t ^ p ≠ 0 := (Real.rpow_pos_of_pos ht_pos p).ne'
      field_simp
    rwa [hrew] at hmul
  linarith [hcomb, hode_inner, hgrad_nonneg, hreg_le]

/-- **Convergence of the anchor distance**: when $q + 1 < p \le 2$ and
$a \ge q(1 - q)$ for $p = 2$, for every global minimizer $x^* \in \mathrm{argmin}\, g$, the limit
$\lim_{t \to +\infty} \|x(t) - x^*\|$ exists in $\mathbb{R}$. -/
theorem exists_tendsto_norm_sub_of_mem_argminSet {g : H → ℝ} {α q a p t₀ : ℝ}
    {u₀ v₀ x_star : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hpq : q + 1 < p) (hp2 : p ≤ 2)
    (ha : 0 < a) (hap : p = 2 → q * (1 - q) ≤ a)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
    (hx_star : x_star ∈ argminSet g) :
    ∃ l : ℝ, Filter.Tendsto (fun t ↦ ‖x t - x_star‖) Filter.atTop (nhds l) := by
  have hq1 : q < 1 := by linarith [hpq, hp2]
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have hint_vel : IntegrableOn (fun t ↦ t ^ q * ‖deriv x t‖ ^ 2) (Set.Ici t₀) volume :=
    (integral_and_pointwise_estimates hg_conv hg_diff ⟨x_star, hx_star⟩
      ht₀ hα hq0 hq1.le hpq hp2 ha hap hx).2.1
  let w : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖x t - x_star‖ ^ 2
  let p_fn : ℝ → ℝ := fun _ ↦ 1
  let q_fn : ℝ → ℝ := fun t ↦ α / t ^ q
  let k_fn : ℝ → ℝ := fun t ↦
    a / (2 * t ^ p) * ‖x_star‖ ^ 2 + ‖derivWithin x (Set.Ici t₀) t‖ ^ 2
  have hw_c2 : ContDiffOn ℝ 2 w (Set.Ici t₀) := by
    have hsub : ContDiffOn ℝ 2 (fun t ↦ x t - x_star) (Set.Ici t₀) :=
      hx.contDiffOn.sub contDiffOn_const
    refine ((contDiffOn_const (c := (1 / 2 : ℝ))).mul (hsub.inner ℝ hsub)).congr fun t _ ↦ ?_
    simp only [w, real_inner_self_eq_norm_sq]
  have hw_bdd : BddBelow (w '' Set.Ici t₀) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    positivity
  have hp_pos : ∀ t ≥ t₀, 0 < p_fn t := fun _ _ ↦ zero_lt_one
  have hk_nn : ∀ t ≥ t₀, 0 ≤ k_fn t := fun t ht ↦ by
    have ht_pos : 0 < t := ht₀.trans_le ht
    have : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
    dsimp only [k_fn]
    positivity
  have hqp_cont : ContinuousOn (fun s ↦ q_fn s / p_fn s) (Set.Ici t₀) := by
    have hrpow : ContinuousOn (fun s : ℝ ↦ s ^ q) (Set.Ici t₀) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (ht₀.trans_le hs).ne'
    exact (continuousOn_const.div hrpow fun s hs ↦
      (Real.rpow_pos_of_pos (ht₀.trans_le hs) q).ne').div_const 1
  have hk_cont : ContinuousOn k_fn (Set.Ici t₀) := by
    have hrpow : ContinuousOn (fun s : ℝ ↦ s ^ p) (Set.Ici t₀) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (ht₀.trans_le hs).ne'
    refine ((continuousOn_const.div (continuousOn_const.mul hrpow) ?_).mul
      continuousOn_const).add (hx.continuousOn_derivWithin.norm.pow 2)
    intro s hs
    exact mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (ht₀.trans_le hs) p).ne'
  have hqp_loc : LocallyIntegrableOn (fun s ↦ q_fn s / p_fn s) (Set.Ici t₀) volume :=
    hqp_cont.locallyIntegrableOn measurableSet_Ici
  have hkp_loc : LocallyIntegrableOn (fun s ↦ k_fn s / p_fn s) (Set.Ici t₀) volume :=
    (hk_cont.div_const 1).locallyIntegrableOn measurableSet_Ici
  let C₂ : ℝ := α / (1 - q)
  obtain ⟨hf_int, C₄, hC₄_pos, htail_bound⟩ :=
    subexponential_tail_integrable_and_bound ht₀ hα hq0 hq1
  have hexp_eq : ∀ t ≥ t₀,
      Real.exp (∫ s in t₀..t, q_fn s / p_fn s) =
        Real.exp (-C₂ * t₀ ^ (1 - q)) * Real.exp (C₂ * t ^ (1 - q)) := by
    intro t ht
    rw [intervalIntegral_damping_eq ht₀ hq1 ht, ← Real.exp_add]
    congr 1
    simp only [C₂]
    ring
  have hexp_inv_eq : ∀ t ≥ t₀,
      (Real.exp (∫ s in t₀..t, q_fn s / p_fn s))⁻¹ =
        Real.exp (C₂ * t₀ ^ (1 - q)) * Real.exp (-C₂ * t ^ (1 - q)) := by
    intro t ht
    rw [intervalIntegral_damping_eq ht₀ hq1 ht, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    simp only [C₂]
    ring
  have hexp_int : IntegrableOn (fun t ↦ (Real.exp (∫ s in t₀..t, q_fn s / p_fn s))⁻¹)
      (Set.Ici t₀) volume := by
    have hmul : IntegrableOn (fun t ↦ Real.exp (C₂ * t₀ ^ (1 - q)) *
        Real.exp (-C₂ * t ^ (1 - q))) (Set.Ici t₀) volume :=
      hf_int.const_mul (Real.exp (C₂ * t₀ ^ (1 - q)))
    exact hmul.congr_fun (fun t ht ↦ (hexp_inv_eq t ht).symm) measurableSet_Ici
  have htq_k_int : IntegrableOn (fun t ↦ t ^ q * k_fn t) (Set.Ici t₀) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hrpow_int : IntegrableOn
        (fun t ↦ (a * ‖x_star‖ ^ 2 / 2) * t ^ (q - p)) (Set.Ioi t₀) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : q - p < -1) ht₀).const_mul _
    have hsum : IntegrableOn
        (fun t ↦ (a * ‖x_star‖ ^ 2 / 2) * t ^ (q - p) + t ^ q * ‖deriv x t‖ ^ 2)
        (Set.Ioi t₀) volume :=
      hrpow_int.add (hint_vel.mono_set Ioi_subset_Ici_self)
    refine hsum.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := ht₀.trans ht
    dsimp only [k_fn]
    rw [hx.derivWithin_eq_deriv_of_gt ht, mul_add]
    congr 1
    rw [Real.rpow_sub ht_pos q p]
    ring
  have hker_int : IntegrableOn
      (fun t ↦ (∫ T in Set.Ioi t, (Real.exp (∫ s in t₀..T, q_fn s / p_fn s))⁻¹) *
        (Real.exp (∫ s in t₀..t, q_fn s / p_fn s) / p_fn t) * k_fn t)
      (Set.Ici t₀) volume := by
    let f : ℝ → ℝ := fun T ↦ Real.exp (-C₂ * T ^ (1 - q))
    have hf_cont : Continuous f :=
      Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr h1mq.le))
    have htail_cont : ContinuousOn (fun t ↦ ∫ T in Set.Ioi t, f T) (Set.Ici t₀) := by
      have hprim : Continuous (fun t ↦ (∫ T in Set.Ioi t₀, f T) - ∫ T in t₀..t, f T) :=
        continuous_const.sub
          (intervalIntegral.continuous_primitive (fun a b ↦ hf_cont.intervalIntegrable a b) t₀)
      refine hprim.continuousOn.congr fun t ht ↦ ?_
      have hunion : Set.Ioc t₀ t ∪ Set.Ioi t = Set.Ioi t₀ := Ioc_union_Ioi_eq_Ioi ht
      have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same (a := t₀)) measurableSet_Ioi
        (hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (hf_int.mono_set ((Ioi_subset_Ioi ht).trans Ioi_subset_Ici_self))
      rw [hunion, ← intervalIntegral.integral_of_le ht] at hsplit
      linarith
    have hker_eq : ∀ t ∈ Set.Ici t₀,
        (∫ T in Set.Ioi t, (Real.exp (∫ s in t₀..T, q_fn s / p_fn s))⁻¹) *
          (Real.exp (∫ s in t₀..t, q_fn s / p_fn s) / p_fn t) * k_fn t =
        (∫ T in Set.Ioi t, f T) * Real.exp (C₂ * t ^ (1 - q)) * k_fn t := by
      intro t ht
      have hcongr : ∫ T in Set.Ioi t, (Real.exp (∫ s in t₀..T, q_fn s / p_fn s))⁻¹ =
          Real.exp (C₂ * t₀ ^ (1 - q)) * ∫ T in Set.Ioi t, f T := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun T hT ↦ ?_
        exact hexp_inv_eq T (ht.trans hT.le)
      rw [hcongr, hexp_eq t ht]
      dsimp only [p_fn]
      have hexp_cancel :
          Real.exp (C₂ * t₀ ^ (1 - q)) * Real.exp (-C₂ * t₀ ^ (1 - q)) = 1 := by
        rw [← Real.exp_add]
        ring_nf
        exact Real.exp_zero
      calc
        (Real.exp (C₂ * t₀ ^ (1 - q)) * ∫ T in Set.Ioi t, f T) *
            (Real.exp (-C₂ * t₀ ^ (1 - q)) * Real.exp (C₂ * t ^ (1 - q)) / 1) * k_fn t =
          (Real.exp (C₂ * t₀ ^ (1 - q)) * Real.exp (-C₂ * t₀ ^ (1 - q))) *
            ((∫ T in Set.Ioi t, f T) * Real.exp (C₂ * t ^ (1 - q)) * k_fn t) := by ring
        _ = (∫ T in Set.Ioi t, f T) * Real.exp (C₂ * t ^ (1 - q)) * k_fn t := by
          rw [hexp_cancel, one_mul]
    have hrhs_cont : ContinuousOn
        (fun t ↦ (∫ T in Set.Ioi t, f T) * Real.exp (C₂ * t ^ (1 - q)) * k_fn t)
        (Set.Ici t₀) := by
      have hexp_c : Continuous (fun t : ℝ ↦ Real.exp (C₂ * t ^ (1 - q))) :=
        Real.continuous_exp.comp (continuous_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr h1mq.le))
      exact (htail_cont.mul hexp_c.continuousOn).mul hk_cont
    have hrhs_int : IntegrableOn
        (fun t ↦ (∫ T in Set.Ioi t, f T) * Real.exp (C₂ * t ^ (1 - q)) * k_fn t)
        (Set.Ici t₀) volume := by
      refine Integrable.mono' (htq_k_int.const_mul C₄)
        (hrhs_cont.aestronglyMeasurable measurableSet_Ici) ?_
      refine (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_
      have hnn : 0 ≤ (∫ T in Set.Ioi t, f T) * Real.exp (C₂ * t ^ (1 - q)) * k_fn t :=
        mul_nonneg (mul_nonneg
          (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)
          (Real.exp_pos _).le) (hk_nn t ht)
      rw [Real.norm_of_nonneg hnn]
      calc
        (∫ T in Set.Ioi t, f T) * Real.exp (C₂ * t ^ (1 - q)) * k_fn t ≤
            (C₄ * t ^ q) * k_fn t :=
          mul_le_mul_of_nonneg_right (htail_bound t ht) (hk_nn t ht)
        _ = C₄ * (t ^ q * k_fn t) := by ring
    exact hrhs_int.congr_fun (fun t ht ↦ (hker_eq t ht).symm) measurableSet_Ici
  have hdiff : ∀ t > t₀, p_fn t * deriv (deriv w) t + q_fn t * deriv w t ≤ k_fn t := by
    intro t ht
    dsimp only [p_fn, q_fn, k_fn]
    rw [one_mul, hx.derivWithin_eq_deriv_of_gt ht]
    exact anchor_sq_damped_deriv_le hg_conv hg_diff ht₀ ha.le hx hx_star ht
  obtain ⟨_, L, hL⟩ := integrableOn_posPart_and_exists_tendsto_of_contDiffOn_two
    hw_c2 hw_bdd hp_pos hk_nn hqp_loc hkp_loc hexp_int hker_int hdiff
  refine ⟨Real.sqrt (2 * L), ?_⟩
  have hsqrt : Tendsto (fun t ↦ Real.sqrt (2 * w t)) atTop (𝓝 (Real.sqrt (2 * L))) :=
    (Real.continuous_sqrt.tendsto (2 * L)).comp (hL.const_mul 2)
  refine hsqrt.congr fun t ↦ ?_
  have h2w : 2 * w t = ‖x t - x_star‖ ^ 2 := by
    dsimp only [w]
    ring
  rw [h2w, Real.sqrt_sq (norm_nonneg _)]

/-- Specialization of `exists_tendsto_norm_sub_of_mem_argminSet` to the
canonical trajectory `tikhonovTrajectory`. -/
theorem tikhonovTrajectory_exists_tendsto_norm_sub_of_mem_argminSet {g : H → ℝ}
    {α q a p t₀ : ℝ} {x_star : H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_lip : ∀ B : Set H, Bornology.IsBounded B → ∃ K : NNReal, LipschitzOnWith K (gradient g) B)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hpq : q + 1 < p) (hp2 : p ≤ 2)
    (ha : 0 < a) (hap : p = 2 → q * (1 - q) ≤ a)
    (hx_star : x_star ∈ argminSet g) (u₀ v₀ : H) :
    let x := tikhonovTrajectory g α q a p t₀ u₀ v₀
    ∃ l : ℝ, Filter.Tendsto (fun t ↦ ‖x t - x_star‖) Filter.atTop (nhds l) := by
  have hp_pos : 0 < p := by linarith
  exact exists_tendsto_norm_sub_of_mem_argminSet hg_conv (hg_smooth.differentiable one_ne_zero)
    ht₀ hα hq0 hpq hp2 ha hap
    (isTikhonovDynSysSolution_tikhonovTrajectory
      hg_conv hg_smooth ⟨x_star, hx_star⟩ hg_lip ht₀ hα hq0 ha hp_pos u₀ v₀)
    hx_star

end AnchorLimit

/-! ### Weak Convergence and `o`-Estimates -/

section WeakConvergenceTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exists_tendsto_of_hasDerivAt_le_inv_rpow {E : ℝ → ℝ} {t₁ K r : ℝ}
    (ht₁ : 0 < t₁) (hK : 0 ≤ K) (hr : 1 < r)
    (hE_nn : ∀ t ≥ t₁, 0 ≤ E t)
    (hE_diff : ∀ t ≥ t₁, DifferentiableAt ℝ E t)
    (hE_deriv : ∀ t ≥ t₁, deriv E t ≤ K * (1 / t ^ r)) :
    ∃ L : ℝ, Tendsto E atTop (𝓝 L) := by
  let G : ℝ → ℝ := fun s ↦ K * (1 / s ^ r)
  have hG_Ioi : IntegrableOn G (Set.Ioi t₁) volume := by
    have hbase : IntegrableOn (fun s : ℝ ↦ K * s ^ (-r)) (Set.Ioi t₁) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -r < -1) ht₁).const_mul K
    refine hbase.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
    simp only [G, Real.rpow_neg (ht₁.trans hs).le, one_div]
  have hG_cont_Ioi : ContinuousOn G (Set.Ioi 0) := by
    have hrpow : ContinuousOn (fun s : ℝ ↦ s ^ r) (Set.Ioi 0) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl ( lt_iff_le_and_ne.mp hs ).2.symm
    exact continuousOn_const.mul (continuousOn_const.div hrpow fun s hs ↦
      (Real.rpow_pos_of_pos hs r).ne')
  let Φ : ℝ → ℝ := fun t ↦ E t - ∫ s in t₁..t, G s
  have hΦ_deriv : ∀ u ∈ Set.Ici t₁, HasDerivAt Φ (deriv E u - G u) u := by
    intro u hu
    have hGu : HasDerivAt (fun t ↦ ∫ s in t₁..t, G s) (G u) u := by
      have hu_pos : 0 < u := ht₁.trans_le hu
      have hsub : Set.uIcc t₁ u ⊆ Set.Ioi 0 := by
        rw [uIcc_of_le hu]
        exact fun s hs ↦ ht₁.trans_le hs.1
      exact intervalIntegral.integral_hasDerivAt_right
        (hG_cont_Ioi.mono hsub).intervalIntegrable
        (hG_cont_Ioi.stronglyMeasurableAtFilter isOpen_Ioi u hu_pos)
        ((hG_cont_Ioi u hu_pos).continuousAt (Ioi_mem_nhds hu_pos))
    exact (hE_diff u hu).hasDerivAt.sub hGu
  have hΦ_anti : AntitoneOn Φ (Set.Ici t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t₁)
      (fun u hu ↦ (hΦ_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hΦ_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    have hu_mem : u ∈ Set.Ici t₁ := interior_subset hu
    rw [(hΦ_deriv u hu_mem).deriv]
    linarith [hE_deriv u hu_mem]
  let Φ_ext : ℝ → ℝ := fun t ↦ Φ (max t₁ t)
  have hΦ_ext_anti : Antitone Φ_ext := fun a b hab ↦
    hΦ_anti (le_max_left t₁ a) (le_max_left t₁ b) (max_le_max_left t₁ hab)
  have hG_int_tendsto : Tendsto (fun t ↦ ∫ s in t₁..t, G s) atTop (𝓝 (∫ s in Set.Ioi t₁, G s)) :=
    intervalIntegral_tendsto_integral_Ioi t₁ hG_Ioi tendsto_id
  have hΦ_ext_bdd : BddBelow (Set.range Φ_ext) := by
    refine ⟨-(∫ s in Set.Ioi t₁, G s), ?_⟩
    rintro _ ⟨t, rfl⟩
    let u := max t₁ t
    have hu : t₁ ≤ u := le_max_left t₁ t
    have hint_le : (∫ s in t₁..u, G s) ≤ ∫ s in Set.Ioi t₁, G s := by
      rw [intervalIntegral.integral_of_le hu]
      exact setIntegral_mono_set hG_Ioi
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
          mul_nonneg hK (one_div_nonneg.mpr (Real.rpow_pos_of_pos (ht₁.trans hs) r).le))
        (Eventually.of_forall Ioc_subset_Ioi_self)
    dsimp only [Φ_ext, Φ]
    linarith [hE_nn u hu]
  have hΦ_tendsto : Tendsto Φ atTop (𝓝 (⨅ t, Φ_ext t)) :=
    (tendsto_atTop_ciInf hΦ_ext_anti hΦ_ext_bdd).congr'
      (eventually_atTop.mpr ⟨t₁, fun t ht ↦ by simp [Φ_ext, max_eq_right ht]⟩)
  refine ⟨(⨅ t, Φ_ext t) + ∫ s in Set.Ioi t₁, G s, ?_⟩
  exact (hΦ_tendsto.add hG_int_tendsto).congr fun t ↦ by simp [Φ]

private lemma hasDerivAt_lyapunov_kinetic_gap {g : H → ℝ} {α q a p t₀ t : ℝ} {u₀ v₀ x_star : H}
    {x : ℝ → H} (hg_diff : Differentiable ℝ g) (ht₀ : 0 < t₀)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) (ht : t₀ < t) :
    HasDerivAt
      (fun s ↦ s ^ (2 * q) * (g (x s) - g x_star) +
        a / (2 * s ^ (p - 2 * q)) * ‖x s‖ ^ 2 +
        (s ^ (2 * q) / 2) * ‖deriv x s‖ ^ 2)
      (2 * q * t ^ (2 * q - 1) * (g (x t) - g x_star) +
        (q * t ^ (2 * q - 1) - α * t ^ q) * ‖deriv x t‖ ^ 2 +
        a * (2 * q - p) / 2 * t ^ (2 * q - p - 1) * ‖x t‖ ^ 2) t := by
  have ht_pos : 0 < t := ht₀.trans ht
  have hx' : HasDerivAt x (deriv x t) t := hx.hasDerivAt_of_gt ht
  have hv' : HasDerivAt (deriv x) (deriv (deriv x) t) t := hx.hasDerivAt_deriv_of_gt ht
  have hg_comp : HasDerivAt (fun s ↦ g (x s) - g x_star) ⟪gradient g (x t), deriv x t⟫_ℝ t := by
    simpa only [Function.comp_def, inner_gradient_left] using
      ((hg_diff (x t)).hasFDerivAt.comp_hasDerivAt t hx').sub_const (g x_star)
  have hd1 : HasDerivAt (fun s ↦ s ^ (2 * q) * (g (x s) - g x_star))
      (2 * q * t ^ (2 * q - 1) * (g (x t) - g x_star) +
        t ^ (2 * q) * ⟪gradient g (x t), deriv x t⟫_ℝ) t :=
    (Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl ht_pos.ne')).mul hg_comp
  have hreg_coeff : HasDerivAt (fun s : ℝ ↦ a / (2 * s ^ (p - 2 * q)))
      (a * (2 * q - p) / 2 * t ^ (2 * q - p - 1)) t := by
    have hev : (fun s : ℝ ↦ a / (2 * s ^ (p - 2 * q))) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (a / 2) * s ^ (2 * q - p) := by
      refine eventuallyEq_of_mem (Ioi_mem_nhds ht_pos) fun s hs ↦ ?_
      have hneg : 2 * q - p = -(p - 2 * q) := by ring
      rw [hneg, Real.rpow_neg hs.le]
      ring
    exact (((Real.hasDerivAt_rpow_const (p := 2 * q - p) (Or.inl ht_pos.ne')).const_mul
      (a / 2)).congr_of_eventuallyEq hev).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s ↦ a / (2 * s ^ (p - 2 * q)) * ‖x s‖ ^ 2)
      (a * (2 * q - p) / 2 * t ^ (2 * q - p - 1) * ‖x t‖ ^ 2 +
        a / (2 * t ^ (p - 2 * q)) * (2 * ⟪x t, deriv x t⟫_ℝ)) t :=
    hreg_coeff.mul hx'.norm_sq
  have hd3 : HasDerivAt (fun s ↦ (s ^ (2 * q) / 2) * ‖deriv x s‖ ^ 2)
      ((2 * q * t ^ (2 * q - 1) / 2) * ‖deriv x t‖ ^ 2 +
        (t ^ (2 * q) / 2) * (2 * ⟪deriv x t, deriv (deriv x) t⟫_ℝ)) t :=
    ((Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl ht_pos.ne')).div_const 2).mul hv'.norm_sq
  refine ((hd1.add hd2).add hd3).congr_deriv ?_
  have htp2q : a / (2 * t ^ (p - 2 * q)) * (2 * ⟪x t, deriv x t⟫_ℝ) =
      t ^ (2 * q) * ⟪(a / t ^ p) • x t, deriv x t⟫_ℝ := by
    rw [real_inner_smul_left]
    have hneg : p - 2 * q = -(2 * q - p) := by ring
    rw [hneg, Real.rpow_neg ht_pos.le, Real.rpow_sub ht_pos (2 * q) p]
    have htp_ne : t ^ p ≠ 0 := (Real.rpow_pos_of_pos ht_pos p).ne'
    have ht2q_ne : t ^ (2 * q) ≠ 0 := (Real.rpow_pos_of_pos ht_pos (2 * q)).ne'
    field_simp
  have hode_inner :
      t ^ (2 * q) * ⟪gradient g (x t), deriv x t⟫_ℝ +
        t ^ (2 * q) * ⟪(a / t ^ p) • x t, deriv x t⟫_ℝ +
        (t ^ (2 * q) / 2) * (2 * ⟪deriv x t, deriv (deriv x) t⟫_ℝ) =
      -α * t ^ q * ‖deriv x t‖ ^ 2 := by
    rw [real_inner_comm (deriv (deriv x) t) (deriv x t)]
    have hsum_in :
        t ^ (2 * q) * ⟪gradient g (x t), deriv x t⟫_ℝ +
          t ^ (2 * q) * ⟪(a / t ^ p) • x t, deriv x t⟫_ℝ +
          (t ^ (2 * q) / 2) * (2 * ⟪deriv (deriv x) t, deriv x t⟫_ℝ) =
        t ^ (2 * q) * ⟪deriv (deriv x) t + gradient g (x t) + (a / t ^ p) • x t, deriv x t⟫_ℝ := by
      rw [inner_add_left, inner_add_left]
      ring
    have hode : deriv (deriv x) t + gradient g (x t) + (a / t ^ p) • x t =
        -(α / t ^ q) • deriv x t := by
      rw [hx.deriv_deriv_eq_of_gt ht, neg_smul, neg_smul]
      abel
    rw [hsum_in, hode, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have ht2q_split : t ^ (2 * q) = t ^ q * t ^ q := by
      rw [← Real.rpow_add ht_pos, ← two_mul]
    have htq_ne : t ^ q ≠ 0 := (Real.rpow_pos_of_pos ht_pos q).ne'
    rw [ht2q_split]
    field_simp
  rw [htp2q]
  linarith [hode_inner]

private lemma tendsto_scaled_energy_zero {g : H → ℝ} {α q a p t₀ : ℝ} {u₀ v₀ x_star : H}
    {x : ℝ → H} (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hpq : q + 1 < p) (hp2 : p ≤ 2)
    (ha : 0 < a) (hap : p = 2 → q * (1 - q) ≤ a)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
    (hx_star : x_star ∈ argminSet g) :
    Tendsto (fun t ↦ t ^ (2 * q) * (g (x t) - g x_star) + (t ^ (2 * q) / 2) * ‖deriv x t‖ ^ 2)
      atTop (𝓝 0) := by
  have hq1 : q < 1 := by linarith [hpq, hp2]
  have hmin_eq : minVal g = g x_star := minVal_eq_of_mem_argminSet hx_star
  obtain ⟨hx_bdd, hint_vel, hint_gap, hO_vel, _⟩ :=
    integral_and_pointwise_estimates hg_conv hg_diff ⟨x_star, hx_star⟩
      ht₀ hα hq0 hq1.le hpq hp2 ha hap hx
  let b : ℝ := α / 2
  have hb0 : 0 < b := half_pos hα
  have hbα : b < α := half_lt_self hα
  obtain ⟨C₁, hC₁, C₂, hC₂, t₁, ht₁, hdissip⟩ :=
    lyapunovEnergy_deriv_add_dissipation_le hg_conv hg_diff hx_star ht₀ hb0 hbα
      hq0 hq1.le hpq hp2 ha hap hx
  let E : ℝ → ℝ := lyapunovEnergy g α q a p b x_star x
  let N : ℝ → ℝ := fun t ↦
    t ^ (2 * q) * (g (x t) - g x_star) +
      a / (2 * t ^ (p - 2 * q)) * ‖x t‖ ^ 2 +
      (t ^ (2 * q) / 2) * ‖deriv x t‖ ^ 2
  let M : ℝ → ℝ := fun t ↦
    -(t ^ (2 * q) / 2) * ‖deriv x t‖ ^ 2 +
      (1 / 2) * ‖b • (x t - x_star) + t ^ q • deriv x t‖ ^ 2 +
      b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - x_star‖ ^ 2
  have hEM_eq : ∀ t, E t - M t = N t := by
    intro t
    simp only [E, M, N, lyapunovEnergy_apply]
    ring
  obtain ⟨C_vel, hC_vel_ev⟩ := hO_vel.bound
  obtain ⟨T_vel, hT_vel⟩ := eventually_atTop.mp hC_vel_ev
  obtain ⟨R_x, hR_x⟩ := (Metric.isBounded_iff_subset_closedBall (0 : H)).mp hx_bdd
  let t₂ : ℝ := max (max t₁ 1) T_vel
  have ht₁_le_t₂ : t₁ ≤ t₂ := (le_max_left t₁ 1).trans (le_max_left _ _)
  have hone_le_t₂ : (1 : ℝ) ≤ t₂ := (le_max_right t₁ 1).trans (le_max_left _ _)
  have hT_vel_le_t₂ : T_vel ≤ t₂ := le_max_right _ _
  have ht₀_lt_t₂ : t₀ < t₂ := ht₁.trans_le ht₁_le_t₂
  have ht₂_pos : 0 < t₂ := zero_lt_one.trans_le hone_le_t₂
  have hM_c1 : ContDiffOn ℝ 1 M (Set.Ici t₂) := by
    have ht_ne : ∀ t ∈ Set.Ici t₂, t ≠ 0 := fun t ht ↦ (ht₂_pos.trans_le ht).ne'
    have hrpow (r : ℝ) : ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ r) (Set.Ici t₂) :=
      contDiffOn_id.rpow_const_of_ne ht_ne
    have hx_c1 : ContDiffOn ℝ 1 (fun t ↦ x t - x_star) (Set.Ici t₂) :=
      ((hx.contDiffOn.of_le one_le_two).mono (Ici_subset_Ici.mpr ht₀_lt_t₂.le)).sub
        contDiffOn_const
    have hv_c1 : ContDiffOn ℝ 1 (derivWithin x (Set.Ici t₀)) (Set.Ici t₂) :=
      hx.contDiffOn_derivWithin.mono (Ici_subset_Ici.mpr ht₀_lt_t₂.le)
    have h1 : ContDiffOn ℝ 1
        (fun t ↦ -(t ^ (2 * q) / 2) *
          ⟪derivWithin x (Set.Ici t₀) t, derivWithin x (Set.Ici t₀) t⟫_ℝ) (Set.Ici t₂) :=
      ((hrpow (2 * q)).div_const 2).neg.mul (hv_c1.inner ℝ hv_c1)
    have hu_c1 : ContDiffOn ℝ 1
        (fun t ↦ b • (x t - x_star) + t ^ q • derivWithin x (Set.Ici t₀) t) (Set.Ici t₂) :=
      ((contDiffOn_const (c := b)).smul hx_c1).add ((hrpow q).smul hv_c1)
    have h2 : ContDiffOn ℝ 1
        (fun t ↦ (1 / 2 : ℝ) *
          ⟪b • (x t - x_star) + t ^ q • derivWithin x (Set.Ici t₀) t,
            b • (x t - x_star) + t ^ q • derivWithin x (Set.Ici t₀) t⟫_ℝ) (Set.Ici t₂) :=
      (contDiffOn_const (c := (1 / 2 : ℝ))).mul (hu_c1.inner ℝ hu_c1)
    have h3 : ContDiffOn ℝ 1
        (fun t ↦ b * (α - b - q * t ^ (q - 1)) / 2 *
          ⟪x t - x_star, x t - x_star⟫_ℝ) (Set.Ici t₂) :=
      (((contDiffOn_const (c := b)).mul
        ((contDiffOn_const (c := α - b)).sub
          ((contDiffOn_const (c := q)).mul (hrpow (q - 1))))).div_const 2).mul
        (hx_c1.inner ℝ hx_c1)
    refine ((h1.add h2).add h3).congr fun t ht ↦ ?_
    have hgt : t₀ < t := ht₀_lt_t₂.trans_le ht
    simp only [M, hx.derivWithin_eq_deriv_of_gt hgt, real_inner_self_eq_norm_sq]
  have hM_ac : ∀ c d, t₂ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval M c d := by
    intro c d htc hcd
    refine (hM_c1.mono ?_).absolutelyContinuousOnInterval
    rw [uIcc_of_le hcd]
    exact fun s hs ↦ htc.trans hs.1
  have hM_bdd : BddBelow (M '' Set.Ici t₂) := by
    refine ⟨-(C_vel ^ 2 / 2), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht_pos : 0 < t := ht₂_pos.trans_le ht
    have htq_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht_pos q
    have hvel := hT_vel t (hT_vel_le_t₂.trans ht)
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (one_div_nonneg.mpr htq_pos.le),
      mul_one_div, le_div_iff₀' htq_pos] at hvel
    have hC_nn : 0 ≤ C_vel := (mul_nonneg htq_pos.le (norm_nonneg _)).trans hvel
    have hsq : t ^ (2 * q) * ‖deriv x t‖ ^ 2 ≤ C_vel ^ 2 := by
      have h2q : t ^ (2 * q) * ‖deriv x t‖ ^ 2 = (t ^ q * ‖deriv x t‖) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (t ^ q) 2, ← Real.rpow_mul ht_pos.le,
          Nat.cast_ofNat, mul_comm q 2]
      rw [h2q]
      exact pow_le_pow_left₀ (mul_nonneg htq_pos.le (norm_nonneg _)) hvel 2
    have hcoef_nn : 0 ≤ α - b - q * t ^ (q - 1) :=
      (half_pos (sub_pos.mpr hbα)).le.trans (hdissip t (ht₁_le_t₂.trans ht)).2.1
    have h2_nn : 0 ≤ (1 / 2 : ℝ) * ‖b • (x t - x_star) + t ^ q • deriv x t‖ ^ 2 := by positivity
    have h3_nn : 0 ≤ b * (α - b - q * t ^ (q - 1)) / 2 * ‖x t - x_star‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg hb0.le hcoef_nn) zero_le_two) (sq_nonneg _)
    dsimp only [M]
    linarith
  let G_M : ℝ → ℝ := fun t ↦
    α * (t ^ q * ‖deriv x t‖ ^ 2) +
      (a * (p - 2 * q) * max R_x 0 ^ 2 / 2) * t ^ (2 * q - p - 1) +
      (a * b * ‖x_star‖ ^ 2 / 2) * t ^ (-(p - q))
  have h2qp : 2 * q < p := by linarith [hpq, hq1]
  have hG_M_int : IntegrableOn G_M (Set.Ici t₂) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hi1 : IntegrableOn (fun t ↦ α * (t ^ q * ‖deriv x t‖ ^ 2)) (Set.Ioi t₂) volume :=
      (hint_vel.mono_set ((Ioi_subset_Ioi ht₀_lt_t₂.le).trans Ioi_subset_Ici_self)).const_mul α
    have hi2 : IntegrableOn
        (fun t ↦ (a * (p - 2 * q) * max R_x 0 ^ 2 / 2) * t ^ (2 * q - p - 1))
        (Set.Ioi t₂) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : 2 * q - p - 1 < -1) ht₂_pos).const_mul _
    have hi3 : IntegrableOn
        (fun t ↦ (a * b * ‖x_star‖ ^ 2 / 2) * t ^ (-(p - q))) (Set.Ioi t₂) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(p - q) < -1) ht₂_pos).const_mul _
    exact (hi1.add hi2).add hi3
  have hM_deriv_le : ∀ t ≥ t₂, deriv M t ≤ G_M t := by
    intro t ht
    have ht_gt : t₀ < t := ht₀_lt_t₂.trans_le ht
    have ht_pos : 0 < t := ht₀.trans ht_gt
    have ht_ge_t₁ : t₁ ≤ t := ht₁_le_t₂.trans ht
    have hEd : HasDerivAt E (deriv E t) t :=
      (hasDerivAt_lyapunovEnergy b x_star hg_diff ht₀ hx ht_gt).differentiableAt.hasDerivAt
    have hNd : HasDerivAt N
        (2 * q * t ^ (2 * q - 1) * (g (x t) - g x_star) +
          (q * t ^ (2 * q - 1) - α * t ^ q) * ‖deriv x t‖ ^ 2 +
          a * (2 * q - p) / 2 * t ^ (2 * q - p - 1) * ‖x t‖ ^ 2) t :=
      hasDerivAt_lyapunov_kinetic_gap (x_star := x_star) hg_diff ht₀ hx ht_gt
    have hMd : HasDerivAt M
        (deriv E t - (2 * q * t ^ (2 * q - 1) * (g (x t) - g x_star) +
          (q * t ^ (2 * q - 1) - α * t ^ q) * ‖deriv x t‖ ^ 2 +
          a * (2 * q - p) / 2 * t ^ (2 * q - p - 1) * ‖x t‖ ^ 2)) t :=
      (hEd.sub hNd).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [Pi.sub_apply]
        linarith [hEM_eq s])
    rw [hMd.deriv]
    have hE_step := (hdissip t ht_ge_t₁).2.2
    have hg_nn : 0 ≤ g (x t) - g x_star := sub_nonneg.mpr (mem_argminSet_iff.mp hx_star (x t))
    have hC₁_nn : 0 ≤ C₁ * t ^ q * (g (x t) - g x_star) :=
      mul_nonneg (mul_nonneg hC₁.le (Real.rpow_pos_of_pos ht_pos q).le) hg_nn
    have hC₂_nn : 0 ≤ C₂ * t ^ q * ‖deriv x t‖ ^ 2 :=
      mul_nonneg (mul_nonneg hC₂.le (Real.rpow_pos_of_pos ht_pos q).le) (sq_nonneg _)
    have hE_le : deriv E t ≤ (a * b * ‖x_star‖ ^ 2 / 2) * t ^ (-(p - q)) := by
      rw [Real.rpow_neg ht_pos.le, ← one_div]
      linarith [hE_step, hC₁_nn, hC₂_nn]
    have hforwlimit3 :
        deriv E t - (2 * q * t ^ (2 * q - 1) * (g (x t) - g x_star) +
          (q * t ^ (2 * q - 1) - α * t ^ q) * ‖deriv x t‖ ^ 2 +
          a * (2 * q - p) / 2 * t ^ (2 * q - p - 1) * ‖x t‖ ^ 2) ≤
        -2 * q * t ^ (2 * q - 1) * (g (x t) - g x_star) +
          (α * t ^ q - q * t ^ (2 * q - 1)) * ‖deriv x t‖ ^ 2 -
          a * (2 * q - p) / 2 * t ^ (2 * q - p - 1) * ‖x t‖ ^ 2 +
          (a * b * ‖x_star‖ ^ 2 / 2) * t ^ (-(p - q)) := by
      linarith [hE_le]
    have ht1_nn : 0 ≤ 2 * q * t ^ (2 * q - 1) * (g (x t) - g x_star) :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_pos_of_pos ht_pos _).le) hg_nn
    have ht2_nn : 0 ≤ q * t ^ (2 * q - 1) * ‖deriv x t‖ ^ 2 :=
      mul_nonneg (mul_nonneg hq0.le (Real.rpow_pos_of_pos ht_pos _).le) (sq_nonneg _)
    have hx_norm : ‖x t‖ ≤ max R_x 0 := by
      have hmem : x t ∈ Metric.closedBall (0 : H) R_x := hR_x ⟨t, ht_gt.le, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left R_x 0)
    have hx_sq : ‖x t‖ ^ 2 ≤ max R_x 0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
    have hreg_bound :
        -(a * (2 * q - p) / 2 * t ^ (2 * q - p - 1) * ‖x t‖ ^ 2) ≤
          (a * (p - 2 * q) * max R_x 0 ^ 2 / 2) * t ^ (2 * q - p - 1) := by
      have hrew1 : -(a * (2 * q - p) / 2 * t ^ (2 * q - p - 1) * ‖x t‖ ^ 2) =
          (a * (p - 2 * q) / 2 * t ^ (2 * q - p - 1)) * ‖x t‖ ^ 2 := by ring
      have hrew2 : (a * (p - 2 * q) * max R_x 0 ^ 2 / 2) * t ^ (2 * q - p - 1) =
          (a * (p - 2 * q) / 2 * t ^ (2 * q - p - 1)) * max R_x 0 ^ 2 := by ring
      rw [hrew1, hrew2]
      refine mul_le_mul_of_nonneg_left hx_sq ?_
      exact mul_nonneg (div_nonneg (mul_nonneg ha.le (sub_pos.mpr h2qp).le) zero_le_two)
        (Real.rpow_pos_of_pos ht_pos _).le
    dsimp only [G_M]
    linarith [hforwlimit3, ht1_nn, ht2_nn, hreg_bound]
  obtain ⟨L_M, hM_tendsto⟩ := exists_tendsto_of_ae_deriv_le_integrable
    hM_ac hM_bdd hG_M_int ((ae_restrict_mem measurableSet_Ici).mono hM_deriv_le)
  obtain ⟨L_E, hE_tendsto⟩ := exists_tendsto_of_hasDerivAt_le_inv_rpow
    (ht₀.trans ht₁) (by positivity : 0 ≤ a * b * ‖x_star‖ ^ 2 / 2) (by linarith : 1 < p - q)
    (fun t ht ↦ (hdissip t ht).1)
    (fun t ht ↦ (hasDerivAt_lyapunovEnergy b x_star hg_diff ht₀ hx
      (ht₁.trans_le ht)).differentiableAt)
    (fun t ht ↦ by
      have hd := (hdissip t ht).2.2
      have ht_pos : 0 < t := (ht₀.trans ht₁).trans_le ht
      have hg_nn : 0 ≤ g (x t) - g x_star := sub_nonneg.mpr (mem_argminSet_iff.mp hx_star (x t))
      have h1 : 0 ≤ C₁ * t ^ q * (g (x t) - g x_star) :=
        mul_nonneg (mul_nonneg hC₁.le (Real.rpow_pos_of_pos ht_pos q).le) hg_nn
      have h2 : 0 ≤ C₂ * t ^ q * ‖deriv x t‖ ^ 2 :=
        mul_nonneg (mul_nonneg hC₂.le (Real.rpow_pos_of_pos ht_pos q).le) (sq_nonneg _)
      linarith)
  have hreg_zero : Tendsto (fun t ↦ a / (2 * t ^ (p - 2 * q)) * ‖x t‖ ^ 2) atTop (𝓝 0) := by
    have hp2q : 0 < p - 2 * q := sub_pos.mpr h2qp
    have hup : Tendsto (fun t : ℝ ↦ (a * max R_x 0 ^ 2 / 2) * t ^ (-(p - 2 * q)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop hp2q).const_mul (a * max R_x 0 ^ 2 / 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · refine eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩
      have : 0 < t ^ (p - 2 * q) := Real.rpow_pos_of_pos (ht₀.trans_le ht) _
      positivity
    · refine eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩
      have ht_pos : 0 < t := ht₀.trans_le ht
      have hx_norm : ‖x t‖ ≤ max R_x 0 := by
        have hmem : x t ∈ Metric.closedBall (0 : H) R_x := hR_x ⟨t, ht, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact hmem.trans (le_max_left R_x 0)
      have hx_sq : ‖x t‖ ^ 2 ≤ max R_x 0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
      have hrew : (a * max R_x 0 ^ 2 / 2) * t ^ (-(p - 2 * q)) =
          a / (2 * t ^ (p - 2 * q)) * max R_x 0 ^ 2 := by
        rw [Real.rpow_neg ht_pos.le]
        ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hx_sq
        (div_nonneg ha.le (mul_nonneg zero_le_two (Real.rpow_pos_of_pos ht_pos _).le))
  let H_fn : ℝ → ℝ := fun t ↦
    t ^ (2 * q) * (g (x t) - g x_star) + (t ^ (2 * q) / 2) * ‖deriv x t‖ ^ 2
  let L_H : ℝ := L_E - L_M
  have hH_tendsto : Tendsto H_fn atTop (𝓝 L_H) := by
    have hsub : Tendsto (fun t ↦ (E t - M t) - a / (2 * t ^ (p - 2 * q)) * ‖x t‖ ^ 2)
        atTop (𝓝 ((L_E - L_M) - 0)) :=
      (hE_tendsto.sub hM_tendsto).sub hreg_zero
    rw [sub_zero] at hsub
    refine hsub.congr fun t ↦ ?_
    rw [hEM_eq t]
    dsimp only [N, H_fn]
    ring
  have hH_nn : ∀ t > (0 : ℝ), 0 ≤ H_fn t := fun t ht ↦ by
    have hg_nn : 0 ≤ g (x t) - g x_star := sub_nonneg.mpr (mem_argminSet_iff.mp hx_star (x t))
    have ht2q : 0 < t ^ (2 * q) := Real.rpow_pos_of_pos ht (2 * q)
    dsimp only [H_fn]
    positivity
  have hLH_nn : 0 ≤ L_H :=
    ge_of_tendsto hH_tendsto (eventually_gt_atTop 0 |>.mono hH_nn)
  have hLH_eq_zero : L_H = 0 := by
    by_contra hne
    have hLH_pos : 0 < L_H := lt_of_le_of_ne hLH_nn (Ne.symm hne)
    obtain ⟨T_H, hT_H⟩ := eventually_atTop.mp
      (hH_tendsto.eventually (Ioi_mem_nhds (half_lt_self hLH_pos)))
    let T₀ : ℝ := max t₀ T_H
    have ht₀_le : t₀ ≤ T₀ := le_max_left t₀ T_H
    have hTH_le : T_H ≤ T₀ := le_max_right t₀ T_H
    have hT₀_pos : 0 < T₀ := ht₀.trans_le ht₀_le
    let f_int : ℝ → ℝ := fun t ↦
      t ^ q * (g (x t) - minVal g) + (1 / 2) * (t ^ q * ‖deriv x t‖ ^ 2)
    have hf_int_Ioi : IntegrableOn f_int (Set.Ioi T₀) volume :=
      (hint_gap.add (hint_vel.const_mul (1 / 2))).mono_set
        ((Ioi_subset_Ioi ht₀_le).trans Ioi_subset_Ici_self)
    have hlow_cont : ContinuousOn (fun t : ℝ ↦ (L_H / 2) * t ^ (-q)) (Set.Ioi T₀) :=
      continuousOn_const.mul
        (continuousOn_id.rpow_const fun t ht ↦ Or.inl (hT₀_pos.trans ht).ne')
    have hlow_int : IntegrableOn (fun t : ℝ ↦ (L_H / 2) * t ^ (-q)) (Set.Ioi T₀) volume := by
      refine Integrable.mono' hf_int_Ioi
        (hlow_cont.aestronglyMeasurable measurableSet_Ioi) ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
      have ht_pos : 0 < t := hT₀_pos.trans ht
      have ht_nq_pos : 0 < t ^ (-q) := Real.rpow_pos_of_pos ht_pos (-q)
      have hnn : 0 ≤ (L_H / 2) * t ^ (-q) := mul_nonneg (half_pos hLH_pos).le ht_nq_pos.le
      rw [Real.norm_of_nonneg hnn]
      have hHt_gt : L_H / 2 < H_fn t := hT_H t (hTH_le.trans ht.le)
      have hmul := mul_le_mul_of_nonneg_right hHt_gt.le ht_nq_pos.le
      have hprod_eq : H_fn t * t ^ (-q) = f_int t := by
        dsimp only [H_fn, f_int]
        rw [hmin_eq]
        have hrpow_q : t ^ (2 * q) * t ^ (-q) = t ^ q := by
          rw [← Real.rpow_add ht_pos]
          ring_nf
        calc
          (t ^ (2 * q) * (g (x t) - g x_star) + t ^ (2 * q) / 2 * ‖deriv x t‖ ^ 2) * t ^ (-q) =
              (t ^ (2 * q) * t ^ (-q)) * (g (x t) - g x_star) +
                (1 / 2) * ((t ^ (2 * q) * t ^ (-q)) * ‖deriv x t‖ ^ 2) := by ring
          _ = t ^ q * (g (x t) - g x_star) + (1 / 2) * (t ^ q * ‖deriv x t‖ ^ 2) := by
            rw [hrpow_q]
      linarith
    have hrpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-q)) (Set.Ioi T₀) volume := by
      have hmul_int : IntegrableOn (fun t : ℝ ↦ (L_H / 2)⁻¹ * ((L_H / 2) * t ^ (-q)))
          (Set.Ioi T₀) volume := hlow_int.const_mul (L_H / 2)⁻¹
      refine hmul_int.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      have hne2 : L_H / 2 ≠ 0 := (half_pos hLH_pos).ne'
      field_simp
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := T₀) (by linarith : -1 ≤ -q) hrpow_int
  rwa [hLH_eq_zero] at hH_tendsto

/-- **Weak convergence to a unique minimizer and $o$-estimates**: when
$q + 1 < p \le 2$ and $a \ge q(1 - q)$ for $p = 2$, every global classical trajectory $x(t)$
converges weakly as $t \to +\infty$ to a unique element $x^* \in \mathrm{argmin}\, g$, and satisfies
$$\|\dot{x}(t)\| = o\left(\frac{1}{t^q}\right), \qquad
  g(x(t)) - \min g = o\left(\frac{1}{t^{2q}}\right) \quad (t \to +\infty).$$ -/
theorem existsUnique_weakLimit_and_isLittleO_estimates {g : H → ℝ} {α q a p t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hpq : q + 1 < p) (hp2 : p ≤ 2)
    (ha : 0 < a) (hap : p = 2 → q * (1 - q) ≤ a)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    (∃! x_star : H, x_star ∈ argminSet g ∧
        Filter.Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) Filter.atTop
          (nhds (toWeakSpace ℝ H x_star))) ∧
      ((fun t ↦ ‖deriv x t‖) =o[atTop] fun t ↦ 1 / t ^ q) ∧
      ((fun t ↦ g (x t) - minVal g) =o[atTop] fun t ↦ 1 / t ^ (2 * q)) := by
  have ⟨x₀, hx₀⟩ := hg_argmin
  have hmin_eq : minVal g = g x₀ := minVal_eq_of_mem_argminSet hx₀
  have hH_zero := tendsto_scaled_energy_zero
    hg_conv hg_diff ht₀ hα hq0 hpq hp2 ha hap hx hx₀
  have hgap_scaled_zero : Tendsto (fun t ↦ t ^ (2 * q) * (g (x t) - minVal g)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hH_zero ?_ ?_
    · refine (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
        mul_nonneg (Real.rpow_pos_of_pos ht (2 * q)).le (sub_minVal_nonneg hg_argmin (x t))
    · refine (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_
      rw [hmin_eq]
      have : 0 ≤ (t ^ (2 * q) / 2) * ‖deriv x t‖ ^ 2 :=
        mul_nonneg (div_nonneg (Real.rpow_pos_of_pos ht (2 * q)).le zero_le_two) (sq_nonneg _)
      linarith
  have hvel_scaled_zero : Tendsto (fun t ↦ t ^ q * ‖deriv x t‖) atTop (𝓝 0) := by
    have hsq_zero : Tendsto (fun t ↦ t ^ (2 * q) * ‖deriv x t‖ ^ 2) atTop (𝓝 0) := by
      have h2H : Tendsto
          (fun t ↦ 2 * (t ^ (2 * q) * (g (x t) - g x₀) + (t ^ (2 * q) / 2) * ‖deriv x t‖ ^ 2))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using hH_zero.const_mul 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2H ?_ ?_
      · exact (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
          mul_nonneg (Real.rpow_pos_of_pos ht (2 * q)).le (sq_nonneg _)
      · refine (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_
        have hg_nn : 0 ≤ g (x t) - g x₀ := sub_nonneg.mpr (mem_argminSet_iff.mp hx₀ (x t))
        have : 0 ≤ t ^ (2 * q) * (g (x t) - g x₀) :=
          mul_nonneg (Real.rpow_pos_of_pos ht (2 * q)).le hg_nn
        linarith
    have hsqrt_zero : Tendsto (fun t ↦ Real.sqrt (t ^ (2 * q) * ‖deriv x t‖ ^ 2))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    refine hsqrt_zero.congr' ?_
    refine (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_
    dsimp only
    have htq_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht q
    have h2q : t ^ (2 * q) * ‖deriv x t‖ ^ 2 = (t ^ q * ‖deriv x t‖) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ q) 2, ← Real.rpow_mul ht.le,
        Nat.cast_ofNat, mul_comm q 2]
    rw [h2q, Real.sqrt_sq (mul_nonneg htq_pos.le (norm_nonneg _))]
  have ho_vel : (fun t ↦ ‖deriv x t‖) =o[atTop] fun t ↦ 1 / t ^ q := by
    rw [isLittleO_iff_tendsto']
    · refine hvel_scaled_zero.congr' ?_
      refine (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_
      dsimp only
      have htq_ne : t ^ q ≠ 0 := (Real.rpow_pos_of_pos ht q).ne'
      field_simp
    · refine (eventually_gt_atTop (0 : ℝ)).mono fun t ht hzero ↦ ?_
      exact absurd hzero (one_div_ne_zero (Real.rpow_pos_of_pos ht q).ne')
  have ho_gap : (fun t ↦ g (x t) - minVal g) =o[atTop] fun t ↦ 1 / t ^ (2 * q) := by
    rw [isLittleO_iff_tendsto']
    · refine hgap_scaled_zero.congr' ?_
      refine (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_
      dsimp only
      have ht2q_ne : t ^ (2 * q) ≠ 0 := (Real.rpow_pos_of_pos ht (2 * q)).ne'
      field_simp
    · refine (eventually_gt_atTop (0 : ℝ)).mono fun t ht hzero ↦ ?_
      exact absurd hzero (one_div_ne_zero (Real.rpow_pos_of_pos ht (2 * q)).ne')
  have hgap_zero : Tendsto (fun t ↦ g (x t) - minVal g) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgap_scaled_zero ?_ ?_
    · exact Eventually.of_forall fun t ↦ sub_minVal_nonneg hg_argmin (x t)
    · refine (eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_
      have h1_le : (1 : ℝ) ≤ t ^ (2 * q) :=
        Real.one_le_rpow ht (mul_pos zero_lt_two hq0).le
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right h1_le (sub_minVal_nonneg hg_argmin (x t))
  have hweak : ∃! x_star : H, x_star ∈ argminSet g ∧
      Filter.Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) Filter.atTop
        (nhds (toWeakSpace ℝ H x_star)) := by
    refine existsUnique_weakLimit_of_opial hg_argmin
      (fun z hz ↦ exists_tendsto_norm_sub_of_mem_argminSet
        hg_conv hg_diff ht₀ hα hq0 hpq hp2 ha hap hx hz) ?_
    intro x_bar hcl
    obtain ⟨t_seq, ht_top, hw_seq⟩ := InnerProductSpace.isWeakSeqClusterPt_iff.mp hcl
    have hg_seq : Tendsto (fun n ↦ g (x (t_seq n))) atTop (𝓝 (minVal g)) := by
      have hsub_seq := hgap_zero.comp ht_top
      simpa only [Function.comp_def, sub_add_cancel, zero_add] using
        hsub_seq.add_const (minVal g)
    have hinner_seq : Tendsto (fun n ↦ ⟪x (t_seq n), gradient g x_bar⟫_ℝ) atTop
        (𝓝 ⟪x_bar, gradient g x_bar⟫_ℝ) :=
      InnerProductSpace.tendsto_inner_of_tendsto_toWeakSpace hw_seq (gradient g x_bar)
    have hrhs_seq : Tendsto
        (fun n ↦ g (x (t_seq n)) - (⟪x (t_seq n), gradient g x_bar⟫_ℝ -
          ⟪x_bar, gradient g x_bar⟫_ℝ))
        atTop (𝓝 (minVal g)) := by
      simpa only [sub_self, sub_zero] using
        hg_seq.sub (hinner_seq.sub_const ⟪x_bar, gradient g x_bar⟫_ℝ)
    have hle_min : g x_bar ≤ minVal g := by
      refine ge_of_tendsto' hrhs_seq fun n ↦ ?_
      have hconv := sub_ge_inner_gradient hg_conv hg_diff x_bar (x (t_seq n))
      rw [real_inner_comm, inner_sub_left] at hconv
      linarith
    exact (mem_argminSet_iff_eq_minVal hg_argmin).mpr
      (le_antisymm hle_min (minVal_le hg_argmin x_bar))
  exact ⟨hweak, ho_vel, ho_gap⟩

/-- **Weak convergence to a minimizer and $o$-estimates**: existential
projection of `existsUnique_weakLimit_and_isLittleO_estimates` matching the paper statement. -/
theorem weak_convergence_and_isLittleO_estimates {g : H → ℝ} {α q a p t₀ : ℝ}
    {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hpq : q + 1 < p) (hp2 : p ≤ 2)
    (ha : 0 < a) (hap : p = 2 → q * (1 - q) ≤ a)
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    (∃ x_star ∈ argminSet g,
        Filter.Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) Filter.atTop
          (nhds (toWeakSpace ℝ H x_star))) ∧
      ((fun t ↦ ‖deriv x t‖) =o[atTop] fun t ↦ 1 / t ^ q) ∧
      ((fun t ↦ g (x t) - minVal g) =o[atTop] fun t ↦ 1 / t ^ (2 * q)) := by
  obtain ⟨⟨x_star, ⟨hx_mem, hx_lim⟩, _⟩, ho_vel, ho_gap⟩ :=
    existsUnique_weakLimit_and_isLittleO_estimates
      hg_conv hg_diff hg_argmin ht₀ hα hq0 hpq hp2 ha hap hx
  exact ⟨⟨x_star, hx_mem, hx_lim⟩, ho_vel, ho_gap⟩

/-- Specialization of `existsUnique_weakLimit_and_isLittleO_estimates` to
the canonical trajectory `tikhonovTrajectory` under the standing hypotheses of the paper. -/
theorem tikhonovTrajectory_weak_convergence_and_isLittleO_estimates {g : H → ℝ} {α q a p t₀ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (hg_lip : ∀ B : Set H, Bornology.IsBounded B → ∃ K : NNReal, LipschitzOnWith K (gradient g) B)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq0 : 0 < q) (hpq : q + 1 < p) (hp2 : p ≤ 2)
    (ha : 0 < a) (hap : p = 2 → q * (1 - q) ≤ a) (u₀ v₀ : H) :
    let x := tikhonovTrajectory g α q a p t₀ u₀ v₀
    (∃! x_star : H, x_star ∈ argminSet g ∧
        Filter.Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) Filter.atTop
          (nhds (toWeakSpace ℝ H x_star))) ∧
      ((fun t ↦ ‖deriv x t‖) =o[atTop] fun t ↦ 1 / t ^ q) ∧
      ((fun t ↦ g (x t) - minVal g) =o[atTop] fun t ↦ 1 / t ^ (2 * q)) := by
  have hp_pos : 0 < p := by linarith
  exact existsUnique_weakLimit_and_isLittleO_estimates
    hg_conv (hg_smooth.differentiable one_ne_zero) hg_argmin
    ht₀ hα hq0 hpq hp2 ha hap
    (isTikhonovDynSysSolution_tikhonovTrajectory
      hg_conv hg_smooth hg_argmin hg_lip ht₀ hα hq0 ha hp_pos u₀ v₀)

/-- **Combined weak-convergence regime summary**: if $0 < q < 1$ and either $q + 1 < p < 2$ or
$p = 2$ with $a \ge q(1 - q)$, then every global classical trajectory $x(t)$ on $[t_0, \infty)$ is
bounded, satisfies $t^q \|\dot{x}(t)\|^2 \in L^1([t_0, \infty))$ and
$t^q (g(x(t)) - \min g) \in L^1([t_0, \infty))$, achieves the $o$-rates
$\|\dot{x}(t)\| = o(1 / t^q)$ and $g(x(t)) - \min g = o(1 / t^{2q})$, admits the anchor-distance
limit $\lim_{t \to +\infty} \|x(t) - x^*\|$ for every $x^* \in \mathrm{argmin}\, g$, and converges
weakly as $t \to +\infty$ to a unique element of $\mathrm{argmin}\, g$. -/
theorem weak_convergence_regime_summary {g : H → ℝ} {α q a p t₀ : ℝ} {u₀ v₀ : H} {x : ℝ → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hg_argmin : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 < α) (ha : 0 < a)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hp_regime : (q + 1 < p ∧ p < 2) ∨ (p = 2 ∧ q * (1 - q) ≤ a))
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    Bornology.IsBounded (x '' Set.Ici t₀) ∧
      IntegrableOn (fun t ↦ t ^ q * ‖deriv x t‖ ^ 2) (Set.Ici t₀) MeasureTheory.volume ∧
      IntegrableOn (fun t ↦ t ^ q * (g (x t) - minVal g)) (Set.Ici t₀) MeasureTheory.volume ∧
      ((fun t ↦ ‖deriv x t‖) =o[atTop] fun t ↦ 1 / t ^ q) ∧
      ((fun t ↦ g (x t) - minVal g) =o[atTop] fun t ↦ 1 / t ^ (2 * q)) ∧
      (∀ x_star ∈ argminSet g,
        ∃ l : ℝ, Filter.Tendsto (fun t ↦ ‖x t - x_star‖) Filter.atTop (nhds l)) ∧
      (∃! x_star : H, x_star ∈ argminSet g ∧
        Filter.Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) Filter.atTop
          (nhds (toWeakSpace ℝ H x_star))) := by
  have hpq : q + 1 < p := by
    rcases hp_regime with ⟨h1, _⟩ | ⟨rfl, _⟩ <;> linarith
  have hp2 : p ≤ 2 := by
    rcases hp_regime with ⟨_, h2⟩ | ⟨rfl, _⟩ <;> linarith
  have hap : p = 2 → q * (1 - q) ≤ a := by
    rintro rfl
    rcases hp_regime with ⟨_, h2⟩ | ⟨_, ha2⟩
    · linarith
    · exact ha2
  obtain ⟨hx_bdd, hint_vel, hint_gap, _, _⟩ :=
    integral_and_pointwise_estimates hg_conv hg_diff hg_argmin
      ht₀ hα hq0 hq1.le hpq hp2 ha hap hx
  obtain ⟨hweak, ho_vel, ho_gap⟩ :=
    existsUnique_weakLimit_and_isLittleO_estimates
      hg_conv hg_diff hg_argmin ht₀ hα hq0 hpq hp2 ha hap hx
  exact ⟨hx_bdd, hint_vel, hint_gap, ho_vel, ho_gap,
    fun x_star hx_star ↦ exists_tendsto_norm_sub_of_mem_argminSet
      hg_conv hg_diff ht₀ hα hq0 hpq hp2 ha hap hx hx_star,
    hweak⟩

end WeakConvergenceTheorem

end Papers.arxiv_2202_08980

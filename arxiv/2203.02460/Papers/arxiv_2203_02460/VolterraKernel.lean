module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoMoments
public import Papers.arxiv_2203_02460.KernelBounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Volterra Kernel Increments, Left-Endpoint Grid, and Itô Moment Helpers

Establishes the singular Volterra kernel increment $L^2$ bounds, the `Ioc`-predictable
left-endpoint discretization `etaLeft`, and Volterra $L^{2k}$ BDG and `BrownianIntegrable` wrappers
used throughout the Picard existence, Euler rate, and limit theorems for `arXiv:2203.02460`.

## Main declarations

* `Papers.«arxiv-2203.02460».volterraKernel`, `Papers.«arxiv-2203.02460».eulerVolterraKernel`:
  singular Volterra kernel $(t - s)^\alpha \mathbf{1}_{\{s < t\}}$ and its Euler discretization
  $(t - \eta_n(s))^\alpha \mathbf{1}_{\{s < t\}}$.
* `Papers.«arxiv-2203.02460».fractional_kernel_increment_sq_le`: exact scaling increment bound
  $\int_0^{t_1} |(t_2 - s)^\alpha - (t_1 - s)^\alpha|^2\,ds + \int_{t_1}^{t_2} (t_2 - s)^{2\alpha}
  \,ds \le C (t_2 - t_1)^{2\alpha + 1}$ for $\alpha \in (-1/2, 1/2)$.
* `Papers.«arxiv-2203.02460».euler_kernel_increment_sq_le`: sharp increment bound for the Euler
  kernel, picking up the extra $1_{\alpha \ge 0} n^{-2\alpha}(t_2 - t_1)$ boundary term on
  $[t_1, t_2]$.
* `Papers.«arxiv-2203.02460».etaLeft`: `Ioc`-predictable left-endpoint grid matching $\eta_n$
  `nnvolume`-almost everywhere, with `isStronglyPredictable_etaLeft_comp`.
* `Papers.«arxiv-2203.02460».brownianIntegrable_of_eLpNorm_two_le`,
  `Papers.«arxiv-2203.02460».eLpNorm_volterraItoIntegral_two_mul_le`,
  `Papers.«arxiv-2203.02460».eLpNorm_volterraItoIntegral_sub_two_mul_le`,
  `Papers.«arxiv-2203.02460».eLpNorm_eulerItoIntegral_sub_two_mul_le`: Volterra $L^{2k}$ BDG
  moment and increment bounds on `IsFilteredPreBrownianReal`.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v1`):
  - `Lemma bound` (`L243–254`), `Lemma Hol` (`L1820–1833`), and Section 3 (`\eqref{rgla}`,
    `\eqref{rglo}`): kernel $L^2$ increment and $L^{2k}$ Volterra BDG infrastructure.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Singular Volterra and Euler kernel `L^2` increment estimates -/

/-- Singular fractional Volterra kernel $(t - s)^\alpha \mathbf{1}_{\{s < t\}}$. -/
def volterraKernel (α t s : ℝ) : ℝ :=
  if s < t then (t - s) ^ α else 0

theorem volterraKernel_def (α t s : ℝ) :
    volterraKernel α t s = if s < t then (t - s) ^ α else 0 := by rfl

theorem measurable_volterraKernel (α t : ℝ) : Measurable (volterraKernel α t) := by
  rw [show volterraKernel α t = fun s ↦ if s < t then (t - s) ^ α else 0 from
    funext fun s ↦ volterraKernel_def α t s]
  exact ((measurable_const.sub measurable_id).pow_const α).ite measurableSet_Iio measurable_const

/-- Euler-discretized Volterra kernel $(t - \eta_n(s))^\alpha \mathbf{1}_{\{s < t\}}$. -/
def eulerVolterraKernel (n : ℕ) (α t s : ℝ) : ℝ :=
  if s < t then (t - etaGrid n s) ^ α else 0

theorem eulerVolterraKernel_def (n : ℕ) (α t s : ℝ) :
    eulerVolterraKernel n α t s = if s < t then (t - etaGrid n s) ^ α else 0 := by rfl

theorem measurable_eulerVolterraKernel (n : ℕ) (α t : ℝ) :
    Measurable (eulerVolterraKernel n α t) := by
  rw [show eulerVolterraKernel n α t = fun s ↦ if s < t then (t - etaGrid n s) ^ α else 0 from
    funext fun s ↦ eulerVolterraKernel_def n α t s]
  exact ((measurable_const.sub (measurable_etaGrid n)).pow_const α).ite
    measurableSet_Iio measurable_const

theorem intervalIntegrable_rpow_sub_sq {α t₁ t₂ : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    IntervalIntegrable (fun s ↦ ((t₂ - s) ^ α - (t₁ - s) ^ α) ^ 2) volume 0 t₁ := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁]
  have hi1 : IntervalIntegrable (fun s ↦ (t₁ - s) ^ (2 * α)) volume 0 t₁ :=
    TauCeti.intervalIntegrable_sub_rpow (by linarith) 0 t₁
  have hi2 : IntervalIntegrable (fun s ↦ (t₂ - s) ^ (2 * α)) volume 0 t₁ :=
    (TauCeti.intervalIntegrable_sub_rpow (by linarith) 0 t₂).mono_set
      (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨ht₁, h12⟩)))
  have hbd : IntegrableOn (fun s ↦ 2 * (t₂ - s) ^ (2 * α) + 2 * (t₁ - s) ^ (2 * α))
      (Ioo 0 t₁) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁).mp ((hi2.const_mul 2).add (hi1.const_mul 2))
  have hmeas : Measurable (fun s ↦ ((t₂ - s) ^ α - (t₁ - s) ^ α) ^ 2) :=
    (((measurable_const.sub measurable_id).pow_const α).sub
      ((measurable_const.sub measurable_id).pow_const α)).pow_const 2
  refine hbd.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have h1 : 0 ≤ t₁ - s := sub_nonneg.mpr hs.2.le
  have h2 : 0 ≤ t₂ - s := h1.trans (sub_le_sub_right h12 s)
  have hp1 : ((t₁ - s) ^ α) ^ 2 = (t₁ - s) ^ (2 * α) := by
    rw [← Real.rpow_two, ← Real.rpow_mul h1, mul_comm α 2]
  have hp2 : ((t₂ - s) ^ α) ^ 2 = (t₂ - s) ^ (2 * α) := by
    rw [← Real.rpow_two, ← Real.rpow_mul h2, mul_comm α 2]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg ((t₂ - s) ^ α + (t₁ - s) ^ α), hp1, hp2]

private lemma intervalIntegrable_one_add_sub_rpow_sq {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ ((1 + x) ^ α - x ^ α) ^ 2) volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb]
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ (2 * α)) (Icc 0 b) :=
    (continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
      Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [hx.1])
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ (1 + x) ^ (2 * α)) volume 0 b :=
    hcont.intervalIntegrable_of_Icc hb
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * α)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hbd : IntegrableOn (fun x : ℝ ↦ 2 * (1 + x) ^ (2 * α) + 2 * x ^ (2 * α))
      (Ioo 0 b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mp ((hi1.const_mul 2).add (hi2.const_mul 2))
  have hmeas : Measurable (fun x : ℝ ↦ ((1 + x) ^ α - x ^ α) ^ 2) :=
    (((measurable_const.add measurable_id).pow_const α).sub
      (measurable_id.pow_const α)).pow_const 2
  refine hbd.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 ≤ x := hx.1.le
  have h1x : 0 ≤ 1 + x := by linarith
  have hp1 : ((1 + x) ^ α) ^ 2 = (1 + x) ^ (2 * α) := by
    rw [← Real.rpow_two, ← Real.rpow_mul h1x, mul_comm α 2]
  have hp2 : (x ^ α) ^ 2 = x ^ (2 * α) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx0, mul_comm α 2]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg ((1 + x) ^ α + x ^ α), hp1, hp2]

private lemma integral_one_add_sub_rpow_sq_le {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    (hα_hi : α < 1 / 2) {b : ℝ} (hb : 0 ≤ b) :
    ∫ x in (0 : ℝ)..b, ((1 + x) ^ α - x ^ α) ^ 2 ≤
      2 * max 1 ((2 : ℝ) ^ (2 * α)) + 2 / (2 * α + 1) + α ^ 2 / (1 - 2 * α) := by
  have h2α1 : 0 < 2 * α + 1 := by linarith
  have hhead_bound : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      ∫ x in (0 : ℝ)..c, ((1 + x) ^ α - x ^ α) ^ 2 ≤
        2 * max 1 ((2 : ℝ) ^ (2 * α)) + 2 / (2 * α + 1) := by
    intro c hc0 hc1
    let g : ℝ → ℝ := fun x ↦ 2 * max 1 ((2 : ℝ) ^ (2 * α)) + 2 * x ^ (2 * α)
    have hg_int : IntervalIntegrable g volume 0 c :=
      intervalIntegrable_const.add
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul 2)
    have hmono := intervalIntegral_mono_Ioo hc0 (intervalIntegrable_one_add_sub_rpow_sq hα_lo hc0)
      hg_int ?_
    · have hg_eval : ∫ x in (0 : ℝ)..c, g x =
          c * (2 * max 1 ((2 : ℝ) ^ (2 * α))) + 2 * (c ^ (2 * α + 1) / (2 * α + 1)) := by
        dsimp only [g]
        rw [intervalIntegral.integral_add intervalIntegrable_const
            ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul 2),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
          Real.zero_rpow h2α1.ne', sub_zero]
      have hc_pow : c ^ (2 * α + 1) ≤ 1 :=
        (Real.rpow_le_rpow hc0 hc1 h2α1.le).trans (by simp)
      have hmax_nn : 0 ≤ 2 * max 1 ((2 : ℝ) ^ (2 * α)) :=
        mul_nonneg (by norm_num) (le_trans zero_le_one (le_max_left _ _))
      have h1 : c * (2 * max 1 ((2 : ℝ) ^ (2 * α))) ≤ 2 * max 1 ((2 : ℝ) ^ (2 * α)) :=
        mul_le_of_le_one_left hmax_nn hc1
      have h2 : 2 * (c ^ (2 * α + 1) / (2 * α + 1)) ≤ 2 / (2 * α + 1) := by
        calc 2 * (c ^ (2 * α + 1) / (2 * α + 1))
            ≤ 2 * (1 / (2 * α + 1)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc_pow h2α1.le) (by norm_num)
          _ = 2 / (2 * α + 1) := by ring
      linarith [hmono, hg_eval]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx0 : 0 ≤ x := hx.1.le
      have hx1 : x ≤ 1 := hx.2.le.trans hc1
      have h1x : 0 < 1 + x := by linarith
      have hp1 : ((1 + x) ^ α) ^ 2 = (1 + x) ^ (2 * α) := by
        rw [← Real.rpow_two, ← Real.rpow_mul h1x.le, mul_comm α 2]
      have hp2 : (x ^ α) ^ 2 = x ^ (2 * α) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hx0, mul_comm α 2]
      have hbd1 : (1 + x) ^ (2 * α) ≤ max 1 ((2 : ℝ) ^ (2 * α)) := by
        by_cases hα0 : 0 ≤ α
        · exact (Real.rpow_le_rpow h1x.le (by linarith) (by linarith)).trans (le_max_right _ _)
        · push Not at hα0
          exact ((Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by linarith)).trans
            (by simp)).trans (le_max_left _ _)
      dsimp only [g]
      nlinarith [sq_nonneg ((1 + x) ^ α + x ^ α), hp1, hp2, hbd1]
  by_cases hb1 : b ≤ 1
  · have h12α : 0 < 1 - 2 * α := by linarith
    exact (hhead_bound b hb hb1).trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) h12α.le))
  · push Not at hb1
    have hall := intervalIntegrable_one_add_sub_rpow_sq hα_lo hb
    have h1_mem : (1 : ℝ) ∈ Set.uIcc 0 b := Set.mem_uIcc.mpr (Or.inl ⟨zero_le_one, hb1.le⟩)
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ ((1 + x) ^ α - x ^ α) ^ 2) volume 0 1 :=
      hall.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc h1_mem)
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ ((1 + x) ^ α - x ^ α) ^ 2) volume 1 b :=
      hall.mono_set (uIcc_subset_uIcc h1_mem Set.right_mem_uIcc)
    have hsplit : ∫ x in (0 : ℝ)..b, ((1 + x) ^ α - x ^ α) ^ 2 =
        (∫ x in (0 : ℝ)..1, ((1 + x) ^ α - x ^ α) ^ 2) +
          ∫ x in (1 : ℝ)..b, ((1 + x) ^ α - x ^ α) ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have htail_int : IntervalIntegrable (fun x : ℝ ↦ α ^ 2 * x ^ (2 * α - 2)) volume 1 b := by
      refine ContinuousOn.intervalIntegrable_of_Icc hb1.le ?_
      have hc : ContinuousOn (fun x : ℝ ↦ x ^ (2 * α - 2)) (Icc 1 b) :=
        continuousOn_id.rpow_const fun x hx ↦ Or.inl (by simp only [id_eq]; linarith [hx.1])
      exact continuousOn_const.mul hc
    have htail_mono := intervalIntegral_mono_Ioo hb1.le hi2 htail_int ?_
    swap
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx.1
      have h1x : 0 < 1 + x := by linarith
      have hmvt := abs_rpow_sub_rpow_le' (by linarith : α ≤ 1) hx0 h1x
      rw [min_eq_left (by linarith), show (1 + x) - x = 1 by ring, abs_one, mul_one] at hmvt
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hmvt 2
      rw [sq_abs] at hsq
      refine hsq.trans_eq ?_
      have hx2 : (x ^ (α - 1)) ^ 2 = x ^ (2 * α - 2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hx0.le]; congr 1; ring
      rw [mul_pow, sq_abs, hx2]
    have htail_eval : ∫ x in (1 : ℝ)..b, α ^ 2 * x ^ (2 * α - 2) =
        α ^ 2 * (1 - b ^ (2 * α - 1)) / (1 - 2 * α) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
          rw [uIcc_of_le hb1.le] at h0; linarith [h0.1]⟩),
        Real.one_rpow, show 2 * α - 2 + 1 = 2 * α - 1 by ring]
      have h1_2a : 1 - 2 * α ≠ 0 := by linarith
      have h2a_1 : 2 * α - 1 = -(1 - 2 * α) := by ring
      rw [h2a_1, div_neg]
      ring
    have htail_bd : ∫ x in (1 : ℝ)..b, ((1 + x) ^ α - x ^ α) ^ 2 ≤ α ^ 2 / (1 - 2 * α) := by
      refine htail_mono.trans (htail_eval.le.trans ?_)
      have hbp : 0 ≤ b ^ (2 * α - 1) := Real.rpow_nonneg (zero_le_one.trans hb1.le) _
      have hdenom : 0 < 1 - 2 * α := by linarith
      calc α ^ 2 * (1 - b ^ (2 * α - 1)) / (1 - 2 * α)
          ≤ α ^ 2 * 1 / (1 - 2 * α) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg α)) hdenom.le
        _ = α ^ 2 / (1 - 2 * α) := by ring
    linarith [hsplit, hhead_bound 1 zero_le_one le_rfl]

/-- Scaling estimate for $\int_0^{t_1} [(t_2 - s)^\alpha - (t_1 - s)^\alpha]^2\,ds$ for all
$0 \le t_1 \le t_2$ and $\alpha \in (-1/2, 1/2)$. -/
theorem rpow_sub_rpow_sq_integral_le {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) :
    ∃ C > 0, ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      ∫ s in (0 : ℝ)..t₁, ((t₂ - s) ^ α - (t₁ - s) ^ α) ^ 2 ≤ C * (t₂ - t₁) ^ (2 * α + 1) := by
  let C : ℝ := 2 * max 1 ((2 : ℝ) ^ (2 * α)) + 2 / (2 * α + 1) + α ^ 2 / (1 - 2 * α)
  have hC : 0 < C := by
    have h1 : 0 < 2 * max 1 ((2 : ℝ) ^ (2 * α)) :=
      mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have h2 : 0 ≤ 2 / (2 * α + 1) := div_nonneg (by norm_num) (by linarith)
    have h3 : 0 ≤ α ^ 2 / (1 - 2 * α) := div_nonneg (sq_nonneg _) (by linarith)
    linarith
  refine ⟨C, hC, fun t₁ t₂ ht₁ h12 ↦ ?_⟩
  rcases h12.eq_or_lt with rfl | h_lt
  · simp only [sub_self, zero_pow two_ne_zero, intervalIntegral.integral_zero]
    exact mul_nonneg hC.le (Real.rpow_nonneg le_rfl _)
  · let h : ℝ := t₂ - t₁
    have hh : 0 < h := sub_pos.mpr h_lt
    have hsub : ∫ s in (0 : ℝ)..t₁, ((t₂ - s) ^ α - (t₁ - s) ^ α) ^ 2 =
        ∫ u in (0 : ℝ)..t₁, ((h + u) ^ α - u ^ α) ^ 2 := by
      have hfun : (fun s : ℝ ↦ ((t₂ - s) ^ α - (t₁ - s) ^ α) ^ 2) =
          fun s : ℝ ↦ ((h + (t₁ - s)) ^ α - (t₁ - s) ^ α) ^ 2 := by
        ext s; simp [h]
      rw [hfun, intervalIntegral.integral_comp_sub_left
        (fun u ↦ ((h + u) ^ α - u ^ α) ^ 2) t₁]
      simp
    have hmul : ∫ u in (0 : ℝ)..t₁, ((h + u) ^ α - u ^ α) ^ 2 =
        h * ∫ x in (0 : ℝ)..(t₁ / h), ((h + h * x) ^ α - (h * x) ^ α) ^ 2 := by
      have hm := intervalIntegral.integral_comp_mul_left
        (fun u ↦ ((h + u) ^ α - u ^ α) ^ 2) hh.ne' (a := 0) (b := t₁ / h)
      rw [mul_zero, mul_div_cancel₀ _ hh.ne'] at hm
      rw [hm, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
    have hpull : ∫ x in (0 : ℝ)..(t₁ / h), ((h + h * x) ^ α - (h * x) ^ α) ^ 2 =
        h ^ (2 * α) * ∫ x in (0 : ℝ)..(t₁ / h), ((1 + x) ^ α - x ^ α) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (div_nonneg ht₁ hh.le)] at hx
      have hx0 : 0 ≤ x := hx.1
      have h1x : 0 ≤ 1 + x := by linarith
      have hpow1 : (h + h * x) ^ α = h ^ α * (1 + x) ^ α := by
        rw [show h + h * x = h * (1 + x) by ring, Real.mul_rpow hh.le h1x]
      have hpow2 : (h * x) ^ α = h ^ α * x ^ α := Real.mul_rpow hh.le hx0
      have hp_sq : (h ^ α) ^ 2 = h ^ (2 * α) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hh.le, mul_comm α 2]
      rw [hpow1, hpow2, ← mul_sub, mul_pow, hp_sq]
    have h2α1_eq : h * h ^ (2 * α) = h ^ (2 * α + 1) := by
      rw [Real.rpow_add hh, Real.rpow_one, mul_comm]
    calc ∫ s in (0 : ℝ)..t₁, ((t₂ - s) ^ α - (t₁ - s) ^ α) ^ 2
        = h * (h ^ (2 * α) * ∫ x in (0 : ℝ)..(t₁ / h), ((1 + x) ^ α - x ^ α) ^ 2) := by
          rw [hsub, hmul, hpull]
      _ = h ^ (2 * α + 1) * ∫ x in (0 : ℝ)..(t₁ / h), ((1 + x) ^ α - x ^ α) ^ 2 := by
          rw [← mul_assoc, h2α1_eq]
      _ ≤ h ^ (2 * α + 1) * C :=
          mul_le_mul_of_nonneg_left (integral_one_add_sub_rpow_sq_le hα_lo hα_hi
            (div_nonneg ht₁ hh.le)) (Real.rpow_nonneg hh.le _)
      _ = C * (t₂ - t₁) ^ (2 * α + 1) := by rw [mul_comm]

/-- Combined fractional Volterra kernel $L^2$ increment estimate for $0 \le t_1 \le t_2$. -/
theorem fractional_kernel_increment_sq_le {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    (hα_hi : α < 1 / 2) :
    ∃ C > 0, ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      (∫ s in (0 : ℝ)..t₁, ((t₂ - s) ^ α - (t₁ - s) ^ α) ^ 2) +
        (∫ s in t₁..t₂, (t₂ - s) ^ (2 * α)) ≤ C * (t₂ - t₁) ^ (2 * α + 1) := by
  obtain ⟨C₀, hC₀, hhead⟩ := rpow_sub_rpow_sq_integral_le hα_lo hα_hi
  have h2α1 : 0 < 2 * α + 1 := by linarith
  refine ⟨C₀ + 1 / (2 * α + 1), by positivity, fun t₁ t₂ ht₁ h12 ↦ ?_⟩
  have htail : ∫ s in t₁..t₂, (t₂ - s) ^ (2 * α) = (t₂ - t₁) ^ (2 * α + 1) / (2 * α + 1) :=
    TauCeti.integral_sub_rpow (by linarith) t₁ t₂
  calc (∫ s in (0 : ℝ)..t₁, ((t₂ - s) ^ α - (t₁ - s) ^ α) ^ 2) +
        (∫ s in t₁..t₂, (t₂ - s) ^ (2 * α))
      ≤ C₀ * (t₂ - t₁) ^ (2 * α + 1) + (t₂ - t₁) ^ (2 * α + 1) / (2 * α + 1) := by
        rw [htail]; exact add_le_add (hhead t₁ t₂ ht₁ h12) le_rfl
    _ = (C₀ + 1 / (2 * α + 1)) * (t₂ - t₁) ^ (2 * α + 1) := by ring

theorem intervalIntegrable_euler_sub_sq {n : ℕ} (hn : 0 < n) {α t₁ t₂ : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    IntervalIntegrable (fun s ↦ ((t₂ - etaGrid n s) ^ α - (t₁ - etaGrid n s) ^ α) ^ 2)
      volume 0 t₁ := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁]
  have hmeas : Measurable (fun s ↦ ((t₂ - etaGrid n s) ^ α - (t₁ - etaGrid n s) ^ α) ^ 2) :=
    (((measurable_const.sub (measurable_etaGrid n)).pow_const α).sub
      ((measurable_const.sub (measurable_etaGrid n)).pow_const α)).pow_const 2
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁).mp
    (intervalIntegrable_rpow_sub_sq hα_lo ht₁ h12)
  rcases le_or_gt α 1 with hα1 | hα1
  · refine hi.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs ((t₂ - s) ^ α - (t₁ - s) ^ α)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_rpow_sub_etaGrid_le hn hα1 hs.1.le hs.2 h12) 2
  · have hcont_bd := (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := t₁)
      (c := 4 * (t₂ ^ α) ^ 2))
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁).mp hcont_bd).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hte1 : 0 ≤ t₁ - etaGrid n s := sub_nonneg.mpr ((etaGrid_le hn hs.1.le).trans hs.2.le)
    have hte2 : 0 ≤ t₂ - etaGrid n s := hte1.trans (sub_le_sub_right h12 _)
    have hp1 : (t₁ - etaGrid n s) ^ α ≤ t₂ ^ α :=
      Real.rpow_le_rpow hte1 ((sub_le_self t₁ (etaGrid_nonneg n s)).trans h12) (by linarith)
    have hp2 : (t₂ - etaGrid n s) ^ α ≤ t₂ ^ α :=
      Real.rpow_le_rpow hte2 (sub_le_self t₂ (etaGrid_nonneg n s)) (by linarith)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := Real.rpow_nonneg hte1 α
    have h2 := Real.rpow_nonneg hte2 α
    nlinarith [sq_nonneg ((t₂ - etaGrid n s) ^ α + (t₁ - etaGrid n s) ^ α), hp1, hp2]

theorem intervalIntegrable_euler_tail_sq {n : ℕ} (hn : 0 < n) {α t₁ t₂ : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    IntervalIntegrable (fun s ↦ (t₂ - etaGrid n s) ^ (2 * α)) volume t₁ t₂ := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h12]
  have hmeas : Measurable (fun s ↦ (t₂ - etaGrid n s) ^ (2 * α)) :=
    (measurable_const.sub (measurable_etaGrid n)).pow_const (2 * α)
  by_cases hα0 : 0 ≤ α
  · refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le h12).mp
        (intervalIntegrable_const (c := t₂ ^ (2 * α)))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs0 : 0 ≤ s := ht₁.trans hs.1.le
    have hte : 0 ≤ t₂ - etaGrid n s := sub_nonneg.mpr ((etaGrid_le hn hs0).trans hs.2.le)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hte _)]
    exact Real.rpow_le_rpow hte (sub_le_self t₂ (etaGrid_nonneg n s)) (by linarith)
  · push Not at hα0
    have hi : IntervalIntegrable (fun s ↦ (t₂ - s) ^ (2 * α)) volume t₁ t₂ :=
      TauCeti.intervalIntegrable_sub_rpow (by linarith) t₁ t₂
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le h12).mp hi).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs0 : 0 ≤ s := ht₁.trans hs.1.le
    have hts : 0 < t₂ - s := sub_pos.mpr hs.2
    have hte : 0 ≤ t₂ - etaGrid n s := hts.le.trans (sub_le_sub_left (etaGrid_le hn hs0) t₂)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hte _)]
    exact Real.rpow_le_rpow_of_nonpos hts (sub_le_sub_left (etaGrid_le hn hs0) t₂) (by linarith)

/-- Sharp Euler kernel $L^2$ tail integral estimate on $[t_1, t_2]$, isolating the boundary
discrepancy term $\mathbf{1}_{\alpha \ge 0} n^{-2\alpha} (t_2 - t_1)$ explaining why literal
`\eqref{rglo}` fails for $\alpha \in (0, 1/2)$ when $|t_2 - t_1| \ll 1/n$. -/
theorem euler_kernel_tail_sq_le {n : ℕ} (hn : 0 < n) {α t₁ t₂ : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    (hα_hi : α < 1 / 2) (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    ∫ s in t₁..t₂, (t₂ - etaGrid n s) ^ (2 * α) ≤
      (t₂ - t₁) ^ (2 * α + 1) / (2 * α + 1) +
        if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * (t₂ - t₁) else 0 := by
  have hint_l := intervalIntegrable_euler_tail_sq hn hα_lo ht₁ h12
  by_cases hα0 : 0 ≤ α
  · rw [ite_eq_left hα0]
    have hint_r : IntervalIntegrable
        (fun s ↦ (t₂ - s) ^ (2 * α) + (n : ℝ) ^ (-(2 * α))) volume t₁ t₂ :=
      (TauCeti.intervalIntegrable_sub_rpow (by linarith) t₁ t₂).add intervalIntegrable_const
    have hmono := intervalIntegral_mono_Ioo h12 hint_l hint_r ?_
    · rw [intervalIntegral.integral_add (TauCeti.intervalIntegrable_sub_rpow (by linarith) t₁ t₂)
          intervalIntegrable_const,
        TauCeti.integral_sub_rpow (by linarith) t₁ t₂,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (t₂ - t₁)] at hmono
      exact hmono
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs0 : 0 ≤ s := ht₁.trans hs.1.le
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hts : 0 ≤ t₂ - s := sub_nonneg.mpr hs.2.le
      have hte : 0 ≤ t₂ - etaGrid n s := hts.trans (sub_le_sub_left (etaGrid_le hn hs0) t₂)
      have hle_add : t₂ - etaGrid n s ≤ (t₂ - s) + (n : ℝ)⁻¹ := by
        linarith [self_sub_etaGrid_le_inv hn s]
      have hp1 : (t₂ - etaGrid n s) ^ (2 * α) ≤ ((t₂ - s) + (n : ℝ)⁻¹) ^ (2 * α) :=
        Real.rpow_le_rpow hte hle_add (by linarith)
      have hp2 := rpow_add_le_add_rpow (r := 2 * α) (by linarith) (by linarith) hts
        (inv_nonneg.mpr hn_pos.le)
      have hnp : ((n : ℝ)⁻¹) ^ (2 * α) = (n : ℝ) ^ (-(2 * α)) := by
        rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_mul hn_pos.le, neg_one_mul]
      linarith [hp1, hp2, hnp]
  · rw [ite_eq_right hα0, add_zero]
    push Not at hα0
    have hint_r : IntervalIntegrable (fun s ↦ (t₂ - s) ^ (2 * α)) volume t₁ t₂ :=
      TauCeti.intervalIntegrable_sub_rpow (by linarith) t₁ t₂
    have hmono := intervalIntegral_mono_Ioo h12 hint_l hint_r ?_
    · rwa [TauCeti.integral_sub_rpow (by linarith) t₁ t₂] at hmono
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs0 : 0 ≤ s := ht₁.trans hs.1.le
      have hts : 0 < t₂ - s := sub_pos.mpr hs.2
      exact Real.rpow_le_rpow_of_nonpos hts (sub_le_sub_left (etaGrid_le hn hs0) t₂) (by linarith)

/-- Sharp Euler Volterra kernel $L^2$ increment estimate for $0 \le t_1 \le t_2$ and
$\alpha \in (-1/2, 1/2)$. -/
theorem euler_kernel_increment_sq_le {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) :
    ∃ C > 0, ∀ n : ℕ, 0 < n → ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      (∫ s in (0 : ℝ)..t₁, ((t₂ - etaGrid n s) ^ α - (t₁ - etaGrid n s) ^ α) ^ 2) +
        (∫ s in t₁..t₂, (t₂ - etaGrid n s) ^ (2 * α)) ≤
          C * ((t₂ - t₁) ^ (2 * α + 1) +
            if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * (t₂ - t₁) else 0) := by
  obtain ⟨C₀, hC₀, hhead_rpow⟩ := rpow_sub_rpow_sq_integral_le hα_lo hα_hi
  have h2α1 : 0 < 2 * α + 1 := by linarith
  refine ⟨C₀ + 1 / (2 * α + 1) + 1, by positivity, fun n hn t₁ t₂ ht₁ h12 ↦ ?_⟩
  have hhead_mono : ∫ s in (0 : ℝ)..t₁, ((t₂ - etaGrid n s) ^ α - (t₁ - etaGrid n s) ^ α) ^ 2 ≤
      ∫ s in (0 : ℝ)..t₁, ((t₂ - s) ^ α - (t₁ - s) ^ α) ^ 2 := by
    refine intervalIntegral_mono_Ioo ht₁ (intervalIntegrable_euler_sub_sq hn hα_lo ht₁ h12)
      (intervalIntegrable_rpow_sub_sq hα_lo ht₁ h12) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [← sq_abs, ← sq_abs ((t₂ - s) ^ α - (t₁ - s) ^ α)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_rpow_sub_etaGrid_le hn (by linarith) hs.1.le hs.2 h12) 2
  have hhead := hhead_mono.trans (hhead_rpow t₁ t₂ ht₁ h12)
  have htail := euler_kernel_tail_sq_le hn hα_lo hα_hi ht₁ h12
  let E : ℝ := if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * (t₂ - t₁) else 0
  have hE_nn : 0 ≤ E := by
    dsimp only [E]
    split_ifs <;> positivity
  have hpow_nn : 0 ≤ (t₂ - t₁) ^ (2 * α + 1) := Real.rpow_nonneg (sub_nonneg.mpr h12) _
  have h1 : (t₂ - t₁) ^ (2 * α + 1) / (2 * α + 1) =
      (1 / (2 * α + 1)) * (t₂ - t₁) ^ (2 * α + 1) := by ring
  calc (∫ s in (0 : ℝ)..t₁, ((t₂ - etaGrid n s) ^ α - (t₁ - etaGrid n s) ^ α) ^ 2) +
        (∫ s in t₁..t₂, (t₂ - etaGrid n s) ^ (2 * α))
      ≤ C₀ * (t₂ - t₁) ^ (2 * α + 1) +
          ((1 / (2 * α + 1)) * (t₂ - t₁) ^ (2 * α + 1) + E) := by
        rw [← h1]; exact add_le_add hhead htail
    _ = (C₀ + 1 / (2 * α + 1)) * (t₂ - t₁) ^ (2 * α + 1) + 1 * E := by ring
    _ ≤ (C₀ + 1 / (2 * α + 1) + 1) * ((t₂ - t₁) ^ (2 * α + 1) + E) := by
        have hpos : (0 : ℝ) < 1 / (2 * α + 1) := div_pos zero_lt_one h2α1
        nlinarith [hC₀, hE_nn, hpow_nn, hpos]

/-! ### 2. `Ioc`-predictable left-endpoint grid and `BrownianIntegrable` / BDG helpers -/

/-- `Ioc`-predictable left-endpoint step function on `ℝ≥0`, matching `etaGrid` everywhere except
at grid points `{k / n | k ∈ ℕ}`. -/
def etaLeft (n : ℕ) (s : ℝ≥0) : ℝ≥0 :=
  if n = 0 then 0
  else if s = 0 then 0
  else ((Nat.ceil ((s : ℝ≥0) * n) - 1 : ℕ) : ℝ≥0) / n

theorem etaLeft_def (n : ℕ) (s : ℝ≥0) :
    etaLeft n s =
      if n = 0 then 0
      else if s = 0 then 0
      else ((Nat.ceil ((s : ℝ≥0) * n) - 1 : ℕ) : ℝ≥0) / n := by rfl

@[simp]
theorem etaLeft_zero_step (s : ℝ≥0) : etaLeft 0 s = 0 := by simp [etaLeft_def]

@[simp]
theorem etaLeft_zero (n : ℕ) : etaLeft n 0 = 0 := by
  rw [etaLeft_def]
  split_ifs with hn hs
  · rfl
  · rfl
  · exact absurd rfl hs

theorem etaLeft_le (n : ℕ) (s : ℝ≥0) : etaLeft n s ≤ s := by
  rw [etaLeft_def]
  split_ifs with hn hs
  · exact zero_le
  · exact zero_le
  · have hn_pos : (0 : ℝ≥0) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hmul_pos : 0 < s * n := mul_pos (pos_iff_ne_zero.mpr hs) hn_pos
    have hceil_pos : 1 ≤ Nat.ceil (s * n) := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hmul_pos)
    have hsub_le : ((Nat.ceil (s * n) - 1 : ℕ) : ℝ≥0) < s * n := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_natCast,
        Nat.cast_sub hceil_pos, Nat.cast_one, sub_lt_iff_lt_add]
      exact_mod_cast Nat.ceil_lt_add_one hmul_pos.le
    exact (div_le_iff₀ hn_pos).mpr hsub_le.le

theorem etaLeft_eq_of_mem_Ioc {n k : ℕ} (hn : 0 < n) {s : ℝ≥0}
    (hs : s ∈ Ioc ((k : ℝ≥0) / n) (((k + 1 : ℕ) : ℝ≥0) / n)) :
    etaLeft n s = (k : ℝ≥0) / n := by
  have hn_pos : (0 : ℝ≥0) < n := Nat.cast_pos.mpr hn
  have hs0 : s ≠ 0 := (lt_of_le_of_lt zero_le hs.1).ne'
  rw [etaLeft_def, ite_eq_right hn.ne', ite_eq_right hs0]
  have h1 : (k : ℝ≥0) < s * n := (div_lt_iff₀ hn_pos).mp hs.1
  have h2 : s * n ≤ (k.succ : ℝ≥0) := by
    have := (le_div_iff₀ hn_pos).mp hs.2
    push_cast at this ⊢
    exact this
  have hceil : Nat.ceil (s * n) = k + 1 :=
    (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr ⟨by exact_mod_cast h1, h2⟩
  rw [hceil, Nat.add_sub_cancel]

theorem etaLeft_coe_eq_etaGrid {n : ℕ} (hn : 0 < n) {s : ℝ≥0}
    (hs_not : ∀ k : ℕ, (s : ℝ) ≠ (k : ℝ) / n) :
    (etaLeft n s : ℝ) = etaGrid n (s : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let k : ℕ := Nat.floor ((n : ℝ) * (s : ℝ))
  have hk_lo : (k : ℝ) / n ≤ (s : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    exact (Nat.floor_le (mul_nonneg hn_pos.le s.coe_nonneg)).trans_eq (mul_comm _ _)
  have hk_hi : (s : ℝ) < ((k + 1 : ℕ) : ℝ) / n := by
    rw [lt_div_iff₀ hn_pos]
    push_cast
    exact (Nat.lt_floor_add_one _).trans_eq' (mul_comm _ _)
  have hk_lt : (k : ℝ) / n < (s : ℝ) := lt_of_le_of_ne hk_lo (hs_not k).symm
  have hs_mem : s ∈ Ioc ((k : ℝ≥0) / n) (((k + 1 : ℕ) : ℝ≥0) / n) := by
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_lt_coe]; simpa using hk_lt
    · rw [← NNReal.coe_le_coe]; simpa using hk_hi.le
  rw [etaLeft_eq_of_mem_Ioc hn hs_mem, etaGrid_eq_of_mem_Ico hn hk_lo hk_hi]
  simp

theorem etaLeft_coe_ae_eq_etaGrid {n : ℕ} (hn : 0 < n) :
    (fun s : ℝ≥0 ↦ (etaLeft n s : ℝ)) =ᵐ[nnvolume] fun s ↦ etaGrid n (s : ℝ) := by
  let S : Set ℝ≥0 := Set.range (fun k : ℕ ↦ (k : ℝ≥0) / n)
  have hS_null : nnvolume S = 0 := (Set.countable_range _).measure_zero nnvolume
  filter_upwards [compl_mem_ae_iff.mpr hS_null] with s hs
  refine etaLeft_coe_eq_etaGrid hn fun k hk ↦ hs ?_
  refine ⟨k, NNReal.eq ?_⟩
  simpa using hk.symm

theorem measurable_etaLeft (n : ℕ) : Measurable (etaLeft n) := by
  classical
  by_cases hn : n = 0
  · subst hn
    have hfun : etaLeft 0 = fun _ ↦ 0 := by ext s; simp
    rw [hfun]
    exact measurable_const
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    intro A hA
    have he : (etaLeft n) ⁻¹' A =
        (if (0 : ℝ≥0) ∈ A then {0} else ∅) ∪
          ⋃ k : ℕ, if ((k : ℝ≥0) / n) ∈ A then
            Ioc ((k : ℝ≥0) / n) (((k + 1 : ℕ) : ℝ≥0) / n) else ∅ := by
      ext s
      simp only [mem_preimage, mem_union, mem_iUnion]
      constructor
      · intro hs
        rcases eq_or_ne s 0 with rfl | hs0
        · refine Or.inl ?_
          simp only [etaLeft_zero] at hs
          simp [hs]
        · have hs0_pos : 0 < s := pos_iff_ne_zero.mpr hs0
          refine Or.inr ⟨Nat.ceil (s * n) - 1, ?_⟩
          have hn_r : (0 : ℝ≥0) < n := Nat.cast_pos.mpr hn_pos
          have hceil_pos : 1 ≤ Nat.ceil (s * n) :=
            Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hs0_pos hn_r))
          have hmem : s ∈ Ioc (((Nat.ceil (s * n) - 1 : ℕ) : ℝ≥0) / n)
              ((((Nat.ceil (s * n) - 1 + 1 : ℕ) : ℝ≥0) / n)) := by
            rw [Nat.sub_add_cancel hceil_pos]
            refine ⟨(div_lt_iff₀ hn_r).mpr ?_, (le_div_iff₀ hn_r).mpr (Nat.le_ceil _)⟩
            rw [← NNReal.coe_lt_coe, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_natCast,
              Nat.cast_sub hceil_pos, Nat.cast_one, sub_lt_iff_lt_add]
            exact_mod_cast Nat.ceil_lt_add_one (mul_nonneg hs0_pos.le hn_r.le)
          rw [etaLeft_eq_of_mem_Ioc hn_pos hmem] at hs
          rw [ite_eq_left hs]
          exact hmem
      · rintro (h0 | ⟨k, hk⟩)
        · by_cases hmem : (0 : ℝ≥0) ∈ A
          · simp only [ite_eq_left hmem, mem_singleton_iff] at h0
            simpa [h0, etaLeft_zero] using hmem
          · simp only [ite_eq_right hmem, mem_empty_iff_false] at h0
        · by_cases hmem : ((k : ℝ≥0) / n) ∈ A
          · simp only [ite_eq_left hmem] at hk
            rwa [etaLeft_eq_of_mem_Ioc hn_pos hk]
          · simp only [ite_eq_right hmem, mem_empty_iff_false] at hk
    rw [he]
    refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun k ↦ ?_)
    · by_cases hmem : (0 : ℝ≥0) ∈ A <;> simp [hmem]
    · by_cases hmem : ((k : ℝ≥0) / n) ∈ A <;> simp [hmem, measurableSet_Ioc]

theorem isStronglyPredictable_time_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → ℝ} {G : ℝ≥0 → Ω → ℝ}
    (hf : Measurable f) (hG : IsStronglyPredictable ℱ G) :
    IsStronglyPredictable ℱ (fun s ω ↦ f s * G s ω) :=
  (hf.comp ℱ.measurable_fst_predictable).stronglyMeasurable.mul hG

theorem isStronglyPredictable_etaLeft_comp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ} (hZ : StronglyAdapted ℱ Z) (n : ℕ) :
    IsStronglyPredictable ℱ (fun s ω ↦ Z (etaLeft n s) ω) := by
  by_cases hn : n = 0
  · simp_rw [hn, etaLeft_zero_step]
    exact (StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (hZ 0).mono (ℱ.mono bot_le)) (fun _ ↦ continuous_const))
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hmeas : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ Z (etaLeft n p.1) p.2) := by
      intro A hA
      have he : (fun p : ℝ≥0 × Ω ↦ Z (etaLeft n p.1) p.2) ⁻¹' A =
          ({0} ×ˢ (Z 0 ⁻¹' A)) ∪ ⋃ k : ℕ,
            Ioc ((k : ℝ≥0) / n) (((k + 1 : ℕ) : ℝ≥0) / n) ×ˢ (Z ((k : ℝ≥0) / n) ⁻¹' A) := by
        ext p
        simp only [mem_preimage, mem_union, mem_prod, mem_singleton_iff, mem_iUnion]
        constructor
        · intro hp
          rcases eq_or_ne p.1 0 with h0 | hp0
          · exact Or.inl ⟨h0, by simpa [h0, etaLeft_zero] using hp⟩
          · have hp0_pos : 0 < p.1 := pos_iff_ne_zero.mpr hp0
            refine Or.inr ⟨Nat.ceil (p.1 * n) - 1, ?_, ?_⟩
            · have hn_r : (0 : ℝ≥0) < n := Nat.cast_pos.mpr hn_pos
              have hceil_pos : 1 ≤ Nat.ceil (p.1 * n) :=
                Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hp0_pos hn_r))
              rw [Nat.sub_add_cancel hceil_pos]
              refine ⟨(div_lt_iff₀ hn_r).mpr ?_, (le_div_iff₀ hn_r).mpr (Nat.le_ceil _)⟩
              rw [← NNReal.coe_lt_coe, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_natCast,
                Nat.cast_sub hceil_pos, Nat.cast_one, sub_lt_iff_lt_add]
              exact_mod_cast Nat.ceil_lt_add_one (mul_nonneg hp0_pos.le hn_r.le)
            · rw [etaLeft_def, ite_eq_right hn, ite_eq_right hp0] at hp
              exact hp
        · rintro (⟨h0, hp⟩ | ⟨k, ht, hp⟩)
          · simpa [h0, etaLeft_zero] using hp
          · simpa only [etaLeft_eq_of_mem_Ioc hn_pos ht] using hp
      rw [he]
      exact (measurableSet_predictable_singleton_bot_prod ((hZ 0).measurable hA)).union
        (.iUnion fun k ↦ measurableSet_predictable_Ioc_prod _ _ ((hZ _).measurable hA))
    exact hmeas.stronglyMeasurable

theorem map_coe_nnvolume_restrict_Ioc (t : ℝ≥0) :
    (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]

theorem integrableOn_Ioc_nnvolume_iff (t : ℝ≥0) {f : ℝ → ℝ} (hf : Measurable f) :
    IntegrableOn (fun s : ℝ≥0 ↦ f (s : ℝ)) (Ioc (0 : ℝ≥0) t) nnvolume ↔
      IntervalIntegrable f volume 0 (t : ℝ) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
  change Integrable (fun s : ℝ≥0 ↦ f (s : ℝ)) (nnvolume.restrict (Ioc (0 : ℝ≥0) t)) ↔
    Integrable f (volume.restrict (Ioc (0 : ℝ) (t : ℝ)))
  rw [← map_coe_nnvolume_restrict_Ioc t, integrable_map_measure hf.aestronglyMeasurable
    NNReal.continuous_coe.aemeasurable]
  rfl

theorem setIntegral_Ioc_nnvolume_eq_interval (t : ℝ≥0) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ s in Ioc (0 : ℝ≥0) t, f (s : ℝ) ∂nnvolume = ∫ s in (0 : ℝ)..(t : ℝ), f s := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  change ∫ s : ℝ≥0, f (s : ℝ) ∂(nnvolume.restrict (Ioc (0 : ℝ≥0) t)) =
    ∫ r, f r ∂(volume.restrict (Ioc (0 : ℝ) (t : ℝ)))
  rw [← map_coe_nnvolume_restrict_Ioc t,
    integral_map NNReal.continuous_coe.aemeasurable hf.aestronglyMeasurable]

/-! ### 3. `BrownianIntegrable` criteria and Volterra $L^{2k}$ / $L^p$ BDG bounds -/

/-- For a strongly predictable process `G` and finite `P`, the map `s ↦ (eLpNorm (G s) q P).toReal`
is measurable on `ℝ≥0`. -/
theorem measurable_eLpNorm_toReal_of_isStronglyPredictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyPredictable ℱ G) {k : ℕ} (hk : 1 ≤ k) :
    Measurable (fun s : ℝ≥0 ↦ (eLpNorm (G s) (2 * k : ℕ) P).toReal) := by
  have hunc_meas : Measurable (Function.uncurry G) :=
    (hG.mono ℱ.predictable_le_prod).measurable
  have h2k_pos : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k)
  have hpow_meas : Measurable (fun p : ℝ≥0 × Ω ↦ ‖Function.uncurry G p‖ₑ ^ ((2 * k : ℕ) : ℝ)) :=
    (hunc_meas.eNorm).pow_const _
  have hlin_meas : Measurable (fun s : ℝ≥0 ↦ ∫⁻ ω, ‖G s ω‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂P) := by
    simpa [Function.uncurry] using hpow_meas.lintegral_prod_right'
  have hrpow_meas :
      Measurable (fun s : ℝ≥0 ↦
        ((∫⁻ ω, ‖G s ω‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂P) ^ (((2 * k : ℕ) : ℝ)⁻¹)).toReal) :=
    (hlin_meas.pow_const _).ennreal_toReal
  have heq : (fun s : ℝ≥0 ↦ (eLpNorm (G s) (2 * k : ℕ) P).toReal) =
      fun s : ℝ≥0 ↦
        ((∫⁻ ω, ‖G s ω‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂P) ^ (((2 * k : ℕ) : ℝ)⁻¹)).toReal := by
    ext s
    have hGs : AEStronglyMeasurable (G s) P :=
      (hunc_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top (2 * k)) hGs, ENNReal.toReal_natCast, one_div]
  rw [heq]
  exact hrpow_meas

/-- Sufficient criterion for `BrownianIntegrable` from strong predictability and dominated
`L²(P)` bounds on each compact horizon `(0, T]`. -/
theorem brownianIntegrable_of_eLpNorm_two_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H)
    (hH_lp : ∀ T : ℝ≥0, ∀ s ∈ Ioc 0 T, MemLp (H s) 2 P)
    (hH_dom : ∀ T : ℝ≥0, ∃ B : ℝ≥0 → ℝ,
      (∀ s ∈ Ioc 0 T, (eLpNorm (H s) 2 P).toReal ≤ B s) ∧
      IntegrableOn (fun s ↦ (B s) ^ 2) (Ioc 0 T) nnvolume) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hH_pred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  obtain ⟨B, hB_le, hB_int⟩ := hH_dom T
  have haesm : AEStronglyMeasurable (Function.uncurry H) ((nnvolume.restrict (Ioc 0 T)).prod P) :=
    (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  change (∫⁻ p, ‖(Function.uncurry H ^ 2) p‖ₑ ∂(nnvolume.restrict (Ioc 0 T)).prod P) < ∞
  rw [lintegral_prod _ (haesm.pow 2).eNorm]
  have hinner : ∀ s ∈ Ioc 0 T,
      (∫⁻ ω, ‖(Function.uncurry H ^ 2) (s, ω)‖ₑ ∂P) ≤ ‖(B s) ^ 2‖ₑ := fun s hs ↦ by
    have hHs := hH_lp T s hs
    have hle2 : eLpNorm (H s) 2 P ≤ ENNReal.ofReal (B s) :=
      le_of_eq_of_le (ENNReal.ofReal_toReal hHs.eLpNorm_ne_top).symm
        (ENNReal.ofReal_le_ofReal (hB_le s hs))
    have hL2_sq : ∫⁻ ω, ‖H s ω‖ₑ ^ (2 : ℝ) ∂P = eLpNorm (H s) 2 P ^ (2 : ℝ) := by
      have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2)
        ENNReal.ofNat_ne_top hHs.aestronglyMeasurable
      rw [ENNReal.toReal_ofNat, one_div] at he
      rw [he, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
    have hB_nn : 0 ≤ B s := ENNReal.toReal_nonneg.trans (hB_le s hs)
    calc ∫⁻ ω, ‖(Function.uncurry H ^ 2) (s, ω)‖ₑ ∂P
        = ∫⁻ ω, ‖H s ω‖ₑ ^ (2 : ℝ) ∂P := lintegral_congr fun ω ↦ by
          simp only [Pi.pow_apply, Function.uncurry_apply_pair, eNorm_pow, ENNReal.rpow_two]
      _ = eLpNorm (H s) 2 P ^ (2 : ℝ) := hL2_sq
      _ ≤ (ENNReal.ofReal (B s)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hle2 (by norm_num)
      _ = ‖(B s) ^ 2‖ₑ := by
          rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hB_nn 2,
            Real.eNorm_eq_ofReal (sq_nonneg _)]
  calc ∫⁻ s in Ioc 0 T, (∫⁻ ω, ‖(Function.uncurry H ^ 2) (s, ω)‖ₑ ∂P) ∂nnvolume
      ≤ ∫⁻ s in Ioc 0 T, ‖(B s) ^ 2‖ₑ ∂nnvolume :=
        setLIntegral_mono' measurableSet_Ioc hinner
    _ < ∞ := hasFiniteIntegral_iff_eNorm.mp hB_int.2

/-- A deterministic measurable kernel supported on `[0, t)` multiplied by a strongly predictable
process `G` with dominated `L^{2k}` norm on `(0, t]` is `BrownianIntegrable` on all horizons. -/
theorem brownianIntegrable_kernel_mul_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {t : ℝ≥0} {f : ℝ → ℝ} (hf : Measurable f) (hf_zero : ∀ s : ℝ, (t : ℝ) ≤ s → f s = 0)
    {G : ℝ≥0 → Ω → ℝ} (hG_pred : IsStronglyPredictable ℱ G)
    {k : ℕ} (hk : 1 ≤ k) (hG_lp : ∀ s ∈ Ioc 0 t, MemLp (G s) (2 * k : ℕ) P)
    {B : ℝ → ℝ} (hB_meas : Measurable B)
    (hB_le : ∀ s ∈ Ioc 0 t, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ B (s : ℝ))
    (hB_int : IntervalIntegrable (fun s ↦ (f s * B s) ^ 2) volume 0 (t : ℝ)) :
    BrownianIntegrable ℱ P (fun s ω ↦ f (s : ℝ) * G s ω) := by
  have hf_meas_nn : Measurable (fun s : ℝ≥0 ↦ f (s : ℝ)) := hf.comp NNReal.continuous_coe.measurable
  refine brownianIntegrable_of_eLpNorm_two_le (isStronglyPredictable_time_mul hf_meas_nn hG_pred)
    (fun T s hs ↦ ?_) (fun T ↦ ?_)
  · by_cases hst : s ≤ t
    · have h2k_ge : (2 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
      exact ((hG_lp s ⟨hs.1, hst⟩).mono_exponent h2k_ge).const_mul (f (s : ℝ))
    · have hfs0 : f (s : ℝ) = 0 := hf_zero (s : ℝ) (by exact_mod_cast (lt_of_not_ge hst).le)
      simp only [hfs0, zero_mul]
      exact MemLp.zero
  · refine ⟨fun s : ℝ≥0 ↦ |f (s : ℝ) * B (s : ℝ)|, fun s hs ↦ ?_, ?_⟩
    · by_cases hst : s ≤ t
      · have hs_mem : s ∈ Ioc 0 t := ⟨hs.1, hst⟩
        have hGs_2k := hG_lp s hs_mem
        have h2k_ge : (2 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
        have hGs_2 : MemLp (G s) 2 P := hGs_2k.mono_exponent h2k_ge
        have hle2 : (eLpNorm (G s) 2 P).toReal ≤ B (s : ℝ) :=
          (ENNReal.toReal_mono hGs_2k.eLpNorm_ne_top
            (eLpNorm_le_eLpNorm_of_exponent_le h2k_ge)).trans (hB_le s hs_mem)
        have heq_mul : (fun ω ↦ f (s : ℝ) * G s ω) = f (s : ℝ) • G s := by
          ext ω; simp [smul_eq_mul]
        dsimp only
        rw [heq_mul, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
          ENNReal.toReal_ofReal (abs_nonneg _), abs_mul]
        exact mul_le_mul_of_nonneg_left
          (hle2.trans (le_abs_self _)) (abs_nonneg _)
      · have hfs0 : f (s : ℝ) = 0 := hf_zero (s : ℝ) (by exact_mod_cast (lt_of_not_ge hst).le)
        simp [hfs0]
    · have hmeas_fb : Measurable (fun s : ℝ ↦ (f s * B s) ^ 2) := (hf.mul hB_meas).pow_const 2
      have hsq_eq : (fun s : ℝ≥0 ↦ (|f (s : ℝ) * B (s : ℝ)|) ^ 2) =
          fun s : ℝ≥0 ↦ (f (s : ℝ) * B (s : ℝ)) ^ 2 := by
        ext s; exact sq_abs _
      rw [hsq_eq, integrableOn_Ioc_nnvolume_iff T hmeas_fb]
      by_cases hTt : T ≤ t
      · exact hB_int.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨T.coe_nonneg, by exact_mod_cast hTt⟩)))
      · have htT : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast (lt_of_not_ge hTt).le
        have htail : IntervalIntegrable (fun s ↦ (f s * B s) ^ 2) volume (t : ℝ) (T : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le htT]
          refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le htT).mp
            (intervalIntegrable_const (c := (0 : ℝ)))).congr_fun ?_ measurableSet_Ioo
          intro s hs
          simp [hf_zero s hs.1.le]
        exact hB_int.trans htail

/-- Constant-$L^{2k}$ version of `brownianIntegrable_kernel_mul_of_le`. -/
theorem brownianIntegrable_kernel_mul_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {t : ℝ≥0} {f : ℝ → ℝ} (hf : Measurable f) (hf_zero : ∀ s : ℝ, (t : ℝ) ≤ s → f s = 0)
    {G : ℝ≥0 → Ω → ℝ} (hG_pred : IsStronglyPredictable ℱ G)
    {k : ℕ} (hk : 1 ≤ k) (hG_lp : ∀ s ∈ Ioc 0 t, MemLp (G s) (2 * k : ℕ) P)
    {M : ℝ} (hG_le : ∀ s ∈ Ioc 0 t, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ M)
    (hf_int : IntervalIntegrable (fun s ↦ (f s) ^ 2) volume 0 (t : ℝ)) :
    BrownianIntegrable ℱ P (fun s ω ↦ f (s : ℝ) * G s ω) := by
  refine brownianIntegrable_kernel_mul_of_le hf hf_zero hG_pred hk hG_lp measurable_const hG_le ?_
  simpa only [mul_pow] using hf_int.mul_const (M ^ 2)

/-- Combined `MemLp` and even-integer BDG moment inequality for deterministic-kernel Itô
integrals `∫₀^t f(s) G_s dW_s` under a measurable `L^{2k}` envelope `B(s)`. -/
theorem kernel_itoIntegral_two_mul_of_le_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ≥0} {f : ℝ → ℝ} (hf : Measurable f)
    (hf_zero : ∀ s : ℝ, (t : ℝ) ≤ s → f s = 0)
    {G : ℝ≥0 → Ω → ℝ} (hG_pred : IsStronglyPredictable ℱ G)
    (hG_lp : ∀ s ∈ Ioc 0 t, MemLp (G s) (2 * k : ℕ) P)
    {B : ℝ → ℝ} (hB_meas : Measurable B)
    (hB_le : ∀ s ∈ Ioc 0 t, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ B (s : ℝ))
    (hB_int : IntervalIntegrable (fun s ↦ (f s * B s) ^ 2) volume 0 (t : ℝ)) :
    MemLp (hW.itoIntegral (fun s ω ↦ f (s : ℝ) * G s ω) t) (2 * k : ℕ) P ∧
      (eLpNorm (hW.itoIntegral (fun s ω ↦ f (s : ℝ) * G s ω) t) (2 * k : ℕ) P).toReal ≤
        Real.sqrt (k * (2 * k - 1)) * Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (f s * B s) ^ 2) := by
  have hbi := brownianIntegrable_kernel_mul_of_le hf hf_zero hG_pred hk hG_lp hB_meas hB_le hB_int
  have hH_lp : ∀ s ∈ Ioc 0 t, MemLp (fun ω ↦ f (s : ℝ) * G s ω) (2 * k : ℕ) P :=
    fun s hs ↦ (hG_lp s hs).const_mul (f (s : ℝ))
  have hB_le' : ∀ s ∈ Ioc 0 t,
      (eLpNorm (fun ω ↦ f (s : ℝ) * G s ω) (2 * k : ℕ) P).toReal ≤ |f (s : ℝ) * B (s : ℝ)| := by
    intro s hs
    have heq_mul : (fun ω ↦ f (s : ℝ) * G s ω) = f (s : ℝ) • G s := by
      ext ω; simp [smul_eq_mul]
    rw [heq_mul, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_mul]
    exact mul_le_mul_of_nonneg_left ((hB_le s hs).trans (le_abs_self _)) (abs_nonneg _)
  have hmeas_fb : Measurable (fun s : ℝ ↦ (f s * B s) ^ 2) := (hf.mul hB_meas).pow_const 2
  have hB_int' :
      IntegrableOn (fun s : ℝ≥0 ↦ (|f (s : ℝ) * B (s : ℝ)|) ^ 2) (Ioc (0 : ℝ≥0) t) nnvolume := by
    have hsq_eq : (fun s : ℝ≥0 ↦ (|f (s : ℝ) * B (s : ℝ)|) ^ 2) =
        fun s : ℝ≥0 ↦ (f (s : ℝ) * B (s : ℝ)) ^ 2 := by
      ext s; exact sq_abs _
    rw [hsq_eq, integrableOn_Ioc_nnvolume_iff t hmeas_fb]
    exact hB_int
  have hmem := hW.memLp_itoIntegral_two_mul_of_le hc hk hbi hH_lp hB_le' hB_int'
  have hbd := hW.eLpNorm_itoIntegral_two_mul_le_of_le hc hk hbi hH_lp hB_le' hB_int'
  have hint_eq : ∫ s in Ioc (0 : ℝ≥0) t, (|f (s : ℝ) * B (s : ℝ)|) ^ 2 ∂nnvolume =
      ∫ s in (0 : ℝ)..(t : ℝ), (f s * B s) ^ 2 := by
    have hsq_eq : (fun s : ℝ≥0 ↦ (|f (s : ℝ) * B (s : ℝ)|) ^ 2) =
        fun s : ℝ≥0 ↦ (f (s : ℝ) * B (s : ℝ)) ^ 2 := by
      ext s; exact sq_abs _
    rw [hsq_eq, setIntegral_Ioc_nnvolume_eq_interval t hmeas_fb]
  rw [hint_eq] at hbd
  exact ⟨hmem, hbd⟩

theorem memLp_kernel_itoIntegral_two_mul_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ≥0} {f : ℝ → ℝ} (hf : Measurable f)
    (hf_zero : ∀ s : ℝ, (t : ℝ) ≤ s → f s = 0)
    {G : ℝ≥0 → Ω → ℝ} (hG_pred : IsStronglyPredictable ℱ G)
    (hG_lp : ∀ s ∈ Ioc 0 t, MemLp (G s) (2 * k : ℕ) P)
    {B : ℝ → ℝ} (hB_meas : Measurable B)
    (hB_le : ∀ s ∈ Ioc 0 t, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ B (s : ℝ))
    (hB_int : IntervalIntegrable (fun s ↦ (f s * B s) ^ 2) volume 0 (t : ℝ)) :
    MemLp (hW.itoIntegral (fun s ω ↦ f (s : ℝ) * G s ω) t) (2 * k : ℕ) P :=
  (kernel_itoIntegral_two_mul_of_le_aux hW hc hk hf hf_zero hG_pred hG_lp hB_meas hB_le hB_int).1

theorem eLpNorm_kernel_itoIntegral_two_mul_le_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ≥0} {f : ℝ → ℝ} (hf : Measurable f)
    (hf_zero : ∀ s : ℝ, (t : ℝ) ≤ s → f s = 0)
    {G : ℝ≥0 → Ω → ℝ} (hG_pred : IsStronglyPredictable ℱ G)
    (hG_lp : ∀ s ∈ Ioc 0 t, MemLp (G s) (2 * k : ℕ) P)
    {B : ℝ → ℝ} (hB_meas : Measurable B)
    (hB_le : ∀ s ∈ Ioc 0 t, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ B (s : ℝ))
    (hB_int : IntervalIntegrable (fun s ↦ (f s * B s) ^ 2) volume 0 (t : ℝ)) :
    (eLpNorm (hW.itoIntegral (fun s ω ↦ f (s : ℝ) * G s ω) t) (2 * k : ℕ) P).toReal ≤
      Real.sqrt (k * (2 * k - 1)) * Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (f s * B s) ^ 2) :=
  (kernel_itoIntegral_two_mul_of_le_aux hW hc hk hf hf_zero hG_pred hG_lp hB_meas hB_le hB_int).2

/-- Constant-$L^{2k}$ version of `eLpNorm_kernel_itoIntegral_two_mul_le_of_le`. -/
theorem eLpNorm_kernel_itoIntegral_two_mul_le_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ≥0} {f : ℝ → ℝ} (hf : Measurable f)
    (hf_zero : ∀ s : ℝ, (t : ℝ) ≤ s → f s = 0)
    {G : ℝ≥0 → Ω → ℝ} (hG_pred : IsStronglyPredictable ℱ G)
    (hG_lp : ∀ s ∈ Ioc 0 t, MemLp (G s) (2 * k : ℕ) P)
    {M : ℝ} (hM : 0 ≤ M) (hG_le : ∀ s ∈ Ioc 0 t, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ M)
    (hf_int : IntervalIntegrable (fun s ↦ (f s) ^ 2) volume 0 (t : ℝ)) :
    (eLpNorm (hW.itoIntegral (fun s ω ↦ f (s : ℝ) * G s ω) t) (2 * k : ℕ) P).toReal ≤
      Real.sqrt (k * (2 * k - 1)) * M * Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (f s) ^ 2) := by
  have hB_int : IntervalIntegrable (fun s ↦ (f s * M) ^ 2) volume 0 (t : ℝ) := by
    simpa only [mul_pow] using hf_int.mul_const (M ^ 2)
  have hbd := eLpNorm_kernel_itoIntegral_two_mul_le_of_le hW hc hk hf hf_zero hG_pred hG_lp
    measurable_const hG_le hB_int
  have hpull : ∫ s in (0 : ℝ)..(t : ℝ), (f s * M) ^ 2 =
      M ^ 2 * ∫ s in (0 : ℝ)..(t : ℝ), (f s) ^ 2 := by
    simp_rw [mul_pow, mul_comm _ (M ^ 2), intervalIntegral.integral_const_mul]
  rw [hpull, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM] at hbd
  linarith [hbd]

/-- For kernels `f₁, f₂` vanishing above `t₁ ≤ t₂`, subtracting their Itô integrals at `t₂` and
`t₁` reduces `P`-a.e. to the single Itô integral of `(f₂ - f₁) * G` up to `t₂`. -/
theorem itoIntegral_kernel_sub_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {t₁ t₂ : ℝ≥0} (h12 : t₁ ≤ t₂) {f₁ f₂ : ℝ → ℝ}
    (hf₁_zero : ∀ s : ℝ, (t₁ : ℝ) ≤ s → f₁ s = 0)
    {G : ℝ≥0 → Ω → ℝ}
    (hH₁ : BrownianIntegrable ℱ P (fun s ω ↦ f₁ (s : ℝ) * G s ω))
    (hH₂ : BrownianIntegrable ℱ P (fun s ω ↦ f₂ (s : ℝ) * G s ω)) :
    (fun ω ↦ hW.itoIntegral (fun s ω ↦ f₂ (s : ℝ) * G s ω) t₂ ω -
        hW.itoIntegral (fun s ω ↦ f₁ (s : ℝ) * G s ω) t₁ ω) =ᵐ[P]
      hW.itoIntegral (fun s ω ↦ (f₂ (s : ℝ) - f₁ (s : ℝ)) * G s ω) t₂ := by
  let H₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ f₁ (s : ℝ) * G s ω
  let H₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦ f₂ (s : ℝ) * G s ω
  have hcut_eq : (fun s ω ↦ if s ≤ t₁ then H₁ s ω else 0) = H₁ := by
    ext s ω
    split_ifs with hst
    · rfl
    · have hts : (t₁ : ℝ) ≤ (s : ℝ) := by exact_mod_cast (lt_of_not_ge hst).le
      simp [H₁, hf₁_zero (s : ℝ) hts]
  have hstop : hW.itoIntegral H₁ t₂ =ᵐ[P] hW.itoIntegral H₁ t₁ := by
    have hind := (hW.itoIntegral_indicator_Iic_indist hc hH₁ t₁).ae_eq_eval t₂
    rw [hcut_eq, min_eq_right h12] at hind
    exact hind
  have hsub := (hW.itoIntegral_sub_indist hc hH₂ hH₁).ae_eq_eval t₂
  have hlin : (H₂ - H₁) = fun (s : ℝ≥0) (ω : Ω) ↦ (f₂ (s : ℝ) - f₁ (s : ℝ)) * G s ω := by
    ext s ω; simp [H₁, H₂, sub_mul]
  rw [hlin] at hsub
  filter_upwards [hstop, hsub] with ω hs1 hs2
  simp only [Pi.sub_apply] at hs2
  change hW.itoIntegral H₂ t₂ ω - hW.itoIntegral H₁ t₁ ω =
    hW.itoIntegral (fun s ω ↦ (f₂ (s : ℝ) - f₁ (s : ℝ)) * G s ω) t₂ ω
  linarith [hs1, hs2]

theorem intervalIntegrable_volterraKernel_sq {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {t : ℝ}
    (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ (volterraKernel α t s) ^ 2) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
    (TauCeti.intervalIntegrable_sub_rpow (r := 2 * α) (by linarith) 0 t)
  refine hi.congr_fun ?_ measurableSet_Ioo
  intro s hs
  dsimp only
  have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
  rw [volterraKernel_def, ite_eq_left hs.2, ← Real.rpow_two, ← Real.rpow_mul hts, mul_comm α 2]

theorem intervalIntegrable_eulerVolterraKernel_sq {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ (eulerVolterraKernel n α t s) ^ 2) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
    (intervalIntegrable_euler_tail_sq hn hα_lo le_rfl ht)
  refine hi.congr_fun ?_ measurableSet_Ioo
  intro s hs
  dsimp only
  have hte : 0 ≤ t - etaGrid n s := sub_nonneg.mpr ((etaGrid_le hn hs.1.le).trans hs.2.le)
  rw [eulerVolterraKernel_def, ite_eq_left hs.2, ← Real.rpow_two, ← Real.rpow_mul hte, mul_comm α 2]

/-- $L^{2k}$ increment bound for the Volterra Itô integral `∫₀^t (t - s)^α G_s dW_s`. -/
theorem eLpNorm_volterraItoIntegral_sub_two_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) :
    ∃ C > 0, ∀ {k : ℕ}, 1 ≤ k → ∀ {t₁ t₂ : ℝ≥0}, t₁ ≤ t₂ →
      ∀ {G : ℝ≥0 → Ω → ℝ}, IsStronglyPredictable ℱ G →
      (∀ s ∈ Ioc 0 t₂, MemLp (G s) (2 * k : ℕ) P) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ s ∈ Ioc 0 t₂, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ M) →
      (eLpNorm (fun ω ↦
          hW.itoIntegral (fun s ω ↦ volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω) t₂ ω -
          hW.itoIntegral (fun s ω ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω) t₁ ω)
        (2 * k : ℕ) P).toReal ≤
          Real.sqrt (k * (2 * k - 1)) * M * Real.sqrt C *
            ((t₂ : ℝ) - (t₁ : ℝ)) ^ (α + 1 / 2) := by
  obtain ⟨C, hC, hker⟩ := fractional_kernel_increment_sq_le hα_lo hα_hi
  refine ⟨C, hC, fun {k} hk {t₁ t₂} h12 {G} hG_pred hG_lp {M} hM hG_le ↦ ?_⟩
  have h12r : (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h12
  have hf1_zero : ∀ s : ℝ, (t₁ : ℝ) ≤ s → volterraKernel α (t₁ : ℝ) s = 0 := fun s hs ↦ by
    simp [volterraKernel_def, not_lt.mpr hs]
  have hf2_zero : ∀ s : ℝ, (t₂ : ℝ) ≤ s → volterraKernel α (t₂ : ℝ) s = 0 := fun s hs ↦ by
    simp [volterraKernel_def, not_lt.mpr hs]
  have hf1_int := intervalIntegrable_volterraKernel_sq hα_lo t₁.coe_nonneg
  have hf2_int := intervalIntegrable_volterraKernel_sq hα_lo t₂.coe_nonneg
  have hG_lp1 : ∀ s ∈ Ioc 0 t₁, MemLp (G s) (2 * k : ℕ) P :=
    fun s hs ↦ hG_lp s ⟨hs.1, hs.2.trans h12⟩
  have hG_le1 : ∀ s ∈ Ioc 0 t₁, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ M :=
    fun s hs ↦ hG_le s ⟨hs.1, hs.2.trans h12⟩
  have hH1 : BrownianIntegrable ℱ P (fun s ω ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω) :=
    brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t₁ : ℝ)) hf1_zero
      hG_pred hk hG_lp1 hG_le1 hf1_int
  have hH2 : BrownianIntegrable ℱ P (fun s ω ↦ volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω) :=
    brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t₂ : ℝ)) hf2_zero
      hG_pred hk hG_lp hG_le hf2_int
  have hae := itoIntegral_kernel_sub_ae_eq hW hc h12 hf1_zero hH1 hH2
  have hdiff_meas :
      Measurable (fun s ↦ volterraKernel α (t₂ : ℝ) s - volterraKernel α (t₁ : ℝ) s) :=
    (measurable_volterraKernel α (t₂ : ℝ)).sub (measurable_volterraKernel α (t₁ : ℝ))
  have hdiff_zero : ∀ s : ℝ, (t₂ : ℝ) ≤ s →
      volterraKernel α (t₂ : ℝ) s - volterraKernel α (t₁ : ℝ) s = 0 := fun s hs ↦ by
    rw [hf2_zero s hs, hf1_zero s (h12r.trans hs), sub_zero]
  have hdiff_head : IntervalIntegrable
      (fun s ↦ (volterraKernel α (t₂ : ℝ) s - volterraKernel α (t₁ : ℝ) s) ^ 2)
      volume 0 (t₁ : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le t₁.coe_nonneg]
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le t₁.coe_nonneg).mp
      (intervalIntegrable_rpow_sub_sq hα_lo t₁.coe_nonneg h12r)).congr_fun ?_ measurableSet_Ioo
    intro s hs
    simp [volterraKernel_def, hs.2, hs.2.trans_le h12r]
  have hdiff_tail : IntervalIntegrable
      (fun s ↦ (volterraKernel α (t₂ : ℝ) s - volterraKernel α (t₁ : ℝ) s) ^ 2)
      volume (t₁ : ℝ) (t₂ : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h12r]
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le h12r).mp
      (TauCeti.intervalIntegrable_sub_rpow (r := 2 * α)
        (by linarith) (t₁ : ℝ) (t₂ : ℝ))).congr_fun ?_ measurableSet_Ioo
    intro s hs
    dsimp only
    have hts : 0 ≤ (t₂ : ℝ) - s := sub_nonneg.mpr hs.2.le
    rw [volterraKernel_def, volterraKernel_def, ite_eq_left hs.2,
      ite_eq_right (not_lt.mpr hs.1.le), sub_zero, ← Real.rpow_two, ← Real.rpow_mul hts,
      mul_comm α 2]
  have hdiff_int := hdiff_head.trans hdiff_tail
  have hbd := eLpNorm_kernel_itoIntegral_two_mul_le_const hW hc hk hdiff_meas hdiff_zero
    hG_pred hG_lp hM hG_le hdiff_int
  have hint_eq1 : ∫ s in (0 : ℝ)..(t₁ : ℝ),
      (volterraKernel α (t₂ : ℝ) s - volterraKernel α (t₁ : ℝ) s) ^ 2 =
      ∫ s in (0 : ℝ)..(t₁ : ℝ), (((t₂ : ℝ) - s) ^ α - ((t₁ : ℝ) - s) ^ α) ^ 2 := by
    rw [intervalIntegral.integral_of_le t₁.coe_nonneg,
      intervalIntegral.integral_of_le t₁.coe_nonneg,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    simp [volterraKernel_def, hs.2, hs.2.trans_le h12r]
  have hint_eq2 : ∫ s in (t₁ : ℝ)..(t₂ : ℝ),
      (volterraKernel α (t₂ : ℝ) s - volterraKernel α (t₁ : ℝ) s) ^ 2 =
      ∫ s in (t₁ : ℝ)..(t₂ : ℝ), ((t₂ : ℝ) - s) ^ (2 * α) := by
    rw [intervalIntegral.integral_of_le h12r, intervalIntegral.integral_of_le h12r,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 ≤ (t₂ : ℝ) - s := sub_nonneg.mpr hs.2.le
    rw [volterraKernel_def, volterraKernel_def, ite_eq_left hs.2,
      ite_eq_right (not_lt.mpr hs.1.le), sub_zero, ← Real.rpow_two, ← Real.rpow_mul hts,
      mul_comm α 2]
  have hint_sum : ∫ s in (0 : ℝ)..(t₂ : ℝ),
      (volterraKernel α (t₂ : ℝ) s - volterraKernel α (t₁ : ℝ) s) ^ 2 ≤
      C * ((t₂ : ℝ) - (t₁ : ℝ)) ^ (2 * α + 1) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hdiff_head hdiff_tail,
      hint_eq1, hint_eq2]
    exact hker (t₁ : ℝ) (t₂ : ℝ) t₁.coe_nonneg h12r
  have hsqrt_le : Real.sqrt (∫ s in (0 : ℝ)..(t₂ : ℝ),
      (volterraKernel α (t₂ : ℝ) s - volterraKernel α (t₁ : ℝ) s) ^ 2) ≤
      Real.sqrt C * ((t₂ : ℝ) - (t₁ : ℝ)) ^ (α + 1 / 2) := by
    refine (Real.sqrt_le_sqrt hint_sum).trans_eq ?_
    have hdt : 0 ≤ (t₂ : ℝ) - (t₁ : ℝ) := sub_nonneg.mpr h12r
    rw [Real.sqrt_mul hC.le, Real.sqrt_eq_rpow ((t₂ - t₁ : ℝ) ^ (2 * α + 1)),
      ← Real.rpow_mul hdt]
    ring_nf
  rw [eLpNorm_congr_ae hae]
  calc (eLpNorm (hW.itoIntegral (fun s ω ↦
        (volterraKernel α (t₂ : ℝ) (s : ℝ) - volterraKernel α (t₁ : ℝ) (s : ℝ)) * G s ω) t₂)
        (2 * k : ℕ) P).toReal
      ≤ Real.sqrt (k * (2 * k - 1)) * M *
          Real.sqrt (∫ s in (0 : ℝ)..(t₂ : ℝ),
            (volterraKernel α (t₂ : ℝ) s - volterraKernel α (t₁ : ℝ) s) ^ 2) := hbd
    _ ≤ Real.sqrt (k * (2 * k - 1)) * M * (Real.sqrt C * ((t₂ : ℝ) - (t₁ : ℝ)) ^ (α + 1 / 2)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = Real.sqrt (k * (2 * k - 1)) * M * Real.sqrt C * ((t₂ : ℝ) - (t₁ : ℝ)) ^ (α + 1 / 2) := by
        ring

/-- Sharp $L^{2k}$ increment bound for the Euler-discretized Volterra Itô integral
`∫₀^t (t - η_n(s))^α G_s dW_s`. -/
theorem eLpNorm_eulerItoIntegral_sub_two_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ {k : ℕ}, 1 ≤ k → ∀ {t₁ t₂ : ℝ≥0}, t₁ ≤ t₂ →
      ∀ {G : ℝ≥0 → Ω → ℝ}, IsStronglyPredictable ℱ G →
      (∀ s ∈ Ioc 0 t₂, MemLp (G s) (2 * k : ℕ) P) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ s ∈ Ioc 0 t₂, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ M) →
      (eLpNorm (fun ω ↦
          hW.itoIntegral (fun s ω ↦ eulerVolterraKernel n α (t₂ : ℝ) (s : ℝ) * G s ω) t₂ ω -
          hW.itoIntegral (fun s ω ↦ eulerVolterraKernel n α (t₁ : ℝ) (s : ℝ) * G s ω) t₁ ω)
        (2 * k : ℕ) P).toReal ≤
          Real.sqrt (k * (2 * k - 1)) * M * Real.sqrt C *
            Real.sqrt (((t₂ : ℝ) - (t₁ : ℝ)) ^ (2 * α + 1) +
              if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * ((t₂ : ℝ) - (t₁ : ℝ)) else 0) := by
  obtain ⟨C, hC, hker⟩ := euler_kernel_increment_sq_le hα_lo hα_hi
  refine ⟨C, hC, fun {n} hn {k} hk {t₁ t₂} h12 {G} hG_pred hG_lp {M} hM hG_le ↦ ?_⟩
  have h12r : (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h12
  have hf1_zero : ∀ s : ℝ, (t₁ : ℝ) ≤ s → eulerVolterraKernel n α (t₁ : ℝ) s = 0 := fun s hs ↦ by
    simp [eulerVolterraKernel_def, not_lt.mpr hs]
  have hf2_zero : ∀ s : ℝ, (t₂ : ℝ) ≤ s → eulerVolterraKernel n α (t₂ : ℝ) s = 0 := fun s hs ↦ by
    simp [eulerVolterraKernel_def, not_lt.mpr hs]
  have hf1_int := intervalIntegrable_eulerVolterraKernel_sq hn hα_lo t₁.coe_nonneg
  have hf2_int := intervalIntegrable_eulerVolterraKernel_sq hn hα_lo t₂.coe_nonneg
  have hG_lp1 : ∀ s ∈ Ioc 0 t₁, MemLp (G s) (2 * k : ℕ) P :=
    fun s hs ↦ hG_lp s ⟨hs.1, hs.2.trans h12⟩
  have hG_le1 : ∀ s ∈ Ioc 0 t₁, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ M :=
    fun s hs ↦ hG_le s ⟨hs.1, hs.2.trans h12⟩
  have hH1 : BrownianIntegrable ℱ P (fun s ω ↦ eulerVolterraKernel n α (t₁ : ℝ) (s : ℝ) * G s ω) :=
    brownianIntegrable_kernel_mul_const (measurable_eulerVolterraKernel n α (t₁ : ℝ)) hf1_zero
      hG_pred hk hG_lp1 hG_le1 hf1_int
  have hH2 : BrownianIntegrable ℱ P (fun s ω ↦ eulerVolterraKernel n α (t₂ : ℝ) (s : ℝ) * G s ω) :=
    brownianIntegrable_kernel_mul_const (measurable_eulerVolterraKernel n α (t₂ : ℝ)) hf2_zero
      hG_pred hk hG_lp hG_le hf2_int
  have hae := itoIntegral_kernel_sub_ae_eq hW hc h12 hf1_zero hH1 hH2
  have hdiff_meas : Measurable
      (fun s ↦ eulerVolterraKernel n α (t₂ : ℝ) s - eulerVolterraKernel n α (t₁ : ℝ) s) :=
    (measurable_eulerVolterraKernel n α (t₂ : ℝ)).sub
      (measurable_eulerVolterraKernel n α (t₁ : ℝ))
  have hdiff_zero : ∀ s : ℝ, (t₂ : ℝ) ≤ s →
      eulerVolterraKernel n α (t₂ : ℝ) s - eulerVolterraKernel n α (t₁ : ℝ) s = 0 := fun s hs ↦ by
    rw [hf2_zero s hs, hf1_zero s (h12r.trans hs), sub_zero]
  have hdiff_head : IntervalIntegrable
      (fun s ↦ (eulerVolterraKernel n α (t₂ : ℝ) s - eulerVolterraKernel n α (t₁ : ℝ) s) ^ 2)
      volume 0 (t₁ : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le t₁.coe_nonneg]
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le t₁.coe_nonneg).mp
      (intervalIntegrable_euler_sub_sq hn hα_lo t₁.coe_nonneg h12r)).congr_fun ?_
      measurableSet_Ioo
    intro s hs
    simp [eulerVolterraKernel_def, hs.2, hs.2.trans_le h12r]
  have hdiff_tail : IntervalIntegrable
      (fun s ↦ (eulerVolterraKernel n α (t₂ : ℝ) s - eulerVolterraKernel n α (t₁ : ℝ) s) ^ 2)
      volume (t₁ : ℝ) (t₂ : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h12r]
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le h12r).mp
      (intervalIntegrable_euler_tail_sq hn hα_lo t₁.coe_nonneg h12r)).congr_fun ?_
      measurableSet_Ioo
    intro s hs
    dsimp only
    have hs0 : 0 ≤ s := t₁.coe_nonneg.trans hs.1.le
    have hte : 0 ≤ (t₂ : ℝ) - etaGrid n s :=
      sub_nonneg.mpr ((etaGrid_le hn hs0).trans hs.2.le)
    rw [eulerVolterraKernel_def, eulerVolterraKernel_def, ite_eq_left hs.2,
      ite_eq_right (not_lt.mpr hs.1.le), sub_zero, ← Real.rpow_two, ← Real.rpow_mul hte,
      mul_comm α 2]
  have hdiff_int := hdiff_head.trans hdiff_tail
  have hbd := eLpNorm_kernel_itoIntegral_two_mul_le_const hW hc hk hdiff_meas hdiff_zero
    hG_pred hG_lp hM hG_le hdiff_int
  have hint_eq1 : ∫ s in (0 : ℝ)..(t₁ : ℝ),
      (eulerVolterraKernel n α (t₂ : ℝ) s - eulerVolterraKernel n α (t₁ : ℝ) s) ^ 2 =
      ∫ s in (0 : ℝ)..(t₁ : ℝ),
        (((t₂ : ℝ) - etaGrid n s) ^ α - ((t₁ : ℝ) - etaGrid n s) ^ α) ^ 2 := by
    rw [intervalIntegral.integral_of_le t₁.coe_nonneg,
      intervalIntegral.integral_of_le t₁.coe_nonneg,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    simp [eulerVolterraKernel_def, hs.2, hs.2.trans_le h12r]
  have hint_eq2 : ∫ s in (t₁ : ℝ)..(t₂ : ℝ),
      (eulerVolterraKernel n α (t₂ : ℝ) s - eulerVolterraKernel n α (t₁ : ℝ) s) ^ 2 =
      ∫ s in (t₁ : ℝ)..(t₂ : ℝ), ((t₂ : ℝ) - etaGrid n s) ^ (2 * α) := by
    rw [intervalIntegral.integral_of_le h12r, intervalIntegral.integral_of_le h12r,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs0 : 0 ≤ s := t₁.coe_nonneg.trans hs.1.le
    have hte : 0 ≤ (t₂ : ℝ) - etaGrid n s :=
      sub_nonneg.mpr ((etaGrid_le hn hs0).trans hs.2.le)
    rw [eulerVolterraKernel_def, eulerVolterraKernel_def, ite_eq_left hs.2,
      ite_eq_right (not_lt.mpr hs.1.le), sub_zero, ← Real.rpow_two, ← Real.rpow_mul hte,
      mul_comm α 2]
  have hint_sum : ∫ s in (0 : ℝ)..(t₂ : ℝ),
      (eulerVolterraKernel n α (t₂ : ℝ) s - eulerVolterraKernel n α (t₁ : ℝ) s) ^ 2 ≤
      C * (((t₂ : ℝ) - (t₁ : ℝ)) ^ (2 * α + 1) +
        if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * ((t₂ : ℝ) - (t₁ : ℝ)) else 0) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hdiff_head hdiff_tail,
      hint_eq1, hint_eq2]
    exact hker n hn (t₁ : ℝ) (t₂ : ℝ) t₁.coe_nonneg h12r
  have hsqrt_le : Real.sqrt (∫ s in (0 : ℝ)..(t₂ : ℝ),
      (eulerVolterraKernel n α (t₂ : ℝ) s - eulerVolterraKernel n α (t₁ : ℝ) s) ^ 2) ≤
      Real.sqrt C * Real.sqrt (((t₂ : ℝ) - (t₁ : ℝ)) ^ (2 * α + 1) +
        if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * ((t₂ : ℝ) - (t₁ : ℝ)) else 0) := by
    refine (Real.sqrt_le_sqrt hint_sum).trans_eq (Real.sqrt_mul hC.le _)
  rw [eLpNorm_congr_ae hae]
  calc (eLpNorm (hW.itoIntegral (fun s ω ↦
        (eulerVolterraKernel n α (t₂ : ℝ) (s : ℝ) - eulerVolterraKernel n α (t₁ : ℝ) (s : ℝ)) *
          G s ω) t₂)
        (2 * k : ℕ) P).toReal
      ≤ Real.sqrt (k * (2 * k - 1)) * M *
          Real.sqrt (∫ s in (0 : ℝ)..(t₂ : ℝ),
            (eulerVolterraKernel n α (t₂ : ℝ) s - eulerVolterraKernel n α (t₁ : ℝ) s) ^ 2) := hbd
    _ ≤ Real.sqrt (k * (2 * k - 1)) * M *
          (Real.sqrt C * Real.sqrt (((t₂ : ℝ) - (t₁ : ℝ)) ^ (2 * α + 1) +
            if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * ((t₂ : ℝ) - (t₁ : ℝ)) else 0)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = Real.sqrt (k * (2 * k - 1)) * M * Real.sqrt C *
          Real.sqrt (((t₂ : ℝ) - (t₁ : ℝ)) ^ (2 * α + 1) +
            if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * ((t₂ : ℝ) - (t₁ : ℝ)) else 0) := by
        ring

/-- Convert an even-integer `L^{2k}(P)` bound to an arbitrary real `L^p(P)` (`0 < p ≤ 2 * k`)
moment bound `∫ |f|^p dP ≤ R^p` on a probability space. -/
theorem integral_rpow_abs_le_of_eLpNorm_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {k : ℕ}
    (hf : MemLp f (2 * k : ℕ) P) {p : ℝ} (hp : 0 < p) (hpk : p ≤ (2 * k : ℕ))
    {R : ℝ} (hR : 0 ≤ R) (hle : (eLpNorm f (2 * k : ℕ) P).toReal ≤ R) :
    ∫ ω, |f ω| ^ p ∂P ≤ R ^ p := by
  have hp_le : ENNReal.ofReal p ≤ (2 * k : ℕ) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hpk
  have hf_p : MemLp f (ENNReal.ofReal p) P := hf.mono_exponent hp_le
  have he_le : eLpNorm f (ENNReal.ofReal p) P ≤ ENNReal.ofReal R :=
    (eLpNorm_le_eLpNorm_of_exponent_le hp_le).trans
      (le_of_eq_of_le (ENNReal.ofReal_toReal hf.eLpNorm_ne_top).symm (ENNReal.ofReal_le_ofReal hle))
  have hl_eq : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P = eLpNorm f (ENNReal.ofReal p) P ^ p := by
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hf_p.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hp.le, one_div] at he
    rw [he, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  have hl_le : ∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂P ≤ ENNReal.ofReal (R ^ p) := by
    have hcongr : (fun ω ↦ ENNReal.ofReal (|f ω| ^ p)) = fun ω ↦ ‖f ω‖ₑ ^ p := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    rw [hcongr, hl_eq, ← ENNReal.ofReal_rpow_of_nonneg hR hp.le]
    exact ENNReal.rpow_le_rpow he_le hp.le
  have hint_eq : ∫ ω, |f ω| ^ p ∂P = (∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂P).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact (hf_p.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable.congr
      (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
  rw [hint_eq]
  exact ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hR _) hl_le

end

end

end Papers.arxiv_2203_02460
